#!/usr/bin/env python3
"""
Suite 2: Quantum Ring-Polymer Cavity Molecular Dynamics (RP-CMD / TRPMD, float64 GPU).

Quantizes BOTH all N anharmonic molecules AND all M cavity photon modes with P ring-polymer beads
at room-temperature mid-IR quantumness (hbar = 1.0 -> beta*hbar*omega_well = 6.325,
and deep-quantum check hbar = 1.25 -> beta*hbar*omega_well = 7.91).

Exact normal-mode free-ring-polymer propagator (Cayley/exact rotation) + PILE equilibrium sampling
with centroid clamping q_bar_0 = 0 -> release with antithetic +/-p_bar_0 pairs.

Blocks:
  2A: Finite-Bead Quantum Centroid Free-Energy Barrier Shift DeltaDeltaF^ddagger_QM(N, M, P, hbar) via
      Matsubara TI with common-random-number variance reduction
  2B: Explicit-Photon Quantum RP-CMD & TRPMD Resonance Scan at N=1 (P=1, 8, 16, 32 convergence)
  2C: Explicit-Photon Quantum RP-CMD N-Scaling (N = 1..4,096 at P=16, fixed Omega_R=1.5)
  2D: Explicit-Photon Quantum RP-CMD Multi-Mode M/N Collapse ((N=256, M=64) vs (N=4, M=1), P=16)
"""
import json
import math
import time
import torch

torch.manual_seed(202602)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 5.0
KBT = 1.0
OMEGA_WELL = math.sqrt(8.0 * EB)     # 6.32455532
OMEGA_BARRIER = math.sqrt(4.0 * EB)  # 4.47213595
DENOM_BC = math.sqrt(KBT / (2.0 * math.pi))


def build_rp_normal_modes(P, hbar):
    """
    Build orthonormal real normal-mode transform C (P x P) and exact free ring-polymer
    frequencies w_nm (P,) for P beads (P=1 or even P>=2).
    Row 0 is the centroid mode (w_nm[0] = 0).
    """
    if P == 1:
        C = torch.ones((1, 1), device=device, dtype=dtype)
        w_nm = torch.zeros(1, device=device, dtype=dtype)
        return C, w_nm
    if P % 2 != 0:
        raise ValueError("P must be 1 or an even integer")
    omega_P = P * KBT / hbar
    C = torch.zeros((P, P), device=device, dtype=dtype)
    w_nm = torch.zeros(P, device=device, dtype=dtype)
    b = torch.arange(P, device=device, dtype=dtype)
    C[0, :] = 1.0 / math.sqrt(P)
    w_nm[0] = 0.0
    row = 1
    for k in range(1, P // 2):
        angle = 2.0 * math.pi * k * b / P
        C[row, :] = math.sqrt(2.0 / P) * torch.cos(angle)
        w_nm[row] = 2.0 * omega_P * math.sin(math.pi * k / P)
        row += 1
        C[row, :] = math.sqrt(2.0 / P) * torch.sin(angle)
        w_nm[row] = 2.0 * omega_P * math.sin(math.pi * k / P)
        row += 1
    # Nyquist mode
    C[row, :] = ((-1.0) ** b) / math.sqrt(P)
    w_nm[row] = 2.0 * omega_P
    # Orthogonality check
    err = torch.max(torch.abs(C @ C.T - torch.eye(P, device=device, dtype=dtype))).item()
    if err > 1e-12:
        raise RuntimeError(f"Normal-mode matrix C not orthogonal: max_err={err}")
    return C, w_nm


def make_free_rp_propagator(w_nm, hdt):
    """Exact rotation coefficients for half-step free ring-polymer propagation."""
    cos_w = torch.cos(w_nm * hdt)
    sin_w = torch.sin(w_nm * hdt)
    # Safe sin(w*hdt)/w for w=0 -> hdt
    sinc_h = torch.where(w_nm > 1e-14, sin_w / w_nm.clamp_min(1e-14), torch.full_like(w_nm, hdt))
    w_sin = w_nm * sin_w
    return cos_w, sinc_h, w_sin


def rp_free_step(q, p, C, cos_w, sinc_h, w_sin):
    """Exact free ring-polymer propagation over hdt along last axis (beads P)."""
    if q.shape[-1] == 1:
        q.add_(p, alpha=sinc_h[0].item())
        return
    # Transform to normal modes: q_nm = q @ C.T
    q_nm = q @ C.T
    p_nm = p @ C.T
    q_new = cos_w * q_nm + sinc_h * p_nm
    p_new = -w_sin * q_nm + cos_w * p_nm
    q.copy_(q_new @ C)
    p.copy_(p_new @ C)


def rp_ou_step(p, C, c1_vec, c2_vec, gen):
    """Exact Ornstein-Uhlenbeck thermostat in normal-mode basis."""
    if p.shape[-1] == 1:
        p.mul_(c1_vec[0].item()).add_(torch.randn(p.shape, generator=gen, device=device, dtype=dtype), alpha=c2_vec[0].item())
        return
    p_nm = p @ C.T
    noise = torch.randn(p_nm.shape, generator=gen, device=device, dtype=dtype)
    p_nm.mul_(c1_vec).add_(noise * c2_vec)
    p.copy_(p_nm @ C)


def clamp_mol0_centroid(q, p, target_bar=0.0):
    """Clamp molecule 0 centroid mean(q[:, 0, :]) = target_bar and mean(p[:, 0, :]) = 0."""
    q0_bar = q[:, 0, :].mean(dim=-1, keepdim=True)
    q[:, 0, :].add_(target_bar - q0_bar)
    p0_bar = p[:, 0, :].mean(dim=-1, keepdim=True)
    p[:, 0, :].sub_(p0_bar)


@torch.no_grad()
def compute_quantum_barrier_shift_ti(
    N,
    M,
    P,
    hbar,
    Omega_R,
    omega_c_vec,
    n_chains=512,
    n_eq=600,
    n_prod=600,
    dt=0.01,
    n_quad=4,
    seed=100,
):
    """
    Block 2A: Exact Quantum Free-Energy Barrier Shift DeltaDeltaF^ddagger_QM(N, M, P, hbar)
    via Gauss-Legendre Thermodynamic Integration over alpha in [0, 1] using the exact
    Matsubara-eliminated effective potential:
      V_eff^QM = 0.5 * alpha * sum_k lam_k^2 * sum_{m=1}^{P-1} [w_m^2 / (w_k^2 + w_m^2)] * D_tilde_{k,m}^2.
    Uses common random numbers between TS (q_bar_0 = 0) and Well (q_bar_0 = 1) chains so
    extensive spectator fluctuations cancel with zero bias!
    """
    if P == 1:
        return {"ddF_qm": 0.0, "se": 0.0, "analytic_1mol_harm": 0.0}

    C, w_nm = build_rp_normal_modes(P, hbar)
    hdt = 0.5 * dt
    cos_w, sinc_h, w_sin = make_free_rp_propagator(w_nm, hdt)
    T_P = P * KBT

    # PILE friction: centroid gamma_0 = 2.0, internal gamma_m = 2.0 * w_m
    gamma_pile = 2.0 * w_nm.clone()
    gamma_pile[0] = 2.0
    c1 = torch.exp(-gamma_pile * dt)
    c2 = torch.sqrt((1.0 - c1 * c1).clamp_min(0.0) * T_P)

    w_c = torch.as_tensor(omega_c_vec, device=device, dtype=dtype).view(M, 1)  # (M, 1)
    # Matsubara kernel K_{k, m} = w_m^2 / (w_k^2 + w_m^2), shape (M, P), zero at m=0!
    w_m2 = (w_nm * w_nm).view(1, P)
    K_mat = w_m2 / (w_c * w_c + w_m2)  # (M, P), K_mat[:, 0] == 0 identically!
    lam2 = (Omega_R * Omega_R) / float(N)

    # Mode weights u_{k, i}
    gen_u = torch.Generator(device=device)
    gen_u.manual_seed(seed + 9999)
    if M == 1:
        u_mat = None
    else:
        phi = torch.rand((M, N), generator=gen_u, device=device, dtype=dtype) * (2.0 * math.pi)
        u_mat = math.sqrt(2.0) * torch.cos(phi)
        u_mat[:, 0] = 1.0
        if N > 1:
            rms = torch.sqrt((u_mat[:, 1:] ** 2).mean(dim=1, keepdim=True).clamp_min(1e-12))
            u_mat[:, 1:] = u_mat[:, 1:] / rms

    # 4-point Gauss-Legendre quadrature on [0, 1]
    gl_x = [0.06943184420297371, 0.33000947820757187, 0.6699905217924281, 0.9305681557970262]
    gl_w = [0.17392742256872693, 0.3260725774312731, 0.3260725774312731, 0.17392742256872693]
    if n_quad == 2:
        gl_x = [0.21132486540518713, 0.7886751345948129]
        gl_w = [0.5, 0.5]

    total_ddf = 0.0
    total_var = 0.0

    def matsubara_force_and_dW(q_cur, alpha_val):
        # q_cur: (B, N, P)
        fq = -4.0 * EB * q_cur * (q_cur * q_cur - 1.0)
        if M == 1:
            D_b = q_cur.sum(dim=1)  # (B, P)
            D_nm = D_b @ C.T        # (B, P)
            K0 = K_mat[0]           # (P,)
            # Exact dF/dalpha per chain = (0.5 / P) * lam2 * sum_m K0[m] * D_nm^2
            dW = (0.5 / P) * lam2 * (K0 * (D_nm * D_nm)).sum(dim=-1)  # (B,)
            if alpha_val > 0.0:
                # Force in normal modes: -alpha * lam2 * K0 * D_nm, transform back to bead space
                f_nm = -(alpha_val * lam2) * (K0 * D_nm)
                f_bead = f_nm @ C  # (B, P)
                fq = fq + f_bead.unsqueeze(1)
        else:
            # D_b: (B, M, P) = einsum('bnp,mn->bmp', q_cur, u_mat)
            D_b = torch.einsum("bnp,mn->bmp", q_cur, u_mat)
            D_nm = D_b @ C.T  # (B, M, P)
            dW = (0.5 / P) * lam2 * (K_mat.unsqueeze(0) * (D_nm * D_nm)).sum(dim=(1, 2))
            if alpha_val > 0.0:
                f_nm = -(alpha_val * lam2) * (K_mat.unsqueeze(0) * D_nm)
                f_bead = f_nm @ C  # (B, M, P)
                fq = fq + torch.einsum("bmp,mn->bnp", f_bead, u_mat)
        return fq, dW

    for q_idx, (alpha_val, weight) in enumerate(zip(gl_x, gl_w)):
        # Run TS (q_bar_0 = 0) and Well (q_bar_0 = 1) with IDENTICAL RNG stream for spectators!
        gen_init = torch.Generator(device=device)
        gen_init.manual_seed(seed + 100 * q_idx)
        # Initialize spectators randomly in left/right wells
        signs = torch.where(torch.rand((n_chains, N), generator=gen_init, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
        q_base = signs.unsqueeze(-1).expand(n_chains, N, P).clone()
        q_base += 0.1 * torch.randn((n_chains, N, P), generator=gen_init, device=device, dtype=dtype)
        p_base = torch.randn((n_chains, N, P), generator=gen_init, device=device, dtype=dtype) * math.sqrt(T_P)

        q_ts = q_base.clone()
        p_ts = p_base.clone()
        q_well = q_base.clone()
        p_well = p_base.clone()
        q_ts[:, 0, :] = 0.05 * torch.randn((n_chains, P), generator=gen_init, device=device, dtype=dtype)
        q_well[:, 0, :] = 1.0 + 0.05 * torch.randn((n_chains, P), generator=gen_init, device=device, dtype=dtype)
        clamp_mol0_centroid(q_ts, p_ts, 0.0)
        clamp_mol0_centroid(q_well, p_well, 1.0)

        fq_ts, _ = matsubara_force_and_dW(q_ts, alpha_val)
        fq_well, _ = matsubara_force_and_dW(q_well, alpha_val)

        # Shared RNG generator per step so spectators see identical thermal noise!
        gen_step = torch.Generator(device=device)
        gen_step.manual_seed(seed + 1000 + 100 * q_idx)

        diff_accum = torch.zeros(n_chains, device=device, dtype=dtype)
        n_samples = 0

        for step in range(n_eq + n_prod):
            # Shared noise tensor (n_chains, N, P) in normal-mode basis
            noise_nm = torch.randn((n_chains, N, P), generator=gen_step, device=device, dtype=dtype)
            # B
            p_ts.add_(fq_ts, alpha=hdt)
            p_well.add_(fq_well, alpha=hdt)
            # A (exact free RP)
            rp_free_step(q_ts, p_ts, C, cos_w, sinc_h, w_sin)
            rp_free_step(q_well, p_well, C, cos_w, sinc_h, w_sin)
            clamp_mol0_centroid(q_ts, p_ts, 0.0)
            clamp_mol0_centroid(q_well, p_well, 1.0)
            # O (exact PILE with shared noise)
            p_ts_nm = p_ts @ C.T
            p_ts_nm.mul_(c1).add_(noise_nm * c2)
            p_ts.copy_(p_ts_nm @ C)
            p_w_nm = p_well @ C.T
            p_w_nm.mul_(c1).add_(noise_nm * c2)
            p_well.copy_(p_w_nm @ C)
            clamp_mol0_centroid(q_ts, p_ts, 0.0)
            clamp_mol0_centroid(q_well, p_well, 1.0)
            # A
            rp_free_step(q_ts, p_ts, C, cos_w, sinc_h, w_sin)
            rp_free_step(q_well, p_well, C, cos_w, sinc_h, w_sin)
            clamp_mol0_centroid(q_ts, p_ts, 0.0)
            clamp_mol0_centroid(q_well, p_well, 1.0)
            # Forces & observables
            fq_ts, dW_ts = matsubara_force_and_dW(q_ts, alpha_val)
            fq_well, dW_well = matsubara_force_and_dW(q_well, alpha_val)
            # B
            p_ts.add_(fq_ts, alpha=hdt)
            p_well.add_(fq_well, alpha=hdt)
            clamp_mol0_centroid(q_ts, p_ts, 0.0)
            clamp_mol0_centroid(q_well, p_well, 1.0)

            if step >= n_eq and (step - n_eq) % 2 == 0:
                diff_accum.add_(dW_ts - dW_well)
                n_samples += 1

        chain_diffs = diff_accum / float(n_samples)
        mean_diff = chain_diffs.mean().item()
        se_diff = chain_diffs.std(unbiased=True).item() / math.sqrt(n_chains)
        total_ddf += weight * mean_diff
        total_var += (weight * se_diff) ** 2

    return {"ddF_qm": total_ddf, "se": math.sqrt(total_var)}


@torch.no_grad()
def run_explicit_photon_rpcmd_bc(
    N,
    M,
    P,
    hbar,
    omega_c_vec,
    Omega_R,
    gamma_mol,
    gamma_c,
    dt,
    n_eq,
    n_steps,
    n_traj,
    trpmd_lambda=0.0,  # 0.0 = pure RPMD, 0.5 = TRPMD
    mode_profile="uniform",
    seed=200,
):
    """
    Explicit-Photon Quantum Ring-Polymer Cavity MD (RP-CMD / TRPMD) Bennett-Chandler flux.
    Both all N molecules AND all M cavity photons are represented as P-bead ring polymers!
    Phase 1: PILE equilibration with molecule-0 centroid clamped at q_bar_0 = 0.
    Phase 2: Antithetic +/-p_bar_0 release + real-time RP-CMD / TRPMD integration.
    """
    if n_traj % 2 != 0:
        raise ValueError("n_traj must be even")
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj

    C, w_nm = build_rp_normal_modes(P, hbar)
    hdt = 0.5 * dt
    cos_w, sinc_h, w_sin = make_free_rp_propagator(w_nm, hdt)
    T_P = P * KBT

    w_c = torch.as_tensor(omega_c_vec, device=device, dtype=dtype).view(1, M, 1)
    eps = Omega_R / math.sqrt(float(N))

    if mode_profile == "uniform" or M == 1:
        u_mat = None
    else:
        phi = torch.rand((M, N), generator=gen, device=device, dtype=dtype) * (2.0 * math.pi)
        u_mat = math.sqrt(2.0) * torch.cos(phi)
        u_mat[:, 0] = 1.0
        if N > 1:
            rms = torch.sqrt((u_mat[:, 1:] ** 2).mean(dim=1, keepdim=True).clamp_min(1e-12))
            u_mat[:, 1:] = u_mat[:, 1:] / rms

    # Initialize half independent equilibrium chains: q (half, N, P), Q (half, M, P)
    signs = torch.where(torch.rand((half, N), generator=gen, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
    q_h = signs.unsqueeze(-1).expand(half, N, P).clone() + 0.1 * torch.randn((half, N, P), generator=gen, device=device, dtype=dtype)
    q_h[:, 0, :] = 0.05 * torch.randn((half, P), generator=gen, device=device, dtype=dtype)
    p_h = torch.randn((half, N, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)
    clamp_mol0_centroid(q_h, p_h, 0.0)

    def dipole_b(q_cur):
        if u_mat is None:
            return q_cur.sum(dim=1, keepdim=True).expand(q_cur.shape[0], M, P)
        return torch.einsum("bnp,mn->bmp", q_cur, u_mat)

    if Omega_R > 0.0:
        D_init = dipole_b(q_h)
        Q_h = -(eps / w_c) * D_init + torch.randn((half, M, P), generator=gen, device=device, dtype=dtype) * (math.sqrt(KBT) / w_c)
        P_h = torch.randn((half, M, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)
    else:
        Q_h = torch.zeros((half, M, P), device=device, dtype=dtype)
        P_h = torch.zeros((half, M, P), device=device, dtype=dtype)

    def forces_rp(q_cur, Q_cur):
        fq = -4.0 * EB * q_cur * (q_cur * q_cur - 1.0)
        if Omega_R > 0.0:
            S = Q_cur + (eps / w_c) * dipole_b(q_cur)
            fQ = -(w_c * w_c) * S
            if u_mat is None:
                fq = fq - ((w_c * eps) * S).sum(dim=1, keepdim=True)
            else:
                fq = fq - torch.einsum("bmp,mn->bnp", (w_c * eps) * S, u_mat)
        else:
            fQ = torch.zeros_like(Q_cur)
        return fq, fQ

    # Phase 1: PILE equilibration with q_bar_0 = 0 clamped
    gamma_eq_m = 2.0 * w_nm.clone()
    gamma_eq_m[0] = 2.0
    c1_eq_m = torch.exp(-gamma_eq_m * dt)
    c2_eq_m = torch.sqrt((1.0 - c1_eq_m * c1_eq_m).clamp_min(0.0) * T_P)
    gamma_eq_c = 2.0 * w_nm.clone()
    gamma_eq_c[0] = 2.0
    c1_eq_c = torch.exp(-gamma_eq_c * dt)
    c2_eq_c = torch.sqrt((1.0 - c1_eq_c * c1_eq_c).clamp_min(0.0) * T_P)

    fq, fQ = forces_rp(q_h, Q_h)
    for _ in range(n_eq):
        p_h.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P_h.add_(fQ, alpha=hdt)
        rp_free_step(q_h, p_h, C, cos_w, sinc_h, w_sin)
        if Omega_R > 0.0:
            rp_free_step(Q_h, P_h, C, cos_w, sinc_h, w_sin)
        clamp_mol0_centroid(q_h, p_h, 0.0)
        rp_ou_step(p_h, C, c1_eq_m, c2_eq_m, gen)
        if Omega_R > 0.0:
            rp_ou_step(P_h, C, c1_eq_c, c2_eq_c, gen)
        clamp_mol0_centroid(q_h, p_h, 0.0)
        rp_free_step(q_h, p_h, C, cos_w, sinc_h, w_sin)
        if Omega_R > 0.0:
            rp_free_step(Q_h, P_h, C, cos_w, sinc_h, w_sin)
        clamp_mol0_centroid(q_h, p_h, 0.0)
        fq, fQ = forces_rp(q_h, Q_h)
        p_h.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P_h.add_(fQ, alpha=hdt)
        clamp_mol0_centroid(q_h, p_h, 0.0)

    # Phase 2: Antithetic +/-p_bar_0 release & real-time RP-CMD / TRPMD
    q = torch.cat([q_h, q_h], dim=0)
    Q = torch.cat([Q_h, Q_h], dim=0)
    P_cav = torch.cat([P_h, P_h], dim=0)
    # Draw fresh centroid momentum p_bar_0 ~ N(0, kBT) -> add to all beads of mol 0
    p0_bar_half = torch.randn(half, generator=gen, device=device, dtype=dtype) * math.sqrt(KBT)
    p_pos = p_h.clone()
    p_pos[:, 0, :].add_(p0_bar_half.unsqueeze(-1))
    p_neg = p_h.clone()
    p_neg[:, 0, :].sub_(p0_bar_half.unsqueeze(-1))
    p = torch.cat([p_pos, p_neg], dim=0)
    p0_init = torch.cat([p0_bar_half, -p0_bar_half], dim=0)

    # Real-time RP-CMD / TRPMD friction vectors (centroid = physical gamma, internal = trpmd_lambda * w_nm)
    gamma_rt_m = trpmd_lambda * w_nm.clone()
    gamma_rt_m[0] = gamma_mol
    c1_rt_m = torch.exp(-gamma_rt_m * dt)
    c2_rt_m = torch.sqrt((1.0 - c1_rt_m * c1_rt_m).clamp_min(0.0) * T_P)
    gamma_rt_c = trpmd_lambda * w_nm.clone()
    gamma_rt_c[0] = gamma_c
    c1_rt_c = torch.exp(-gamma_rt_c * dt)
    c2_rt_c = torch.sqrt((1.0 - c1_rt_c * c1_rt_c).clamp_min(0.0) * T_P)

    fq, fQ = forces_rp(q, Q)
    for _ in range(n_steps):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P_cav.add_(fQ, alpha=hdt)
        rp_free_step(q, p, C, cos_w, sinc_h, w_sin)
        if Omega_R > 0.0:
            rp_free_step(Q, P_cav, C, cos_w, sinc_h, w_sin)
        rp_ou_step(p, C, c1_rt_m, c2_rt_m, gen)
        if Omega_R > 0.0:
            rp_ou_step(P_cav, C, c1_rt_c, c2_rt_c, gen)
        rp_free_step(q, p, C, cos_w, sinc_h, w_sin)
        if Omega_R > 0.0:
            rp_free_step(Q, P_cav, C, cos_w, sinc_h, w_sin)
        fq, fQ = forces_rp(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P_cav.add_(fQ, alpha=hdt)

    q0_bar_final = q[:, 0, :].mean(dim=-1)
    flux = p0_init * (q0_bar_final > 0.0).to(dtype) / DENOM_BC
    pair_flux = 0.5 * (flux[:half] + flux[half:])
    return pair_flux.mean().item(), pair_flux.std(unbiased=True).item() / math.sqrt(half)


t0 = time.time()
out = {
    "suite": "suite2_quantum_rpcmd",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
    "params": {"Eb": EB, "kBT": KBT, "omega_well": OMEGA_WELL, "omega_barrier": OMEGA_BARRIER, "hbar_main": 1.0, "hbar_deep": 1.25},
}
print(f"=== SUITE 2: Quantum Ring-Polymer Cavity MD (RP-CMD / TRPMD) on {out['device']} ===")

# -------------------------------------------------------------------------
# BLOCK 2A: Exact Quantum Free-Energy Barrier Shift DeltaDeltaF^ddagger_QM
# -------------------------------------------------------------------------
print("\n[Block 2A] Exact Quantum Free-Energy Barrier Shift DeltaDeltaF^ddagger_QM (hbar=1.0, Omega_R=2.0, wc=5.5)")
b2a = {"P_convergence_N1": [], "N_scan_P16": [], "M_over_N_P16": [], "deep_quantum_hbar125": []}

for P in [1, 8, 16, 32]:
    res = compute_quantum_barrier_shift_ti(1, 1, P, 1.0, 2.0, [5.5], n_chains=512, n_eq=500, n_prod=600, seed=100 + P)
    print(f"  P-conv N=1, P={P:2d}: ddF_QM = {res['ddF_qm']:+.6f} +/- {res['se']:.6f}")
    b2a["P_convergence_N1"].append({"P": P, **res})

for N in [1, 4, 16, 64, 256, 1024, 4096]:
    nc = 512 if N <= 64 else (256 if N <= 256 else (128 if N <= 1024 else 64))
    res = compute_quantum_barrier_shift_ti(N, 1, 16, 1.0, 2.0, [5.5], n_chains=nc, n_eq=500, n_prod=500, seed=200 + N)
    print(f"  TI N={N:4d} (P=16, nc={nc:3d}): ddF_QM = {res['ddF_qm']:+.6f} +/- {res['se']:.6f} | N*ddF = {N*res['ddF_qm']:+.5f}")
    b2a["N_scan_P16"].append({"N": N, "P": 16, "n_chains": nc, **res})

# Multi-mode M/N collapse for quantum barrier shift! (N=64, M=16 -> M/N=1/4 vs N=4, M=1!)
for N, M in [(4, 1), (16, 4), (64, 16), (256, 64)]:
    w_vec = [5.5] if M == 1 else [math.sqrt(5.5 ** 2 + (9.0 * a / (M - 1))) for a in range(M)]
    nc = 256 if N <= 64 else 128
    res = compute_quantum_barrier_shift_ti(N, M, 16, 1.0, 2.0, w_vec, n_chains=nc, n_eq=400, n_prod=400, seed=300 + 5 * N + M)
    print(f"  TI Multi-mode (N={N:3d}, M={M:2d}, M/N=0.25): ddF_QM = {res['ddF_qm']:+.6f} +/- {res['se']:.6f}")
    b2a["M_over_N_P16"].append({"N": N, "M": M, "M_over_N": M / N, **res})

# Deep quantum check hbar = 1.25 (beta*hbar*w_well = 7.91 ~ 1640 cm^-1 at 300 K!)
for N in [1, 4, 16, 64]:
    res = compute_quantum_barrier_shift_ti(N, 1, 32, 1.25, 2.0, [5.5], n_chains=256, n_eq=500, n_prod=500, seed=400 + N)
    print(f"  Deep-QM (hbar=1.25, P=32) N={N:2d}: ddF_QM = {res['ddF_qm']:+.6f} +/- {res['se']:.6f} | N*ddF = {N*res['ddF_qm']:+.5f}")
    b2a["deep_quantum_hbar125"].append({"N": N, "P": 32, "hbar": 1.25, **res})
out["block2a_quantum_barrier_ti"] = b2a

# -------------------------------------------------------------------------
# BLOCK 2B: Explicit-Photon Quantum RP-CMD & TRPMD Resonance Scan + P-Conv
# -------------------------------------------------------------------------
print("\n[Block 2B] Explicit-Photon Quantum RP-CMD Resonance Scan at N=1 (hbar=1.0, Omega_R=1.5, gamma_m=0.04, gamma_c=0.4)")
b2b = {"off_by_P": {}, "wc_scan_P16_rpmd": [], "wc_scan_P16_trpmd": [], "P_conv_res": []}

for P in [1, 8, 16, 32]:
    nt = 4096 if P <= 16 else 2048
    k_off, se_off = run_explicit_photon_rpcmd_bc(1, 1, P, 1.0, [5.5], 0.0, 0.04, 0.40, 0.01, 400, 3000, nt, trpmd_lambda=0.0, seed=500 + P)
    k_on, se_on = run_explicit_photon_rpcmd_bc(1, 1, P, 1.0, [5.5], 1.5, 0.04, 0.40, 0.01, 400, 3000, nt, trpmd_lambda=0.0, seed=550 + P)
    b2b["off_by_P"][str(P)] = {"kappa": k_off, "se": se_off}
    b2b["P_conv_res"].append({"P": P, "k_off": k_off, "se_off": se_off, "k_on": k_on, "se_on": se_on, "dk": k_on - k_off})
    print(f"  P-conv N=1 wc=5.5 P={P:2d}: OFF={k_off:.5f}+/-{se_off:.5f}, ON={k_on:.5f}+/-{se_on:.5f} (ratio={k_on/max(k_off,1e-6):.2f}x)")

k_off_p16 = b2b["off_by_P"]["16"]["kappa"]
se_off_p16 = b2b["off_by_P"]["16"]["se"]
for idx, wc in enumerate([3.0, 4.472, 5.0, 5.5, 6.0, 6.325, 7.5, 9.0]):
    k_r, se_r = run_explicit_photon_rpcmd_bc(1, 1, 16, 1.0, [wc], 1.5, 0.04, 0.40, 0.01, 400, 3000, 4096, trpmd_lambda=0.0, seed=600 + idx)
    b2b["wc_scan_P16_rpmd"].append({"wc": wc, "kappa": k_r, "se": se_r, "dk": k_r - k_off_p16})
    print(f"  RP-CMD (P=16) N=1 wc={wc:5.3f}: kappa={k_r:.5f}+/-{se_r:.5f} (dk={k_r-k_off_p16:+.5f})")

# TRPMD cross-check (lambda=0.5 eliminates any spurious internal-mode resonance!)
k_off_tr, se_off_tr = run_explicit_photon_rpcmd_bc(1, 1, 16, 1.0, [5.5], 0.0, 0.04, 0.40, 0.01, 400, 3000, 4096, trpmd_lambda=0.5, seed=699)
b2b["trpmd_off_P16"] = {"kappa": k_off_tr, "se": se_off_tr}
for idx, wc in enumerate([3.0, 5.5, 6.325, 9.0]):
    k_t, se_t = run_explicit_photon_rpcmd_bc(1, 1, 16, 1.0, [wc], 1.5, 0.04, 0.40, 0.01, 400, 3000, 4096, trpmd_lambda=0.5, seed=700 + idx)
    b2b["wc_scan_P16_trpmd"].append({"wc": wc, "kappa": k_t, "se": se_t, "dk": k_t - k_off_tr})
out["block2b_rpcmd_resonance"] = b2b

# -------------------------------------------------------------------------
# BLOCK 2C: Explicit-Photon Quantum RP-CMD N-Scaling (N = 1..4,096 at P=16!)
# -------------------------------------------------------------------------
print("\n[Block 2C] Explicit-Photon Quantum RP-CMD N-Scaling (P=16, hbar=1.0, wc=5.5, Omega_R=1.5)")
b2c = []
for N in [1, 4, 16, 64, 256, 1024, 4096]:
    if N <= 16:
        nt = 4096
    elif N <= 64:
        nt = 2048
    elif N <= 256:
        nt = 1024
    elif N <= 1024:
        nt = 512
    else:
        nt = 256  # 256 * 4096 * 16 = 16.8M floats (~134 MB in float64!)
    ns = 3000 if N <= 1024 else 1500
    k_ref = k_off_p16
    se_ref = se_off_p16
    if ns == 1500:
        k_ref, se_ref = run_explicit_photon_rpcmd_bc(1, 1, 16, 1.0, [5.5], 0.0, 0.04, 0.40, 0.01, 400, 1500, 4096, trpmd_lambda=0.0, seed=799)
    k, se = run_explicit_photon_rpcmd_bc(N, 1, 16, 1.0, [5.5], 1.5, 0.04, 0.40, 0.01, 400, ns, nt, trpmd_lambda=0.0, seed=800 + N)
    dk = k - k_ref
    dse = math.hypot(se, se_ref)
    print(f"  RP-CMD (P=16) N={N:4d} (nt={nt:4d}, ns={ns}): kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f} | N*dk={N*dk:+.4f}")
    b2c.append({"N": N, "P": 16, "n_traj": nt, "n_steps": ns, "kappa": k, "se": se, "k_ref": k_ref, "dk": dk, "dse": dse})
out["block2c_rpcmd_N_scan"] = b2c

# -------------------------------------------------------------------------
# BLOCK 2D: Explicit-Photon Quantum RP-CMD Multi-Mode M/N Collapse (P=16!)
# -------------------------------------------------------------------------
print("\n[Block 2D] Explicit-Photon Quantum RP-CMD Multi-Mode M/N Collapse (P=16, hbar=1.0, Omega_R=1.5/mode)")
b2d = []
for N, M in [(4, 1), (16, 4), (64, 16), (256, 64)]:
    w_vec = [5.5] if M == 1 else [math.sqrt(5.5 ** 2 + (9.0 * a / (M - 1))) for a in range(M)]
    nt = 2048 if N <= 64 else 1024
    k, se = run_explicit_photon_rpcmd_bc(N, M, 16, 1.0, w_vec, 1.5, 0.04, 0.40, 0.01, 400, 3000, nt, trpmd_lambda=0.0, mode_profile="random_fp", seed=900 + 5 * N + M)
    dk = k - k_off_p16
    dse = math.hypot(se, se_off_p16)
    print(f"  RP-CMD FP (N={N:3d}, M={M:2d}, M/N=0.25, P=16): kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f}")
    b2d.append({"N": N, "M": M, "M_over_N": M / N, "P": 16, "n_traj": nt, "kappa": k, "se": se, "dk": dk, "dse": dse})
out["block2d_rpcmd_multimode"] = b2d

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 2 COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
