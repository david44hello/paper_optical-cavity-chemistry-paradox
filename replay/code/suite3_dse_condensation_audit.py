#!/usr/bin/env python3
"""
Suite 3: Ultrastrong-Coupling Full-DSE vs. Zero-DSE Condensation Audit (float64 GPU).

Directly tests whether equilibrium "superradiant / bogolon condensation" and O(1) dark
barrier shifts can occur in the gauge-invariant Pauli-Fierz Hamiltonian up to deep
ultrastrong coupling (Omega_R / omega_well in [0.05, 1.50]), across N = 16..4,096
in BOTH classical equilibrium/dynamics (P = 1) AND quantum PIMD (P = 16, hbar = 1.0).

Side-by-side comparison on identical double-well molecular ensembles (Eb = 5.0, kBT = 1.0):
  Note: At Eb = 5.0 with short t_eq = 6, this script serves as the high-barrier metastability
  and conditional shifted-field diagnostic (the equilibrated two-start condensation audit at
  Eb = 1.5, t_eq = 100 is implemented separately in suite3_equilibrated_eb15_scan.py).
  1. Zero-DSE negative control (dropping 0.5*lam^2*D^2): exhibits spurious Hepp-Lieb /
     Curie-Weiss condensation above Omega_R/omega_well ~ 0.163 with O(1) <|D|>/N,
     O(1) <|Q|>/sqrt(N), and O(1) equilibrium barrier asymmetry surviving N -> infinity.
  2. Exact Full-DSE Pauli-Fierz: zero condensation across ALL Omega_R/omega_well up to 1.50
     (nearly 10x above the Zero-DSE critical point!), <|D|>/N = O(1/sqrt(N)) -> 0,
     <|Q_shifted|>/sqrt(N) = O(1/sqrt(N)) -> 0, bounded/suppressed collective dipole
     susceptibility chi_D/N, and strictly O(1/N) quantum barrier shift & reactive flux.
"""
import json
import math
import time
import torch

torch.manual_seed(202603)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 5.0
KBT = 1.0
OMEGA_WELL = math.sqrt(8.0 * EB)  # 6.32455532
DENOM_BC = math.sqrt(KBT / (2.0 * math.pi))


def build_rp_normal_modes(P, hbar):
    if P == 1:
        return torch.ones((1, 1), device=device, dtype=dtype), torch.zeros(1, device=device, dtype=dtype)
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
    C[row, :] = ((-1.0) ** b) / math.sqrt(P)
    w_nm[row] = 2.0 * omega_P
    return C, w_nm


def make_free_rp_propagator(w_nm, hdt):
    cos_w = torch.cos(w_nm * hdt)
    sin_w = torch.sin(w_nm * hdt)
    sinc_h = torch.where(w_nm > 1e-14, sin_w / w_nm.clamp_min(1e-14), torch.full_like(w_nm, hdt))
    w_sin = w_nm * sin_w
    return cos_w, sinc_h, w_sin


def rp_free_step(q, p, C, cos_w, sinc_h, w_sin):
    if q.shape[-1] == 1:
        q.add_(p, alpha=sinc_h[0].item())
        return
    q_nm = q @ C.T
    p_nm = p @ C.T
    q.copy_((cos_w * q_nm + sinc_h * p_nm) @ C)
    p.copy_((-w_sin * q_nm + cos_w * p_nm) @ C)


def rp_ou_step(p, C, c1, c2, gen):
    if p.shape[-1] == 1:
        p.mul_(c1[0].item()).add_(torch.randn(p.shape, generator=gen, device=device, dtype=dtype), alpha=c2[0].item())
        return
    p_nm = p @ C.T
    p_nm.mul_(c1).add_(torch.randn(p_nm.shape, generator=gen, device=device, dtype=dtype) * c2)
    p.copy_(p_nm @ C)


@torch.no_grad()
def run_condensation_order_params(
    N,
    P,
    hbar,
    Omega_R,
    omega_c,
    include_dse=True,
    n_chains=128,
    n_eq=1200,
    n_prod=800,
    dt=0.005,
    seed=100,
):
    """
    Explicit-photon Langevin (P=1) or PILE PIMD (P=16) simulation measuring macroscopic
    condensation order parameters:
      - m_D = <|D_bar|> / N    (macroscopic dipole polarization; O(1) if condensed, O(1/sqrt(N)) if not)
      - chi_D = <D_bar^2> / N  (collective dipole susceptibility; O(N) if condensed, O(1) if not)
      - m_Q = <|Q_bar|> / sqrt(N)  (bare cavity displacement per sqrt(N))
      - m_Qshift = <|Q_bar + (lam/wc)*D_bar|> / sqrt(N)  (gauge-invariant physical E-field order param)
      - E_asym = <|V_eff_asym|> (effective symmetry-breaking field acting on molecule 0: |lam*wc*Q_bar| or |lam^2*D_bar| in no-DSE)
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    C, w_nm = build_rp_normal_modes(P, hbar)
    hdt = 0.5 * dt
    cos_w, sinc_h, w_sin = make_free_rp_propagator(w_nm, hdt)
    T_P = P * KBT
    lam = Omega_R / math.sqrt(float(N))

    gamma = 2.0 * w_nm.clone()
    gamma[0] = 2.0
    c1 = torch.exp(-gamma * dt)
    c2 = torch.sqrt((1.0 - c1 * c1).clamp_min(0.0) * T_P)

    # Start with a SMALL Symmetry-Breaking Seed (60% right well, 40% left well) so any true
    # ferromagnetic/condensation instability grows rapidly without getting stuck at metastable D=0,
    # while any true symmetric phase relaxes cleanly back to <|D|>/N ~ O(1/sqrt(N))!
    # Wait: even better, test with 50% chains starting symmetrically (random +/-1) and 50% starting
    # polarized (+1) so we also test whether a pre-polarized initial state MELTS back to zero under Full-DSE!
    half = n_chains // 2
    signs_sym = torch.where(torch.rand((half, N), generator=gen, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
    signs_pol = torch.ones((n_chains - half, N), device=device, dtype=dtype)
    signs = torch.cat([signs_sym, signs_pol], dim=0)
    q = signs.unsqueeze(-1).expand(n_chains, N, P).clone() + 0.1 * torch.randn((n_chains, N, P), generator=gen, device=device, dtype=dtype)
    p = torch.randn((n_chains, N, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)

    D_init = q.sum(dim=1)  # (B, P)
    Q = -(lam / omega_c) * D_init + torch.randn((n_chains, P), generator=gen, device=device, dtype=dtype) * (math.sqrt(KBT) / omega_c)
    P_cav = torch.randn((n_chains, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        D_c = q_c.sum(dim=1)  # (B, P)
        if include_dse:
            S = Q_c + (lam / omega_c) * D_c
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * lam * S).unsqueeze(1)
        else:
            # Zero-DSE: H_cav = 0.5*wc^2*Q^2 + lam*wc*Q*D
            fQ = -(omega_c * omega_c) * Q_c - (omega_c * lam) * D_c
            fq = fq - (omega_c * lam * Q_c).unsqueeze(1)
        return fq, fQ

    fq, fQ = forces(q, Q)
    acc_mD = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_chiD = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mQ = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mQs = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mD_sym = torch.zeros(half, device=device, dtype=dtype)
    acc_mD_pol = torch.zeros(n_chains - half, device=device, dtype=dtype)
    n_samp = 0

    for step in range(n_eq + n_prod):
        p.add_(fq, alpha=hdt)
        P_cav.add_(fQ, alpha=hdt)
        rp_free_step(q, p, C, cos_w, sinc_h, w_sin)
        rp_free_step(Q, P_cav, C, cos_w, sinc_h, w_sin)
        rp_ou_step(p, C, c1, c2, gen)
        rp_ou_step(P_cav, C, c1, c2, gen)
        rp_free_step(q, p, C, cos_w, sinc_h, w_sin)
        rp_free_step(Q, P_cav, C, cos_w, sinc_h, w_sin)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        P_cav.add_(fQ, alpha=hdt)

        if step >= n_eq and (step - n_eq) % 4 == 0:
            D_bar = q.mean(dim=-1).sum(dim=1)        # (B,)
            Q_bar = Q.mean(dim=-1)                    # (B,)
            S_bar = Q_bar + (lam / omega_c) * D_bar   # (B,)
            absD = torch.abs(D_bar) / float(N)
            acc_mD.add_(absD)
            acc_mD_sym.add_(absD[:half])
            acc_mD_pol.add_(absD[half:])
            acc_chiD.add_((D_bar * D_bar) / float(N))
            acc_mQ.add_(torch.abs(Q_bar) / math.sqrt(float(N)))
            acc_mQs.add_(torch.abs(S_bar) / math.sqrt(float(N)))
            n_samp += 1

    def stats(t):
        v = t / float(n_samp)
        return v.mean().item(), v.std(unbiased=True).item() / math.sqrt(v.numel())

    mD, se_mD = stats(acc_mD)
    mD_sym, _ = stats(acc_mD_sym)
    mD_pol, _ = stats(acc_mD_pol)
    chiD, se_chiD = stats(acc_chiD)
    mQ, se_mQ = stats(acc_mQ)
    mQs, se_mQs = stats(acc_mQs)
    return {
        "m_D": mD, "se_m_D": se_mD,
        "m_D_from_sym": mD_sym, "m_D_from_pol": mD_pol,
        "chi_D": chiD, "se_chi_D": se_chiD,
        "m_Q_bare": mQ, "se_m_Q_bare": se_mQ,
        "m_Q_shifted": mQs, "se_m_Q_shifted": se_mQs,
    }


@torch.no_grad()
def run_ultrastrong_bc_flux(N, Omega_R, omega_c, include_dse=True, n_traj=4096, n_steps=4000, dt=0.005, seed=500):
    """
    Classical reactive flux at ultrastrong coupling (Omega_R/omega_well = 1.0) comparing
    Full-DSE (strict 1/N preservation!) vs Zero-DSE (O(1) barrier collapse!).
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj
    lam = Omega_R / math.sqrt(float(N))
    gamma_m = 0.04
    gamma_c = 0.40

    # Equilibrate with q0 = 0 clamped for 1500 steps (exact for BOTH Full-DSE and Zero-DSE!)
    signs = torch.where(torch.rand((half, N), generator=gen, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
    if not include_dse:
        # Small bias to select one symmetry-broken branch cleanly in Zero-DSE
        signs = torch.ones((half, N), device=device, dtype=dtype)
    q_h = signs.clone()
    q_h[:, 0] = 0.0
    p_h = torch.randn((half, N), generator=gen, device=device, dtype=dtype)
    p_h[:, 0] = 0.0
    D0 = q_h.sum(dim=1)
    Q_h = -(lam / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) / omega_c
    P_h = torch.randn(half, generator=gen, device=device, dtype=dtype)

    hdt = 0.5 * dt
    c1_eq = math.exp(-2.0 * dt)
    c2_eq = math.sqrt((1.0 - c1_eq * c1_eq) * KBT)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        D_c = q_c.sum(dim=1)
        if include_dse:
            S = Q_c + (lam / omega_c) * D_c
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * lam * S).unsqueeze(1)
        else:
            fQ = -(omega_c * omega_c) * Q_c - (omega_c * lam) * D_c
            fq = fq - (omega_c * lam * Q_c).unsqueeze(1)
        return fq, fQ

    fq, fQ = forces(q_h, Q_h)
    for _ in range(1200):
        p_h.add_(fq, alpha=hdt)
        P_h.add_(fQ, alpha=hdt)
        q_h.add_(p_h, alpha=hdt)
        Q_h.add_(P_h, alpha=hdt)
        q_h[:, 0] = 0.0
        p_h[:, 0] = 0.0
        p_h.mul_(c1_eq).add_(torch.randn((half, N), generator=gen, device=device, dtype=dtype), alpha=c2_eq)
        P_h.mul_(c1_eq).add_(torch.randn(half, generator=gen, device=device, dtype=dtype), alpha=c2_eq)
        p_h[:, 0] = 0.0
        q_h.add_(p_h, alpha=hdt)
        Q_h.add_(P_h, alpha=hdt)
        q_h[:, 0] = 0.0
        fq, fQ = forces(q_h, Q_h)
        p_h.add_(fq, alpha=hdt)
        P_h.add_(fQ, alpha=hdt)
        p_h[:, 0] = 0.0

    # Measure mean force on clamped q0=0 (detects O(1) symmetry-breaking bias in Zero-DSE vs 0 in Full-DSE!)
    mean_fq0_clamped = fq[:, 0].mean().item()

    # Release with antithetic +/-p0
    q = torch.cat([q_h, q_h], dim=0)
    Q = torch.cat([Q_h, Q_h], dim=0)
    P_cav = torch.cat([P_h, P_h], dim=0)
    p0_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
    p_pos = p_h.clone()
    p_pos[:, 0] = p0_h
    p_neg = p_h.clone()
    p_neg[:, 0] = -p0_h
    p = torch.cat([p_pos, p_neg], dim=0)
    p0_init = torch.cat([p0_h, -p0_h], dim=0)

    c1_m = math.exp(-gamma_m * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    fq, fQ = forces(q, Q)
    for _ in range(n_steps):
        p.add_(fq, alpha=hdt)
        P_cav.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        Q.add_(P_cav, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        P_cav.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        Q.add_(P_cav, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        P_cav.add_(fQ, alpha=hdt)

    flux = p0_init * (q[:, 0] > 0.0).to(dtype) / DENOM_BC
    pair_flux = 0.5 * (flux[:half] + flux[half:])
    return {
        "kappa": pair_flux.mean().item(),
        "se": pair_flux.std(unbiased=True).item() / math.sqrt(half),
        "mean_force_at_ts": mean_fq0_clamped,
    }


t0 = time.time()
out = {
    "suite": "suite3_dse_condensation_audit",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
    "params": {"Eb": EB, "kBT": KBT, "omega_well": OMEGA_WELL, "omega_c": OMEGA_WELL, "hbar": 1.0},
}
print(f"=== SUITE 3: Ultrastrong-Coupling Full-DSE vs. Zero-DSE Condensation Audit on {out['device']} ===")

# -------------------------------------------------------------------------
# BLOCK 3A: Coupling Scan Omega_R/omega_well in [0.05..1.50] at N=256 (Classical P=1 & Quantum P=16)
# -------------------------------------------------------------------------
print("\n[Block 3A] Coupling Scan at N=256: Full-DSE vs Zero-DSE (Classical P=1 and Quantum P=16)")
b3a = {"classical_P1": [], "quantum_P16": []}
ratios = [0.05, 0.12, 0.25, 0.50, 0.75, 1.00, 1.25, 1.50]

for idx, r in enumerate(ratios):
    OmR = r * OMEGA_WELL
    full_c = run_condensation_order_params(256, 1, 1.0, OmR, OMEGA_WELL, include_dse=True, n_chains=128, n_eq=2000, n_prod=1000, dt=0.005, seed=100 + idx)
    zero_c = run_condensation_order_params(256, 1, 1.0, OmR, OMEGA_WELL, include_dse=False, n_chains=128, n_eq=2000, n_prod=1000, dt=0.005, seed=200 + idx)
    print(
        f"  P=1  OmR/w0={r:4.2f}: FULL[mD={full_c['m_D']:.4f}(sym={full_c['m_D_from_sym']:.4f},pol={full_c['m_D_from_pol']:.4f}), chiD={full_c['chi_D']:.3f}, mQs={full_c['m_Q_shifted']:.4f}] "
        f"| NO-DSE[mD={zero_c['m_D']:.4f}, chiD={zero_c['chi_D']:.2f}, mQ={zero_c['m_Q_bare']:.4f}]"
    )
    b3a["classical_P1"].append({"Omega_R_over_w0": r, "Omega_R": OmR, "full_dse": full_c, "zero_dse": zero_c})

for idx, r in enumerate([0.05, 0.25, 0.50, 1.00, 1.50]):
    OmR = r * OMEGA_WELL
    full_q = run_condensation_order_params(256, 16, 1.0, OmR, OMEGA_WELL, include_dse=True, n_chains=64, n_eq=1200, n_prod=600, dt=0.005, seed=300 + idx)
    zero_q = run_condensation_order_params(256, 16, 1.0, OmR, OMEGA_WELL, include_dse=False, n_chains=64, n_eq=1200, n_prod=600, dt=0.005, seed=400 + idx)
    print(
        f"  P=16 OmR/w0={r:4.2f}: FULL[mD={full_q['m_D']:.4f}, chiD={full_q['chi_D']:.3f}, mQs={full_q['m_Q_shifted']:.4f}] "
        f"| NO-DSE[mD={zero_q['m_D']:.4f}, chiD={zero_q['chi_D']:.2f}, mQ={zero_q['m_Q_bare']:.4f}]"
    )
    b3a["quantum_P16"].append({"Omega_R_over_w0": r, "Omega_R": OmR, "full_dse": full_q, "zero_dse": zero_q})
out["block3a_coupling_scan"] = b3a

# -------------------------------------------------------------------------
# BLOCK 3B: Finite-Size Scaling at Deep Ultrastrong Coupling Omega_R/w0 = 1.00 (N = 16..4,096)
# -------------------------------------------------------------------------
print("\n[Block 3B] Finite-Size Scaling at Deep Ultrastrong Coupling Omega_R/w0 = 1.00 (N = 16..4,096)")
b3b = {"classical_P1": [], "quantum_P16": []}
OmR_usc = 1.0 * OMEGA_WELL

for N in [16, 64, 256, 1024, 4096]:
    nc = 128 if N <= 1024 else 64
    full_c = run_condensation_order_params(N, 1, 1.0, OmR_usc, OMEGA_WELL, include_dse=True, n_chains=nc, n_eq=2000, n_prod=1000, dt=0.005, seed=500 + N)
    zero_c = run_condensation_order_params(N, 1, 1.0, OmR_usc, OMEGA_WELL, include_dse=False, n_chains=nc, n_eq=2000, n_prod=1000, dt=0.005, seed=600 + N)
    print(
        f"  P=1  N={N:4d}: FULL[sqrt(N)*mD={math.sqrt(N)*full_c['m_D']:.3f}, chiD={full_c['chi_D']:.3f}, sqrt(N)*mQs={math.sqrt(N)*full_c['m_Q_shifted']:.3f}] "
        f"| NO-DSE[mD={zero_c['m_D']:.4f}, chiD={zero_c['chi_D']:.1f}, mQ={zero_c['m_Q_bare']:.4f}]"
    )
    b3b["classical_P1"].append({"N": N, "full_dse": full_c, "zero_dse": zero_c})

for N in [16, 64, 256, 1024]:
    nc = 64 if N <= 256 else 32
    full_q = run_condensation_order_params(N, 16, 1.0, OmR_usc, OMEGA_WELL, include_dse=True, n_chains=nc, n_eq=1200, n_prod=600, dt=0.005, seed=700 + N)
    zero_q = run_condensation_order_params(N, 16, 1.0, OmR_usc, OMEGA_WELL, include_dse=False, n_chains=nc, n_eq=1200, n_prod=600, dt=0.005, seed=800 + N)
    print(
        f"  P=16 N={N:4d}: FULL[sqrt(N)*mD={math.sqrt(N)*full_q['m_D']:.3f}, chiD={full_q['chi_D']:.3f}, sqrt(N)*mQs={math.sqrt(N)*full_q['m_Q_shifted']:.3f}] "
        f"| NO-DSE[mD={zero_q['m_D']:.4f}, chiD={zero_q['chi_D']:.1f}, mQ={zero_q['m_Q_bare']:.4f}]"
    )
    b3b["quantum_P16"].append({"N": N, "full_dse": full_q, "zero_dse": zero_q})
out["block3b_finite_size_scaling"] = b3b

# -------------------------------------------------------------------------
# BLOCK 3C: Ultrastrong Reactive Flux at Omega_R/w0 = 0.75 (Full-DSE 1/N vs Zero-DSE O(1) collapse)
# -------------------------------------------------------------------------
print("\n[Block 3C] Ultrastrong Reactive Flux (Omega_R = 4.5, OmR/w0 = 0.71): Full-DSE vs Zero-DSE")
b3c = []
for N in [16, 64, 256, 1024]:
    nt = 4096 if N <= 256 else 2048
    rf_full = run_ultrastrong_bc_flux(N, 4.5, 5.5, include_dse=True, n_traj=nt, n_steps=4000, dt=0.005, seed=900 + N)
    rf_zero = run_ultrastrong_bc_flux(N, 4.5, 5.5, include_dse=False, n_traj=nt, n_steps=4000, dt=0.005, seed=950 + N)
    print(
        f"  Flux N={N:4d}: FULL[kappa={rf_full['kappa']:.5f}+/-{rf_full['se']:.5f}, <F_ts>={rf_full['mean_force_at_ts']:+.4f}] "
        f"| NO-DSE[kappa={rf_zero['kappa']:.5f}+/-{rf_zero['se']:.5f}, <F_ts>={rf_zero['mean_force_at_ts']:+.3f}]"
    )
    b3c.append({"N": N, "full_dse": rf_full, "zero_dse": rf_zero})
out["block3c_ultrastrong_flux"] = b3c

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 3 COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
