#!/usr/bin/env python3
"""
Suite 1: Classical Multimode Fabry-Perot Master Atlas (float64 GPU).

Exact gauge-invariant multimode Pauli-Fierz Hamiltonian with full dipole self-energy (DSE):
  H = sum_i [p_i^2/2 + V_i(q_i)]
    + sum_k [P_k^2/2 + 0.5*w_k^2 * (Q_k + (lam_k/w_k)*sum_i u_{k,i} q_i)^2]
with V_i(q) = E_{b,i} * (q^2 - 1)^2, m = 1, kBT = 1, lam_k = Omega_R / sqrt(N).

Blocks:
  1A: Kramers energy-diffusion (ED) resonance scans (N=1,4,16) + N-scaling (N=1..65,536)
  1B: Grote-Hynes (GH) spatial-diffusion resonance scan (N=1) + N-scaling (N=1..65,536)
  1C: Universal (N, M) 2D Fabry-Perot multimode collapse atlas (M=1..1024, N=4..4096)
  1D: 3D isotropic orientational disorder + static frequency disorder (N=1..1024)
  1E: Explicit cooperative resonant solvent VSC (1 solute + z=6 local shell in N-solvent cavity)
"""
import json
import math
import time
import torch

torch.manual_seed(202601)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB_DEFAULT = 5.0
KBT = 1.0
OMEGA_WELL = math.sqrt(8.0 * EB_DEFAULT)     # 6.32455532
OMEGA_BARRIER = math.sqrt(4.0 * EB_DEFAULT)  # 4.47213595
DENOM_BC = math.sqrt(KBT / (2.0 * math.pi))


def sample_dw_eq(shape, eb_tensor=None, gen=None):
    """Exact vectorized rejection sampling from p(q) ~ exp(-eb*(q^2-1)^2) on [-2.3, 2.3]."""
    if eb_tensor is None:
        n_total = 1
        for s in shape:
            n_total *= s
        out = torch.empty(n_total, device=device, dtype=dtype)
        filled = 0
        while filled < n_total:
            need = n_total - filled
            batch = max(need * 4, 8192)
            q = (torch.rand(batch, generator=gen, device=device, dtype=dtype) * 4.6) - 2.3
            u = torch.rand(batch, generator=gen, device=device, dtype=dtype)
            vals = q[u < torch.exp(-EB_DEFAULT * (q * q - 1.0) ** 2)]
            take = min(vals.numel(), need)
            out[filled:filled + take] = vals[:take]
            filled += take
        return out.view(shape)
    else:
        # Per-element Eb sampling via parallel rejection loop
        eb = eb_tensor.expand(shape).contiguous()
        q = torch.empty(shape, device=device, dtype=dtype)
        done = torch.zeros(shape, device=device, dtype=torch.bool)
        while not bool(done.all().item()):
            cand = (torch.rand(shape, generator=gen, device=device, dtype=dtype) * 4.6) - 2.3
            u = torch.rand(shape, generator=gen, device=device, dtype=dtype)
            acc = (~done) & (u < torch.exp(-eb * (cand * cand - 1.0) ** 2))
            q = torch.where(acc, cand, q)
            done = done | acc
        return q


@torch.no_grad()
def run_multimode_bc(
    N,
    M,
    omega_c_vec,
    Omega_R,
    gamma_mol,
    gamma_c,
    dt,
    n_steps,
    n_traj,
    measure_steps=None,
    mode_profile="uniform",  # "uniform", "random_fp", "orient3d"
    eb_disorder_std=0.0,
    seed=100,
):
    """
    Exact Bennett-Chandler reactive-flux BAOAB Langevin integration with exact conditional
    Gaussian initialization of cavity modes and antithetic +/-p0 pairing.
    """
    if n_traj % 2 != 0:
        raise ValueError("n_traj must be even for antithetic pairing")
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj

    w_c = torch.as_tensor(omega_c_vec, device=device, dtype=dtype).view(1, M)
    # Per-molecule barrier height Eb (tagged molecule 0 always at EB_DEFAULT)
    if eb_disorder_std > 0.0 and N > 1:
        eb_rest = torch.clamp(
            EB_DEFAULT + eb_disorder_std * torch.randn((half, N - 1), generator=gen, device=device, dtype=dtype),
            min=3.0, max=7.5
        )
        eb_half = torch.cat([torch.full((half, 1), EB_DEFAULT, device=device, dtype=dtype), eb_rest], dim=1)
        eb = torch.cat([eb_half, eb_half], dim=0)
    else:
        eb = None

    # Spatial / orientational coupling weights u_{k, i}
    # For M=1 & uniform: u = 1. For random_fp: u_{k,i} = sqrt(2)*cos(phi_{k,i}), mean(u^2)=1.
    # For orient3d: e_i ~ Uniform(S^2), u_i = sqrt(3)*cos(theta_i) so <u_i^2> = 1 -> same macroscopic Omega_R!
    if mode_profile == "uniform":
        u_mat = None
        eps = Omega_R / math.sqrt(N)
    elif mode_profile == "random_fp":
        phi = torch.rand((M, N), generator=gen, device=device, dtype=dtype) * (2.0 * math.pi)
        u_mat = math.sqrt(2.0) * torch.cos(phi)
        # Fix molecule 0 at unit RMS antinode weight 1.0 (or average over cos^2 -> E[u^2]=1);
        # setting u[:, 0] = 1.0 gives exact fixed-position antinode, while normalizing rest keeps exact Omega_R
        u_mat[:, 0] = 1.0
        if N > 1:
            rms = torch.sqrt((u_mat[:, 1:] ** 2).mean(dim=1, keepdim=True).clamp_min(1e-12))
            u_mat[:, 1:] = u_mat[:, 1:] / rms
        eps = Omega_R / math.sqrt(N)
    elif mode_profile == "orient3d":
        # Trajectory-varying 3D isotropic orientation cos(theta) ~ Uniform[-1, 1]
        # Normalized by sqrt(3) so macroscopic Omega_R^2 = lam^2 * sum cos^2(theta_i) is held fixed!
        cos_th = (2.0 * torch.rand((half, N), generator=gen, device=device, dtype=dtype) - 1.0) * math.sqrt(3.0)
        u_orient = torch.cat([cos_th, cos_th], dim=0)  # (B, N)
        u_mat = None
        eps = Omega_R / math.sqrt(N)
    else:
        raise ValueError(f"Unknown mode_profile: {mode_profile}")

    # Initial molecular positions q: (B, N)
    if N > 1:
        if eb is None:
            q_rest = sample_dw_eq((half, N - 1), gen=gen)
        else:
            q_rest = sample_dw_eq((half, N - 1), eb_tensor=eb[:half, 1:], gen=gen)
        q_half = torch.cat([torch.zeros((half, 1), device=device, dtype=dtype), q_rest], dim=1)
        q = torch.cat([q_half, q_half], dim=0)
    else:
        q = torch.zeros((B, 1), device=device, dtype=dtype)

    # Initial molecular momenta p: (B, N) with antithetic +/-p0
    p_half = torch.randn((half, N), generator=gen, device=device, dtype=dtype)
    p_anti = p_half.clone()
    p_anti[:, 0] = -p_half[:, 0]
    p = torch.cat([p_half, p_anti], dim=0)
    p0 = p[:, 0].clone()

    def collective_dipole(q_cur):
        bs = q_cur.shape[0]
        if mode_profile == "uniform":
            return q_cur.sum(dim=1, keepdim=True).expand(bs, M)
        elif mode_profile == "random_fp":
            return q_cur @ u_mat.T
        else:
            return (q_cur * u_orient[:bs]).sum(dim=1, keepdim=True).expand(bs, M)

    # Exact conditional Gaussian cavity initialization
    if Omega_R > 0.0:
        D0 = collective_dipole(q[:half])
        Q_half = -(eps / w_c) * D0 + torch.randn((half, M), generator=gen, device=device, dtype=dtype) / w_c
        Q = torch.cat([Q_half, Q_half], dim=0)
        P_half = torch.randn((half, M), generator=gen, device=device, dtype=dtype)
        P = torch.cat([P_half, P_half], dim=0)
    else:
        Q = torch.zeros((B, M), device=device, dtype=dtype)
        P = torch.zeros((B, M), device=device, dtype=dtype)

    c1_m = math.exp(-gamma_mol * dt)
    c2_m = math.sqrt(max(0.0, 1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt(max(0.0, 1.0 - c1_c * c1_c) * KBT)
    hdt = 0.5 * dt

    def compute_forces(q_cur, Q_cur):
        if eb is None:
            fq = -4.0 * EB_DEFAULT * q_cur * (q_cur * q_cur - 1.0)
        else:
            fq = -4.0 * eb * q_cur * (q_cur * q_cur - 1.0)
        if Omega_R > 0.0:
            D_cur = collective_dipole(q_cur)
            S = Q_cur + (eps / w_c) * D_cur
            fQ = -(w_c * w_c) * S
            if mode_profile == "uniform":
                fq = fq - ((w_c * eps) * S).sum(dim=1, keepdim=True)
            elif mode_profile == "random_fp":
                fq = fq - ((w_c * eps) * S) @ u_mat
            else:
                fq = fq - ((w_c * eps) * S).sum(dim=1, keepdim=True) * u_orient
        else:
            fQ = torch.zeros_like(Q_cur)
        return fq, fQ

    fq, fQ = compute_forces(q, Q)
    if measure_steps is None:
        measure_steps = [n_steps]
    measure_set = set(measure_steps)
    traces = {}

    for step in range(1, n_steps + 1):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn((B, M), generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq, fQ = compute_forces(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)

        if step in measure_set:
            flux = p0 * (q[:, 0] > 0.0).to(dtype) / DENOM_BC
            pair_flux = 0.5 * (flux[:half] + flux[half:])
            traces[str(step)] = {
                "t": round(step * dt, 4),
                "kappa": pair_flux.mean().item(),
                "se": pair_flux.std(unbiased=True).item() / math.sqrt(half),
            }
    return traces


@torch.no_grad()
def run_solvent_vsc_bc(
    N_solv,
    z_shell,
    Omega_R,
    omega_c,
    omega_s,
    g_loc,
    gamma_solute,
    gamma_s,
    gamma_c,
    dt,
    n_steps,
    n_traj,
    seed=500,
):
    """
    Block 1E: Explicit cooperative resonant solvent VSC.
    1 double-well solute q0 (NOT coupled directly to cavity!) interacts locally with z_shell
    nearest-neighbor harmonic solvent molecules via 0.5*g_loc * sum_{j=0}^{z-1} (x_j - q0)^2.
    All N_solv harmonic solvent molecules (freq omega_s) couple to the cavity at fixed
    collective solvent Rabi splitting Omega_R.
    """
    if N_solv < z_shell:
        raise ValueError("N_solv must be >= z_shell")
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj
    ws2 = omega_s * omega_s
    w_shell = math.sqrt(ws2 + g_loc)

    # Exact conditional equilibrium of solvent x with q0 = 0 clamped:
    # shell j < z_shell: stiffness ws2 + g_loc; bulk j >= z_shell: stiffness ws2
    x_half = torch.randn((half, N_solv), generator=gen, device=device, dtype=dtype)
    x_half[:, :z_shell] /= w_shell
    if N_solv > z_shell:
        x_half[:, z_shell:] /= omega_s
    x = torch.cat([x_half, x_half], dim=0)

    q0 = torch.zeros(B, device=device, dtype=dtype)
    p0_half = torch.randn(half, generator=gen, device=device, dtype=dtype)
    p0 = torch.cat([p0_half, -p0_half], dim=0)
    p0_init = p0.clone()

    px_half = torch.randn((half, N_solv), generator=gen, device=device, dtype=dtype)
    px = torch.cat([px_half, px_half], dim=0)

    eps = Omega_R / math.sqrt(N_solv)
    if Omega_R > 0.0:
        D0 = x[:half].sum(dim=1)
        Q_half = -(eps / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) / omega_c
        Q = torch.cat([Q_half, Q_half], dim=0)
        P_half = torch.randn(half, generator=gen, device=device, dtype=dtype)
        P = torch.cat([P_half, P_half], dim=0)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    c1_0 = math.exp(-gamma_solute * dt)
    c2_0 = math.sqrt(max(0.0, 1.0 - c1_0 * c1_0) * KBT)
    c1_s = math.exp(-gamma_s * dt)
    c2_s = math.sqrt(max(0.0, 1.0 - c1_s * c1_s) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt(max(0.0, 1.0 - c1_c * c1_c) * KBT)
    hdt = 0.5 * dt

    def forces(q0_c, x_c, Q_c):
        diff = x_c[:, :z_shell] - q0_c.unsqueeze(1)
        fq0 = -4.0 * EB_DEFAULT * q0_c * (q0_c * q0_c - 1.0) + g_loc * diff.sum(dim=1)
        fx = -ws2 * x_c
        fx[:, :z_shell] -= g_loc * diff
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * x_c.sum(dim=1)
            fQ = -(omega_c * omega_c) * S
            fx = fx - (omega_c * eps * S).unsqueeze(1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq0, fx, fQ

    fq0, fx, fQ = forces(q0, x, Q)
    for _ in range(n_steps):
        p0.add_(fq0, alpha=hdt)
        px.add_(fx, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q0.add_(p0, alpha=hdt)
        x.add_(px, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p0.mul_(c1_0).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_0)
        px.mul_(c1_s).add_(torch.randn((B, N_solv), generator=gen, device=device, dtype=dtype), alpha=c2_s)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q0.add_(p0, alpha=hdt)
        x.add_(px, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq0, fx, fQ = forces(q0, x, Q)
        p0.add_(fq0, alpha=hdt)
        px.add_(fx, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)

    flux = p0_init * (q0 > 0.0).to(dtype) / DENOM_BC
    pair_flux = 0.5 * (flux[:half] + flux[half:])
    return pair_flux.mean().item(), pair_flux.std(unbiased=True).item() / math.sqrt(half)


t0 = time.time()
out = {
    "suite": "suite1_multimode_atlas",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
    "params": {"Eb": EB_DEFAULT, "kBT": KBT, "omega_well": OMEGA_WELL, "omega_barrier": OMEGA_BARRIER},
}
print(f"=== SUITE 1: Classical Multimode Fabry-Perot Master Atlas on {out['device']} ===")

# -------------------------------------------------------------------------
# BLOCK 1A: Kramers Energy-Diffusion (ED) Resonance Scans & N-Scaling (1..65536)
# -------------------------------------------------------------------------
print("\n[Block 1A] Kramers ED (gamma_m=0.04, gamma_c=0.40, Omega_R=1.5, dt=0.01, n_steps=4000)")
b1a = {"wc_scans": {}, "N_scan": []}
tr_off_ed = run_multimode_bc(1, 1, [5.5], 0.0, 0.04, 0.40, 0.01, 4000, 16384, [2000, 3000, 4000], seed=1000)
k_off_ed = tr_off_ed["4000"]["kappa"]
se_off_ed = tr_off_ed["4000"]["se"]
b1a["off"] = tr_off_ed
print(f"  OFF: kappa(t=40) = {k_off_ed:.5f} +/- {se_off_ed:.5f} (t=20:{tr_off_ed['2000']['kappa']:.4f}, t=30:{tr_off_ed['3000']['kappa']:.4f})")

for N_res in [1, 4, 16]:
    rows = []
    for idx, wc in enumerate([2.5, 3.5, 4.472, 5.0, 5.5, 6.0, 6.325, 7.0, 8.5, 10.0]):
        tr = run_multimode_bc(N_res, 1, [wc], 1.5, 0.04, 0.40, 0.01, 4000, 8192, [4000], seed=1100 + 50 * N_res + idx)
        k = tr["4000"]["kappa"]
        se = tr["4000"]["se"]
        rows.append({"wc": wc, "kappa": k, "se": se, "dkappa": k - k_off_ed, "ratio": k / k_off_ed})
    b1a["wc_scans"][str(N_res)] = rows
    peak = max(rows, key=lambda r: r["kappa"])
    print(f"  Resonance scan N={N_res:2d}: peak at wc={peak['wc']} -> kappa={peak['kappa']:.5f} ({peak['ratio']:.2f}x)")

for N in [1, 2, 4, 8, 16, 32, 64, 256, 1024, 4096, 16384, 65536]:
    if N <= 64:
        nt = 16384
    elif N <= 256:
        nt = 8192
    elif N <= 1024:
        nt = 4096
    elif N <= 4096:
        nt = 2048
    elif N <= 16384:
        nt = 1024
    else:
        nt = 512
    # At N=65536, run 2000 steps (t=20, where plateau is already reached within ~0.01) or 3000 steps;
    # let's check runtime: 512*65536 = 33M floats -> ~25s for 1500 steps; use 2000 steps at N>=16384 and compare to off at t=20!
    ns = 4000 if N <= 4096 else 2000
    msteps = [2000, 3000, 4000] if ns == 4000 else [1000, 2000]
    tr = run_multimode_bc(N, 1, [5.5], 1.5, 0.04, 0.40, 0.01, ns, nt, msteps, seed=1500 + N)
    k_ref = k_off_ed if ns == 4000 else tr_off_ed["2000"]["kappa"]
    se_ref = se_off_ed if ns == 4000 else tr_off_ed["2000"]["se"]
    k = tr[str(ns)]["kappa"]
    se = tr[str(ns)]["se"]
    dk = k - k_ref
    dse = math.hypot(se, se_ref)
    print(f"  ED N={N:5d} (nt={nt:5d}, steps={ns}): kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f} | N*dk={N*dk:+.4f}")
    b1a["N_scan"].append({"N": N, "n_traj": nt, "n_steps": ns, "traces": tr, "kappa": k, "se": se, "dkappa": dk, "dse": dse})
out["block1a_ed"] = b1a

# -------------------------------------------------------------------------
# BLOCK 1B: Grote-Hynes Spatial-Diffusion (GH) Resonance & N-Scaling (1..65536)
# -------------------------------------------------------------------------
print("\n[Block 1B] Grote-Hynes GH (gamma_m=3.0, gamma_c=0.25, Omega_R=4.0, dt=0.01, n_steps=600)")
b1b = {"wc_scan_N1": [], "N_scan": []}
tr_off_gh = run_multimode_bc(1, 1, [OMEGA_BARRIER], 0.0, 3.0, 0.25, 0.01, 600, 16384, [300, 450, 600], seed=2000)
k_off_gh = tr_off_gh["600"]["kappa"]
se_off_gh = tr_off_gh["600"]["se"]
b1b["off"] = tr_off_gh
print(f"  OFF: kappa(t=6) = {k_off_gh:.5f} +/- {se_off_gh:.5f}")

for idx, wc in enumerate([1.5, 2.0, 2.8, 3.5, 4.472, 5.5, 6.325, 8.0, 10.0]):
    tr = run_multimode_bc(1, 1, [wc], 4.0, 3.0, 0.25, 0.01, 600, 16384, [600], seed=2100 + idx)
    k = tr["600"]["kappa"]
    se = tr["600"]["se"]
    b1b["wc_scan_N1"].append({"wc": wc, "kappa": k, "se": se, "dkappa": k - k_off_gh, "rel_pct": 100.0 * (k - k_off_gh) / k_off_gh})

for N in [1, 2, 4, 8, 16, 32, 64, 256, 1024, 4096, 16384, 65536]:
    if N <= 256:
        nt = 16384
    elif N <= 1024:
        nt = 8192
    elif N <= 4096:
        nt = 4096
    elif N <= 16384:
        nt = 2048
    else:
        nt = 1024
    tr = run_multimode_bc(N, 1, [OMEGA_BARRIER], 4.0, 3.0, 0.25, 0.01, 600, nt, [300, 600], seed=2500 + N)
    k = tr["600"]["kappa"]
    se = tr["600"]["se"]
    dk = k - k_off_gh
    dse = math.hypot(se, se_off_gh)
    print(f"  GH N={N:5d} (nt={nt:5d}): kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f} | N*dk={N*dk:+.4f}")
    b1b["N_scan"].append({"N": N, "n_traj": nt, "traces": tr, "kappa": k, "se": se, "dkappa": dk, "dse": dse})
out["block1b_gh"] = b1b

# -------------------------------------------------------------------------
# BLOCK 1C: Universal (N, M) 2D Dispersive Fabry-Perot Collapse Atlas (M=1..1024)
# -------------------------------------------------------------------------
print("\n[Block 1C] Universal (N, M) Dispersive Fabry-Perot Collapse Atlas (ED regime, wc0=5.5, Omega_R=1.5/mode)")
b1c = []
# Pairs covering M/N in {1/4, 1/8, 1/16, 1/64, 1/256} across N from 4 up to 4096 and M from 1 up to 1024!
nm_pairs = [
    (4, 1), (16, 4), (64, 16), (256, 64), (1024, 256), (4096, 1024),   # M/N = 1/4!
    (16, 2), (64, 8), (256, 32), (1024, 128),                           # M/N = 1/8!
    (16, 1), (64, 4), (256, 16), (1024, 64), (4096, 256),               # M/N = 1/16!
    (64, 1), (256, 4), (1024, 16),                                      # M/N = 1/64!
]
for N, M in nm_pairs:
    # Realistic 2D Fabry-Perot dispersion: w(k_par) = sqrt(w0^2 + c_par^2 * k^2) with uniform k^2 spacing (constant 2D DOS!)
    # span w in [5.5, 6.26] (within anharmonic well bandwidth!)
    if M == 1:
        w_vec = [5.5]
    else:
        w_vec = [math.sqrt(5.5 ** 2 + (9.0 * a / (M - 1))) for a in range(M)]
    nt = 8192 if N <= 256 else (4096 if N <= 1024 else 1024)
    tr = run_multimode_bc(N, M, w_vec, 1.5, 0.04, 0.40, 0.01, 4000, nt, [4000], mode_profile="random_fp", seed=3000 + 7 * N + M)
    k = tr["4000"]["kappa"]
    se = tr["4000"]["se"]
    dk = k - k_off_ed
    dse = math.hypot(se, se_off_ed)
    print(f"  FP (N={N:4d}, M={M:4d}, M/N={M/N:.4f}, nt={nt:4d}): kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f}")
    b1c.append({"N": N, "M": M, "M_over_N": M / N, "n_traj": nt, "w_min": w_vec[0], "w_max": w_vec[-1], "kappa": k, "se": se, "dkappa": dk, "dse": dse})
out["block1c_multimode_fp"] = b1c

# -------------------------------------------------------------------------
# BLOCK 1D: 3D Orientational Disorder + Static Frequency Disorder (sigma_Eb=0.75)
# -------------------------------------------------------------------------
print("\n[Block 1D] 3D Isotropic Orientational Disorder + Static Frequency Disorder (ED regime, wc=5.5, Omega_R=1.5)")
b1d = []
for N in [1, 4, 16, 64, 256, 1024]:
    nt = 8192 if N <= 256 else 4096
    tr = run_multimode_bc(
        N, 1, [5.5], 1.5, 0.04, 0.40, 0.01, 4000, nt, [4000],
        mode_profile="orient3d", eb_disorder_std=0.75, seed=4000 + N
    )
    k = tr["4000"]["kappa"]
    se = tr["4000"]["se"]
    dk = k - k_off_ed
    dse = math.hypot(se, se_off_ed)
    print(f"  Disorder3D N={N:4d}: kappa={k:.5f}+/-{se:.5f} | dk={dk:+.5f}+/-{dse:.5f} | N*dk={N*dk:+.4f}")
    b1d.append({"N": N, "n_traj": nt, "kappa": k, "se": se, "dkappa": dk, "dse": dse})
out["block1d_disorder3d"] = b1d

# -------------------------------------------------------------------------
# BLOCK 1E: Explicit Cooperative Resonant Solvent VSC (1 solute + z=6 shell in N-solvent cavity)
# -------------------------------------------------------------------------
print("\n[Block 1E] Cooperative Resonant Solvent VSC (z=6 shell, g_loc=2.0, ws=wc=5.5, Omega_R=2.5)")
b1e = []
for N_s in [6, 16, 64, 256, 1024]:
    nt = 8192 if N_s <= 256 else 4096
    k_off_s, se_off_s = run_solvent_vsc_bc(N_s, 6, 0.0, 5.5, 5.5, 2.0, 0.02, 0.03, 0.40, 0.01, 4000, nt, seed=5000 + N_s)
    k_on_s, se_on_s = run_solvent_vsc_bc(N_s, 6, 2.5, 5.5, 5.5, 2.0, 0.02, 0.03, 0.40, 0.01, 4000, nt, seed=5500 + N_s)
    dk = k_on_s - k_off_s
    dse = math.hypot(se_on_s, se_off_s)
    print(f"  SolventVSC N_solv={N_s:4d} (z/N={6/N_s:.4f}): OFF={k_off_s:.5f}, ON={k_on_s:.5f} | dk={dk:+.5f}+/-{dse:.5f} | (N/z)*dk={N_s*dk/6:+.4f}")
    b1e.append({"N_solv": N_s, "z_shell": 6, "k_off": k_off_s, "se_off": se_off_s, "k_on": k_on_s, "se_on": se_on_s, "dkappa": dk, "dse": dse})
out["block1e_solvent_vsc"] = b1e

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 1 COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
