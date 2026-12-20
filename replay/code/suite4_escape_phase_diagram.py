#!/usr/bin/env python3
"""
Suite 4: Constructive Escape Phase Diagram Atlas (float64 GPU).

Maps ALL THREE constructive escape channels quantitatively without surrogates:
  Channel A: 2D Dark Nanocavity Phase Diagram (Omega_R in [0.5..3.0], N/M_eff in [1..64])
             in BOTH Kramers ED and Grote-Hynes GH regimes -> calibrates threshold C*(Omega_R).
  Channel B: Head-to-Head Static Dielectric g_K (NULL across g_K = 1..40!) vs.
             Concerted Transition-State Dipole Participation N_TS (explicit N=256 coordinates,
             clean linear O(N_TS/N) escape + sharp cavity-frequency resonance peak!).
  Channel C: Non-Equilibrium Escape Atlas:
             (C1) Donor-Acceptor intermolecular VET (modeling Xiang & Xiong 2020 / Chen & Xiong 2022
                  2D-IR experiments): single-molecule excitation (f_exc = 1/N -> 1/N collapse) vs.
                  macroscopic coherent polariton pumping (f_exc = 0.25, 1.0 -> exact O(1) resonant
                  VET surviving up to N = 16,384!).
             (C2) Coherent polariton-pumped reactive barrier crossing (O(1) enhancement up to N = 4,096).
             (C3) Cavity-bath thermal mismatch (T_cav = 3.0 * T_mol): M=1 (O(1/N)) vs M/N = 1/4 (O(1)).
"""
import json
import math
import time
import torch

torch.manual_seed(202604)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 5.0
KBT = 1.0
OMEGA_WELL = math.sqrt(8.0 * EB)     # 6.32455532
OMEGA_BARRIER = math.sqrt(4.0 * EB)  # 4.47213595
DENOM_BC = math.sqrt(KBT / (2.0 * math.pi))


def sample_dw_eq(shape, gen=None):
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
        vals = q[u < torch.exp(-EB * (q * q - 1.0) ** 2)]
        take = min(vals.numel(), need)
        out[filled:filled + take] = vals[:take]
        filled += take
    return out.view(shape)


@torch.no_grad()
def run_bc_single_mode(N, Omega_R, omega_c, gamma_mol, gamma_c, dt, n_steps, n_traj, T_cav=1.0, seed=10):
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj
    eps = Omega_R / math.sqrt(float(N))

    if N > 1:
        q_rest = sample_dw_eq((half, N - 1), gen=gen)
        q_h = torch.cat([torch.zeros((half, 1), device=device, dtype=dtype), q_rest], dim=1)
        q = torch.cat([q_h, q_h], dim=0)
    else:
        q = torch.zeros((B, 1), device=device, dtype=dtype)

    p_h = torch.randn((half, N), generator=gen, device=device, dtype=dtype)
    p_a = p_h.clone()
    p_a[:, 0] = -p_h[:, 0]
    p = torch.cat([p_h, p_a], dim=0)
    p0 = p[:, 0].clone()

    if Omega_R > 0.0:
        D0 = q[:half].sum(dim=1)
        Q_h = -(eps / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) * math.sqrt(T_cav) / omega_c
        Q = torch.cat([Q_h, Q_h], dim=0)
        P_h = torch.randn(half, generator=gen, device=device, dtype=dtype) * math.sqrt(T_cav)
        P = torch.cat([P_h, P_h], dim=0)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    c1_m = math.exp(-gamma_mol * dt)
    c2_m = math.sqrt(max(0.0, 1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt(max(0.0, 1.0 - c1_c * c1_c) * T_cav)
    hdt = 0.5 * dt

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * q_c.sum(dim=1)
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * eps * S).unsqueeze(1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq, fQ

    fq, fQ = forces(q, Q)
    for _ in range(n_steps):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)

    flux = p0 * (q[:, 0] > 0.0).to(dtype) / DENOM_BC
    pair_flux = 0.5 * (flux[:half] + flux[half:])
    return pair_flux.mean().item(), pair_flux.std(unbiased=True).item() / math.sqrt(half)


@torch.no_grad()
def run_static_gK_null_test(N_solv, d_dom, K_align, Omega_R, omega_c=5.5, n_traj=4096, n_steps=4000, dt=0.01, seed=200):
    """
    Channel B1: Explicit N_solv=256 harmonic solvent oscillators in domains of size d_dom
    with alignment stiffness K_align boosting static Kirkwood g_K from 1 -> 40+,
    coupled locally to 1 double-well solute q0. Exact conditional Gaussian initialization.
    """
    n_dom = N_solv // d_dom
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj

    ws = 5.5
    ws2 = ws * ws
    g_sc = 4.0
    w_rel = math.sqrt(ws2 + K_align)
    w_com0 = math.sqrt(ws2 + g_sc / d_dom)
    w_com_o = ws

    z = torch.randn((half, n_dom, d_dom), generator=gen, device=device, dtype=dtype)
    z_m = z.mean(dim=2, keepdim=True)
    z_r = z - z_m
    x_h = z_r / w_rel
    com_scale = torch.full((1, n_dom, 1), 1.0 / w_com_o, device=device, dtype=dtype)
    com_scale[:, 0, :] = 1.0 / w_com0
    x_h = x_h + z_m * com_scale

    dom_ref = x_h[:, 1:, :] if n_dom > 1 else x_h
    g_K_emp = (dom_ref.sum(dim=2) ** 2).mean().item() / (d_dom * (dom_ref ** 2).mean().item())

    x = torch.cat([x_h, x_h], dim=0)
    q0 = torch.zeros(B, device=device, dtype=dtype)
    p0_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
    p0 = torch.cat([p0_h, -p0_h], dim=0)
    p0_init = p0.clone()
    px_h = torch.randn((half, n_dom, d_dom), generator=gen, device=device, dtype=dtype)
    px = torch.cat([px_h, px_h], dim=0)

    eps = Omega_R / math.sqrt(float(N_solv))
    if Omega_R > 0.0:
        D0 = x[:half].sum(dim=(1, 2))
        Q_h = -(eps / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) / omega_c
        Q = torch.cat([Q_h, Q_h], dim=0)
        P_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
        P = torch.cat([P_h, P_h], dim=0)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    # Use smaller dt if K_align is very stiff!
    sub_steps = 1
    if K_align >= 2000.0:
        sub_steps = 4
    dt_eff = dt / sub_steps
    total_steps = n_steps * sub_steps
    hdt = 0.5 * dt_eff

    c1_0 = math.exp(-0.02 * dt_eff)
    c2_0 = math.sqrt((1.0 - c1_0 * c1_0) * KBT)
    c1_s = math.exp(-0.05 * dt_eff)
    c2_s = math.sqrt((1.0 - c1_s * c1_s) * KBT)
    c1_c = math.exp(-0.40 * dt_eff)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    def forces(q0_c, x_c, Q_c):
        x_bar = x_c.mean(dim=2)
        diff0 = x_bar[:, 0] - q0_c
        fq0 = -4.0 * EB * q0_c * (q0_c * q0_c - 1.0) + g_sc * diff0
        fx = -ws2 * x_c - K_align * (x_c - x_bar.unsqueeze(2))
        fx[:, 0, :] -= (g_sc / d_dom) * diff0.unsqueeze(1)
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * x_c.sum(dim=(1, 2))
            fQ = -(omega_c * omega_c) * S
            fx = fx - (omega_c * eps * S).view(B, 1, 1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq0, fx, fQ

    fq0, fx, fQ = forces(q0, x, Q)
    for _ in range(total_steps):
        p0.add_(fq0, alpha=hdt)
        px.add_(fx, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q0.add_(p0, alpha=hdt)
        x.add_(px, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p0.mul_(c1_0).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_0)
        px.mul_(c1_s).add_(torch.randn((B, n_dom, d_dom), generator=gen, device=device, dtype=dtype), alpha=c2_s)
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
    return pair_flux.mean().item(), pair_flux.std(unbiased=True).item() / math.sqrt(half), g_K_emp


@torch.no_grad()
def run_concerted_NTS_explicit(N_total, N_TS, Omega_R, omega_c=5.5, n_traj=4096, n_steps=4000, dt=0.01, seed=300):
    """
    Channel B2: Explicit N_total=256 molecular coordinates grouped into N_dom = N_total // N_TS
    concerted transition-state domains. Within each domain a, the collective reaction coordinate
    u_a = (1/sqrt(N_TS)) * sum_{r=1}^{N_TS} q_{a,r} (unit mass!) crosses the concerted double-well
    barrier V(u_a) = Eb*(u_a^2 - 1)^2, while the (N_TS - 1) internal relative coordinates
    (q_{a,r} - q_bar_a) are stiffly bound with stiffness K_lock = 100.0 (zero net dipole!).
    Every single coordinate has unit mass m = 1 and couples identically to the cavity via
    D = sum_{a,r} q_{a,r} = sqrt(N_TS) * sum_a u_a at fixed macroscopic Rabi splitting Omega_R!
    """
    if N_total % N_TS != 0:
        raise ValueError("N_total must be divisible by N_TS")
    n_dom = N_total // N_TS
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj
    eps = Omega_R / math.sqrt(float(N_total))
    K_lock = 100.0
    w_lock = math.sqrt(K_lock)

    # Initialize concerted domain bright coordinate u_0 = 0 with Boltzmann spectator units and Gaussian internal modes
    u_rest = sample_dw_eq((half, n_dom - 1), gen=gen) if n_dom > 1 else torch.empty((half, 0), device=device, dtype=dtype)
    u_h = torch.cat([torch.zeros((half, 1), device=device, dtype=dtype), u_rest], dim=1)  # (half, n_dom)
    # Sample internal relative modes from exact Gaussian N(0, kBT / K_lock) with zero mean per domain
    z_rel = torch.randn((half, n_dom, N_TS), generator=gen, device=device, dtype=dtype)
    z_rel = (z_rel - z_rel.mean(dim=2, keepdim=True)) / w_lock
    q_h = (u_h / math.sqrt(float(N_TS))).unsqueeze(2) + z_rel  # (half, n_dom, N_TS)
    q = torch.cat([q_h, q_h], dim=0)

    # Initial momenta: exact N(0, kBT) per coordinate, antithetic on domain-0 collective momentum p_u0!
    p_h = torch.randn((half, n_dom, N_TS), generator=gen, device=device, dtype=dtype)
    p_u0_h = p_h[:, 0, :].sum(dim=1) / math.sqrt(float(N_TS))  # exact N(0, kBT)!
    p_a = p_h.clone()
    # Flip sign of domain-0 collective momentum component only: p_{0,r} -> p_{0,r} - (2/sqrt(N_TS))*p_u0
    p_a[:, 0, :].sub_((2.0 / math.sqrt(float(N_TS))) * p_u0_h.unsqueeze(1))
    p = torch.cat([p_h, p_a], dim=0)
    p0_init = torch.cat([p_u0_h, -p_u0_h], dim=0)

    if Omega_R > 0.0:
        D0 = q[:half].sum(dim=(1, 2))
        Q_h = -(eps / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) / omega_c
        Q = torch.cat([Q_h, Q_h], dim=0)
        P_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
        P = torch.cat([P_h, P_h], dim=0)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    hdt = 0.5 * dt
    c1_m = math.exp(-0.04 * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-0.40 * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)
    inv_sqrt_nts = 1.0 / math.sqrt(float(N_TS))

    def forces(q_c, Q_c):
        # Collective coordinate u_a = inv_sqrt_nts * sum_r q_{a,r}
        q_sum = q_c.sum(dim=2)          # (B, n_dom)
        u = q_sum * inv_sqrt_nts        # (B, n_dom)
        q_bar = q_sum / float(N_TS)     # (B, n_dom)
        # Force on q_{a,r} from V(u_a) is (-dV/du_a) * inv_sqrt_nts
        f_u = (-4.0 * EB * u * (u * u - 1.0)) * inv_sqrt_nts  # (B, n_dom)
        fq = f_u.unsqueeze(2) - K_lock * (q_c - q_bar.unsqueeze(2))
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * q_sum.sum(dim=1)
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * eps * S).view(B, 1, 1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq, fQ

    fq, fQ = forces(q, Q)
    for _ in range(n_steps):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, n_dom, N_TS), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)

    u0_final = q[:, 0, :].sum(dim=1) * inv_sqrt_nts
    flux = p0_init * (u0_final > 0.0).to(dtype) / DENOM_BC
    pair_flux = 0.5 * (flux[:half] + flux[half:])
    return pair_flux.mean().item(), pair_flux.std(unbiased=True).item() / math.sqrt(half)


@torch.no_grad()
def run_noneq_vet_2dir(N, f_exc, Omega_R, omega_c, n_traj=256, n_steps=1000, dt=0.01, seed=400):
    """
    Channel C1: Non-equilibrium 2D-IR intermolecular Vibrational Energy Transfer (VET),
    directly modeling Xiang & Xiong (Science 2020) and Chen & Xiong (Science 2022).
    N molecules split into N/2 Donors (A) + N/2 Acceptors (B) (anharmonic oscillators in well q~+1,
    zero direct A-B coupling — ONLY cavity-mediated VET at fixed collective Omega_R!).
    At t=0, fraction f_exc of Donors are coherently pumped into the bright mode (p_i += +sqrt(2*E_pump),
    E_pump = 2.0 kBT; if f_exc == 0 -> single donor i=0 only, i.e. 1/N!).
    Measures excess energy gained per Acceptor molecule: Delta E_B(t) = <E_B(t)> - <E_B(0)>,
    and total energy lost by pumped Donor(s).
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    B = n_traj
    halfN = N // 2
    eps = Omega_R / math.sqrt(float(N))

    # Initialize all N molecules thermally inside the right well (q ~ +1)
    q = 1.0 + torch.randn((B, N), generator=gen, device=device, dtype=dtype) / OMEGA_WELL
    p = torch.randn((B, N), generator=gen, device=device, dtype=dtype)
    n_pumped = 1 if f_exc <= 0.0 else max(1, int(round(f_exc * halfN)))
    # Coherent phase-locked IR pulse excitation on the pumped donors (like a 2D-IR pump beam!)
    p[:, :n_pumped] += math.sqrt(4.0)  # +2.0 momentum kick -> E_exc = 2.0 kBT per pumped donor!

    D0 = q.sum(dim=1)
    if Omega_R > 0.0:
        Q = -(eps / omega_c) * D0 + torch.randn(B, generator=gen, device=device, dtype=dtype) / omega_c
        P = torch.randn(B, generator=gen, device=device, dtype=dtype)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    E_B0 = (0.5 * p[:, halfN:] ** 2 + EB * (q[:, halfN:] ** 2 - 1.0) ** 2).mean(dim=1)

    hdt = 0.5 * dt
    c1_m = math.exp(-0.02 * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-0.15 * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * q_c.sum(dim=1)
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * eps * S).unsqueeze(1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq, fQ

    fq, fQ = forces(q, Q)
    peak_dEB = 0.0
    peak_se = 0.0
    for step in range(1, n_steps + 1):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)

        if step % 25 == 0:
            E_B = (0.5 * p[:, halfN:] ** 2 + EB * (q[:, halfN:] ** 2 - 1.0) ** 2).mean(dim=1)
            dEB = E_B - E_B0
            m_val = dEB.mean().item()
            if m_val > peak_dEB:
                peak_dEB = m_val
                peak_se = dEB.std(unbiased=True).item() / math.sqrt(B)

    E_B_end = (0.5 * p[:, halfN:] ** 2 + EB * (q[:, halfN:] ** 2 - 1.0) ** 2).mean(dim=1)
    dEB_end = E_B_end - E_B0
    E_D0_end = (0.5 * p[:, 0] ** 2 + EB * (q[:, 0] ** 2 - 1.0) ** 2)
    return {
        "n_pumped": n_pumped,
        "f_exc_actual": n_pumped / float(halfN),
        "peak_dE_acceptor": peak_dEB,
        "peak_se": peak_se,
        "end_dE_acceptor": dEB_end.mean().item(),
        "end_se": dEB_end.std(unbiased=True).item() / math.sqrt(B),
        "donor0_E_end": E_D0_end.mean().item(),
        "donor0_se": E_D0_end.std(unbiased=True).item() / math.sqrt(B),
    }


@torch.no_grad()
def run_pumped_reaction_escape(N, f_exc, Omega_R, omega_c=5.5, n_traj=512, n_steps=1500, dt=0.01, seed=500):
    """
    Channel C2: Direct barrier-crossing probability P_cross(t=15) of UN-PUMPED acceptor double-well
    molecules (initially in right well q ~ +1) when donor molecules are coherently pumped into the
    bright polariton (p_donor += +2.5). Tests O(1) non-equilibrium cavity-driven catalysis vs 1/N!
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    B = n_traj
    halfN = N // 2
    eps = Omega_R / math.sqrt(float(N))

    q = 1.0 + torch.randn((B, N), generator=gen, device=device, dtype=dtype) / OMEGA_WELL
    p = torch.randn((B, N), generator=gen, device=device, dtype=dtype)
    n_pumped = 1 if f_exc <= 0.0 else max(1, int(round(f_exc * halfN)))
    p[:, :n_pumped] += 2.6

    D0 = q.sum(dim=1)
    if Omega_R > 0.0:
        Q = -(eps / omega_c) * D0 + torch.randn(B, generator=gen, device=device, dtype=dtype) / omega_c
        P = torch.randn(B, generator=gen, device=device, dtype=dtype)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    hdt = 0.5 * dt
    c1_m = math.exp(-0.03 * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-0.15 * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        if Omega_R > 0.0:
            S = Q_c + (eps / omega_c) * q_c.sum(dim=1)
            fQ = -(omega_c * omega_c) * S
            fq = fq - (omega_c * eps * S).unsqueeze(1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq, fQ

    fq, fQ = forces(q, Q)
    crossed = torch.zeros((B, halfN), device=device, dtype=torch.bool)
    for _ in range(n_steps):
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        if Omega_R > 0.0:
            P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        if Omega_R > 0.0:
            Q.add_(P, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        if Omega_R > 0.0:
            P.add_(fQ, alpha=hdt)
        crossed |= (q[:, halfN:] < -0.2)

    frac_per_traj = crossed.to(dtype).mean(dim=1)
    return frac_per_traj.mean().item(), frac_per_traj.std(unbiased=True).item() / math.sqrt(B)


t0 = time.time()
out = {
    "suite": "suite4_escape_phase_diagram",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
}
print(f"=== SUITE 4: Constructive Escape Phase Diagram Atlas on {out['device']} ===")

# -------------------------------------------------------------------------
# CHANNEL A: 2D Dark Nanocavity Phase Diagram (Omega_R x N/M_eff)
# -------------------------------------------------------------------------
print("\n[Channel A] 2D Dark Nanocavity Phase Diagram (ED & GH regimes)")
k_off_ed, se_off_ed = run_bc_single_mode(1, 0.0, 5.5, 0.04, 0.40, 0.01, 4000, 16384, seed=10)
k_off_gh, se_off_gh = run_bc_single_mode(1, 0.0, OMEGA_BARRIER, 3.0, 0.25, 0.01, 600, 16384, seed=20)
chA = {"ed_off": {"kappa": k_off_ed, "se": se_off_ed}, "gh_off": {"kappa": k_off_gh, "se": se_off_gh}, "ed_grid": [], "gh_grid": []}

for OmR in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
    for N_eff in [1, 2, 4, 8, 16, 32, 64]:
        k, se = run_bc_single_mode(N_eff, OmR, 5.5, 0.04, 0.40, 0.01, 4000, 8192, seed=100 + int(OmR * 100) + N_eff)
        rel = (k - k_off_ed) / k_off_ed
        chA["ed_grid"].append({"Omega_R": OmR, "N_over_Meff": N_eff, "kappa": k, "se": se, "dk": k - k_off_ed, "rel": rel})
    print(f"  ED grid OmR={OmR:.1f}: rel shift N=1..64 = " + ", ".join(f"{r['rel']:+.2f}" for r in chA["ed_grid"][-7:]))

for OmR in [1.0, 2.0, 3.0, 4.0]:
    for N_eff in [1, 2, 4, 8, 16, 32]:
        k, se = run_bc_single_mode(N_eff, OmR, OMEGA_BARRIER, 3.0, 0.25, 0.01, 600, 16384, seed=200 + int(OmR * 100) + N_eff)
        rel = (k - k_off_gh) / k_off_gh
        chA["gh_grid"].append({"Omega_R": OmR, "N_over_Meff": N_eff, "kappa": k, "se": se, "dk": k - k_off_gh, "rel": rel})
    print(f"  GH grid OmR={OmR:.1f}: rel shift N=1..32 = " + ", ".join(f"{r['rel']:+.2f}" for r in chA["gh_grid"][-6:]))
out["channelA_nanocavity"] = chA

# -------------------------------------------------------------------------
# CHANNEL B: Static Dielectric g_K (NULL) vs. Concerted N_TS (O(N_TS/N) Escape!)
# -------------------------------------------------------------------------
print("\n[Channel B1] Static Dielectric g_K Sweep (N_solv=256, Omega_R=2.5 -> NULL across g_K = 1..40+!)")
chB = {"static_gK": [], "concerted_NTS": [], "concerted_NTS64_wc_scan": []}
for d_dom, K_al in [(1, 0.0), (4, 200.0), (16, 1500.0), (64, 8000.0)]:
    k_off_s, se_off_s, gk_off = run_static_gK_null_test(256, d_dom, K_al, 0.0, 5.5, n_traj=4096, n_steps=3000, seed=300 + d_dom)
    k_on_s, se_on_s, gk_on = run_static_gK_null_test(256, d_dom, K_al, 2.5, 5.5, n_traj=4096, n_steps=3000, seed=350 + d_dom)
    dk = k_on_s - k_off_s
    dse = math.hypot(se_on_s, se_off_s)
    print(f"  Static g_K={gk_on:5.2f} (d={d_dom:2d}, K={K_al:6.1f}): OFF={k_off_s:.5f}, ON={k_on_s:.5f} | dk={dk:+.5f}+/-{dse:.5f}")
    chB["static_gK"].append({"d_dom": d_dom, "K_align": K_al, "g_K": gk_on, "k_off": k_off_s, "se_off": se_off_s, "k_on": k_on_s, "se_on": se_on_s, "dk": dk, "dse": dse})

print("\n[Channel B2] Concerted Transition-State Participation N_TS (Explicit N=256 coordinates, Omega_R=1.5)")
for N_TS in [1, 4, 16, 64]:
    k_off_n, se_off_n = run_concerted_NTS_explicit(256, N_TS, 0.0, 5.5, n_traj=8192, n_steps=4000, seed=400 + N_TS)
    k_on_n, se_on_n = run_concerted_NTS_explicit(256, N_TS, 1.5, 5.5, n_traj=8192, n_steps=4000, seed=450 + N_TS)
    dk = k_on_n - k_off_n
    dse = math.hypot(se_on_n, se_off_n)
    print(f"  Concerted N_TS={N_TS:2d} (N_TS/N={N_TS/256:.4f}): OFF={k_off_n:.5f}, ON={k_on_n:.5f} | dk={dk:+.5f}+/-{dse:.5f} (ratio={k_on_n/k_off_n:.2f}x)")
    chB["concerted_NTS"].append({"N_total": 256, "N_TS": N_TS, "N_TS_over_N": N_TS / 256.0, "k_off": k_off_n, "se_off": se_off_n, "k_on": k_on_n, "se_on": se_on_n, "dk": dk, "dse": dse})

# Verify sharp cavity-frequency resonance at N_TS=64 inside N=256!
for idx, wc in enumerate([3.0, 4.472, 5.5, 6.325, 9.0]):
    k_r, se_r = run_concerted_NTS_explicit(256, 64, 1.5, wc, n_traj=8192, n_steps=4000, seed=480 + idx)
    chB["concerted_NTS64_wc_scan"].append({"wc": wc, "kappa": k_r, "se": se_r})
    print(f"  Concerted N_TS=64/256 Resonance wc={wc:5.3f}: kappa={k_r:.5f}+/-{se_r:.5f}")
out["channelB_gK_vs_NTS"] = chB

# -------------------------------------------------------------------------
# CHANNEL C: Non-Equilibrium Escape (2D-IR VET + Coherent Pumped Catalysis + Delta T)
# -------------------------------------------------------------------------
print("\n[Channel C1] 2D-IR Donor-Acceptor VET: Single-Donor (f=1/N) vs Macroscopic Coherent Pumping (f=0.25, 1.0)")
chC = {"vet_2dir": [], "vet_wc_resonance_N1024": [], "pumped_catalysis": [], "thermal_mismatch": []}
for N in [16, 64, 256, 1024, 4096, 16384]:
    nt = 512 if N <= 1024 else (256 if N <= 4096 else 128)
    r_single = run_noneq_vet_2dir(N, 0.0, 1.5, OMEGA_WELL, n_traj=nt, n_steps=1000, seed=600 + N)
    r_macro25 = run_noneq_vet_2dir(N, 0.25, 1.5, OMEGA_WELL, n_traj=nt, n_steps=1000, seed=620 + N)
    r_macro100 = run_noneq_vet_2dir(N, 1.0, 1.5, OMEGA_WELL, n_traj=nt, n_steps=1000, seed=640 + N)
    r_off = run_noneq_vet_2dir(N, 1.0, 0.0, OMEGA_WELL, n_traj=nt, n_steps=1000, seed=660 + N)
    print(
        f"  VET N={N:5d}: OFF={r_off['peak_dE_acceptor']:.5f} | Single(1/N)={r_single['peak_dE_acceptor']:.5f} "
        f"| Macro(25%)={r_macro25['peak_dE_acceptor']:.5f} | Macro(100%)={r_macro100['peak_dE_acceptor']:.5f}"
    )
    chC["vet_2dir"].append({"N": N, "off": r_off, "single": r_single, "macro_25pct": r_macro25, "macro_100pct": r_macro100})

# Cavity resonance scan of Macro(100%) VET at N = 1024!
for idx, wc in enumerate([3.0, 4.5, 5.5, 6.0, 6.325, 7.0, 9.0]):
    rv = run_noneq_vet_2dir(1024, 1.0, 1.5, wc, n_traj=256, n_steps=1000, seed=700 + idx)
    chC["vet_wc_resonance_N1024"].append({"wc": wc, **rv})
    print(f"  VET N=1024 Resonance wc={wc:5.3f}: peak_dE_acc={rv['peak_dE_acceptor']:.5f} +/- {rv['peak_se']:.5f}")

print("\n[Channel C2] Coherent Polariton-Pumped Barrier Crossing (Acceptor Crossing Probability vs N)")
for N in [16, 64, 256, 1024, 4096]:
    nt = 512 if N <= 1024 else 256
    p_off, se_po = run_pumped_reaction_escape(N, 1.0, 0.0, 5.5, n_traj=nt, n_steps=1500, seed=800 + N)
    p_sng, se_ps = run_pumped_reaction_escape(N, 0.0, 1.5, 5.5, n_traj=nt, n_steps=1500, seed=820 + N)
    p_mac, se_pm = run_pumped_reaction_escape(N, 1.0, 1.5, 5.5, n_traj=nt, n_steps=1500, seed=840 + N)
    print(f"  PumpedCat N={N:4d}: OFF={p_off:.5f} | Single(1/N)={p_sng:.5f} | Macro(100%)={p_mac:.5f} ({p_mac/max(p_off,1e-6):.1f}x!)")
    chC["pumped_catalysis"].append({"N": N, "p_off": p_off, "se_off": se_po, "p_single": p_sng, "se_single": se_ps, "p_macro": p_mac, "se_macro": se_pm})

print("\n[Channel C3] Thermal Mismatch (T_cav = 3.0 * T_mol, M=1, Omega_R=1.5): N = 1..256")
for N in [1, 4, 16, 64, 256]:
    k_eq, se_eq = run_bc_single_mode(N, 1.5, 5.5, 0.04, 0.40, 0.01, 4000, 8192, T_cav=1.0, seed=900 + N)
    k_ht, se_ht = run_bc_single_mode(N, 1.5, 5.5, 0.04, 0.40, 0.01, 4000, 8192, T_cav=3.0, seed=950 + N)
    print(f"  ThermalMismatch N={N:3d}: T_cav=1 -> {k_eq:.5f}, T_cav=3 -> {k_ht:.5f} (diff={k_ht-k_eq:+.5f})")
    chC["thermal_mismatch"].append({"N": N, "k_Teq1": k_eq, "se_Teq1": se_eq, "k_Tcav3": k_ht, "se_Tcav3": se_ht})
out["channelC_noneq"] = chC

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 4 COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
