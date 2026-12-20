#!/usr/bin/env python3
"""
Suite 3 Equilibrated Two-Start Phase Scan at Eb = 1.5 (float64 GPU).

Eliminates high-barrier kinetic trapping by scanning the exact double well
V(q) = Eb * (q^2 - 1)^2 with Eb = 1.5, omega_0 = sqrt(12) = 3.4641016, kBT = 1.0,
N = 256, dt = 0.005, t_eq = 100.0 (20,000 steps, >30 Kramers hop times at optimal
centroid friction gamma_0 = 3.0), t_prod = 30.0 (6,000 steps).

Computes exact 1D bare equilibrium quadrature (chi_D_bare = E_0[q^2], a = E_0[|q|])
and runs BOTH disordered (sym) and fully polarized (pol, m_D(0)=1) starts for BOTH
Full-DSE and Zero-DSE across Omega_R/omega_0 in [0.0, 0.10, 0.25, 0.50, 0.75, 1.00, 1.50]
for both classical (P = 1, n_chains = 128) and quantum PIMD (P = 16, hbar = 1.0, n_chains = 64).

Reports both centroid susceptibility chi_D_centroid = <D_bar^2>/N and equal-imaginary-time
bead susceptibility chi_D_bead = <mean_s(D_s^2)>/N, two-start convergence z-scores,
and direct comparison with the exact Zero-DSE equilibrium lower bound N*(a^2 - 2*ln(2)/Omega_R^2).
"""
import json
import math
import time
import numpy as np
import torch

torch.manual_seed(202651)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 1.5
KBT = 1.0
OMEGA_0 = math.sqrt(8.0 * EB)  # sqrt(12) = 3.4641016151377544
HBAR = 1.0


def exact_bare_moments(eb):
    """High-precision 1D numerical quadrature for bare V(q) = eb * (q^2 - 1)^2 at kBT = 1."""
    q = np.linspace(-5.0, 5.0, 20001)
    w = np.exp(-eb * (q * q - 1.0) ** 2)
    z = np.trapezoid(w, q) if hasattr(np, "trapezoid") else np.trapz(w, q)
    q2 = (np.trapezoid(w * q * q, q) if hasattr(np, "trapezoid") else np.trapz(w * q * q, q)) / z
    absq = (np.trapezoid(w * np.abs(q), q) if hasattr(np, "trapezoid") else np.trapz(w * np.abs(q), q)) / z
    return float(q2), float(absq)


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
def run_equilibrated_point(N, P, Omega_R, include_dse, init_mode, n_chains, n_eq, n_prod, dt, seed):
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    C, w_nm = build_rp_normal_modes(P, HBAR)
    hdt = 0.5 * dt
    cos_w, sinc_h, w_sin = make_free_rp_propagator(w_nm, hdt)
    T_P = P * KBT
    lam = Omega_R / math.sqrt(float(N))

    # Optimal Kramers-turnover centroid friction gamma_0 = 3.0; critical PILE internal damping 2*w_nm
    gamma = 2.0 * w_nm.clone()
    gamma[0] = 3.0
    c1 = torch.exp(-gamma * dt)
    c2 = torch.sqrt((1.0 - c1 * c1).clamp_min(0.0) * T_P)

    if init_mode == "sym":
        signs = torch.where(torch.rand((n_chains, N), generator=gen, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
    elif init_mode == "pol":
        signs = torch.ones((n_chains, N), device=device, dtype=dtype)
    else:
        raise ValueError(f"Unknown init_mode: {init_mode}")

    q = signs.unsqueeze(-1).expand(n_chains, N, P).clone() + 0.1 * torch.randn((n_chains, N, P), generator=gen, device=device, dtype=dtype)
    p = torch.randn((n_chains, N, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)
    D_init = q.sum(dim=1)  # (B, P)
    Q = -(lam / OMEGA_0) * D_init + torch.randn((n_chains, P), generator=gen, device=device, dtype=dtype) * (math.sqrt(KBT) / OMEGA_0)
    P_cav = torch.randn((n_chains, P), generator=gen, device=device, dtype=dtype) * math.sqrt(T_P)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        if Omega_R == 0.0:
            fQ = -(OMEGA_0 * OMEGA_0) * Q_c
            return fq, fQ
        D_c = q_c.sum(dim=1)
        if include_dse:
            S = Q_c + (lam / OMEGA_0) * D_c
            fQ = -(OMEGA_0 * OMEGA_0) * S
            fq = fq - (OMEGA_0 * lam * S).unsqueeze(1)
        else:
            fQ = -(OMEGA_0 * OMEGA_0) * Q_c - (OMEGA_0 * lam) * D_c
            fq = fq - (OMEGA_0 * lam * Q_c).unsqueeze(1)
        return fq, fQ

    fq, fQ = forces(q, Q)
    acc_chi_c = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_chi_b = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mD = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mQ = torch.zeros(n_chains, device=device, dtype=dtype)
    acc_mQs = torch.zeros(n_chains, device=device, dtype=dtype)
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

        if step >= n_eq and (step - n_eq) % 10 == 0:
            D_beads = q.sum(dim=1)                  # (B, P)
            D_bar = D_beads.mean(dim=-1)            # (B,)
            Q_bar = Q.mean(dim=-1)                  # (B,)
            S_bar = Q_bar + (lam / OMEGA_0) * D_bar
            acc_chi_c.add_((D_bar * D_bar) / float(N))
            acc_chi_b.add_((D_beads * D_beads).mean(dim=-1) / float(N))
            acc_mD.add_(torch.abs(D_bar) / float(N))
            acc_mQ.add_(torch.abs(Q_bar) / math.sqrt(float(N)))
            acc_mQs.add_(torch.abs(S_bar) / math.sqrt(float(N)))
            n_samp += 1

    def stats(t):
        v = t / float(n_samp)
        return v.mean().item(), v.std(unbiased=True).item() / math.sqrt(v.numel())

    chi_c, se_chi_c = stats(acc_chi_c)
    chi_b, se_chi_b = stats(acc_chi_b)
    mD, se_mD = stats(acc_mD)
    mQ, se_mQ = stats(acc_mQ)
    mQs, se_mQs = stats(acc_mQs)
    return {
        "chi_D_centroid": chi_c, "se_chi_D_centroid": se_chi_c,
        "chi_D_bead": chi_b, "se_chi_D_bead": se_chi_b,
        "m_D_centroid": mD, "se_m_D_centroid": se_mD,
        "m_Q_bare": mQ, "se_m_Q_bare": se_mQ,
        "m_Q_shifted": mQs, "se_m_Q_shifted": se_mQs,
    }


t0 = time.time()
chi_bare_15, a_bare_15 = exact_bare_moments(1.5)
chi_bare_50, a_bare_50 = exact_bare_moments(5.0)
N_SCAN = 256
RATIOS = [0.0, 0.10, 0.25, 0.50, 0.75, 1.00, 1.50]

out = {
    "suite": "suite3_equilibrated_eb15_scan",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
    "params": {
        "Eb": EB, "kBT": KBT, "omega_0": OMEGA_0, "hbar": HBAR,
        "N": N_SCAN, "dt": 0.005, "n_eq": 20000, "t_eq": 100.0,
        "n_prod": 6000, "t_prod": 30.0, "gamma_centroid": 3.0,
    },
    "exact_quadrature": {
        "Eb_1.5": {"chi_D_bare": chi_bare_15, "a_bare": a_bare_15, "Omega_R_crit_zero_dse": 1.0 / math.sqrt(chi_bare_15), "Omega_R_over_w0_crit": 1.0 / (math.sqrt(chi_bare_15) * OMEGA_0)},
        "Eb_5.0": {"chi_D_bare": chi_bare_50, "a_bare": a_bare_50},
    },
    "classical_P1": [],
    "quantum_P16": [],
}

print(f"=== SUITE 3 EQUILIBRATED TWO-START SCAN (Eb=1.5, w0={OMEGA_0:.4f}, N={N_SCAN}) on {out['device']} ===")
print(f"Exact bare quadrature Eb=1.5: chi_D_bare={chi_bare_15:.6f}, a_bare={a_bare_15:.6f}, OmR_c/w0={out['exact_quadrature']['Eb_1.5']['Omega_R_over_w0_crit']:.5f}")

for P, n_chains, key in [(1, 128, "classical_P1"), (16, 64, "quantum_P16")]:
    print(f"\n--- P = {P} (n_chains = {n_chains}, t_eq = 100.0, t_prod = 30.0) ---")
    for idx, r in enumerate(RATIOS):
        OmR = r * OMEGA_0
        lb_zero = 0.0 if OmR <= 0.0 else max(0.0, N_SCAN * (a_bare_15 * a_bare_15 - 2.0 * math.log(2.0) / (OmR * OmR)))
        f_sym = run_equilibrated_point(N_SCAN, P, OmR, True, "sym", n_chains, 20000, 6000, 0.005, 1000 * P + 100 + idx)
        f_pol = run_equilibrated_point(N_SCAN, P, OmR, True, "pol", n_chains, 20000, 6000, 0.005, 1000 * P + 200 + idx)
        z_full = (f_pol["chi_D_centroid"] - f_sym["chi_D_centroid"]) / math.hypot(f_pol["se_chi_D_centroid"], f_sym["se_chi_D_centroid"])

        if r == 0.0:
            z_sym, z_pol, z_zero = f_sym, f_pol, z_full
        else:
            z_sym = run_equilibrated_point(N_SCAN, P, OmR, False, "sym", n_chains, 20000, 6000, 0.005, 1000 * P + 300 + idx)
            z_pol = run_equilibrated_point(N_SCAN, P, OmR, False, "pol", n_chains, 20000, 6000, 0.005, 1000 * P + 400 + idx)
            z_zero = (z_pol["chi_D_centroid"] - z_sym["chi_D_centroid"]) / max(1e-12, math.hypot(z_pol["se_chi_D_centroid"], z_sym["se_chi_D_centroid"]))

        print(
            f"  P={P:2d} r={r:4.2f}: FULL[sym={f_sym['chi_D_centroid']:.3f}+/-{f_sym['se_chi_D_centroid']:.3f}, "
            f"pol={f_pol['chi_D_centroid']:.3f}+/-{f_pol['se_chi_D_centroid']:.3f}, bead={f_sym['chi_D_bead']:.3f}, z={z_full:+.2f}] "
            f"| ZERO[sym={z_sym['chi_D_centroid']:.2f}, pol={z_pol['chi_D_centroid']:.2f}, LB={lb_zero:.1f}]"
        )
        out[key].append({
            "Omega_R_over_w0": r,
            "Omega_R": OmR,
            "zero_dse_exact_lb": lb_zero,
            "full_dse_sym": f_sym,
            "full_dse_pol": f_pol,
            "full_dse_two_start_z": z_full,
            "zero_dse_sym": z_sym,
            "zero_dse_pol": z_pol,
            "zero_dse_two_start_z": z_zero,
        })

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 3 EQUILIBRATED EB=1.5 SCAN COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
