#!/usr/bin/env python3
"""
Suite 1E Clean Cooperative Solvent VSC Addendum (float64 GPU):
1 double-well solute q0 (NOT coupled directly to cavity!) coupled via bilinear
Caldeira-Leggett interaction 0.5 * k_c * sum_{j=0}^{z-1} (x_j - c_s * q0)^2
with c_s = 0.35, k_c = 2.5 to z=6 local resonant solvent oscillators (ws = 5.5)
embedded in an N_solv-molecule solvent bath (N_solv = 6, 12, 24, 64, 256, 1024)
coupled to a single cavity mode (wc = 5.5, fixed collective solvent Rabi splitting Omega_R = 2.5).
Note: Counterterm c_s^2 keeps bare solute barrier near Eb=5.0 so kappa_off ~ 0.055-0.059 (t=40),
yielding a modest cooperative solvent VSC signal at small N_solv=6 that dilutes into noise at large N_solv.
"""
import json
import math
import time
import torch

torch.manual_seed(202615)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 5.0
KBT = 1.0
DENOM_BC = math.sqrt(KBT / (2.0 * math.pi))


@torch.no_grad()
def run_clean_solvent_vsc(N_solv, z_shell, Omega_R, omega_c=5.5, omega_s=5.5, k_c=2.5, c_s=0.35, n_traj=8192, n_steps=4000, dt=0.01, seed=100):
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    half = n_traj // 2
    B = n_traj
    ws2 = omega_s * omega_s
    w_shell = math.sqrt(ws2 + k_c)

    # Exact conditional equilibrium at q0 = 0 clamped:
    # V_solv(x|q0=0) = 0.5*ws2*sum x_j^2 + 0.5*k_c*sum_{j<z} x_j^2
    x_h = torch.randn((half, N_solv), generator=gen, device=device, dtype=dtype)
    x_h[:, :z_shell] /= w_shell
    if N_solv > z_shell:
        x_h[:, z_shell:] /= omega_s
    x = torch.cat([x_h, x_h], dim=0)

    q0 = torch.zeros(B, device=device, dtype=dtype)
    p0_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
    p0 = torch.cat([p0_h, -p0_h], dim=0)
    p0_init = p0.clone()
    px_h = torch.randn((half, N_solv), generator=gen, device=device, dtype=dtype)
    px = torch.cat([px_h, px_h], dim=0)

    eps = Omega_R / math.sqrt(float(N_solv))
    if Omega_R > 0.0:
        D0 = x[:half].sum(dim=1)
        Q_h = -(eps / omega_c) * D0 + torch.randn(half, generator=gen, device=device, dtype=dtype) / omega_c
        Q = torch.cat([Q_h, Q_h], dim=0)
        P_h = torch.randn(half, generator=gen, device=device, dtype=dtype)
        P = torch.cat([P_h, P_h], dim=0)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    hdt = 0.5 * dt
    c1_0 = math.exp(-0.02 * dt)
    c2_0 = math.sqrt((1.0 - c1_0 * c1_0) * KBT)
    c1_s = math.exp(-0.02 * dt)
    c2_s = math.sqrt((1.0 - c1_s * c1_s) * KBT)
    c1_c = math.exp(-0.40 * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    def forces(q0_c, x_c, Q_c):
        # 0.5 * k_c * sum_{j<z} (x_j - c_s * q0)^2
        diff = x_c[:, :z_shell] - c_s * q0_c.unsqueeze(1)
        fq0 = -4.0 * EB * q0_c * (q0_c * q0_c - 1.0) + (k_c * c_s) * diff.sum(dim=1)
        fx = -ws2 * x_c
        fx[:, :z_shell] -= k_c * diff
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
out = {"suite": "suite1e_solvent_vsc_clean", "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU", "rows": []}
print("=== SUITE 1E CLEAN: Cooperative Resonant Solvent VSC (z=6 shell, k_c=2.5, c_s=0.35, Omega_R=2.5) ===")
for N_s in [6, 12, 24, 64, 256, 1024]:
    nt = 8192 if N_s <= 256 else 4096
    k_off, se_off = run_clean_solvent_vsc(N_s, 6, 0.0, n_traj=nt, seed=100 + N_s)
    k_on, se_on = run_clean_solvent_vsc(N_s, 6, 2.5, n_traj=nt, seed=200 + N_s)
    dk = k_on - k_off
    dse = math.hypot(se_on, se_off)
    print(f"  N_solv={N_s:4d} (z/N={6/N_s:.4f}): OFF={k_off:.5f}+/-{se_off:.5f}, ON={k_on:.5f}+/-{se_on:.5f} | dk={dk:+.5f}+/-{dse:.5f} (ratio={k_on/max(k_off,1e-6):.2f}x) | (N/z)*dk={N_s*dk/6:+.4f}")
    out["rows"].append({"N_solv": N_s, "z_shell": 6, "z_over_N": 6.0 / N_s, "k_off": k_off, "se_off": se_off, "k_on": k_on, "se_on": se_on, "dk": dk, "dse": dse})
out["elapsed_sec"] = time.time() - t0
print(f"=== COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
