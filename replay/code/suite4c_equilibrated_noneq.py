#!/usr/bin/env python3
"""
Suite 4C Boltzmann-Equilibrated Non-Equilibrium VET & Steady-State Thermal Detuning Scan (float64 GPU).

Eliminates harmonic-initialization relaxation transients and max_t extreme-value selection bias:
  Part 1 (Fixed-Window Non-Equilibrium VET, Eb = 5.0, wc = w0 = sqrt(40), Omega_R = 1.5,
          gamma_m = 0.04, gamma_c = 0.40, dt = 0.005):
    - ALL N molecules initialized via exact rejection sampling from exp(-Eb*(q^2-1)^2) on q > 0,
      exact Gaussian momenta p ~ N(0,1), and exact conditional Gaussian cavity Q, P.
    - Four conditions across N in [16, 64, 256, 1024, 4096, 16384]:
        (1) Cavity-OFF unpumped control (f_exc = 0, Omega_R = 0)
        (2) Cavity-ON  unpumped control (f_exc = 0, Omega_R = 1.5)
        (3) Single-donor hot pump (1 donor receives p_0 += 4.0 -> delta_E = 8.0 kBT, Omega_R = 1.5)
        (4) Macroscopic coherent pump (f_exc = 0.5 -> N/2 donors receive p_i += 4.0, Omega_R = 1.5)
    - Reports PRE-REGISTERED fixed-window time average over t in [2.0, 10.0] (mean +/- SE across
      independent trajectories — zero max_t bias!) plus fixed snapshots at t = 5.0 and t = 10.0.

  Part 2 (Continuous-Thermostat Steady-State Cavity-Bath Thermal Detuning Scan,
          Delta T_cav = +0.5 kBT, T_cav = 1.5, T_mol = 1.0, gamma_m = 0.2, gamma_c = 0.4,
          Omega_R = 1.5, wc = w0 = sqrt(40), Eb = 5.0, dt = 0.005, t_eq = 80.0, t_prod = 80.0):
    - Scans N in [4, 16, 64, 256, 1024] + T_cav = 1.0 equilibrium baseline at N = 16.
    - Measures steady-state molecular kinetic temperature shift Delta T_mol = <p_i^2> - 1.0
      and cavity kinetic temperature <P_c^2> - 1.0, verifying exact continuous-thermostat
      energy balance N*gamma_m*Delta T_mol + gamma_c*(<P_c^2> - T_cav) = 0 and upper bound
      Delta T_mol <= (gamma_c / (N * gamma_m)) * Delta T_cav.
"""
import json
import math
import time
import torch

torch.manual_seed(202652)
device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
dtype = torch.float64

EB = 5.0
KBT = 1.0
OMEGA_0 = math.sqrt(8.0 * EB)  # sqrt(40) = 6.324555320336759


def sample_right_well_boltzmann(shape, gen):
    """Exact vectorized rejection sampling from p(q) ~ exp(-Eb*(q^2-1)^2) on q in [0, 2.3]."""
    n_total = 1
    for s in shape:
        n_total *= s
    out = torch.empty(n_total, device=device, dtype=dtype)
    filled = 0
    while filled < n_total:
        need = n_total - filled
        batch = max(need * 4, 8192)
        q = torch.rand(batch, generator=gen, device=device, dtype=dtype) * 2.3
        u = torch.rand(batch, generator=gen, device=device, dtype=dtype)
        vals = q[u < torch.exp(-EB * (q * q - 1.0) ** 2)]
        take = min(vals.numel(), need)
        out[filled:filled + take] = vals[:take]
        filled += take
    return out.view(shape)


def sample_full_dw_boltzmann(shape, gen):
    """Exact vectorized rejection sampling from p(q) ~ exp(-Eb*(q^2-1)^2) on [-2.3, 2.3]."""
    q_pos = sample_right_well_boltzmann(shape, gen)
    signs = torch.where(torch.rand(shape, generator=gen, device=device, dtype=dtype) > 0.5, 1.0, -1.0).to(dtype)
    return q_pos * signs


@torch.no_grad()
def run_boltzmann_vet_condition(N, cond_name, Omega_R, n_traj, dt=0.005, t_end=10.0, seed=100):
    """
    Part 1: Exact Boltzmann-equilibrated right-well acceptors & donors + fixed-window [2.0, 10.0] average.
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    B = n_traj
    halfN = N // 2
    eps = Omega_R / math.sqrt(float(N))

    # Exact thermal equilibrium at t = 0^-
    q = sample_right_well_boltzmann((B, N), gen)
    p = torch.randn((B, N), generator=gen, device=device, dtype=dtype)
    D0 = q.sum(dim=1)
    if Omega_R > 0.0:
        Q = -(eps / OMEGA_0) * D0 + torch.randn(B, generator=gen, device=device, dtype=dtype) / OMEGA_0
        P = torch.randn(B, generator=gen, device=device, dtype=dtype)
    else:
        Q = torch.zeros(B, device=device, dtype=dtype)
        P = torch.zeros(B, device=device, dtype=dtype)

    # Record exact equilibrium initial acceptor energy E_acc(0) BEFORE pump kick
    E_acc0 = (0.5 * p[:, halfN:] ** 2 + EB * (q[:, halfN:] ** 2 - 1.0) ** 2).mean(dim=1)

    # Apply instantaneous pump kick at t = 0^+ (delta_E = 0.5 * 4^2 = 8.0 kBT per pumped donor)
    if cond_name in ("off_unpumped", "on_unpumped"):
        n_pumped = 0
    elif cond_name == "single_donor":
        n_pumped = 1
        p[:, 0] += 4.0
    elif cond_name == "macro_pump_half":
        n_pumped = halfN
        p[:, :halfN] += 4.0
    else:
        raise ValueError(f"Unknown cond_name: {cond_name}")

    E_donor0_init = (0.5 * p[:, 0] ** 2 + EB * (q[:, 0] ** 2 - 1.0) ** 2)

    gamma_m = 0.04
    gamma_c = 0.40
    hdt = 0.5 * dt
    c1_m = math.exp(-gamma_m * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * KBT)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        if Omega_R > 0.0:
            S = Q_c + (eps / OMEGA_0) * q_c.sum(dim=1)
            fQ = -(OMEGA_0 * OMEGA_0) * S
            fq = fq - (OMEGA_0 * eps * S).unsqueeze(1)
        else:
            fQ = torch.zeros_like(Q_c)
        return fq, fQ

    n_steps = int(round(t_end / dt))       # 2000 steps for t_end = 10.0
    step_win_start = int(round(2.0 / dt))  # step 400 -> t = 2.0
    step_t5 = int(round(5.0 / dt))         # step 1000 -> t = 5.0
    step_t10 = n_steps                     # step 2000 -> t = 10.0
    sample_stride = 20                     # every 0.1 time units -> 81 samples in [2.0, 10.0]

    fq, fQ = forces(q, Q)
    win_acc_sum = torch.zeros(B, device=device, dtype=dtype)
    win_d0_sum = torch.zeros(B, device=device, dtype=dtype)
    win_count = 0
    snap_t5 = None
    snap_t10 = None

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

        if step >= step_win_start and (step - step_win_start) % sample_stride == 0:
            E_acc = (0.5 * p[:, halfN:] ** 2 + EB * (q[:, halfN:] ** 2 - 1.0) ** 2).mean(dim=1)
            dE_acc = E_acc - E_acc0
            win_acc_sum.add_(dE_acc)
            E_d0 = 0.5 * p[:, 0] ** 2 + EB * (q[:, 0] ** 2 - 1.0) ** 2
            win_d0_sum.add_(E_d0 - E_donor0_init)
            win_count += 1
            if step == step_t5:
                snap_t5 = (dE_acc.mean().item(), dE_acc.std(unbiased=True).item() / math.sqrt(B))
            if step == step_t10:
                snap_t10 = (dE_acc.mean().item(), dE_acc.std(unbiased=True).item() / math.sqrt(B))

    win_acc_per_traj = win_acc_sum / float(win_count)
    win_d0_per_traj = win_d0_sum / float(win_count)
    return {
        "n_traj": B,
        "n_pumped": n_pumped,
        "win_samples": win_count,
        "window_mean_dE_acc": win_acc_per_traj.mean().item(),
        "window_se_dE_acc": win_acc_per_traj.std(unbiased=True).item() / math.sqrt(B),
        "snap_t5_dE_acc": snap_t5[0],
        "snap_t5_se": snap_t5[1],
        "snap_t10_dE_acc": snap_t10[0],
        "snap_t10_se": snap_t10[1],
        "window_mean_dE_donor0": win_d0_per_traj.mean().item(),
        "window_se_dE_donor0": win_d0_per_traj.std(unbiased=True).item() / math.sqrt(B),
    }


@torch.no_grad()
def run_steady_state_thermal_detuning(N, T_cav, Omega_R, gamma_m, gamma_c, n_chains, dt=0.005, t_eq=80.0, t_prod=80.0, seed=500):
    """
    Part 2: Continuous-thermostat steady-state thermal detuning (T_cav vs T_mol = 1.0).
    Measures <p_i^2> - 1.0 and <P_c^2> - 1.0 and checks exact energy balance & upper bound.
    """
    gen = torch.Generator(device=device)
    gen.manual_seed(seed)
    B = n_chains
    eps = Omega_R / math.sqrt(float(N))

    q = sample_full_dw_boltzmann((B, N), gen)
    p = torch.randn((B, N), generator=gen, device=device, dtype=dtype)
    D0 = q.sum(dim=1)
    Q = -(eps / OMEGA_0) * D0 + torch.randn(B, generator=gen, device=device, dtype=dtype) * math.sqrt(T_cav) / OMEGA_0
    P = torch.randn(B, generator=gen, device=device, dtype=dtype) * math.sqrt(T_cav)

    hdt = 0.5 * dt
    c1_m = math.exp(-gamma_m * dt)
    c2_m = math.sqrt((1.0 - c1_m * c1_m) * KBT)
    c1_c = math.exp(-gamma_c * dt)
    c2_c = math.sqrt((1.0 - c1_c * c1_c) * T_cav)

    def forces(q_c, Q_c):
        fq = -4.0 * EB * q_c * (q_c * q_c - 1.0)
        S = Q_c + (eps / OMEGA_0) * q_c.sum(dim=1)
        fQ = -(OMEGA_0 * OMEGA_0) * S
        fq = fq - (OMEGA_0 * eps * S).unsqueeze(1)
        return fq, fQ

    n_eq = int(round(t_eq / dt))
    n_prod = int(round(t_prod / dt))
    fq, fQ = forces(q, Q)

    acc_Tm = torch.zeros(B, device=device, dtype=dtype)
    acc_Tc = torch.zeros(B, device=device, dtype=dtype)
    n_samp = 0

    for step in range(n_eq + n_prod):
        p.add_(fq, alpha=hdt)
        P.add_(fQ, alpha=hdt)
        q.add_(p, alpha=hdt)
        Q.add_(P, alpha=hdt)
        p.mul_(c1_m).add_(torch.randn((B, N), generator=gen, device=device, dtype=dtype), alpha=c2_m)
        P.mul_(c1_c).add_(torch.randn(B, generator=gen, device=device, dtype=dtype), alpha=c2_c)
        q.add_(p, alpha=hdt)
        Q.add_(P, alpha=hdt)
        fq, fQ = forces(q, Q)
        p.add_(fq, alpha=hdt)
        P.add_(fQ, alpha=hdt)

        if step >= n_eq and (step - n_eq) % 10 == 0:
            acc_Tm.add_((p * p).mean(dim=1))
            acc_Tc.add_(P * P)
            n_samp += 1

    Tm_chain = acc_Tm / float(n_samp)
    Tc_chain = acc_Tc / float(n_samp)
    dTm_chain = Tm_chain - 1.0
    dTc_chain = Tc_chain - 1.0
    # Energy balance residual per chain: N*gamma_m*(T_m - 1.0) + gamma_c*(T_c_eff - T_cav)
    res_chain = N * gamma_m * dTm_chain + gamma_c * (Tc_chain - T_cav)
    exact_bound = (gamma_c / (N * gamma_m)) * (T_cav - 1.0)
    return {
        "N": N,
        "T_cav_bath": T_cav,
        "n_chains": B,
        "dT_mol": dTm_chain.mean().item(),
        "se_dT_mol": dTm_chain.std(unbiased=True).item() / math.sqrt(B),
        "N_times_dT_mol": N * dTm_chain.mean().item(),
        "dT_cav_eff": dTc_chain.mean().item(),
        "se_dT_cav_eff": dTc_chain.std(unbiased=True).item() / math.sqrt(B),
        "energy_balance_upper_bound": exact_bound,
        "energy_balance_pred_from_Tc": (gamma_c / (N * gamma_m)) * (T_cav - Tc_chain.mean().item()),
        "energy_balance_residual": res_chain.mean().item(),
        "se_energy_balance_residual": res_chain.std(unbiased=True).item() / math.sqrt(B),
    }


t0 = time.time()
out = {
    "suite": "suite4c_equilibrated_noneq",
    "device": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU",
    "dtype": str(dtype),
    "params_vet": {
        "Eb": EB, "kBT": KBT, "wc": OMEGA_0, "Omega_R": 1.5,
        "gamma_m": 0.04, "gamma_c": 0.40, "dt": 0.005,
        "fixed_window": [2.0, 10.0], "pump_delta_E_kBT": 8.0,
    },
    "params_thermal": {
        "Eb": EB, "kBT": KBT, "wc": OMEGA_0, "Omega_R": 1.5,
        "gamma_m": 0.20, "gamma_c": 0.40, "T_mol_bath": 1.0, "T_cav_bath": 1.5,
        "dt": 0.005, "t_eq": 80.0, "t_prod": 80.0,
    },
    "part1_boltzmann_vet": [],
    "part2_steady_state_thermal": [],
}

print(f"=== SUITE 4C: Boltzmann-Equilibrated Fixed-Window VET & Steady-State Delta-T on {out['device']} ===")
print("\n[Part 1] True Boltzmann Right-Well VET (Fixed Window t in [2.0, 10.0], Zero max_t Bias)")
for N in [16, 64, 256, 1024, 4096, 16384]:
    nt = 512 if N <= 1024 else (256 if N == 4096 else 128)
    r_off = run_boltzmann_vet_condition(N, "off_unpumped", 0.0, nt, seed=1000 + N)
    r_on0 = run_boltzmann_vet_condition(N, "on_unpumped", 1.5, nt, seed=2000 + N)
    r_sng = run_boltzmann_vet_condition(N, "single_donor", 1.5, nt, seed=3000 + N)
    r_mac = run_boltzmann_vet_condition(N, "macro_pump_half", 1.5, nt, seed=4000 + N)
    print(
        f"  N={N:5d} (nt={nt:3d}): OFF={r_off['window_mean_dE_acc']:+.5f}+/-{r_off['window_se_dE_acc']:.5f} | "
        f"ON0={r_on0['window_mean_dE_acc']:+.5f}+/-{r_on0['window_se_dE_acc']:.5f} | "
        f"Single={r_sng['window_mean_dE_acc']:+.5f}+/-{r_sng['window_se_dE_acc']:.5f} | "
        f"Macro(0.5)={r_mac['window_mean_dE_acc']:+.5f}+/-{r_mac['window_se_dE_acc']:.5f}"
    )
    out["part1_boltzmann_vet"].append({
        "N": N,
        "off_unpumped": r_off,
        "on_unpumped": r_on0,
        "single_donor": r_sng,
        "macro_pump_half": r_mac,
    })

print("\n[Part 2] Steady-State Thermal Detuning (T_cav=1.5 vs T_mol=1.0, gamma_m=0.2, gamma_c=0.4)")
# Equilibrium baseline check at T_cav = 1.0, N = 16
eq_base = run_steady_state_thermal_detuning(16, 1.0, 1.5, 0.2, 0.4, 256, seed=5000)
print(f"  Equil Baseline (N=16, T_cav=1.0): dT_mol={eq_base['dT_mol']:+.5f}+/-{eq_base['se_dT_mol']:.5f}, dT_cav={eq_base['dT_cav_eff']:+.5f}")
out["part2_equilibrium_baseline_N16"] = eq_base

for N in [4, 16, 64, 256, 1024]:
    nc = 256 if N <= 256 else 128
    res = run_steady_state_thermal_detuning(N, 1.5, 1.5, 0.2, 0.4, nc, seed=5100 + N)
    print(
        f"  N={N:4d} (nc={nc:3d}): dT_mol={res['dT_mol']:+.5f}+/-{res['se_dT_mol']:.5f} "
        f"(bound={res['energy_balance_upper_bound']:.5f}, pred={res['energy_balance_pred_from_Tc']:.5f}, "
        f"N*dT={res['N_times_dT_mol']:+.4f}, dT_cav={res['dT_cav_eff']:+.4f}, res={res['energy_balance_residual']:+.4f})"
    )
    out["part2_steady_state_thermal"].append(res)

out["elapsed_sec"] = time.time() - t0
print(f"\n=== SUITE 4C COMPLETE in {out['elapsed_sec']:.1f}s ===")
print("JSON_RESULT_BEGIN")
print(json.dumps(out, indent=2))
print("JSON_RESULT_END")
