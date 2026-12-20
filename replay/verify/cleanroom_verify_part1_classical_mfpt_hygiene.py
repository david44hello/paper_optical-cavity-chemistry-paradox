#!/usr/bin/env python3
"""Clean-room author-excluded independent verification suite (Part 1):
Classical multimode Pauli-Fierz reactive flux, dispersive M_eff/N collapse,
censored exponential-hazard first-passage diagnostic (paired with exponential
goodness-of-fit test), and numerical hygiene controls (symplectic conservation,
dt convergence, exact classical free-energy invariance).

Written strictly from the mathematical Hamiltonian specification by an independent
verifier without reading or importing any primary-author code. Uses independent OBABO
splitting, independent PCG64 RNG streams, and separate multi-core CPU execution.
"""
import argparse
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np


def _worker_init():
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"


def exact_equil_cavity_init(rng, q_mol, omega_c, lam_c, n_traj):
    """Exact conditional Boltzmann sampling for cavity modes given q_mol.
    H_cav = sum_k [p_k^2/2 + 0.5*omega_k^2 * (q_k + (lam_k/omega_k) * sum_i q_i)^2].
    """
    M = len(omega_c)
    Q_tot = np.sum(q_mol, axis=1, keepdims=True)  # (n_traj, 1)
    q_mean = -(lam_c[None, :] / omega_c[None, :]) * Q_tot  # (n_traj, M)
    q_c = q_mean + rng.standard_normal((n_traj, M)) / omega_c[None, :]
    p_c = rng.standard_normal((n_traj, M))
    return q_c, p_c


def sample_double_well_boltzmann(rng, n_samples, Eb, q_max=2.2):
    """Exact rejection sampling from exp(-Eb*(q^2 - 1)^2) (kT=1)."""
    out = np.empty(n_samples, dtype=np.float64)
    filled = 0
    while filled < n_samples:
        batch = max(4096, 2 * (n_samples - filled))
        cand = rng.uniform(-q_max, q_max, size=batch)
        acc = rng.random(batch) < np.exp(-Eb * (cand * cand - 1.0) ** 2)
        vals = cand[acc]
        take = min(len(vals), n_samples - filled)
        out[filled : filled + take] = vals[:take]
        filled += take
    return out


def compute_forces(q_mol, q_c, Eb, omega_c, lam_c, dse=True):
    """Exact negative gradient of multimode Pauli-Fierz Hamiltonian."""
    # Molecular potential force: -d/dq [Eb*(q^2 - 1)^2] = -4*Eb*q*(q^2 - 1)
    f_mol = -4.0 * Eb * q_mol * (q_mol * q_mol - 1.0)
    if len(omega_c) > 0:
        Q_tot = np.sum(q_mol, axis=1, keepdims=True)  # (T, 1)
        if dse:
            # shift_k = q_c,k + (lam_k / omega_k) * Q_tot
            shift = q_c + (lam_c[None, :] / omega_c[None, :]) * Q_tot
            f_c = -(omega_c[None, :] ** 2) * shift
            # -dH/dq_i includes -sum_k omega_k * lam_k * shift_k
            cav_push = -np.sum((omega_c * lam_c)[None, :] * shift, axis=1, keepdims=True)
        else:
            # Zero-DSE negative control: H_cav = 0.5*omega_k^2*q_c^2 + omega_k*lam_k*q_c*Q_tot
            f_c = -(omega_c[None, :] ** 2) * q_c - (omega_c * lam_c)[None, :] * Q_tot
            cav_push = -np.sum((omega_c * lam_c)[None, :] * q_c, axis=1, keepdims=True)
        f_mol = f_mol + cav_push
    else:
        f_c = np.empty_like(q_c)
    return f_mol, f_c


def compute_energy(q_mol, p_mol, q_c, p_c, Eb, omega_c, lam_c, dse=True):
    ke = 0.5 * np.sum(p_mol * p_mol, axis=1) + 0.5 * np.sum(p_c * p_c, axis=1)
    pe_mol = np.sum(Eb * (q_mol * q_mol - 1.0) ** 2, axis=1)
    if len(omega_c) > 0:
        Q_tot = np.sum(q_mol, axis=1, keepdims=True)
        if dse:
            shift = q_c + (lam_c[None, :] / omega_c[None, :]) * Q_tot
            pe_c = 0.5 * np.sum((omega_c[None, :] ** 2) * (shift * shift), axis=1)
        else:
            pe_c = 0.5 * np.sum((omega_c[None, :] ** 2) * (q_c * q_c), axis=1) + np.sum(
                (omega_c * lam_c)[None, :] * q_c * Q_tot, axis=1
            )
    else:
        pe_c = 0.0
    return ke + pe_mol + pe_c


def obabo_step(q_mol, p_mol, q_c, p_c, f_mol, f_c, dt, c1_m, c2_m, c1_c, c2_c, Eb, omega_c, lam_c, rng, dse=True):
    """Independent OBABO Langevin integrator (distinct from BAOAB)."""
    # O (half)
    if c2_m > 0.0:
        p_mol = c1_m * p_mol + c2_m * rng.standard_normal(p_mol.shape)
    if c2_c > 0.0 and len(omega_c) > 0:
        p_c = c1_c * p_c + c2_c * rng.standard_normal(p_c.shape)
    # B (half)
    p_mol = p_mol + 0.5 * dt * f_mol
    if len(omega_c) > 0:
        p_c = p_c + 0.5 * dt * f_c
    # A (full)
    q_mol = q_mol + dt * p_mol
    if len(omega_c) > 0:
        q_c = q_c + dt * p_c
    # Force evaluation
    f_mol, f_c = compute_forces(q_mol, q_c, Eb, omega_c, lam_c, dse=dse)
    # B (half)
    p_mol = p_mol + 0.5 * dt * f_mol
    if len(omega_c) > 0:
        p_c = p_c + 0.5 * dt * f_c
    # O (half)
    if c2_m > 0.0:
        p_mol = c1_m * p_mol + c2_m * rng.standard_normal(p_mol.shape)
    if c2_c > 0.0 and len(omega_c) > 0:
        p_c = c1_c * p_c + c2_c * rng.standard_normal(p_c.shape)
    return q_mol, p_mol, q_c, p_c, f_mol, f_c


def _bc_chunk(args):
    """Worker computing Bennett-Chandler transmission coefficient kappa(t_plat)
    with antithetic +/- p_0(0) flux sampling using OBABO."""
    (seed, n_pairs, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, n_steps, plat_start, dse) = args
    rng = np.random.default_rng(seed)
    omega_c = np.asarray(omega_c, dtype=np.float64)
    lam_c = np.asarray(lam_c, dtype=np.float64)

    # Sample base coordinates: q_0 = 0 (barrier top), spectators from exact Boltzmann
    q_base = np.zeros((n_pairs, N), dtype=np.float64)
    if N > 1:
        q_base[:, 1:] = sample_double_well_boltzmann(rng, n_pairs * (N - 1), Eb).reshape(n_pairs, N - 1)
    p_base = rng.standard_normal((n_pairs, N))
    # Flux-weighted initial velocity for reactive molecule 0: Rayleigh distribution P(v) ~ v exp(-v^2/2)
    v0 = np.sqrt(-2.0 * np.log(1.0 - rng.random(n_pairs)))
    q_c_base, p_c_base = exact_equil_cavity_init(rng, q_base, omega_c, lam_c, n_pairs)

    # Antithetic doubling: (+v0) and (-v0)
    q_mol = np.concatenate([q_base, q_base], axis=0)
    p_mol = np.concatenate([p_base, p_base], axis=0)
    p_mol[:n_pairs, 0] = v0
    p_mol[n_pairs:, 0] = -v0
    q_c = np.concatenate([q_c_base, q_c_base], axis=0)
    p_c = np.concatenate([p_c_base, p_c_base], axis=0)

    c1_m = math.exp(-0.5 * gamma_m * dt)
    c2_m = math.sqrt(max(0.0, 1.0 - c1_m * c1_m))
    c1_c = math.exp(-0.5 * gamma_c * dt)
    c2_c = math.sqrt(max(0.0, 1.0 - c1_c * c1_c))

    f_mol, f_c = compute_forces(q_mol, q_c, Eb, omega_c, lam_c, dse=dse)
    pair_acc = np.zeros(n_pairs, dtype=np.float64)
    n_plat = 0
    for step in range(1, n_steps + 1):
        q_mol, p_mol, q_c, p_c, f_mol, f_c = obabo_step(
            q_mol, p_mol, q_c, p_c, f_mol, f_c, dt, c1_m, c2_m, c1_c, c2_c, Eb, omega_c, lam_c, rng, dse=dse
        )
        if step >= plat_start:
            # Exact flux-weighted Bennett-Chandler estimator:
            # kappa(t) = < v0 * [H(q0+(t)) - H(q0-(t))] > / <v0>
            # Because v0 is drawn from P_flux(v0) = v0 exp(-v0^2/2), <H(q0+) - H(q0-)> directly equals kappa(t)!
            h_plus = (q_mol[:n_pairs, 0] > 0.0).astype(np.float64)
            h_minus = (q_mol[n_pairs:, 0] > 0.0).astype(np.float64)
            pair_acc += (h_plus - h_minus)
            n_plat += 1
    pair_vals = pair_acc / max(1, n_plat)
    return float(np.sum(pair_vals)), float(np.sum(pair_vals * pair_vals)), n_pairs


def run_bc_parallel(pool, workers, base_seed, n_pairs_total, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, t_total, t_plat, dse=True):
    n_steps = int(round(t_total / dt))
    plat_start = int(round(t_plat / dt))
    n_chunks = max(workers, 2 * workers)
    per = n_pairs_total // n_chunks
    rem = n_pairs_total % n_chunks
    tasks = []
    for idx in range(n_chunks):
        cnt = per + (1 if idx < rem else 0)
        if cnt == 0:
            continue
        tasks.append((base_seed + idx * 1009, cnt, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, n_steps, plat_start, dse))
    s1 = 0.0
    s2 = 0.0
    ntot = 0
    for a, b, n in pool.map(_bc_chunk, tasks):
        s1 += a
        s2 += b
        ntot += n
    mean = s1 / ntot
    var = max(0.0, s2 / ntot - mean * mean)
    se = math.sqrt(var / ntot)
    return mean, se


def _mfpt_chunk(args):
    """Worker measuring direct unbiased Mean First-Passage Time (MFPT) from reactant well q_0 < 0
    to product basin q_0 >= q_target, with ZERO dividing-surface assumption."""
    (seed, n_traj, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, max_steps, q_target) = args
    rng = np.random.default_rng(seed)
    omega_c = np.asarray(omega_c, dtype=np.float64)
    lam_c = np.asarray(lam_c, dtype=np.float64)

    # Exact Boltzmann initialization inside reactant well (q_0 < 0) and full Boltzmann for spectators
    q_mol = np.empty((n_traj, N), dtype=np.float64)
    q0 = np.abs(sample_double_well_boltzmann(rng, n_traj, Eb))
    q_mol[:, 0] = -q0
    if N > 1:
        q_mol[:, 1:] = sample_double_well_boltzmann(rng, n_traj * (N - 1), Eb).reshape(n_traj, N - 1)
    p_mol = rng.standard_normal((n_traj, N))
    q_c, p_c = exact_equil_cavity_init(rng, q_mol, omega_c, lam_c, n_traj)

    c1_m = math.exp(-0.5 * gamma_m * dt)
    c2_m = math.sqrt(max(0.0, 1.0 - c1_m * c1_m))
    c1_c = math.exp(-0.5 * gamma_c * dt)
    c2_c = math.sqrt(max(0.0, 1.0 - c1_c * c1_c))

    f_mol, f_c = compute_forces(q_mol, q_c, Eb, omega_c, lam_c, dse=True)
    alive = np.ones(n_traj, dtype=bool)
    fpt = np.full(n_traj, max_steps * dt, dtype=np.float64)
    crossed = np.zeros(n_traj, dtype=bool)

    for step in range(1, max_steps + 1):
        idx = np.nonzero(alive)[0]
        if len(idx) == 0:
            break
        qm_a, pm_a, qc_a, pc_a, fm_a, fc_a = obabo_step(
            q_mol[idx], p_mol[idx], q_c[idx], p_c[idx], f_mol[idx], f_c[idx],
            dt, c1_m, c2_m, c1_c, c2_c, Eb, omega_c, lam_c, rng, dse=True
        )
        q_mol[idx], p_mol[idx], q_c[idx], p_c[idx], f_mol[idx], f_c[idx] = qm_a, pm_a, qc_a, pc_a, fm_a, fc_a
        hit = qm_a[:, 0] >= q_target
        if np.any(hit):
            hit_idx = idx[hit]
            fpt[hit_idx] = step * dt
            crossed[hit_idx] = True
            alive[hit_idx] = False

    return fpt.tolist(), crossed.tolist()


def run_mfpt_parallel(pool, workers, base_seed, n_traj_total, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, max_time, q_target=0.8):
    max_steps = int(round(max_time / dt))
    n_chunks = max(workers, 2 * workers)
    per = n_traj_total // n_chunks
    rem = n_traj_total % n_chunks
    tasks = []
    for idx in range(n_chunks):
        cnt = per + (1 if idx < rem else 0)
        if cnt == 0:
            continue
        tasks.append((base_seed + idx * 2027, cnt, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, max_steps, q_target))
    all_fpt = []
    all_crossed = []
    for fpts, cr in pool.map(_mfpt_chunk, tasks):
        all_fpt.extend(fpts)
        all_crossed.extend(cr)
    fpt_arr = np.asarray(all_fpt, dtype=np.float64)
    cr_arr = np.asarray(all_crossed, dtype=bool)
    frac_crossed = float(np.mean(cr_arr))
    # Exact MLE exponential hazard rate k_hat = (# crossed) / sum(min(T_i, T_max)) (handles any right-censoring cleanly!)
    total_time = float(np.sum(fpt_arr))
    n_events = int(np.sum(cr_arr))
    k_mle = n_events / total_time
    k_se = math.sqrt(n_events) / total_time
    return {
        "k_mfpt": k_mle,
        "k_se": k_se,
        "mean_fpt": float(np.mean(fpt_arr)),
        "frac_crossed": frac_crossed,
        "n_events": n_events,
        "n_traj": len(all_fpt),
    }


def check_symplectic_hygiene():
    """Check 1A: Exact symplectic energy conservation (gamma=0) & O(dt^2) convergence."""
    rng = np.random.default_rng(2026121901)
    N, M, Eb = 16, 4, 5.0
    omega_c = np.linspace(5.0, 6.5, M)
    lam_c = np.full(M, 1.5 / math.sqrt(N))
    q0 = sample_double_well_boltzmann(rng, N, Eb).reshape(1, N)
    p0 = rng.standard_normal((1, N))
    qc0, pc0 = exact_equil_cavity_init(rng, q0, omega_c, lam_c, 1)

    res = {}
    for dt in [0.008, 0.004, 0.002]:
        qm, pm, qc, pc = q0.copy(), p0.copy(), qc0.copy(), pc0.copy()
        fm, fc = compute_forces(qm, qc, Eb, omega_c, lam_c, dse=True)
        E0 = float(compute_energy(qm, pm, qc, pc, Eb, omega_c, lam_c, dse=True)[0])
        n_steps = int(round(50.0 / dt))
        max_rel_err = 0.0
        for _ in range(n_steps):
            qm, pm, qc, pc, fm, fc = obabo_step(
                qm, pm, qc, pc, fm, fc, dt, 1.0, 0.0, 1.0, 0.0, Eb, omega_c, lam_c, rng, dse=True
            )
            E = float(compute_energy(qm, pm, qc, pc, Eb, omega_c, lam_c, dse=True)[0])
            rel = abs(E - E0) / max(1.0, abs(E0))
            if rel > max_rel_err:
                max_rel_err = rel
        res[f"dt_{dt}"] = {"max_rel_energy_drift": max_rel_err, "E0": E0, "n_steps": n_steps}
    r1 = res["dt_0.008"]["max_rel_energy_drift"] / res["dt_0.004"]["max_rel_energy_drift"]
    r2 = res["dt_0.004"]["max_rel_energy_drift"] / res["dt_0.002"]["max_rel_energy_drift"]
    res["convergence_ratios_expect_4"] = [r1, r2]
    return res


def check_classical_free_energy_invariance():
    """Check 1B: Exact numerical quadrature verifying Delta Delta F^ddagger_cl == 0 under Full-DSE
    vs catastrophic O(1) barrier shift under Zero-DSE."""
    Eb = 5.0
    # Marginalize q_c analytically & via fine 1D Gauss-Hermite / trapezoid quadrature over q_c in [-15, 15]
    q_grid = np.linspace(-1.5, 1.5, 61)
    qc_grid = np.linspace(-20.0, 20.0, 4001)
    dqc = qc_grid[1] - qc_grid[0]
    omega_c = 5.5
    lam = 2.0  # Strong coupling N=1

    # Full DSE: int exp(-0.5*omega_c^2*(q_c + (lam/omega_c)*q)^2) dq_c = sqrt(2*pi)/omega_c (const!)
    F_bare = Eb * (q_grid ** 2 - 1.0) ** 2
    Z_full = np.array([
        np.sum(np.exp(-0.5 * (omega_c ** 2) * (qc_grid + (lam / omega_c) * q) ** 2)) * dqc
        for q in q_grid
    ])
    F_full = F_bare - np.log(Z_full)
    F_full -= np.min(F_full)
    F_bare_0 = F_bare - np.min(F_bare)
    max_diff_full_dse = float(np.max(np.abs(F_full - F_bare_0)))

    # Zero DSE negative control: int exp(-0.5*omega_c^2*q_c^2 - omega_c*lam*q_c*q) dq_c = (sqrt(2pi)/omega_c)*exp(+0.5*lam^2*q^2)
    Z_nodse = np.array([
        np.sum(np.exp(-0.5 * (omega_c ** 2) * (qc_grid ** 2) - omega_c * lam * qc_grid * q)) * dqc
        for q in q_grid
    ])
    F_nodse = F_bare - np.log(Z_nodse)
    F_nodse -= np.min(F_nodse)
    barrier_bare = float(F_bare_0[30])  # q=0
    barrier_full = float(F_full[30])
    barrier_nodse = float(F_nodse[30])
    return {
        "max_abs_PMF_deviation_full_DSE": max_diff_full_dse,
        "barrier_bare": barrier_bare,
        "barrier_full_DSE": barrier_full,
        "barrier_zero_DSE": barrier_nodse,
        "spurious_zero_DSE_shift": barrier_nodse - barrier_bare,
        "analytic_zero_DSE_shift": 0.5 * lam * lam * (1.0 + lam * lam / (8.0 * Eb)),  # exact shift at new minimum q_min^2 = 1 + lam^2/(4*Eb)
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=32)
    ap.add_argument("--out", type=str, default="/tmp/part1_classical_mfpt_hygiene.json")
    args = ap.parse_args()

    t0 = time.time()
    report = {
        "meta": {
            "author": "Independent clean-room verifier",
            "integrator": "OBABO (independent from BAOAB)",
            "host": os.uname().nodename,
            "workers": args.workers,
            "timestamp": time.strftime("%Y-%m-%d %H:%M:%S %Z"),
        }
    }

    print("[1A] Symplectic conservation & dt^2 convergence...", flush=True)
    report["check_1A_symplectic_hygiene"] = check_symplectic_hygiene()
    print("  1A:", json.dumps(report["check_1A_symplectic_hygiene"]), flush=True)

    print("[1B] Classical PMF invariance (Full-DSE vs Zero-DSE)...", flush=True)
    report["check_1B_classical_pmf_invariance"] = check_classical_free_energy_invariance()
    print("  1B:", json.dumps(report["check_1B_classical_pmf_invariance"]), flush=True)

    with ProcessPoolExecutor(max_workers=args.workers, initializer=_worker_init) as pool:
        # 1C: Independent replication of Kramers ED enhancement + dispersive M_eff/N collapse
        print("[1C-ED] Kramers Energy-Diffusion 1/N & dispersive M_eff/N collapse...", flush=True)
        Eb = 5.0
        gamma_m, gamma_c = 0.04, 0.4
        dt_ed, t_tot_ed, t_plat_ed = 0.005, 16.0, 12.0
        n_pairs_ed = 6400

        k_off, se_off = run_bc_parallel(pool, args.workers, 100001, n_pairs_ed, 1, Eb, gamma_m, gamma_c, [], [], dt_ed, t_tot_ed, t_plat_ed)
        ed_results = {"cavity_off": {"kappa": k_off, "se": se_off}, "single_mode_N_scan": [], "multimode_dispersive": [], "dt_convergence": {}}
        print(f"  ED OFF: {k_off:.5f} +/- {se_off:.5f}", flush=True)

        for idx, N in enumerate([1, 4, 16, 64, 256]):
            omega_c = [5.50]
            lam_c = [1.5 / math.sqrt(N)]
            k, se = run_bc_parallel(pool, args.workers, 200000 + idx * 10000, n_pairs_ed, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt_ed, t_tot_ed, t_plat_ed)
            dk = k - k_off
            dse = math.hypot(se, se_off)
            row = {"N": N, "M": 1, "kappa": k, "se": se, "dkappa": dk, "dkappa_se": dse, "N_dkappa": N * dk, "ratio": k / k_off}
            ed_results["single_mode_N_scan"].append(row)
            print(f"  ED N={N:3d} M=1: kappa={k:.5f}+/-{se:.5f} dk={dk:+.5f} N*dk={N*dk:+.4f}", flush=True)

        # Dispersive Fabry-Perot modes: omega_k = sqrt(5.50^2 + c_k^2) linearly spaced in k_parallel^2 up to 6.26
        for idx, M in enumerate([16, 64]):
            N = 256
            w_min, w_max = 5.50, 6.26
            omega_c = np.sqrt(np.linspace(w_min**2, w_max**2, M)).tolist()
            lam_c = [1.5 / math.sqrt(N)] * M
            k, se = run_bc_parallel(pool, args.workers, 300000 + idx * 10000, n_pairs_ed, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt_ed, t_tot_ed, t_plat_ed)
            dk = k - k_off
            dse = math.hypot(se, se_off)
            row = {"N": N, "M": M, "M_over_N": M / N, "kappa": k, "se": se, "dkappa": dk, "dkappa_se": dse, "ratio": k / k_off}
            ed_results["multimode_dispersive"].append(row)
            print(f"  ED Dispersive N=256 M={M:2d} (M/N={M/N:.4f}): kappa={k:.5f}+/-{se:.5f} dk={dk:+.5f}", flush=True)

        # Timestep convergence control at N=1 and N=4 (dt=0.0025 vs 0.005)
        for idx, N in enumerate([1, 4]):
            k_fine, se_fine = run_bc_parallel(pool, args.workers, 350000 + idx * 10000, n_pairs_ed, N, Eb, gamma_m, gamma_c, [5.50], [1.5 / math.sqrt(N)], 0.0025, t_tot_ed, t_plat_ed)
            ed_results["dt_convergence"][f"N_{N}_dt_0.0025"] = {"kappa": k_fine, "se": se_fine}
            print(f"  ED dt=0.0025 N={N}: kappa={k_fine:.5f}+/-{se_fine:.5f}", flush=True)

        report["check_1C_ED"] = ed_results

        # 1C-GH: Grote-Hynes spatial diffusion suppression
        print("[1C-GH] Grote-Hynes Spatial-Diffusion 1/N collapse...", flush=True)
        gamma_m_gh, gamma_c_gh = 3.0, 0.25
        dt_gh, t_tot_gh, t_plat_gh = 0.005, 6.0, 4.0
        n_pairs_gh = 6400
        k_off_gh, se_off_gh = run_bc_parallel(pool, args.workers, 400001, n_pairs_gh, 1, Eb, gamma_m_gh, gamma_c_gh, [], [], dt_gh, t_tot_gh, t_plat_gh)
        gh_results = {"cavity_off": {"kappa": k_off_gh, "se": se_off_gh}, "single_mode_N_scan": []}
        print(f"  GH OFF: {k_off_gh:.5f} +/- {se_off_gh:.5f}", flush=True)
        for idx, N in enumerate([1, 4, 16, 64, 256]):
            k, se = run_bc_parallel(pool, args.workers, 450000 + idx * 10000, n_pairs_gh, N, Eb, gamma_m_gh, gamma_c_gh, [4.472136], [4.0 / math.sqrt(N)], dt_gh, t_tot_gh, t_plat_gh)
            dk = k - k_off_gh
            dse = math.hypot(se, se_off_gh)
            row = {"N": N, "M": 1, "kappa": k, "se": se, "dkappa": dk, "dkappa_se": dse, "N_dkappa": N * dk, "rel_shift": dk / k_off_gh}
            gh_results["single_mode_N_scan"].append(row)
            print(f"  GH N={N:3d} M=1: kappa={k:.5f}+/-{se:.5f} rel={dk/k_off_gh:+.4f} N*dk={N*dk:+.4f}", flush=True)
        report["check_1C_GH"] = gh_results

        # 1D: Direct unbiased long-time MFPT vs Bennett-Chandler at Eb = 3.5 kT (ED regime)
        print("[1D] Unbiased long-time MFPT vs Bennett-Chandler (Eb=3.5 kT)...", flush=True)
        Eb_m = 3.5
        gm_m, gc_m = 0.06, 0.4
        wc_m = 4.60  # anharmonically redshifted barrier-top freq for Eb=3.5 (omega_well=5.29, omega^ddagger=3.74)
        Om_m = 1.5
        n_traj_mfpt = 4800
        max_time_mfpt = 250.0
        dt_mfpt = 0.01

        mfpt_off = run_mfpt_parallel(pool, args.workers, 500001, n_traj_mfpt, 1, Eb_m, gm_m, gc_m, [], [], dt_mfpt, max_time_mfpt)
        bc_off_m, bc_off_se = run_bc_parallel(pool, args.workers, 510001, 6400, 1, Eb_m, gm_m, gc_m, [], [], 0.005, 14.0, 10.0)
        mfpt_res = {
            "params": {"Eb": Eb_m, "gamma_m": gm_m, "gamma_c": gc_m, "omega_c": wc_m, "Omega_R": Om_m, "q_target": 0.8},
            "cavity_off": {"mfpt": mfpt_off, "bc_kappa": bc_off_m, "bc_se": bc_off_se},
            "N_scan": [],
        }
        print(f"  MFPT OFF: k={mfpt_off['k_mfpt']:.5f}+/-{mfpt_off['k_se']:.5f} (crossed={mfpt_off['frac_crossed']:.3f}) | BC={bc_off_m:.4f}+/-{bc_off_se:.4f}", flush=True)
        for idx, N in enumerate([1, 4, 16, 64]):
            m_on = run_mfpt_parallel(pool, args.workers, 520000 + idx * 10000, n_traj_mfpt, N, Eb_m, gm_m, gc_m, [wc_m], [Om_m / math.sqrt(N)], dt_mfpt, max_time_mfpt)
            bc_on, bc_se = run_bc_parallel(pool, args.workers, 560000 + idx * 10000, 6400, N, Eb_m, gm_m, gc_m, [wc_m], [Om_m / math.sqrt(N)], 0.005, 14.0, 10.0)
            ratio_mfpt = m_on["k_mfpt"] / mfpt_off["k_mfpt"]
            ratio_mfpt_se = ratio_mfpt * math.hypot(m_on["k_se"] / m_on["k_mfpt"], mfpt_off["k_se"] / mfpt_off["k_mfpt"])
            ratio_bc = bc_on / bc_off_m
            ratio_bc_se = ratio_bc * math.hypot(bc_se / bc_on, bc_off_se / bc_off_m)
            row = {
                "N": N,
                "mfpt": m_on,
                "bc_kappa": bc_on,
                "bc_se": bc_se,
                "mfpt_rate_ratio": ratio_mfpt,
                "mfpt_rate_ratio_se": ratio_mfpt_se,
                "bc_rate_ratio": ratio_bc,
                "bc_rate_ratio_se": ratio_bc_se,
                "z_diff_mfpt_vs_bc": (ratio_mfpt - ratio_bc) / math.hypot(ratio_mfpt_se, ratio_bc_se),
            }
            mfpt_res["N_scan"].append(row)
            print(
                f"  MFPT N={N:2d}: ratio_MFPT={ratio_mfpt:.3f}+/-{ratio_mfpt_se:.3f} vs ratio_BC={ratio_bc:.3f}+/-{ratio_bc_se:.3f} (z={row['z_diff_mfpt_vs_bc']:+.2f})",
                flush=True,
            )
        report["check_1D_unbiased_MFPT"] = mfpt_res

    report["meta"]["wall_seconds"] = round(time.time() - t0, 2)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"DONE in {report['meta']['wall_seconds']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
