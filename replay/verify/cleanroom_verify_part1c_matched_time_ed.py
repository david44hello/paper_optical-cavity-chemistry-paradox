#!/usr/bin/env python3
"""Clean-room verification Part 1c (Matched-Time ED Replication at t = 40.0):
Exact apples-to-apples matched-time clean-room OBABO replication of Kramers Energy-Diffusion
at t = 40.0 (matching primary Suite 1A time horizon) across BOTH dt = 0.005 AND dt = 0.01,
for Cavity OFF and N in {1, 4, 16, 64} (Eb=5.0, gamma_m=0.04, gamma_c=0.4, wc=5.50, Omega_R=1.5).

Written strictly clean-room by Independent clean-room verifier (OBABO integrator, independent PCG64 seeds) and executed
on linux-cpu-workstation in one single gate invocation.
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


def sample_double_well_boltzmann(rng, n_samples, Eb, q_max=2.2):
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


def compute_forces(q_mol, q_c, Eb, omega_c, lam_c):
    f_mol = -4.0 * Eb * q_mol * (q_mol * q_mol - 1.0)
    if len(omega_c) > 0:
        Q_tot = np.sum(q_mol, axis=1, keepdims=True)
        shift = q_c + (lam_c[None, :] / omega_c[None, :]) * Q_tot
        f_c = -(omega_c[None, :] ** 2) * shift
        cav_push = -np.sum((omega_c * lam_c)[None, :] * shift, axis=1, keepdims=True)
        f_mol = f_mol + cav_push
    else:
        f_c = np.empty_like(q_c)
    return f_mol, f_c


def _ed_t40_chunk(args):
    (seed, n_pairs, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, t_total) = args
    rng = np.random.default_rng(seed)
    omega_c = np.asarray(omega_c, dtype=np.float64)
    lam_c = np.asarray(lam_c, dtype=np.float64)
    M = len(omega_c)

    q_base = np.zeros((n_pairs, N), dtype=np.float64)
    if N > 1:
        q_base[:, 1:] = sample_double_well_boltzmann(rng, n_pairs * (N - 1), Eb).reshape(n_pairs, N - 1)
    p_base = rng.standard_normal((n_pairs, N))
    v0 = np.sqrt(-2.0 * np.log(1.0 - rng.random(n_pairs)))

    if M > 0:
        Q_tot = np.sum(q_base, axis=1, keepdims=True)
        q_c_base = -(lam_c[None, :] / omega_c[None, :]) * Q_tot + rng.standard_normal((n_pairs, M)) / omega_c[None, :]
        p_c_base = rng.standard_normal((n_pairs, M))
    else:
        q_c_base = np.empty((n_pairs, 0), dtype=np.float64)
        p_c_base = np.empty((n_pairs, 0), dtype=np.float64)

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

    f_mol, f_c = compute_forces(q_mol, q_c, Eb, omega_c, lam_c)
    n_steps = int(round(t_total / dt))
    step_t20 = int(round(20.0 / dt))
    step_t30 = int(round(30.0 / dt))
    step_t36 = int(round(36.0 / dt))

    res_t20 = res_t30 = res_t40 = None
    plat_acc = np.zeros(n_pairs, dtype=np.float64)
    n_plat = 0

    for step in range(1, n_steps + 1):
        p_mol = c1_m * p_mol + c2_m * rng.standard_normal(p_mol.shape)
        if M > 0:
            p_c = c1_c * p_c + c2_c * rng.standard_normal(p_c.shape)
        p_mol = p_mol + 0.5 * dt * f_mol
        if M > 0:
            p_c = p_c + 0.5 * dt * f_c
        q_mol = q_mol + dt * p_mol
        if M > 0:
            q_c = q_c + dt * p_c
        f_mol, f_c = compute_forces(q_mol, q_c, Eb, omega_c, lam_c)
        p_mol = p_mol + 0.5 * dt * f_mol
        if M > 0:
            p_c = p_c + 0.5 * dt * f_c
        p_mol = c1_m * p_mol + c2_m * rng.standard_normal(p_mol.shape)
        if M > 0:
            p_c = c1_c * p_c + c2_c * rng.standard_normal(p_c.shape)

        if step == step_t20:
            res_t20 = (q_mol[:n_pairs, 0] > 0.0).astype(np.float64) - (q_mol[n_pairs:, 0] > 0.0).astype(np.float64)
        if step == step_t30:
            res_t30 = (q_mol[:n_pairs, 0] > 0.0).astype(np.float64) - (q_mol[n_pairs:, 0] > 0.0).astype(np.float64)
        if step >= step_t36:
            diff = (q_mol[:n_pairs, 0] > 0.0).astype(np.float64) - (q_mol[n_pairs:, 0] > 0.0).astype(np.float64)
            plat_acc += diff
            n_plat += 1
            if step == n_steps:
                res_t40 = diff

    plat_vals = plat_acc / max(1, n_plat)
    def stats(arr):
        return float(np.sum(arr)), float(np.sum(arr * arr))
    return (stats(res_t20), stats(res_t30), stats(res_t40), stats(plat_vals), n_pairs)


def run_parallel(pool, workers, base_seed, n_pairs_total, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, t_total=40.0):
    n_chunks = max(workers, 2 * workers)
    per = n_pairs_total // n_chunks
    rem = n_pairs_total % n_chunks
    tasks = []
    for idx in range(n_chunks):
        cnt = per + (1 if idx < rem else 0)
        if cnt > 0:
            tasks.append((base_seed + idx * 1021, cnt, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, t_total))
    keys = ["t20", "t30", "t40", "plat_36_40"]
    s1 = {k: 0.0 for k in keys}
    s2 = {k: 0.0 for k in keys}
    ntot = 0
    for r20, r30, r40, rpl, n in pool.map(_ed_t40_chunk, tasks):
        for k, (a, b) in zip(keys, [r20, r30, r40, rpl]):
            s1[k] += a
            s2[k] += b
        ntot += n
    out = {}
    for k in keys:
        mean = s1[k] / ntot
        se = math.sqrt(max(0.0, s2[k] / ntot - mean * mean) / ntot)
        out[k] = {"kappa": mean, "se": se}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=64)
    ap.add_argument("--out", type=str, default="verify/part1c_matched_time_ed.json")
    args = ap.parse_args()

    t0 = time.time()
    Eb, gamma_m, gamma_c = 5.0, 0.04, 0.4
    n_pairs = 8192
    report = {
        "meta": {
            "author": "Independent clean-room verifier (clean-room matched-time t=40 ED verifier)",
            "integrator": "OBABO",
            "host": os.uname().nodename,
            "workers": args.workers,
            "n_pairs": n_pairs,
            "params": {"Eb": Eb, "gamma_m": gamma_m, "gamma_c": gamma_c, "omega_c": 5.50, "Omega_R": 1.5, "t_total": 40.0},
        },
        "by_dt": {},
    }

    with ProcessPoolExecutor(max_workers=args.workers, initializer=_worker_init) as pool:
        for d_idx, dt in enumerate([0.01, 0.005]):
            dt_key = f"dt_{dt}"
            off = run_parallel(pool, args.workers, 700000 + d_idx * 50000, n_pairs, 1, Eb, gamma_m, gamma_c, [], [], dt)
            k_off40, se_off40 = off["t40"]["kappa"], off["t40"]["se"]
            print(f"[dt={dt}] OFF t40={k_off40:.5f}+/-{se_off40:.5f} (t20={off['t20']['kappa']:.5f}, t30={off['t30']['kappa']:.5f})", flush=True)
            rows = []
            for n_idx, N in enumerate([1, 4, 16, 64]):
                res = run_parallel(pool, args.workers, 710000 + d_idx * 50000 + n_idx * 10000, n_pairs, N, Eb, gamma_m, gamma_c, [5.50], [1.5 / math.sqrt(N)], dt)
                k40, se40 = res["t40"]["kappa"], res["t40"]["se"]
                dk40 = k40 - k_off40
                dse40 = math.hypot(se40, se_off40)
                rows.append({
                    "N": N,
                    "t20": res["t20"],
                    "t30": res["t30"],
                    "t40": res["t40"],
                    "plat_36_40": res["plat_36_40"],
                    "dk_t40": dk40,
                    "dse_t40": dse40,
                    "N_dk_t40": N * dk40,
                })
                print(f"[dt={dt}] N={N:2d} t40={k40:.5f}+/-{se40:.5f} dk={dk40:+.5f}+/-{dse40:.5f} N*dk={N*dk40:+.4f}", flush=True)
            report["by_dt"][dt_key] = {"cavity_off": off, "N_scan": rows}

    report["meta"]["wall_s"] = round(time.time() - t0, 2)
    Path(args.out).write_text(json.dumps(report, indent=2) + "\n")
    print(f"DONE in {report['meta']['wall_s']}s -> {args.out}", flush=True)


if __name__ == "__main__":
    main()
