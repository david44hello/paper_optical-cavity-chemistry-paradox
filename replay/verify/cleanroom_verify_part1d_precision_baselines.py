#!/usr/bin/env python3
"""Clean-room verification Part 1d (High-Precision Baselines & Exact Matched Endpoints):
  1. High-precision OBABO ED trajectory check (n_pairs = 32,768, dt = 0.01) at exact endpoints
     t = 20, 30, 40, 60 for Cavity OFF, N = 1 ON, and N = 64 ON (Eb=5.0, gm=0.04, gc=0.4,
     wc=5.50, Omega_R=1.5) — pins down true OFF kappa(t=40) to +/-0.0039 and characterizes
     the exact finite-time reactive-flux decay from t=20 -> 40 -> 60.
  2. Exact matched t = 3.0, 4.5, 6.0 endpoint GH check (n_pairs = 16,384, dt = 0.005) for:
     (a) Exact Suite 1B parameters (gm=3.0, gc=0.25, wc=4.472136, Omega_R=4.0; OFF, N=1, 4, 16, 64, 256)
     (b) Secondary moderate-coupling GH check (gm=2.0, gc=1.0, wc=4.472136, Omega_R=1.5; OFF, N=1, 16, 256).

Written strictly clean-room by Independent clean-room verifier (OBABO integrator, independent PCG64 seeds) and
executed in one single gate invocation on linux-cpu-workstation.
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


def _traj_chunk(args):
    (seed, n_pairs, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, sample_times) = args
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
    step_map = {int(round(t / dt)): f"t{t:g}" for t in sample_times}
    max_step = max(step_map.keys())
    stats = {}

    for step in range(1, max_step + 1):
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

        if step in step_map:
            lbl = step_map[step]
            diff = (q_mol[:n_pairs, 0] > 0.0).astype(np.float64) - (q_mol[n_pairs:, 0] > 0.0).astype(np.float64)
            stats[lbl] = (float(np.sum(diff)), float(np.sum(diff * diff)))

    return stats, n_pairs


def run_parallel(pool, workers, base_seed, n_pairs_total, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, sample_times):
    n_chunks = max(workers, 2 * workers)
    per = n_pairs_total // n_chunks
    rem = n_pairs_total % n_chunks
    tasks = []
    for idx in range(n_chunks):
        cnt = per + (1 if idx < rem else 0)
        if cnt > 0:
            tasks.append((base_seed + idx * 1031, cnt, N, Eb, gamma_m, gamma_c, omega_c, lam_c, dt, sample_times))
    keys = [f"t{t:g}" for t in sample_times]
    s1 = {k: 0.0 for k in keys}
    s2 = {k: 0.0 for k in keys}
    ntot = 0
    for st, n in pool.map(_traj_chunk, tasks):
        for k in keys:
            s1[k] += st[k][0]
            s2[k] += st[k][1]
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
    ap.add_argument("--out", type=str, default="verify/part1d_precision_baselines.json")
    args = ap.parse_args()

    t0 = time.time()
    Eb = 5.0
    report = {
        "meta": {
            "author": "Independent clean-room verifier (clean-room high-precision baseline & exact-endpoint verifier)",
            "integrator": "OBABO",
            "host": os.uname().nodename,
            "workers": args.workers,
            "timestamp": time.strftime("%Y-%m-%d %H:%M:%S %Z"),
        }
    }

    with ProcessPoolExecutor(max_workers=args.workers, initializer=_worker_init) as pool:
        # 1. High-precision ED t=20, 30, 40, 60 (n_pairs = 32,768, dt = 0.01)
        print("[1D-ED] High-precision ED (n_pairs=32768, dt=0.01, t=20,30,40,60)...", flush=True)
        ed_times = [20.0, 30.0, 40.0, 60.0]
        ed_off = run_parallel(pool, args.workers, 800001, 32768, 1, Eb, 0.04, 0.4, [], [], 0.01, ed_times)
        print(f"  ED OFF: t20={ed_off['t20']['kappa']:.5f} t30={ed_off['t30']['kappa']:.5f} t40={ed_off['t40']['kappa']:.5f}+/-{ed_off['t40']['se']:.5f} t60={ed_off['t60']['kappa']:.5f}+/-{ed_off['t60']['se']:.5f}", flush=True)
        ed_rows = []
        for idx, N in enumerate([1, 64]):
            res = run_parallel(pool, args.workers, 810000 + idx * 10000, 32768, N, Eb, 0.04, 0.4, [5.50], [1.5 / math.sqrt(N)], 0.01, ed_times)
            dk40 = res["t40"]["kappa"] - ed_off["t40"]["kappa"]
            dse40 = math.hypot(res["t40"]["se"], ed_off["t40"]["se"])
            ed_rows.append({"N": N, "traces": res, "dk_t40": dk40, "dse_t40": dse40})
            print(f"  ED N={N:2d}: t20={res['t20']['kappa']:.5f} t30={res['t30']['kappa']:.5f} t40={res['t40']['kappa']:.5f}+/-{res['t40']['se']:.5f} t60={res['t60']['kappa']:.5f}+/-{res['t60']['se']:.5f} | dk40={dk40:+.5f}+/-{dse40:.5f}", flush=True)
        report["ed_precision_t20_60"] = {
            "params": {"Eb": Eb, "gamma_m": 0.04, "gamma_c": 0.4, "omega_c": 5.50, "Omega_R": 1.5, "dt": 0.01, "n_pairs": 32768},
            "cavity_off": ed_off,
            "N_scan": ed_rows,
        }

        # 2a. Exact Suite 1B GH matched endpoint t=6.0 (gm=3.0, gc=0.25, wc=4.472136, Omega_R=4.0, n_pairs=16,384, dt=0.005)
        print("[1D-GH-Suite1B] Matched t=6.0 endpoint GH (gm=3.0, gc=0.25, Om=4.0, n_pairs=16384, dt=0.005)...", flush=True)
        gh_times = [3.0, 4.5, 6.0]
        gh_off = run_parallel(pool, args.workers, 830001, 16384, 1, Eb, 3.0, 0.25, [], [], 0.005, gh_times)
        print(f"  GH(S1B) OFF: t3={gh_off['t3']['kappa']:.5f} t4.5={gh_off['t4.5']['kappa']:.5f} t6={gh_off['t6']['kappa']:.5f}+/-{gh_off['t6']['se']:.5f}", flush=True)
        gh_rows = []
        for idx, N in enumerate([1, 4, 16, 64, 256]):
            res = run_parallel(pool, args.workers, 840000 + idx * 10000, 16384, N, Eb, 3.0, 0.25, [4.47213595499958], [4.0 / math.sqrt(N)], 0.005, gh_times)
            dk6 = res["t6"]["kappa"] - gh_off["t6"]["kappa"]
            dse6 = math.hypot(res["t6"]["se"], gh_off["t6"]["se"])
            gh_rows.append({"N": N, "traces": res, "dk_t6": dk6, "dse_t6": dse6, "N_dk_t6": N * dk6})
            print(f"  GH(S1B) N={N:3d}: t6={res['t6']['kappa']:.5f}+/-{res['t6']['se']:.5f} dk6={dk6:+.5f}+/-{dse6:.5f} N*dk6={N*dk6:+.4f}", flush=True)
        report["gh_suite1b_exact_t6"] = {
            "params": {"Eb": Eb, "gamma_m": 3.0, "gamma_c": 0.25, "omega_c": 4.47213595499958, "Omega_R": 4.0, "dt": 0.005, "n_pairs": 16384},
            "cavity_off": gh_off,
            "N_scan": gh_rows,
        }

        # 2b. Secondary moderate-coupling GH check (gm=2.0, gc=1.0, wc=4.472136, Omega_R=1.5, n_pairs=16,384, dt=0.005)
        print("[1D-GH-Mod] Secondary GH check (gm=2.0, gc=1.0, Om=1.5, n_pairs=16384, dt=0.005)...", flush=True)
        gh2_off = run_parallel(pool, args.workers, 900001, 16384, 1, Eb, 2.0, 1.0, [], [], 0.005, gh_times)
        print(f"  GH(mod) OFF: t6={gh2_off['t6']['kappa']:.5f}+/-{gh2_off['t6']['se']:.5f}", flush=True)
        gh2_rows = []
        for idx, N in enumerate([1, 16, 256]):
            res = run_parallel(pool, args.workers, 910000 + idx * 10000, 16384, N, Eb, 2.0, 1.0, [4.47213595499958], [1.5 / math.sqrt(N)], 0.005, gh_times)
            dk6 = res["t6"]["kappa"] - gh2_off["t6"]["kappa"]
            dse6 = math.hypot(res["t6"]["se"], gh2_off["t6"]["se"])
            gh2_rows.append({"N": N, "traces": res, "dk_t6": dk6, "dse_t6": dse6, "N_dk_t6": N * dk6})
            print(f"  GH(mod) N={N:3d}: t6={res['t6']['kappa']:.5f}+/-{res['t6']['se']:.5f} dk6={dk6:+.5f}+/-{dse6:.5f}", flush=True)
        report["gh_moderate_t6"] = {
            "params": {"Eb": Eb, "gamma_m": 2.0, "gamma_c": 1.0, "omega_c": 4.47213595499958, "Omega_R": 1.5, "dt": 0.005, "n_pairs": 16384},
            "cavity_off": gh2_off,
            "N_scan": gh2_rows,
        }

    report["meta"]["wall_s"] = round(time.time() - t0, 2)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"DONE in {report['meta']['wall_s']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
