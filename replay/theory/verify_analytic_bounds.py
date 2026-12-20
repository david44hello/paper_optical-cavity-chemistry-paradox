#!/usr/bin/env python3
"""
Numerical Verification of Analytic Identities and Bounds
(Theorem 3.1, Theorem 3.3, and Proposition 3.4 of paper/main.tex).
Zero bare asserts (compatible with python3 -B -O). Supports --check-only for read-only archives.
"""
import argparse
import json
import math
import time
from pathlib import Path
import numpy as np

TRAPZ = getattr(np, "trapezoid", np.trapz)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def verify_theorem31_matsubara_and_dse():
    """Verify Theorem 3.1(b)-(c) harmonic, Matsubara, and zero-DSE equilibrium lower-bound benchmarks."""
    beta = 1.0
    hbar = 1.0
    omega0 = math.sqrt(40.0)
    omega_c = math.sqrt(40.0)
    gamma_c = 0.4
    P = 32
    n_idx = np.arange(1, P)
    nu_n = (2.0 * P / (beta * hbar)) * np.sin(np.pi * n_idx / P)
    w_k = (nu_n**2 + np.abs(nu_n) * gamma_c) / (omega_c**2 + nu_n**2 + np.abs(nu_n) * gamma_c)

    usc_results = []
    for ratio in [0.1, 0.5, 1.0, 1.5, 2.0]:
        Omega_R = ratio * omega0
        df_by_N = {}
        ub_by_N = {}
        for N in [16, 64, 256, 1024, 16384]:
            lam2 = Omega_R**2 / N
            chi_n = N / (nu_n**2 + omega0**2)
            df_exact = (0.5 / beta) * float(np.sum(np.log(1.0 + lam2 * w_k * chi_n)))
            df_jensen = (0.5 / beta) * float(np.sum(lam2 * w_k * chi_n))
            check(df_exact > 0.0, f"Delta F_PF must be strictly positive (got {df_exact})")
            check(df_exact <= df_jensen + 1e-12, f"Delta F_PF violated Jensen bound: {df_exact} > {df_jensen}")
            df_by_N[str(N)] = df_exact
            ub_by_N[str(N)] = df_jensen
        vals = list(df_by_N.values())
        check(max(vals) - min(vals) < 1e-12, f"Total Delta F_PF not O(1): {vals}")
        usc_results.append({
            "Omega_R_over_omega0": ratio,
            "Delta_F_PF_total_exact": vals[0],
            "Delta_F_PF_Jensen_UB": list(ub_by_N.values())[0],
            "Delta_F_per_mol_at_N16384": vals[0] / 16384.0,
        })

    dse_control = []
    for ratio in [0.5, 0.9, 1.05, 1.5]:
        Omega_R = ratio * omega0
        H_full = np.array([[omega0**2 + Omega_R**2, omega_c * Omega_R],
                           [omega_c * Omega_R, omega_c**2]])
        H_nodse = np.array([[omega0**2, omega_c * Omega_R],
                            [omega_c * Omega_R, omega_c**2]])
        ev_full = float(np.min(np.linalg.eigvalsh(H_full)))
        ev_nodse = float(np.min(np.linalg.eigvalsh(H_nodse)))
        check(ev_full > 0.0, f"Full DSE must stay strictly positive definite, got {ev_full}")
        if ratio > 1.0:
            check(ev_nodse < 0.0, f"Zero DSE must become unstable for ratio={ratio}, got {ev_nodse}")
        dse_control.append({
            "Omega_R_over_omega0": ratio,
            "min_eig_full_DSE": ev_full,
            "min_eig_zero_DSE": ev_nodse,
        })

    # Exact 1D bare quartic double-well moments & zero-DSE classical equilibrium lower bound
    q_grid = np.linspace(-3.0, 3.0, 60001)
    dw_exact_moments = {}
    for Eb_val in [1.5, 5.0]:
        w_q = np.exp(-Eb_val * (q_grid**2 - 1.0) ** 2)
        Z0 = float(TRAPZ(w_q, q_grid))
        a_abs = float(TRAPZ(np.abs(q_grid) * w_q, q_grid) / Z0)
        q2_mean = float(TRAPZ((q_grid**2) * w_q, q_grid) / Z0)
        w0_val = math.sqrt(8.0 * Eb_val)
        lb_256 = {}
        for r in [0.25, 0.50, 1.00, 1.50]:
            OmR = r * w0_val
            t_param = 0.5 * (OmR**2)
            lb_val = max(0.0, 256.0 * (a_abs**2 - math.log(2.0) / t_param))
            lb_256[f"OmR_over_w0_{r:.2f}"] = lb_val
        dw_exact_moments[f"Eb_{Eb_val:.1f}"] = {
            "omega0": w0_val,
            "E0_abs_q": a_abs,
            "E0_q2_exact": q2_mean,
            "gaussian_ref_sqrtN_mD": math.sqrt(2.0 * q2_mean / math.pi),
            "zero_dse_chiD_eq_LB_N256": lb_256,
        }
    check(abs(dw_exact_moments["Eb_1.5"]["E0_q2_exact"] - 0.83538) < 2e-5, "Eb=1.5 bare variance mismatch")
    check(abs(dw_exact_moments["Eb_5.0"]["E0_abs_q"] - 0.9496272) < 2e-6, "Eb=5.0 bare E|q| mismatch")

    omega_b = math.sqrt(20.0)
    check(nu_n[0] > omega_b, "First Matsubara mode must exceed barrier frequency")
    Omega_R = 2.0
    barrier_scaling = []
    for N_TS in [1, 4, 16]:
        for N in [16, 64, 256, 1024, 4096]:
            if N <= N_TS:
                continue
            lam2 = Omega_R**2 / N
            g_R = N_TS / (nu_n**2 + omega0**2)
            g_TS = N_TS / (nu_n**2 - omega_b**2)
            chi_env = (N - N_TS) / (nu_n**2 + omega0**2)
            dF_R = (0.5 / beta) * float(np.sum(np.log(1.0 + lam2 * w_k * g_R / (1.0 + lam2 * w_k * chi_env))))
            dF_TS = (0.5 / beta) * float(np.sum(np.log(1.0 + lam2 * w_k * g_TS / (1.0 + lam2 * w_k * chi_env))))
            ddF_exact = dF_TS - dF_R
            ub_R = (0.5 / beta) * float(np.sum(lam2 * w_k * g_R))
            ub_TS = (0.5 / beta) * float(np.sum(lam2 * w_k * g_TS))
            check(-ub_R - 1e-12 <= ddF_exact <= ub_TS + 1e-12,
                  f"Theorem 3.1(c) violated: {ddF_exact} not in [{-ub_R}, {ub_TS}]")
            barrier_scaling.append({
                "N_TS": N_TS,
                "N": N,
                "ddF_QM_exact": ddF_exact,
                "Thm31c_UB": ub_TS,
                "scaled_N_over_NTS_times_ddF": (N / N_TS) * ddF_exact,
            })

    asymp = [r["scaled_N_over_NTS_times_ddF"] for r in barrier_scaling if r["N"] == 4096]
    check(max(asymp) - min(asymp) < 1e-3, f"Scaled barrier shift failed N_TS/N collapse: {asymp}")

    # Independent 1D discretized transfer-matrix evaluation of bare P=16, Eb=1.5 centroid & bead variances
    P_tm, Eb_tm, beta_tm, hbar_tm = 16, 1.5, 1.0, 1.0
    q_tm = np.linspace(-3.5, 3.5, 241)
    dq_tm = q_tm[1] - q_tm[0]
    V_tm = Eb_tm * (q_tm ** 2 - 1.0) ** 2
    K_tm = np.exp(-(beta_tm / P_tm) * (
        0.5 * (P_tm / (beta_tm * hbar_tm)) ** 2 * (q_tm[:, None] - q_tm[None, :]) ** 2
        + 0.5 * (V_tm[:, None] + V_tm[None, :])
    )) * dq_tm
    evals_tm, evecs_tm = np.linalg.eigh(K_tm)
    r_tm = evals_tm / np.max(np.abs(evals_tm))
    rP_tm = r_tm ** P_tm
    Zn_tm = float(np.sum(rP_tm))
    Q2_tm = (evecs_tm.T @ (q_tm[:, None] * evecs_tm)) ** 2
    q_bead_sq_p16 = float(np.sum(Q2_tm * rP_tm[:, None]) / Zn_tm)
    q_cent_sq_p16 = q_bead_sq_p16 / P_tm + sum(
        2.0 * (P_tm - d) / (P_tm * P_tm) * float(np.sum(Q2_tm * (r_tm ** (P_tm - d))[:, None] * (r_tm ** d)[None, :]) / Zn_tm)
        for d in range(1, P_tm)
    )
    omrc_over_w0_p16 = 1.0 / math.sqrt(8.0 * Eb_tm * q_cent_sq_p16)
    check(abs(q_cent_sq_p16 - 0.654809) < 1e-5, f"Bare P=16 centroid variance mismatch: {q_cent_sq_p16}")
    check(abs(omrc_over_w0_p16 - 0.356740) < 1e-5, f"Bare P=16 instability threshold mismatch: {omrc_over_w0_p16}")
    dw_exact_moments["Eb_1.5_quantum_P16_transfer_matrix"] = {
        "P": P_tm,
        "grid_points": len(q_tm),
        "bead_variance_exact": q_bead_sq_p16,
        "centroid_variance_exact": q_cent_sq_p16,
        "zero_dse_OmegaRc_over_w0_exact": omrc_over_w0_p16,
    }

    return {
        "usc_free_energy_nogo": usc_results,
        "full_vs_zero_dse_hessian": dse_control,
        "double_well_exact_moments": dw_exact_moments,
        "quantum_barrier_scaling": barrier_scaling,
        "asymptotic_N_over_NTS_ddF_at_N4096": asymp,
    }


def verify_theorem33_gle_fp_and_gk():
    """Verify Theorem 3.3(a)-(c): Matrix Dyson, global GH, exact matrix-accretivity PGH bound,
    exact Hadamard vs asymptotic rank-1 screening, static g_K, and full-band 3D FP integrals."""
    rng = np.random.default_rng(20261219)
    omega_b = math.sqrt(20.0)
    gamma_m = 3.0
    gamma_c = 0.25
    omega_c = math.sqrt(20.0)
    Omega_R = 4.0

    # 3.3a-1. Exact Multi-Mode (M=4, N=32) direct (N+M)x(N+M) determinant vs Matrix Dyson
    N_chk, M_chk = 32, 4
    om_chk = np.linspace(5.5, 7.0, N_chk)
    om_cav_chk = np.array([4.472, 4.8, 5.2, 5.6])
    U_chk = rng.normal(0.0, 1.0, size=(M_chk, N_chk))
    lam_vec = np.full(M_chk, Omega_R / math.sqrt(N_chk))

    def det_direct_multimode(z):
        A = np.zeros((N_chk + M_chk, N_chk + M_chk))
        A[0, 0] = z**2 + z * gamma_m - omega_b**2
        for j in range(1, N_chk):
            A[j, j] = z**2 + z * gamma_m + om_chk[j]**2
        for k in range(M_chk):
            A[N_chk + k, N_chk + k] = z**2 + z * gamma_c
            v = np.zeros(N_chk + M_chk)
            v[:N_chk] = lam_vec[k] * U_chk[k]
            v[N_chk + k] = om_cav_chk[k]
            A += np.outer(v, v)
        return float(np.linalg.det(A))

    def f_matrix_dyson_multimode(z):
        D = np.diag((z**2 + z * gamma_c) / (z**2 + z * gamma_c + om_cav_chk**2))
        chi_j = 1.0 / (z**2 + z * gamma_m + om_chk[1:]**2)
        W = lam_vec[:, None] * U_chk[:, 1:]
        Lam = (W * chi_j[None, :]) @ W.T
        v_c = lam_vec * U_chk[:, 0]
        K_cav = float(v_c @ np.linalg.solve(np.eye(M_chk) + D @ Lam, D @ v_c)) / z
        return z**2 + z * (gamma_m + K_cav) - omega_b**2

    lo, hi = 1e-4, omega_b
    f_lo = det_direct_multimode(lo)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if det_direct_multimode(mid) * f_lo > 0:
            lo = mid
        else:
            hi = mid
    z_direct_m4 = 0.5 * (lo + hi)

    lo, hi = 1e-4, omega_b
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if f_matrix_dyson_multimode(mid) < 0:
            lo = mid
        else:
            hi = mid
    z_dyson_m4 = 0.5 * (lo + hi)
    dyson_m4_err = abs(z_direct_m4 - z_dyson_m4)
    check(dyson_m4_err < 1e-12, f"Matrix Dyson M=4 vs direct det mismatch: {dyson_m4_err}")

    # 3.3a-2. Global Grote-Hynes upper bound stress tests (scalar + non-diagonal M=4 Matrix Dyson)
    def check_global_gh_bound(wb, gm, wc, gc, om_r_sq, label):
        z0 = 0.5 * (-gm + math.sqrt(gm**2 + 4.0 * wb**2))
        def Kcav(z):
            return (om_r_sq / z) * (z**2 + z * gc) / (z**2 + z * gc + wc**2)
        lo, hi = 1e-8, wb
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if mid**2 + mid * (gm + Kcav(mid)) - wb**2 < 0:
                lo = mid
            else:
                hi = mid
        z_gh = 0.5 * (lo + hi)
        frac_drop = (z0 - z_gh) / z0
        global_ub_markov = z0 * Kcav(z0) / (wb**2)
        global_ub_general = Kcav(z0) / z0
        check(0.0 <= frac_drop <= global_ub_markov + 1e-12,
              f"Global Markov GH bound failed on {label}: {frac_drop} > {global_ub_markov}")
        check(global_ub_markov <= global_ub_general + 1e-12, "Markov UB must be <= general UB")
        return {
            "label": label, "frac_drop": frac_drop,
            "global_UB_markov": global_ub_markov, "global_UB_general": global_ub_general,
        }

    gh_stress_tests = [
        check_global_gh_bound(1.0, 0.1, 0.1, 0.1, 0.75, "extreme_stress_1"),
        check_global_gh_bound(math.sqrt(2.0), 1.0, 0.1, 0.1, 0.5, "extreme_stress_2"),
        check_global_gh_bound(omega_b, gamma_m, omega_c, gamma_c, Omega_R**2, "production_N1"),
    ]
    z0_m4 = 0.5 * (-gamma_m + math.sqrt(gamma_m**2 + 4.0 * omega_b**2))
    D_z0 = np.diag((z0_m4**2 + z0_m4 * gamma_c) / (z0_m4**2 + z0_m4 * gamma_c + om_cav_chk**2))
    chi_z0 = 1.0 / (z0_m4**2 + z0_m4 * gamma_m + om_chk[1:]**2)
    W_z0 = lam_vec[:, None] * U_chk[:, 1:]
    Lam_z0 = (W_z0 * chi_z0[None, :]) @ W_z0.T
    v_c0 = lam_vec * U_chk[:, 0]
    Kcav_m4_z0 = float(v_c0 @ np.linalg.solve(np.eye(M_chk) + D_z0 @ Lam_z0, D_z0 @ v_c0)) / z0_m4
    drop_m4 = (z0_m4 - z_dyson_m4) / z0_m4
    ub_m4 = z0_m4 * Kcav_m4_z0 / (omega_b**2)
    check(0.0 <= drop_m4 <= ub_m4 + 1e-12, f"Non-diagonal M=4 global GH bound failed: {drop_m4} > {ub_m4}")
    gh_stress_tests.append({
        "label": "nondiagonal_M4_matrix_dyson",
        "frac_drop": drop_m4, "global_UB_markov": ub_m4, "global_UB_general": Kcav_m4_z0 / z0_m4,
    })

    # 3.3a-3. Exact Matrix-Accretivity PGH Bound + Closed-Form Separatrix Integral Verification
    # Exact identity: (1/pi) int_0^inf |v_sep(w)|^2 (gc^2 + w^2) dw = (4/3)*wb*gc^2 + (28/15)*wb^3
    om_pgh = np.linspace(1e-4, 60.0, 20000)
    vsep_sq = 2.0 * math.pi**2 * (om_pgh**2) / (omega_b**2 * np.cosh(0.5 * math.pi * om_pgh / omega_b)**2)
    gc_test = 0.4
    num_int_acc = float(TRAPZ(vsep_sq * (gc_test**2 + om_pgh**2), om_pgh) / math.pi)
    exact_int_acc = (4.0 / 3.0) * omega_b * (gc_test**2) + (28.0 / 15.0) * (omega_b**3)
    acc_int_rel_err = abs(num_int_acc - exact_int_acc) / exact_int_acc
    check(acc_int_rel_err < 1e-10, f"Exact PGH accretivity integral mismatch: {acc_int_rel_err}")

    # Verify non-diagonal M=4 matrix accretivity bound Re K(-i*w) <= sum_k v_k^2 (gc_k^2 + w^2)/(gc_k * wc_k^2)
    om_m4 = np.linspace(0.01, 40.0, 2000)
    vsep_m4 = 2.0 * math.pi**2 * (om_m4**2) / (omega_b**2 * np.cosh(0.5 * math.pi * om_m4 / omega_b)**2)
    ReK_m4 = np.zeros_like(om_m4)
    UB_m4 = np.zeros_like(om_m4)
    for idx_w, w in enumerate(om_m4):
        z = -1j * w
        D_w = np.diag((z**2 + z * gamma_c) / (z**2 + z * gamma_c + om_cav_chk**2))
        chi_w = 1.0 / (z**2 + z * gamma_m + om_chk[1:]**2)
        Lam_w = (W_z0 * chi_w[None, :]) @ W_z0.T
        ReK_m4[idx_w] = float(np.real((v_c0 @ np.linalg.solve(np.eye(M_chk) + D_w @ Lam_w, D_w @ v_c0)) / z))
        UB_m4[idx_w] = float(np.sum((v_c0**2) * (gamma_c**2 + w**2) / (gamma_c * om_cav_chk**2)))
    check(bool(np.all(ReK_m4 >= -1e-12)), "Passive non-diagonal Re K must be >= 0")
    check(bool(np.all(ReK_m4 <= UB_m4 + 1e-12)), "Matrix accretivity pointwise bound failed on M=4!")
    dE_m4_exact = float(TRAPZ(ReK_m4 * vsep_m4, om_m4) / math.pi)
    dE_m4_accretivity_ub = float(np.sum((v_c0**2 / om_cav_chk**2) * ((4.0 / 3.0) * omega_b * gamma_c + (28.0 / 15.0) * (omega_b**3) / gamma_c)))
    check(0.0 <= dE_m4_exact <= dE_m4_accretivity_ub + 1e-12, "Global PGH accretivity bound failed on M=4!")

    # Also verify exact Hadamard M x M Matrix Dyson PGH scaling + accretivity UB
    pgh_scaling = []
    om_sub = np.linspace(0.001, 40.0, 8000)
    vsep_sub = 2.0 * math.pi**2 * (om_sub**2) / (omega_b**2 * np.cosh(0.5 * math.pi * om_sub / omega_b)**2)
    for (N, M, N_TS) in [(64, 1, 1), (256, 1, 1), (256, 16, 1), (256, 1, 16), (1024, 1, 1)]:
        lam = 1.5 / math.sqrt(N)
        U = np.ones((M, N), dtype=float)
        if M > 1:
            H = np.array([[1.0]])
            while H.shape[0] < N:
                H = np.block([[H, H], [H, -H]])
            U = H[:M, :]
        G_spec = U[:, N_TS:] @ U[:, N_TS:].T
        v_react = lam * math.sqrt(N_TS) * U[:, 0]
        ReK = np.zeros_like(om_sub)
        for i_w, w in enumerate(om_sub):
            z = -1j * w
            Dk = (z**2 + z * 0.4) / (z**2 + z * 0.4 + 5.5**2)
            chi_s = 1.0 / (z**2 + z * 0.04 + 6.325**2)
            Mat = np.eye(M, dtype=np.complex128) + (lam**2 * Dk * chi_s) * G_spec
            ReK[i_w] = float(np.real((v_react @ np.linalg.solve(Mat, Dk * v_react)) / z))
        check(bool(np.all(ReK >= -1e-12)), "Passive Re K_cav(-i*omega) must be nonnegative")
        dE_cav = float(TRAPZ(ReK * vsep_sub, om_sub) / math.pi)
        dE_ub = float(np.sum((v_react**2 / (5.5**2)) * ((4.0 / 3.0) * omega_b * 0.4 + (28.0 / 15.0) * (omega_b**3) / 0.4)))
        check(dE_cav <= dE_ub + 1e-12, f"Accretivity PGH UB failed: {dE_cav} > {dE_ub}")
        pgh_scaling.append({
            "N": N, "M": M, "N_TS": N_TS,
            "dE_cav": dE_cav, "dE_accretivity_UB": dE_ub,
            "scaled_N_over_MNTS": (N / (M * N_TS)) * dE_cav,
        })
    pgh_vals = [r["scaled_N_over_MNTS"] for r in pgh_scaling]
    check((max(pgh_vals) - min(pgh_vals)) / np.mean(pgh_vals) < 0.05, f"PGH Matrix Dyson dE_cav drift: {pgh_vals}")

    # 3.3b. Difference-squared static alignment g_K audit
    N_dom = 16
    omega_mol = 6.325
    gk_audit = []
    for K_dom in [0.0, 5.0, 20.0, 80.0, 320.0, 1000.0]:
        var_com = 1.0 / (omega_mol**2)
        var_int = 1.0 / (omega_mol**2 + K_dom)
        var_single = (var_com + (N_dom - 1) * var_int) / N_dom
        gk_audit.append({"K_dom": K_dom, "g_K": float(var_com / var_single), "single_mol_var_ratio": float(var_single / var_com)})
    check(gk_audit[-1]["g_K"] > 10.0, "Expected g_K > 10 at K_dom=1000")

    # 3.3c. Exact integer longitudinal order n_z = 6 (L_z = 6*lambda/(2*n_r) = 10.714286 um)
    # Verify: (i) UV-cutoff Lorentzian, (ii) UV-free sech^2, AND (iii) full-band observable-weighted
    # GH/PGH 1/omega_k^2 integral up to UV cutoff omega_UV = 3*omega0 (discrete vs closed-form) & 100*omega0!
    c_light = 2.99792458e8
    n_r = 1.4
    lam_IR = 5.0e-6
    n_z_exact = 6
    L_z = (n_z_exact * lam_IR) / (2.0 * n_r)
    omega0_phys = 2.0 * math.pi * c_light / lam_IR
    Gamma_res = 0.05 * omega0_phys
    omega_max = 3.0 * omega0_phys
    rho = 1.0e28
    pref_eta = (4.0 * math.pi * n_r**2) / (rho * L_z * lam_IR**2)

    I_exact_closed = (0.5 * Gamma_res**2) * math.log(1.0 + ((omega_max - omega0_phys) / Gamma_res)**2) \
                     + omega0_phys * Gamma_res * math.atan((omega_max - omega0_phys) / Gamma_res)
    eta_exact_closed = (1.0 / (math.pi * rho * L_z)) * (n_r / c_light)**2 * I_exact_closed
    # Full-band observable-weighted 1/omega_k^2 sum: (1/N) sum_{w0 <= wk <= wmax} (w0/wk)^2 -> pref_eta * ln(wmax/w0)
    eta_fullband_closed_3x = pref_eta * math.log(omega_max / omega0_phys)
    eta_fullband_closed_100x = pref_eta * math.log(100.0)

    om_uvfree = np.linspace(omega0_phys, 6.0 * omega0_phys, 40000)
    w_sep_phys = (om_uvfree / omega0_phys)**2 / (np.cosh(0.5 * math.pi * (om_uvfree - omega0_phys) / (0.2 * omega0_phys))**2)
    eta_uvfree_cont = (1.0 / (math.pi * rho * L_z)) * (n_r / c_light)**2 * float(TRAPZ(om_uvfree * w_sep_phys, om_uvfree))

    fp_convergence = []
    for L_xy_um in [50.0, 100.0, 200.0, 400.0, 800.0]:
        L_xy = L_xy_um * 1e-6
        A = L_xy**2
        N_tot = rho * A * L_z
        dk = 2.0 * math.pi / L_xy
        k_max = (n_r / c_light) * math.sqrt(omega_max**2 - omega0_phys**2)
        n_max = int(math.ceil(k_max / dk))
        nx = np.arange(-n_max, n_max + 1)
        kx2 = (nx * dk)**2
        k2 = kx2[:, None] + kx2[None, :]
        mask = k2 <= k_max**2
        om_2d = np.sqrt(omega0_phys**2 + (c_light / n_r)**2 * k2[mask])
        M_eff_lor = 2.0 * float(np.sum((Gamma_res**2) / ((om_2d - omega0_phys)**2 + Gamma_res**2)))
        M_eff_uvfree = 2.0 * float(np.sum((om_2d / omega0_phys)**2 / (np.cosh(0.5 * math.pi * (om_2d - omega0_phys) / (0.2 * omega0_phys))**2)))
        M_eff_fullband = 2.0 * float(np.sum((omega0_phys / om_2d) ** 2))
        eta_disc = M_eff_lor / N_tot
        eta_disc_uvfree = M_eff_uvfree / N_tot
        eta_disc_fb = M_eff_fullband / N_tot
        fp_convergence.append({
            "L_xy_um": L_xy_um, "n_z_exact": n_z_exact, "L_z_um": L_z * 1e6,
            "N_molecules": N_tot, "M_eff_discrete": M_eff_lor,
            "eta_discrete": eta_disc, "eta_exact_closed_form": eta_exact_closed,
            "rel_err": abs(eta_disc - eta_exact_closed) / eta_exact_closed,
            "eta_uvfree_discrete": eta_disc_uvfree, "eta_uvfree_cont": eta_uvfree_cont,
            "rel_err_uvfree": abs(eta_disc_uvfree - eta_uvfree_cont) / eta_uvfree_cont,
            "eta_fullband_3x_discrete": eta_disc_fb, "eta_fullband_3x_closed": eta_fullband_closed_3x,
            "rel_err_fullband_3x": abs(eta_disc_fb - eta_fullband_closed_3x) / eta_fullband_closed_3x,
            "eta_fullband_100x_closed": eta_fullband_closed_100x,
        })
    check(fp_convergence[-1]["rel_err"] < 1e-5, f"3D FP closed-form err too large: {fp_convergence[-1]}")
    check(fp_convergence[-1]["rel_err_uvfree"] < 1e-5, f"3D FP UV-free err too large: {fp_convergence[-1]}")
    check(fp_convergence[-1]["rel_err_fullband_3x"] < 5e-4, f"3D FP full-band err too large: {fp_convergence[-1]}")

    # 3.3a-4. Orthogonal vs Rank-1 uniform (u_k == 1) Matrix Dyson screening
    # Report BOTH: (i) exact Sylvester-Hadamard spectator Gram matrix G_spec = N*I_M - 1*1^T (matching simulation)
    # and (ii) asymptotic M << N diagonal Gram matrix G_spec = (N-1)*I_M.
    N_mat, M_mat = 256, 64
    lam2_m = (1.5**2) / N_mat
    z_probe = -1j * 5.50
    Dk_val = (z_probe**2 + z_probe * 0.4) / (z_probe**2 + z_probe * 0.4 + 5.50**2)
    chi_single = 1.0 / (z_probe**2 + z_probe * 0.04 + 6.325**2)
    D_mat = Dk_val * np.eye(M_mat, dtype=np.complex128)
    v_c = math.sqrt(lam2_m) * np.ones(M_mat, dtype=np.complex128)

    G_had_exact = N_mat * np.eye(M_mat, dtype=np.complex128) - np.ones((M_mat, M_mat), dtype=np.complex128)
    Lam_had_exact = lam2_m * chi_single * G_had_exact
    K_had_exact = float(np.real((v_c @ np.linalg.solve(np.eye(M_mat) + D_mat @ Lam_had_exact, D_mat @ v_c)) / z_probe))

    Lam_orth_diag = (N_mat - 1) * lam2_m * chi_single * np.eye(M_mat, dtype=np.complex128)
    K_orth_diag = float(np.real((v_c @ np.linalg.solve(np.eye(M_mat) + D_mat @ Lam_orth_diag, D_mat @ v_c)) / z_probe))

    Lam_rank1 = (N_mat - 1) * lam2_m * chi_single * np.ones((M_mat, M_mat), dtype=np.complex128)
    K_rank1 = float(np.real((v_c @ np.linalg.solve(np.eye(M_mat) + D_mat @ Lam_rank1, D_mat @ v_c)) / z_probe))

    lam2_64 = (1.5**2) / 64.0
    K_N64_M16_diag = float(np.real(16.0 * (lam2_64 * Dk_val / (1.0 + 63.0 * lam2_64 * Dk_val * chi_single)) / z_probe))
    check(abs(K_orth_diag - K_N64_M16_diag) / abs(K_N64_M16_diag) < 0.05, "Asymptotic diagonal scaling mismatch")
    check(abs(K_rank1) < 0.01 * abs(K_had_exact), "Rank-1 mutual screening failed")

    # Also compute bare-separatrix frequency-integrated dissipation ratio (Hadamard vs rank-1)
    # for BOTH degenerate (omega_k == 5.50) AND dispersive (sqrt(linspace(5.50^2, 6.26^2, 64))) grids!
    om_disp = np.sqrt(np.linspace(5.50**2, 6.26**2, M_mat))
    D_disp_probe = (z_probe**2 + z_probe * 0.4) / (z_probe**2 + z_probe * 0.4 + om_disp**2)
    # Woodbury/exact M x M at z_probe for dispersive grid:
    # (D^{-1} + a*N*I - a*1*1^T)^{-1} vs (D^{-1} + a*(N-1)*1*1^T)^{-1}
    a_p = lam2_m * chi_single
    A_had_disp = np.diag(1.0 / D_disp_probe + a_p * N_mat) - a_p * np.ones((M_mat, M_mat), dtype=np.complex128)
    K_had_disp_probe = float(np.real((v_c @ np.linalg.solve(A_had_disp, v_c)) / z_probe))
    A_r1_disp = np.diag(1.0 / D_disp_probe) + a_p * (N_mat - 1) * np.ones((M_mat, M_mat), dtype=np.complex128)
    K_r1_disp_probe = float(np.real((v_c @ np.linalg.solve(A_r1_disp, v_c)) / z_probe))

    ReK_had_w = np.zeros_like(om_sub)
    ReK_r1_w = np.zeros_like(om_sub)
    ReK_had_disp_w = np.zeros_like(om_sub)
    ReK_r1_disp_w = np.zeros_like(om_sub)
    for i_w, w in enumerate(om_sub):
        zw = -1j * w
        Dkw = (zw**2 + zw * 0.4) / (zw**2 + zw * 0.4 + 5.50**2)
        chiw = 1.0 / (zw**2 + zw * 0.04 + 6.325**2)
        ReK_had_w[i_w] = float(np.real(M_mat * lam2_m * Dkw / (zw * (1.0 + (N_mat - M_mat) * lam2_m * Dkw * chiw))))
        ReK_r1_w[i_w] = float(np.real(M_mat * lam2_m * Dkw / (zw * (1.0 + M_mat * (N_mat - 1) * lam2_m * Dkw * chiw))))
        # Exact Sherman-Morrison for diagonal + rank-1 dispersive matrices (O(M) per frequency!)
        D_dw = (zw**2 + zw * 0.4) / (zw**2 + zw * 0.4 + om_disp**2)
        aw = lam2_m * chiw
        # Hadamard: (diag(1/D + aw*N) - aw * 1 1^T)^{-1} 1 -> sum(d) / (1 - aw * sum(d))
        d_had = 1.0 / (1.0 / D_dw + aw * N_mat)
        s_had = np.sum(d_had)
        ReK_had_disp_w[i_w] = float(np.real(lam2_m * (s_had / (1.0 - aw * s_had)) / zw))
        # Rank-1: (diag(1/D) + aw*(N-1) * 1 1^T)^{-1} 1 -> sum(D) / (1 + aw*(N-1)*sum(D))
        s_r1 = np.sum(D_dw)
        ReK_r1_disp_w[i_w] = float(np.real(lam2_m * (s_r1 / (1.0 + aw * (N_mat - 1) * s_r1)) / zw))

    dE_had_int = float(TRAPZ(ReK_had_w * vsep_sub, om_sub) / math.pi)
    dE_r1_int = float(TRAPZ(ReK_r1_w * vsep_sub, om_sub) / math.pi)
    int_screen_ratio = dE_had_int / dE_r1_int
    dE_had_disp_int = float(TRAPZ(ReK_had_disp_w * vsep_sub, om_sub) / math.pi)
    dE_r1_disp_int = float(TRAPZ(ReK_r1_disp_w * vsep_sub, om_sub) / math.pi)
    int_disp_ratio = dE_had_disp_int / dE_r1_disp_int
    check(abs(int_screen_ratio - 4.746) < 0.05, f"Integrated degenerate ratio mismatch: {int_screen_ratio}")
    check(abs(int_disp_ratio - 4.201) < 0.05, f"Integrated dispersive ratio mismatch: {int_disp_ratio}")

    return {
        "matrix_dyson_M4_vs_direct_det_error": dyson_m4_err,
        "global_gh_stress_tests": gh_stress_tests,
        "matrix_accretivity_pgh_check": {
            "separatrix_integral_rel_err": acc_int_rel_err,
            "M4_nondiagonal_dE_exact": dE_m4_exact,
            "M4_nondiagonal_dE_accretivity_UB": dE_m4_accretivity_ub,
        },
        "kramers_pgh_matrix_dyson_scaling": pgh_scaling,
        "static_gK_diffsq_audit": gk_audit,
        "fabry_perot_3D_exact_closed_vs_discrete": fp_convergence,
        "matrix_dyson_orth_vs_rank1": {
            "ReK_hadamard_exact_N256_M64": K_had_exact,
            "ReK_diag_asymp_N256_M64": K_orth_diag,
            "ReK_diag_asymp_N64_M16": K_N64_M16_diag,
            "ReK_rank1_uniform_N256_M64": K_rank1,
            "screening_collapse_factor_hadamard_exact": K_had_exact / K_rank1,
            "screening_collapse_factor_diag_asymp": K_orth_diag / K_rank1,
            "integrated_dE_hadamard_exact": dE_had_int,
            "integrated_dE_rank1_uniform": dE_r1_int,
            "integrated_dissipation_ratio_hadamard_vs_rank1": int_screen_ratio,
            "screening_collapse_factor_dispersive_probe": K_had_disp_probe / K_r1_disp_probe,
            "integrated_dissipation_ratio_dispersive": int_disp_ratio,
        },
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-only", action="store_true", help="Run all checks without writing receipt file (safe in read-only archive)")
    ap.add_argument("--out-file", type=str, default=None, help="Optional path to write JSON receipt")
    args = ap.parse_args()

    t0 = time.time()
    r1 = verify_theorem31_matsubara_and_dse()
    r2 = verify_theorem33_gle_fp_and_gk()
    out = {
        "status": "ANALYTIC_BENCHMARKS_VERIFIED",
        "runtime_sec": round(time.time() - t0, 3),
        "theorem31_benchmarks": r1,
        "theorem33_benchmarks": r2,
    }
    if not args.check_only:
        out_path = Path(args.out_file) if args.out_file else (Path(__file__).resolve().parent / "analytic_verification_receipt.json")
        out_path.write_text(json.dumps(out, indent=2) + "\n")
    print("ANALYTIC_BENCHMARKS_VERIFIED in", out["runtime_sec"], "s")
    print(f"  Thm 3.1(b) Full-DSE Delta F (Omega_R=2w0): {r1['usc_free_energy_nogo'][-1]['Delta_F_PF_total_exact']:.6f} <= Jensen UB {r1['usc_free_energy_nogo'][-1]['Delta_F_PF_Jensen_UB']:.6f}")
    print(f"  Thm 3.1(b) Eb=1.5 bare E[q^2]={r1['double_well_exact_moments']['Eb_1.5']['E0_q2_exact']:.5f}, E[|q|]={r1['double_well_exact_moments']['Eb_1.5']['E0_abs_q']:.6f}, P=16 cent={r1['double_well_exact_moments']['Eb_1.5_quantum_P16_transfer_matrix']['centroid_variance_exact']:.6f}")
    print(f"  Thm 3.3(a) M=4 Matrix Dyson vs direct (36x36) det err: {r2['matrix_dyson_M4_vs_direct_det_error']:.3e}")
    print(f"  Thm 3.3(a) Matrix-accretivity PGH M=4: dE={r2['matrix_accretivity_pgh_check']['M4_nondiagonal_dE_exact']:.4f} <= UB={r2['matrix_accretivity_pgh_check']['M4_nondiagonal_dE_accretivity_UB']:.4f} (int err={r2['matrix_accretivity_pgh_check']['separatrix_integral_rel_err']:.2e})")
    fp_last = r2["fabry_perot_3D_exact_closed_vs_discrete"][-1]
    print(f"  Thm 3.3(c) 3D FP exact n_z={fp_last['n_z_exact']}: Lor err={fp_last['rel_err']:.2e}, UV-free err={fp_last['rel_err_uvfree']:.2e}, Full-band(3x) err={fp_last['rel_err_fullband_3x']:.2e}, Full-band(100x)={fp_last['eta_fullband_100x_closed']:.3e}")
    print(f"  Thm 3.3(a) Exact Hadamard screening: {r2['matrix_dyson_orth_vs_rank1']['screening_collapse_factor_hadamard_exact']:.1f}x (ReK={r2['matrix_dyson_orth_vs_rank1']['ReK_hadamard_exact_N256_M64']:.5f}) | Asymptotic diag: {r2['matrix_dyson_orth_vs_rank1']['screening_collapse_factor_diag_asymp']:.1f}x")


if __name__ == "__main__":
    main()
