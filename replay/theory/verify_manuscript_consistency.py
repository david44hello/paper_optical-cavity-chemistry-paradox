#!/usr/bin/env python3
"""
Automated Manuscript-to-JSON Consistency Verifier (v1).
Checks selected numerical assertions against frozen JSON summaries and the paper LaTeX source
(does not independently verify general mathematical theorems, trajectory provenance, or equilibration):
independently recalculates all 18 tabulated experimental coordinates (exact Eq. 18 [eq:etaFP_box] top-hat,
single-branch UV100 Eq. 20 [eq:etaFP_fb], and all-longitudinal-orders UV100), weighted quantum TI slopes,
all four constant-ratio M/N chi^2 statistics (1/4, 1/8, 1/16, 1/64), two-start convergence,
Boltzmann fixed-window VET, steady-state thermal balance, and matched-time ED/GH z-scores.
Compatible with python3 -B -O.
"""
import argparse
import json
import math
from pathlib import Path
import numpy as np

N_AVOGADRO = 6.02214076e23


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CONSISTENCY FAILURE: {msg}")


def weighted_loglog_slope(Ns, vals, ses):
    x = np.log(np.asarray(Ns, dtype=float))
    y = np.log(np.asarray(vals, dtype=float))
    sig_y = np.asarray(ses, dtype=float) / np.asarray(vals, dtype=float)
    w = 1.0 / (sig_y ** 2)
    S = np.sum(w)
    Sx = np.sum(w * x)
    Sy = np.sum(w * y)
    Sxx = np.sum(w * x * x)
    Sxy = np.sum(w * x * y)
    det = S * Sxx - Sx * Sx
    slope = (S * Sxy - Sx * Sy) / det
    se = math.sqrt(S / det)
    return float(slope), float(se)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--tex", type=Path, default=None, help="Optional explicit path to manuscript .tex file")
    args = ap.parse_args()
    root = args.root.resolve()

    tex_candidates = []
    if args.tex is not None:
        tex_candidates.append(args.tex)
    tex_candidates.extend([
        root / "paper" / "paper_S051_v1.tex",
        root / "paper" / "main.tex",
        root.parent / "paper_S051_v1.tex",
        root / "paper_S051_v1.tex",
    ])
    tex_path = next((p for p in tex_candidates if p.exists()), None)
    tex = tex_path.read_text(encoding="utf-8") if tex_path is not None else None
    s1 = json.loads((root / "data" / "suite1_multimode_atlas.json").read_text())
    s2 = json.loads((root / "data" / "suite2_quantum_rpcmd.json").read_text())
    s3eq = json.loads((root / "data" / "suite3_equilibrated_eb15_scan.json").read_text())
    s3a = json.loads((root / "data" / "suite3_ergodic_addendum.json").read_text())
    s4c = json.loads((root / "data" / "suite4c_equilibrated_noneq.json").read_text())
    v1d = json.loads((root / "verify" / "part1d_precision_baselines.json").read_text())
    eb = json.loads((root / "theory" / "experimental_benchmarks.json").read_text())
    an = json.loads((root / "theory" / "analytic_verification_receipt.json").read_text())

    # 1. Exact Hadamard screening factor (single-freq & integrated) & matrix-accretivity PGH check
    had_fac = an["theorem33_benchmarks"]["matrix_dyson_orth_vs_rank1"]["screening_collapse_factor_hadamard_exact"]
    int_fac = an["theorem33_benchmarks"]["matrix_dyson_orth_vs_rank1"]["integrated_dissipation_ratio_hadamard_vs_rank1"]
    check(abs(had_fac - 1087.6) < 0.2, f"Expected Hadamard screening ~1087.6x, got {had_fac}")
    check(abs(int_fac - 4.746) < 0.02, f"Expected integrated ratio ~4.746x, got {int_fac}")
    if tex is not None:
        check("1{,}087.6\\times" in tex, "Missing exact Hadamard screening factor 1,087.6x in manuscript tex")
    check(an["theorem33_benchmarks"]["matrix_accretivity_pgh_check"]["separatrix_integral_rel_err"] < 1e-10, "Accretivity integral error")

    # 2. Suite 1: all 6 disorder points + M/N=1/4 constant chi^2
    check(len(s1["block1d_disorder3d"]) == 6, "Expected 6 disorder points")
    n1024_d3 = s1["block1d_disorder3d"][-1]
    check(n1024_d3["N"] == 1024 and abs(n1024_d3["dkappa"] - 0.04404) < 1e-4, "N=1024 disorder mismatch")
    fp_q4 = [r for r in s1["block1c_multimode_fp"] if abs(r["M_over_N"] - 0.25) < 1e-9]
    w_q4 = np.array([1.0 / (r["se"] ** 2) for r in fp_q4])
    k_q4 = np.array([r["kappa"] for r in fp_q4])
    mu_q4 = float(np.sum(w_q4 * k_q4) / np.sum(w_q4))
    chi2_q4 = float(np.sum(w_q4 * (k_q4 - mu_q4) ** 2))
    check(abs(chi2_q4 - 1.9499) < 0.01, f"M/N=1/4 chi^2 mismatch: {chi2_q4}")
    # Also check M/N=1/8, 1/16, 1/64 constant-fit chi^2 statistics
    for denom, expected_chi2 in [(8, 7.6475), (16, 12.2992), (64, 0.2705)]:
        rows_r = [r for r in s1["block1c_multimode_fp"] if r["N"] // r["M"] == denom]
        kr = np.array([r["kappa"] for r in rows_r], dtype=float)
        sr = np.array([r["se"] for r in rows_r], dtype=float)
        wr = 1.0 / (sr ** 2)
        mur = float(np.sum(wr * kr) / np.sum(wr))
        c2r = float(np.sum(wr * (kr - mur) ** 2))
        check(abs(c2r - expected_chi2) < 0.01, f"M/N=1/{denom} chi^2 mismatch: {c2r}")

    # 3. Suite 2: Quantum TI weighted log-log slopes (P=16 & deep-quantum P=32)
    ti_p16 = [r for r in s2["block2a_quantum_barrier_ti"]["N_scan_P16"] if r["N"] <= 256]
    sl16, se16 = weighted_loglog_slope([r["N"] for r in ti_p16], [r["ddF_qm"] for r in ti_p16], [r["se"] for r in ti_p16])
    check(abs(sl16 - (-1.00095)) < 1e-4 and abs(se16 - 0.00547) < 1e-4, f"P=16 slope mismatch: {sl16}+/-{se16}")
    ti_dq = s2["block2a_quantum_barrier_ti"]["deep_quantum_hbar125"]
    sldq, sedq = weighted_loglog_slope([r["N"] for r in ti_dq], [r["ddF_qm"] for r in ti_dq], [r["se"] for r in ti_dq])
    check(abs(sldq - (-1.00214)) < 1e-4 and abs(sedq - 0.00840) < 1e-4, f"Deep-QM slope mismatch: {sldq}+/-{sedq}")

    # 4. Suite 3 two-start Eb=1.5 scan: full-DSE |z| <= 1.75, zero-DSE > exact LB, Eb=5 ranges
    max_z = max(abs(r["full_dse_two_start_z"]) for k in ("classical_P1", "quantum_P16") for r in s3eq[k])
    check(max_z <= 1.75, f"Full-DSE two-start z too large: {max_z}")
    for r in s3eq["classical_P1"]:
        if r["zero_dse_exact_lb"] > 0:
            check(r["zero_dse_sym"]["chi_D_centroid"] > r["zero_dse_exact_lb"], "Zero-DSE sym violated LB")
            check(r["zero_dse_pol"]["chi_D_centroid"] > r["zero_dse_exact_lb"], "Zero-DSE pol violated LB")
    eb5_p1 = [r["full_dse"]["chi_D"] for r in s3a["partA_clean_sym_Eb5"]["P1"]]
    eb5_p16 = [r["full_dse"]["chi_D"] for r in s3a["partA_clean_sym_Eb5"]["P16"]]
    check(abs(min(eb5_p1) - 0.832) < 0.002 and abs(max(eb5_p1) - 1.100) < 0.002, "Eb=5 P=1 range mismatch")
    check(abs(min(eb5_p16) - 0.569) < 0.002 and abs(max(eb5_p16) - 0.776) < 0.002, "Eb=5 P=16 range mismatch")

    # 5. Suite 4C Boltzmann fixed-window VET & steady-state thermal balance + Part 1D matched GH
    v16k = [r for r in s4c["part1_boltzmann_vet"] if r["N"] == 16384][0]
    check(abs(v16k["off_unpumped"]["window_mean_dE_acc"]) < 2.0 * v16k["off_unpumped"]["window_se_dE_acc"], "OFF unpumped not null")
    check(abs(v16k["single_donor"]["window_mean_dE_acc"]) < 2.0 * v16k["single_donor"]["window_se_dE_acc"], "Single donor not null")
    check(abs(v16k["macro_pump_half"]["window_mean_dE_acc"] - 0.1556) < 2e-4, "Macro pump N=16384 mismatch")
    for r in s4c["part2_steady_state_thermal"]:
        check(r["dT_mol"] < r["energy_balance_upper_bound"] + 2.0 * r["se_dT_mol"], "Thermal bound violated")
    p_goff = s1["block1b_gh"]["off"]["600"]
    i_goff = v1d["gh_suite1b_exact_t6"]["cavity_off"]["t6"]
    check(abs(i_goff["kappa"] - p_goff["kappa"]) / math.hypot(i_goff["se"], p_goff["se"]) <= 1.60, "GH OFF t=6 mismatch")
    for r in v1d["gh_suite1b_exact_t6"]["N_scan"]:
        pr = [x for x in s1["block1b_gh"]["N_scan"] if x["N"] == r["N"]][0]
        z = abs(r["traces"]["t6"]["kappa"] - pr["kappa"]) / math.hypot(r["traces"]["t6"]["se"], pr["se"])
        check(z <= 1.60, f"GH t=6 N={r['N']} z={z}")

    # 6. Full independent recalculation of all 18 quantitative experimental benchmarks (incl. all-longitudinal sums)
    check(len(eb["benchmarks"]) == 18, f"Expected 18 benchmarks, got {len(eb['benchmarks'])}")
    for b in eb["benchmarks"]:
        check("naive_gK_times_M_over_N" not in b, f"Stale naive_gK field in {b['id']}")
        check("parameter_status" in b and len(b["parameter_status"]) > 10, f"Missing parameter_status in {b['id']}")
        check(b["required_NTS_for_1pct_dark_shift"] >= 1.0, f"Req N_TS < 1 in {b['id']}")
        if b["L_z_um"] is not None:
            lam0_um = 1e4 / b["nu0_cm1"]
            lam0_m = lam0_um * 1e-6
            rho = 1e3 * N_AVOGADRO * b["conc_M"]
            eta_fp = (b["n_r"] ** 2) / (rho * (b["L_z_um"] * 1e-6) * (lam0_m ** 2))
            ratio = b["OmegaR_cm1"] / b["nu0_cm1"]
            m_eff_box = 4.0 * math.pi * eta_fp * (ratio + 0.5 * ratio * ratio)
            fb_uv100 = 4.0 * math.pi * eta_fp * math.log(100.0)
            m0 = 2.0 * b["n_r"] * b["L_z_um"] / lam0_um
            jmax = int(math.floor(100.0 * m0))
            all_ord = 4.0 * math.pi * eta_fp * sum(math.log((100.0 * m0) / j) for j in range(1, jmax + 1))
            check(abs(b["M_eff_over_N"] - m_eff_box) / m_eff_box < 2e-3, f"Recalc M_eff mismatch on {b['id']}")
            check(abs(b["eta_FP_fullband_UV100"] - fb_uv100) / fb_uv100 < 2e-3, f"Recalc UV100 mismatch on {b['id']}")
            check(abs(b["eta_FP_all_longitudinal_UV100"] - all_ord) / all_ord < 2e-3, f"Recalc all-orders mismatch on {b['id']}")
        else:
            check(abs(b["M_eff_over_N"] - 1.0 / b["N_eff_direct"]) < 1e-12, f"Localized M_eff mismatch on {b['id']}")

    fig_code = (root / "figures" / "make_publication_figures.py").read_text(encoding="utf-8")
    check("y_mult" not in fig_code, "Undisclosed y_mult still present")
    check("N_d3[:5]" not in fig_code, "Truncated disorder slice still present")
    check("Unbiased MFPT" not in fig_code, "Legacy 'Unbiased MFPT' label still present")

    print("MANUSCRIPT_CONSISTENCY_VERIFIED: ALL 6 CHECK GROUPS (SLOPES, CHI2, 18/18 + ALL-ORDERS RECALC) PASSED")


if __name__ == "__main__":
    main()
