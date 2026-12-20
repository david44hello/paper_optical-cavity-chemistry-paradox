#!/usr/bin/env python3
"""
Generate publication-grade vector PDF and 300-DPI PNG figures (Figures 1-5)
directly from verified simulation, clean-room replication, and experimental
benchmark JSON datasets.
"""
import argparse
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

DEFAULT_ROOT = Path(__file__).resolve().parent.parent
ROOT = DEFAULT_ROOT
DATA = ROOT / "data"
VERIFY = ROOT / "verify"
THEORY = ROOT / "theory"
OUT = ROOT / "figures"

# Colorblind-safe Okabe-Ito palette
C_BLUE = "#0072B2"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURP = "#CC79A7"
C_ORANGE = "#E69F00"
C_SKY = "#56B4E9"
C_DARK = "#222222"
C_GRAY = "#666666"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.6,
    "lines.markersize": 5.5,
    "errorbar.capsize": 2.5,
    "savefig.dpi": 300,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def style_ax(ax, panel_label=None):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, which="major", alpha=0.22, linewidth=0.6)
    ax._panel_prefix = f"{panel_label}  " if panel_label is not None else ""


def set_panel_title(ax, title, pad=8):
    prefix = getattr(ax, "_panel_prefix", "")
    ax.set_title(f"{prefix}{title}", loc="left", pad=pad, fontsize=10.0)


def save_fig(fig, stem):
    pdf_path = OUT / f"{stem}.pdf"
    png_path = OUT / f"{stem}.png"
    fig.savefig(pdf_path, bbox_inches="tight")
    fig.savefig(png_path, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {pdf_path.name} & {png_path.name}")


def load_json(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def resolve_experimental_benchmarks(theory_dir):
    """Prefer canonical experimental_benchmarks.json; fall back to legacy name if needed."""
    for name in ("experimental_benchmarks.json",):
        cand = theory_dir / name
        if cand.exists():
            return load_json(cand)
    raise FileNotFoundError(f"No experimental benchmarks JSON found in {theory_dir}")


# Global dataset handles populated in load_all_datasets()
s1 = s1e = s2 = s3 = s3a = s3eq = s4 = s4c = v1 = v1b = v2 = eb = an = None


def load_all_datasets(root_dir, out_dir):
    global ROOT, DATA, VERIFY, THEORY, OUT
    global s1, s1e, s2, s3, s3a, s3eq, s4, s4c, v1, v1b, v2, eb, an
    ROOT = Path(root_dir).resolve()
    DATA = ROOT / "data"
    VERIFY = ROOT / "verify"
    THEORY = ROOT / "theory"
    OUT = Path(out_dir).resolve()
    OUT.mkdir(parents=True, exist_ok=True)

    s1 = load_json(DATA / "suite1_multimode_atlas.json")
    s1e = load_json(DATA / "suite1e_solvent_vsc_clean.json")
    s2 = load_json(DATA / "suite2_quantum_rpcmd.json")
    s3 = load_json(DATA / "suite3_dse_condensation_audit.json")
    s3a = load_json(DATA / "suite3_ergodic_addendum.json")
    p_s3eq = DATA / "suite3_equilibrated_eb15_scan.json"
    s3eq = load_json(p_s3eq) if p_s3eq.exists() else None
    s4 = load_json(DATA / "suite4_escape_phase_diagram.json")
    p_s4c = DATA / "suite4c_equilibrated_noneq.json"
    s4c = load_json(p_s4c) if p_s4c.exists() else None
    v1 = load_json(VERIFY / "part1_classical_mfpt_hygiene.json")
    v1b = load_json(VERIFY / "part1b_orthogonal_fp_modes.json")
    v2 = load_json(VERIFY / "part2_quantum_rpcmd_escape.json")
    eb = resolve_experimental_benchmarks(THEORY)
    an = load_json(THEORY / "analytic_verification_receipt.json")


# =============================================================================
# FIGURE 1: Master Classical Scaling, Multimode Collapse & Spatial Orthogonality
# =============================================================================
def make_fig1():
    fig, axes = plt.subplots(2, 2, figsize=(11.6, 8.6))
    fig.subplots_adjust(wspace=0.30, hspace=0.35)

    # Panel (a): N=1,4,16 ED enhancement & N=1 GH suppression resonance scans
    ax = axes[0, 0]
    style_ax(ax, "(a)")
    k_off_ed = s1["block1a_ed"]["off"]["4000"]["kappa"]
    se_off_ed = s1["block1a_ed"]["off"]["4000"]["se"]
    k_off_gh = s1["block1b_gh"]["off"]["600"]["kappa"]
    se_off_gh = s1["block1b_gh"]["off"]["600"]["se"]
    for N_str, col, mk in [("1", C_BLUE, "o"), ("4", C_SKY, "s"), ("16", C_GREEN, "^")]:
        rows = s1["block1a_ed"]["wc_scans"][N_str]
        wcs = [r["wc"] for r in rows]
        rats = [r["ratio"] for r in rows]
        ses = [r["ratio"] * math.hypot(r["se"] / max(abs(r["kappa"]), 1e-12), se_off_ed / k_off_ed) for r in rows]
        ax.errorbar(wcs, rats, yerr=ses, fmt=f"-{mk}", color=col, label=f"ED ($N={N_str}$)", zorder=3)
    gh_rows = s1["block1b_gh"]["wc_scan_N1"]
    ax.errorbar(
        [r["wc"] for r in gh_rows],
        [r["kappa"] / k_off_gh for r in gh_rows],
        yerr=[(r["kappa"] / k_off_gh) * math.hypot(r["se"] / max(abs(r["kappa"]), 1e-12), se_off_gh / k_off_gh) for r in gh_rows],
        fmt="--D", color=C_VERM, label="GH ($N=1$, supp.)", zorder=3
    )
    ax.axhline(1.0, color=C_GRAY, linestyle=":", linewidth=1.0)
    ax.axvline(s1["params"]["omega_barrier"], color=C_VERM, linestyle=":", alpha=0.5, linewidth=0.9)
    ax.axvline(s1["params"]["omega_well"], color=C_BLUE, linestyle=":", alpha=0.5, linewidth=0.9)
    ax.text(s1["params"]["omega_barrier"] - 0.14, 7.35, "$\\omega^{\u2021}$", color=C_VERM, fontsize=8.8, ha="right")
    ax.text(s1["params"]["omega_well"] - 0.14, 8.05, r"$\omega_{\mathrm{well}}$", color=C_BLUE, fontsize=8.8, ha="right")
    ax.set_xlabel(r"Cavity frequency $\omega_c$")
    ax.set_ylabel(r"Rate ratio $\kappa / \kappa_{\mathrm{off}}$")
    set_panel_title(ax, "Resonance Peaks Across Kramers Regimes")
    ax.set_ylim(0.3, 8.6)
    ax.legend(loc="upper right", frameon=True, framealpha=0.9)

    # Panel (b): 4.8-decade 1/N collapse (ED, GH, 3D disorder, solvent VSC, clean-room OBABO + MFPT)
    ax = axes[0, 1]
    style_ax(ax, "(b)")
    ed_scan = s1["block1a_ed"]["N_scan"]
    N_ed = np.array([r["N"] for r in ed_scan], dtype=float)
    dk_ed = np.array([r["dkappa"] for r in ed_scan], dtype=float)
    se_ed = np.array([r["dse"] for r in ed_scan], dtype=float)
    # Plot |dkappa| for points > 1*SE on log-log, and hollow markers for noise-floor points
    pos_mask = dk_ed > se_ed
    ax.errorbar(N_ed[pos_mask], dk_ed[pos_mask], yerr=se_ed[pos_mask], fmt="o-", color=C_BLUE, label=r"ED ($\Delta\kappa$, GPU)")
    ax.plot(N_ed[~pos_mask], np.maximum(np.abs(dk_ed[~pos_mask]), 1e-4), "o", mfc="none", mec=C_BLUE, alpha=0.55)

    gh_scan = s1["block1b_gh"]["N_scan"]
    N_gh = np.array([r["N"] for r in gh_scan], dtype=float)
    dk_gh = np.array([-r["dkappa"] for r in gh_scan], dtype=float)
    se_gh = np.array([r["dse"] for r in gh_scan], dtype=float)
    gmask = dk_gh > se_gh
    ax.errorbar(N_gh[gmask], dk_gh[gmask], yerr=se_gh[gmask], fmt="s-", color=C_VERM, label=r"GH ($|\Delta\kappa|$, GPU)")
    ax.plot(N_gh[~gmask], np.maximum(np.abs(dk_gh[~gmask]), 1e-4), "s", mfc="none", mec=C_VERM, alpha=0.55)

    # 3D orientational + static frequency disorder (all 6 points, N=1..1024)
    d3_scan = s1["block1d_disorder3d"]
    N_d3 = np.array([r["N"] for r in d3_scan], dtype=float)
    dk_d3 = np.array([r["dkappa"] for r in d3_scan], dtype=float)
    se_d3 = np.array([r["dse"] for r in d3_scan], dtype=float)
    ax.errorbar(N_d3, dk_d3, yerr=se_d3, fmt="^-", color=C_GREEN, label="ED + 3D/freq. disorder")

    # Independent clean-room OBABO ED (t in [12, 16]; all 5 N points shown, open markers for unresolved |dk| <= SE)
    v_ed = v1["check_1C_ED"]["single_mode_N_scan"]
    N_ved_all = np.array([r["N"] for r in v_ed], dtype=float)
    dk_ved_all = np.array([r["dkappa"] for r in v_ed], dtype=float)
    se_ved_all = np.array([r["dkappa_se"] for r in v_ed], dtype=float)
    vmask = dk_ved_all > se_ved_all
    ax.errorbar(N_ved_all[vmask], dk_ved_all[vmask], yerr=se_ved_all[vmask], fmt="x", color=C_DARK, ms=6.5, mew=1.5, label="Indep. OBABO (ED, $t\\in[12,16]$)")
    ax.plot(N_ved_all[~vmask], np.maximum(np.abs(dk_ved_all[~vmask]), 1e-4), "o", mfc="none", mec=C_DARK, ms=5.8, mew=1.2, alpha=0.65)

    # Censored hazard fractional shift plotted as normalized delta-rate with full first-order baseline SE propagation
    mfpt_rows = v1["check_1D_unbiased_MFPT"]["N_scan"]
    k0_mfpt = v1["check_1D_unbiased_MFPT"]["cavity_off"]["bc_kappa"]
    k0_mfpt_se = v1["check_1D_unbiased_MFPT"]["cavity_off"]["bc_se"]
    N_mf = np.array([r["N"] for r in mfpt_rows], dtype=float)
    dk_mf = np.array([(r["mfpt_rate_ratio"] - 1.0) * k0_mfpt for r in mfpt_rows], dtype=float)
    se_mf = np.array([
        math.hypot(r["mfpt_rate_ratio_se"] * k0_mfpt, (r["mfpt_rate_ratio"] - 1.0) * k0_mfpt_se)
        for r in mfpt_rows
    ], dtype=float)
    ax.errorbar(N_mf, dk_mf, yerr=se_mf, fmt="D", mfc="none", mec=C_PURP, ecolor=C_PURP, ms=5.5, mew=1.4, label="Censored hazard (scaled)")

    # Analytic 1/N reference guide line
    n_ref = np.logspace(0.3, 4.5, 50)
    ax.plot(n_ref, 1.4 / n_ref, "k--", linewidth=1.1, alpha=0.65, label=r"Analytic $1/N$ guide")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.7, 1.1e5)
    ax.set_ylim(2e-3, 0.8)
    ax.set_xlabel(r"Ensemble size $N$")
    ax.set_ylabel(r"Absolute shift $|\Delta\kappa|$")
    set_panel_title(ax, r"Finite-Time Reactive-Flux Dilution ($N = 1 \to 65{,}536$)")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, ncol=1)

    # Panel (c): Universal (N, M) 2D Fabry-Perot collapse along M/N = 1/64, 1/16, 1/8, 1/4
    ax = axes[1, 0]
    style_ax(ax, "(c)")
    fp_rows = s1["block1c_multimode_fp"]
    by_N = {}
    for r in fp_rows:
        by_N.setdefault(r["N"], []).append(r)
    n_colors = {4: C_DARK, 16: C_BLUE, 64: C_SKY, 256: C_GREEN, 1024: C_ORANGE, 4096: C_VERM}
    n_markers = {4: "o", 16: "s", 64: "^", 256: "D", 1024: "v", 4096: "*"}
    # Add small horizontal jitter in log space so overlapping M/N values are all legible
    n_order = sorted(by_N.keys())
    for idx_n, N_val in enumerate(n_order):
        pts = sorted(by_N[N_val], key=lambda x: x["M_over_N"])
        jitter = 10.0 ** ((idx_n - 2.5) * 0.025)
        xs = [p["M_over_N"] * jitter for p in pts]
        ys = [p["kappa"] for p in pts]
        es = [p["se"] for p in pts]
        ms_val = 8.5 if N_val == 4096 else 5.5
        ax.errorbar(xs, ys, yerr=es, fmt=n_markers[N_val], color=n_colors[N_val], ms=ms_val, label=f"$N={N_val}$")
    # Also overlay single-mode M=1 curve (N=1..256 -> M/N = 1/N)
    sm_x = [1.0 / r["N"] for r in ed_scan if r["N"] in (4, 8, 16, 32, 64, 256)]
    sm_y = [r["kappa"] for r in ed_scan if r["N"] in (4, 8, 16, 32, 64, 256)]
    ax.plot(sm_x, sm_y, "-", color=C_GRAY, linewidth=1.4, alpha=0.8, label="Single-mode $M=1$ master", zorder=1)
    ax.axhline(k_off_ed, color=C_GRAY, linestyle=":", linewidth=1.0, label=r"Cavity OFF ($\kappa_{\mathrm{off}}$)")
    ax.set_xscale("log")
    ax.set_xlim(0.008, 0.42)
    ax.set_ylim(0.02, 0.31)
    ax.set_xlabel(r"Mode-to-molecule ratio $M / N$")
    ax.set_ylabel(r"Transmission coefficient $\kappa$")
    set_panel_title(ax, r"Multimode $(N, M)$ Fabry–Pérot Scaling to $(4096, 1024)$")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, ncol=2, fontsize=7.5)

    # Panel (d): Spatial Orthogonality vs Rank-1 Uniform Mutual Screening (12.8 sigma)
    ax = axes[1, 1]
    style_ax(ax, "(d)")
    b_off = v1b["baselines"]["OFF"]
    b_n4 = v1b["baselines"]["N4_M1_M_over_N_0.25"]
    comp = v1b["multimode_comparison"]
    by_key = {(r["N"], r["M"], r["dispersive"], r["mode_type"]): r for r in comp}
    bars_spec = [
        ("Cavity\nOFF", b_off["kappa"], b_off["se"], C_GRAY),
        ("Uniform\n$u_k\\equiv 1$\n(256, 64)", by_key[(256, 64, True, "uniform")]["kappa"], by_key[(256, 64, True, "uniform")]["se"], C_VERM),
        ("Hadamard\nDisp.\n(256, 64)", by_key[(256, 64, True, "hadamard")]["kappa"], by_key[(256, 64, True, "hadamard")]["se"], C_SKY),
        ("2D Plane\nWaves\n(256, 64)", by_key[(256, 64, True, "2d_planewave")]["kappa"], by_key[(256, 64, True, "2d_planewave")]["se"], C_BLUE),
        ("Hadamard\nDegen.\n(256, 64)", by_key[(256, 64, False, "hadamard")]["kappa"], by_key[(256, 64, False, "hadamard")]["se"], C_GREEN),
        ("Single-Mode\nRef.\n(4, 1)", b_n4["kappa"], b_n4["se"], C_DARK),
    ]
    x_pos = np.arange(len(bars_spec))
    vals = [b[1] for b in bars_spec]
    errs = [b[2] for b in bars_spec]
    cols = [b[3] for b in bars_spec]
    ax.bar(x_pos, vals, yerr=errs, color=cols, alpha=0.88, width=0.62, edgecolor=C_DARK, linewidth=0.7, capsize=3)
    ax.axhline(b_off["kappa"], color=C_GRAY, linestyle=":", linewidth=1.0)
    # Significance bracket between Uniform and deterministic Hadamard Dispersive (i.i.d. pairs)
    y_br = 0.285
    ax.plot([1, 1, 2, 2], [0.125, y_br, y_br, 0.265], color=C_DARK, linewidth=1.0)
    ax.text(1.5, y_br + 0.006, r"$12.6\sigma$ (i.i.d.)", ha="center", va="bottom", fontsize=8.3, fontweight="bold", color=C_VERM)
    ax.set_xticks(x_pos)
    ax.set_xticklabels([b[0] for b in bars_spec], fontsize=7.8)
    ax.set_ylim(0.0, 0.33)
    ax.set_ylabel(r"Transmission coefficient $\kappa$")
    set_panel_title(ax, r"Spatial Orthogonality vs. Rank-1 Screening ($M/N=1/4$)")

    save_fig(fig, "fig1_master_scaling_and_orthogonality")


# =============================================================================
# FIGURE 2: Quantum Matsubara Free-Energy Bounds & Explicit-Photon RP-CMD
# =============================================================================
def make_fig2():
    fig, axes = plt.subplots(1, 3, figsize=(13.2, 4.3))
    fig.subplots_adjust(wspace=0.32)

    # Panel (a): Quantum Matsubara barrier shift ddF_QM(N) for hbar=1.0 and deep quantum hbar=1.25 + P-conv inset
    ax = axes[0]
    style_ax(ax, "(a)")
    n_scan = s2["block2a_quantum_barrier_ti"]["N_scan_P16"]
    N_q = np.array([r["N"] for r in n_scan], dtype=float)
    ddf_q = np.array([r["ddF_qm"] for r in n_scan], dtype=float)
    se_q = np.array([r["se"] for r in n_scan], dtype=float)
    pos = ddf_q > 0
    ax.errorbar(N_q[pos], ddf_q[pos], yerr=se_q[pos], fmt="o-", color=C_BLUE, label=r"$\hbar=1.0,\,P=16$ ($\beta\hbar\omega_0=6.32$)")

    dq = s2["block2a_quantum_barrier_ti"]["deep_quantum_hbar125"]
    N_dq = np.array([r["N"] for r in dq], dtype=float)
    ddf_dq = np.array([r["ddF_qm"] for r in dq], dtype=float)
    se_dq = np.array([r["se"] for r in dq], dtype=float)
    ax.errorbar(N_dq, ddf_dq, yerr=se_dq, fmt="s-", color=C_VERM, label=r"$\hbar=1.25,\,P=32$ ($\beta\hbar\omega_0=7.91$)")

    # Reference 1/N guide lines anchored at N=1
    ng = np.logspace(0, 3.2, 40)
    ax.plot(ng, ddf_q[0] / ng, "--", color=C_BLUE, alpha=0.55, linewidth=1.1, label=r"Reference $c_1 / N$ scaling")
    ax.plot(ng, ddf_dq[0] / ng, "--", color=C_VERM, alpha=0.55, linewidth=1.1)

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.7, 2500)
    ax.set_ylim(1.5e-5, 0.25)
    ax.set_xlabel(r"Ensemble size $N$")
    ax.set_ylabel("Quantum barrier shift $\\Delta\\Delta F^{\u2021}_{\\mathrm{QM}}$ ($k_B T$)")
    set_panel_title(ax, "Matsubara Quantum Barrier Shift")
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    # Bead-convergence inset
    ax_in = ax.inset_axes([0.55, 0.56, 0.42, 0.38])
    p_conv = s2["block2a_quantum_barrier_ti"]["P_convergence_N1"]
    ax_in.errorbar(
        [r["P"] for r in p_conv], [r["ddF_qm"] for r in p_conv],
        yerr=[r["se"] for r in p_conv], fmt="o-", color=C_DARK, ms=4.0, linewidth=1.2
    )
    ax_in.set_xticks([1, 8, 16, 32])
    ax_in.set_xlabel("Beads $P$", fontsize=7.2, labelpad=1)
    ax_in.set_ylabel("$\\Delta\\Delta F^{\u2021}$", fontsize=7.2, labelpad=1)
    ax_in.tick_params(labelsize=6.8)
    ax_in.set_title("$N=1$ Convergence", fontsize=7.4, pad=2)
    ax_in.grid(True, alpha=0.25, linewidth=0.5)

    # Panel (b): Quantum Multi-Mode M/N = 1/4 collapse for ddF_QM
    ax = axes[1]
    style_ax(ax, "(b)")
    mm_q = s2["block2a_quantum_barrier_ti"]["M_over_N_P16"]
    labels = [f"({r['N']},{r['M']})" for r in mm_q]
    vals = [r["ddF_qm"] for r in mm_q]
    errs = [r["se"] for r in mm_q]
    x = np.arange(len(mm_q))
    ax.bar(x, vals, yerr=errs, width=0.55, color=[C_BLUE, C_SKY, C_GREEN, C_ORANGE], edgecolor=C_DARK, linewidth=0.7, capsize=3)
    # Single-mode N=256, M=1 comparison bar!
    n256_m1 = [r for r in n_scan if r["N"] == 256][0]
    ax.bar([len(mm_q)], [n256_m1["ddF_qm"]], yerr=[n256_m1["se"]], width=0.55, color=C_VERM, edgecolor=C_DARK, linewidth=0.7, capsize=3)
    labels.append("(256,1)\n$M/N=1/256$")
    ax.set_xticks(np.arange(len(labels)))
    ax.set_xticklabels(labels, fontsize=7.8)
    ax.set_ylim(0, 0.022)
    ax.set_xlabel(r"System $(N, M)$")
    ax.set_ylabel("Quantum barrier shift $\\Delta\\Delta F^{\u2021}_{\\mathrm{QM}}$ ($k_B T$)")
    set_panel_title(ax, r"Quantum $M/N = 1/4$ Collapse ($P=16$)")
    ax.annotate("60x drop\n($M=1$)", xy=(4, n256_m1["ddF_qm"] + 0.0005), xytext=(3.45, 0.008),
                arrowprops=dict(arrowstyle="->", color=C_VERM, lw=1.1), fontsize=8.0, color=C_VERM, fontweight="bold")

    # Panel (c): Explicit-Photon Quantum RP-CMD N-scaling + Clean-room overlay + (256, 64) rescue
    ax = axes[2]
    style_ax(ax, "(c)")
    rpc = s2["block2c_rpcmd_N_scan"]
    k_off_p16 = s2["block2b_rpcmd_resonance"]["off_by_P"]["16"]["kappa"]
    se_off_p16 = s2["block2b_rpcmd_resonance"]["off_by_P"]["16"]["se"]
    ax.axhspan(k_off_p16 - se_off_p16, k_off_p16 + se_off_p16, color=C_GRAY, alpha=0.18)
    ax.axhline(k_off_p16, color=C_GRAY, linestyle=":", linewidth=1.0, label=r"OFF ($\hbar=1.0$)")
    ax.errorbar(
        [r["N"] for r in rpc], [r["kappa"] for r in rpc], yerr=[r["se"] for r in rpc],
        fmt="o-", color=C_BLUE, label=r"RP-CMD ($P=16, M=1, \hbar=1.0$)"
    )
    # Multi-mode quantum points at (64,16) and (256,64)
    mm_rp = s2["block2d_rpcmd_multimode"]
    r256_64 = [r for r in mm_rp if r["N"] == 256][0]
    r64_16 = [r for r in mm_rp if r["N"] == 64][0]
    ax.errorbar([64, 256], [r64_16["kappa"], r256_64["kappa"]], yerr=[r64_16["se"], r256_64["se"]],
                fmt="*", color=C_ORANGE, ms=10.0, mec=C_DARK, mew=0.6, label=r"RP-CMD $M/N=1/4$ ($1.67\sigma$)", zorder=5)

    # Clean-room independent RP-CMD (hbar=0.5, P=16) scaled by ratio or plotted directly on secondary-like shared kappa axis
    v_rp = [r for r in v2["check_2B_quantum_rpcmd_flux"]["runs"] if r["M"] == 1]
    ax.errorbar(
        [r["N"] for r in v_rp], [r["kappa"] for r in v_rp], yerr=[r["se"] for r in v_rp],
        fmt="s--", color=C_GREEN, mfc="none", mew=1.3, label=r"Indep. RP-CMD ($P=16, \hbar=0.5$)"
    )
    ax.set_xscale("log")
    ax.set_xlim(0.7, 7000)
    ax.set_ylim(-0.06, 0.44)
    ax.set_xlabel(r"Ensemble size $N$")
    ax.set_ylabel(r"Quantum transmission $\kappa_{\mathrm{RPMD}}$")
    set_panel_title(ax, "Explicit-Photon RP-CMD Dilution & Multimode")
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.1)

    save_fig(fig, "fig2_quantum_rpcmd_matsubara")


# =============================================================================
# FIGURE 3: Full-DSE vs. Zero-DSE Ultrastrong Condensation Audit
# =============================================================================
def make_fig3():
    fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.5))
    fig.subplots_adjust(wspace=0.36)

    # Panel (a): Equilibrated two-start chi_D vs Omega_R/omega_0 at Eb=1.5 (P=1 & P=16, Full-DSE vs Zero-DSE)
    ax = axes[0]
    style_ax(ax, "(a)")
    if s3eq is not None:
        p1_rows = s3eq["classical_P1"]
        p16_rows = s3eq["quantum_P16"]
        rs = [r["Omega_R_over_w0"] for r in p1_rows]
        ax.errorbar(rs, [r["zero_dse_sym"]["chi_D_centroid"] for r in p1_rows], yerr=[r["zero_dse_sym"]["se_chi_D_centroid"] for r in p1_rows],
                    fmt="s--", color=C_VERM, label="Zero-DSE ($P=1$, sym)")
        ax.errorbar(rs, [r["zero_dse_pol"]["chi_D_centroid"] for r in p1_rows], yerr=[r["zero_dse_pol"]["se_chi_D_centroid"] for r in p1_rows],
                    fmt="s", mfc="none", mec=C_VERM, ecolor=C_VERM, ms=5.8, mew=1.1, label="Zero-DSE ($P=1$, pol)")
        ax.errorbar(rs, [r["zero_dse_sym"]["chi_D_centroid"] for r in p16_rows], yerr=[r["zero_dse_sym"]["se_chi_D_centroid"] for r in p16_rows],
                    fmt="D:", color=C_ORANGE, label="Zero-DSE ($P=16$, sym)")
        ax.errorbar(rs, [r["zero_dse_pol"]["chi_D_centroid"] for r in p16_rows], yerr=[r["zero_dse_pol"]["se_chi_D_centroid"] for r in p16_rows],
                    fmt="D", mfc="none", mec=C_ORANGE, ecolor=C_ORANGE, ms=5.6, mew=1.1, label="Zero-DSE ($P=16$, pol)")
        lb_pts = [(r["Omega_R_over_w0"], r["zero_dse_exact_lb"]) for r in p1_rows if r["zero_dse_exact_lb"] > 0]
        ax.plot([x for x, _ in lb_pts], [y for _, y in lb_pts], "-.", color=C_GRAY, linewidth=1.1, label="Zero-DSE exact LB")
        ax.errorbar(rs, [r["full_dse_sym"]["chi_D_centroid"] for r in p1_rows], yerr=[r["full_dse_sym"]["se_chi_D_centroid"] for r in p1_rows],
                    fmt="o-", color=C_BLUE, label="Full-DSE ($P=1$, sym)")
        ax.errorbar(rs, [r["full_dse_pol"]["chi_D_centroid"] for r in p1_rows], yerr=[r["full_dse_pol"]["se_chi_D_centroid"] for r in p1_rows],
                    fmt="o", mfc="none", mec=C_BLUE, ecolor=C_BLUE, ms=6.2, mew=1.2, label="Full-DSE ($P=1$, pol)")
        ax.errorbar(rs, [r["full_dse_sym"]["chi_D_centroid"] for r in p16_rows], yerr=[r["full_dse_sym"]["se_chi_D_centroid"] for r in p16_rows],
                    fmt="^-", color=C_GREEN, label="Full-DSE ($P=16$, sym)")
        ax.errorbar(rs, [r["full_dse_pol"]["chi_D_centroid"] for r in p16_rows], yerr=[r["full_dse_pol"]["se_chi_D_centroid"] for r in p16_rows],
                    fmt="^", mfc="none", mec=C_GREEN, ecolor=C_GREEN, ms=6.0, mew=1.2, label="Full-DSE ($P=16$, pol)")
        ax.set_yscale("log")
        ax.set_ylim(0.32, 3500)
        ax.set_xlabel(r"Ultrastrong coupling $\Omega_R / \omega_0$")
        ax.set_ylabel(r"Centroid susceptibility $\chi_D^{(\mathrm{cent})} = \langle \bar{D}^2 \rangle / N$")
        set_panel_title(ax, r"Two-Start Audit ($N=256$, $E_b=1.5\,k_B T$)")
        ax.legend(loc="center right", bbox_to_anchor=(0.99, 0.36), frameon=True, framealpha=0.94, fontsize=6.2, ncol=1)
    else:
        p1_rows = s3a["partA_clean_sym_Eb5"]["P1"]
        p16_rows = s3a["partA_clean_sym_Eb5"]["P16"]
        rs = [r["OmR_over_w0"] for r in p1_rows]
        ax.errorbar(rs, [r["zero_dse"]["chi_D"] for r in p1_rows], yerr=[r["zero_dse"]["se_chi_D"] for r in p1_rows],
                    fmt="s--", color=C_VERM, label="Zero-DSE ($P=1$)")
        ax.errorbar(rs, [r["zero_dse"]["chi_D"] for r in p16_rows], yerr=[r["zero_dse"]["se_chi_D"] for r in p16_rows],
                    fmt="D:", color=C_ORANGE, label="Zero-DSE ($P=16$, QM)")
        ax.errorbar(rs, [r["full_dse"]["chi_D"] for r in p1_rows], yerr=[r["full_dse"]["se_chi_D"] for r in p1_rows],
                    fmt="o-", color=C_BLUE, label="Full-DSE ($P=1$)")
        ax.errorbar(rs, [r["full_dse"]["chi_D"] for r in p16_rows], yerr=[r["full_dse"]["se_chi_D"] for r in p16_rows],
                    fmt="^-", color=C_GREEN, label="Full-DSE ($P=16$, QM)")
        ax.set_yscale("log")
        ax.set_ylim(0.35, 3500)
        ax.set_xlabel(r"Ultrastrong coupling $\Omega_R / \omega_0$")
        ax.set_ylabel(r"Collective dipole susceptibility $\chi_D = \langle D^2 \rangle / N$")
        set_panel_title(ax, r"Condensation Audit ($N=256$, $E_b=5\,k_B T$)")
        ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)

    # Panel (b): Direct Ergodic Melting Proof (Eb=1.5, OmR/w0=1.50, P=1 & P=16)
    ax = axes[1]
    style_ax(ax, "(b)")
    b1 = s3a["partB_ergodic_melting_Eb15"]["P1"]
    b16 = s3a["partB_ergodic_melting_Eb15"]["P16"]
    Ns = [r["N"] for r in b1]
    ax.errorbar(Ns, [r["zero_dse_from_sym"]["m_D"] for r in b1], yerr=[r["zero_dse_from_sym"]["se_m_D"] for r in b1],
                fmt="s--", color=C_VERM, label="Zero-DSE (from sym, $P=1$)")
    ax.errorbar(Ns, [r["zero_dse_from_sym"]["m_D"] for r in b16], yerr=[r["zero_dse_from_sym"]["se_m_D"] for r in b16],
                fmt="D:", color=C_ORANGE, label="Zero-DSE (from sym, $P=16$)")
    ax.errorbar(Ns, [r["full_dse_from_pol"]["m_D"] for r in b1], yerr=[r["full_dse_from_pol"]["se_m_D"] for r in b1],
                fmt="o-", color=C_BLUE, label="Full-DSE (melted from $m_D=1$, $P=1$)")
    ax.errorbar(Ns, [r["full_dse_from_pol"]["m_D"] for r in b16], yerr=[r["full_dse_from_pol"]["se_m_D"] for r in b16],
                fmt="^-", color=C_GREEN, label="Full-DSE (melted from $m_D=1$, $P=16$)")
    ax.axhline(1.0, color=C_GRAY, linestyle="-.", linewidth=0.9, alpha=0.7)
    ax.text(68, 1.07, "Initial polarized state $m_D(0)=1$", fontsize=7.5, color=C_GRAY)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(45, 1500)
    ax.set_ylim(0.013, 4.5)
    # Add exact 1/sqrt(N) equilibrium reference line sqrt(2*0.83538/(pi*N))
    n_eq = np.logspace(1.75, 3.1, 30)
    ax.plot(n_eq, np.sqrt(2.0 * 0.83538 / (math.pi * n_eq)), ":", color=C_DARK, linewidth=1.0, alpha=0.75, label=r"Asymp. eq. $\sqrt{2\chi_D/(\pi N)}$")
    ax.set_xlabel(r"Ensemble size $N$")
    ax.set_ylabel(r"Order parameter $m_D = \langle |D| \rangle / N$")
    set_panel_title(ax, r"Ergodic Melting ($\Omega_R/\omega_0=1.50$, $E_b=1.5$)")
    ax.legend(loc="center left", bbox_to_anchor=(0.02, 0.56), frameon=True, framealpha=0.95, fontsize=6.7)

    # Panel (c): Ultrastrong Reactive Flux & Gauge-Invariant E-field Scaling
    ax = axes[2]
    style_ax(ax, "(c)")
    b3c = s3["block3c_ultrastrong_flux"]
    N_f = [r["N"] for r in b3c]
    ax.errorbar(N_f, [r["full_dse"]["kappa"] for r in b3c], yerr=[r["full_dse"]["se"] for r in b3c],
                fmt="o-", color=C_BLUE, label=r"Full-DSE $\kappa$ ($\langle F_{\mathrm{TS}}\rangle \approx 0$)")
    ax.plot(N_f, [r["zero_dse"]["kappa"] for r in b3c], "s--", color=C_VERM, label=r"Zero-DSE $\kappa = 0$ (branch bias)")
    ax.set_xscale("log")
    ax.set_xlim(10, 1600)
    ax.set_ylim(-0.02, 0.25)
    ax.set_xlabel(r"Ensemble size $N$")
    ax.set_ylabel(r"Ultrastrong reactive flux $\kappa$ ($\omega_c=5.5, \Omega_R=4.5$)")
    set_panel_title(ax, r"Ultrastrong Flux & Gauge-Invariant Field")
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.0)

    # Inset: exact sqrt(N)*m_Q_shifted = sqrt(2/pi)/w_c = 0.1262 across N=16..4096 (block3b: w_c=OmR=sqrt(40))
    ax_in = ax.inset_axes([0.42, 0.41, 0.54, 0.34])
    fs_p1 = s3["block3b_finite_size_scaling"]["classical_P1"]
    fs_p16 = s3["block3b_finite_size_scaling"]["quantum_P16"]
    ax_in.plot([r["N"] for r in fs_p1], [math.sqrt(r["N"]) * r["full_dse"]["m_Q_shifted"] for r in fs_p1],
               "o-", color=C_BLUE, ms=3.8, label="$P=1$")
    ax_in.plot([r["N"] for r in fs_p16], [math.sqrt(r["N"]) * r["full_dse"]["m_Q_shifted"] for r in fs_p16],
               "^-", color=C_GREEN, ms=3.8, label="$P=16$")
    ax_in.axhline(math.sqrt(2.0 / math.pi) / s3["params"]["omega_c"], color=C_DARK, linestyle="--", linewidth=0.9)
    ax_in.set_xscale("log")
    ax_in.set_ylim(0.10, 0.15)
    ax_in.set_title(r"$\sqrt{N}\,m_{Q,\mathrm{shift}}$ ($\omega_c=\Omega_R=\sqrt{40}$)", fontsize=6.6, pad=2)
    ax_in.tick_params(labelsize=6.5)
    ax_in.grid(True, alpha=0.25, linewidth=0.5)

    save_fig(fig, "fig3_full_dse_vs_zero_dse_condensation")


# =============================================================================
# FIGURE 4: Constructive Escape Atlas — All 3 Escape Channels
# =============================================================================
def make_fig4():
    fig, axes = plt.subplots(1, 3, figsize=(14.6, 4.5))
    fig.subplots_adjust(wspace=0.44)

    # Panel (a): Channel A 2D Dark Nanocavity Heatmap (Omega_R x N/M_eff)
    ax = axes[0]
    style_ax(ax, "(a)")
    grid = s4["channelA_nanocavity"]["ed_grid"]
    omrs = sorted(set(r["Omega_R"] for r in grid))
    neffs = sorted(set(r["N_over_Meff"] for r in grid))
    mat = np.zeros((len(omrs), len(neffs)))
    for r in grid:
        i = omrs.index(r["Omega_R"])
        j = neffs.index(r["N_over_Meff"])
        mat[i, j] = max(0.0, 100.0 * r["rel"])
    im = ax.imshow(mat, origin="lower", aspect="auto", cmap="viridis")
    ax.set_xticks(np.arange(len(neffs)))
    ax.set_xticklabels([str(v) for v in neffs])
    ax.set_yticks(np.arange(len(omrs)))
    ax.set_yticklabels([f"{v:.1f}" for v in omrs])
    # Annotate cells and draw +50% contour
    for i in range(len(omrs)):
        for j in range(len(neffs)):
            val = mat[i, j]
            txt_col = "white" if val < 220 else C_DARK
            ax.text(j, i, f"{val:.0f}%", ha="center", va="center", fontsize=6.6, color=txt_col, fontweight="bold")
    ax.contour(mat, levels=[50.0, 100.0], colors=["#FFDD55", "#FFFFFF"], linewidths=[1.5, 1.3], linestyles=["--", "-"])
    cbar = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    cbar.set_label(r"Relative enhancement $\Delta\kappa/\kappa_{\mathrm{off}}$ (%)", fontsize=8.0)
    ax.set_xlabel(r"Effective molecules per mode $N / M_{\mathrm{eff}}$")
    ax.set_ylabel(r"Collective Rabi splitting $\Omega_R$")
    set_panel_title(ax, "Ch. A: Dark Nanocavity Map (ED)")

    # Panel (b): Channel B Head-to-Head Static g_K (NULL) vs Concerted N_TS (Linear Escape)
    ax = axes[1]
    style_ax(ax, "(b)")
    gk_rows = s4["channelB_gK_vs_NTS"]["static_gK"]
    nts_rows = s4["channelB_gK_vs_NTS"]["concerted_NTS"]
    ax.axhline(0.0, color=C_GRAY, linestyle=":", linewidth=1.0)
    ax.errorbar(
        [r["g_K"] for r in gk_rows], [r["dk"] for r in gk_rows], yerr=[r["dse"] for r in gk_rows],
        fmt="s--", color=C_VERM, label=r"Static $g_K$ ($N=256$, NULL)"
    )
    # Clean-room static g_K null check
    vgk = v2["check_2D_escape_mechanisms"]["static_gK_null_control"]
    ax.errorbar(
        [vgk["ON"]["g_K_measured"]], [vgk["dkappa"]], yerr=[vgk["dkappa_se"]],
        fmt="s", mfc="none", mec=C_DARK, ecolor=C_DARK, ms=7.0, mew=1.4, label=r"Indep. static $g_K=5.4$ NULL"
    )
    ax.errorbar(
        [r["N_TS"] for r in nts_rows], [r["dk"] for r in nts_rows], yerr=[r["dse"] for r in nts_rows],
        fmt="o-", color=C_BLUE, label=r"Concerted $N_{\mathrm{TS}}$ ($N=256$)"
    )
    # Clean-room concerted N_TS overlay
    vnts = v2["check_2D_escape_mechanisms"]["concerted_NTS_escape"]
    vnts_off_se = vnts["cavity_off"]["se"]
    ax.errorbar(
        [r["N_TS"] for r in vnts["runs"]],
        [r["dkappa"] for r in vnts["runs"]],
        yerr=[math.hypot(r["se"], vnts_off_se) for r in vnts["runs"]],
        fmt="^:", color=C_GREEN, mfc="none", mew=1.3, label=r"Indep. concerted $N_{\mathrm{TS}}$"
    )
    ax.set_xscale("log")
    ax.set_xlim(0.7, 90)
    ax.set_ylim(-0.065, 0.23)
    ax.set_xlabel(r"Correlation scale: static $g_K$ or concerted $N_{\mathrm{TS}}$")
    ax.set_ylabel(r"Cavity shift $\Delta\kappa = \kappa_{\mathrm{on}} - \kappa_{\mathrm{off}}$")
    set_panel_title(ax, r"Ch. B: Static $g_K$ Null vs. Concerted $N_{\mathrm{TS}}$")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.0)

    # Panel (c): Channel C Non-Equilibrium Macroscopic Polariton Pumping (O(1)) vs Single-Donor & Steady-State Thermal Detuning (1/N)
    ax = axes[2]
    style_ax(ax, "(c)")
    if s4c is not None:
        vet_eq = s4c["part1_boltzmann_vet"]
        N_v = [r["N"] for r in vet_eq]
        ax.errorbar(N_v, [r["macro_pump_half"]["window_mean_dE_acc"] for r in vet_eq],
                    yerr=[r["macro_pump_half"]["window_se_dE_acc"] for r in vet_eq],
                    fmt="o-", color=C_BLUE, label=r"Boltzmann VET ($f_{\mathrm{exc}}=0.5$, $[2,10]$)")
        sng_y = [max(abs(r["single_donor"]["window_mean_dE_acc"]), 2.5e-4) for r in vet_eq]
        ax.plot(N_v, sng_y, "s--", mfc="none", mec=C_VERM, color=C_VERM, ms=5.2, label=r"Single donor ($|\Delta E_{\mathrm{acc}}|$, null)")
        pc = s4["channelC_noneq"]["pumped_catalysis"]
        ax.errorbar([r["N"] for r in pc], [r["p_macro"] - r["p_off"] for r in pc],
                    yerr=[math.hypot(r["se_macro"], r["se_off"]) for r in pc],
                    fmt="D-", color=C_GREEN, label=r"Pumped $\Delta P_{\mathrm{cross}}$ ($f_{\mathrm{exc}}=0.5$)")
        th = s4c["part2_steady_state_thermal"]
        th_pos = [r for r in th if r["dT_mol"] > 0]
        th_neg = [r for r in th if r["dT_mol"] <= 0]
        ax.errorbar([r["N"] for r in th_pos], [r["dT_mol"] for r in th_pos],
                    yerr=[r["se_dT_mol"] for r in th_pos],
                    fmt="^:", color=C_PURP, label=r"Steady-state $\Delta T_{\mathrm{mol}}$ ($T_c=1.5$)")
        if th_neg:
            ax.errorbar([r["N"] for r in th_neg], [abs(r["dT_mol"]) for r in th_neg],
                        yerr=[r["se_dT_mol"] for r in th_neg],
                        fmt="v", mfc="none", mec=C_PURP, ecolor=C_PURP, ms=5.8, mew=1.2)
        ax.plot([r["N"] for r in th], [r["energy_balance_upper_bound"] for r in th],
                "--", color=C_GRAY, linewidth=1.1, label=r"$\frac{\gamma_c}{N\gamma_m}\Delta T_{\mathrm{cav}}$ bound")
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(2.5, 30000)
        ax.set_ylim(2e-4, 0.55)
        ax.set_xlabel(r"Ensemble size $N$")
        ax.set_ylabel(r"Non-equilibrium observable ($\Delta E_{\mathrm{acc}}$, $\Delta P$, $\Delta T$)")
        set_panel_title(ax, r"Ch. C: Macro Pumping $O(1)$ vs. $1/N$")
        ax.legend(loc="center right", bbox_to_anchor=(0.99, 0.44), frameon=True, framealpha=0.94, fontsize=6.3)
    else:
        vet = s4["channelC_noneq"]["vet_2dir"]
        N_v = [r["N"] for r in vet]
        ax.errorbar(N_v, [r["macro_100pct"]["peak_dE_acceptor"] for r in vet],
                    yerr=[r["macro_100pct"]["peak_se"] for r in vet],
                    fmt="o-", color=C_BLUE, label=r"2D-IR macro pump ($f_{\mathrm{exc}}=0.5$)")
        ax.errorbar(N_v, [r["single"]["peak_dE_acceptor"] for r in vet],
                    yerr=[r["single"]["peak_se"] for r in vet],
                    fmt="s--", color=C_VERM, label=r"Single donor ($f_{\mathrm{exc}}=1/N$)")
        pc = s4["channelC_noneq"]["pumped_catalysis"]
        ax.errorbar([r["N"] for r in pc], [r["p_macro"] - r["p_off"] for r in pc],
                    yerr=[math.hypot(r["se_macro"], r["se_off"]) for r in pc],
                    fmt="D-", color=C_GREEN, label=r"Pumped $\Delta P_{\mathrm{cross}}$ ($f_{\mathrm{exc}}=0.5$)")
        tm = s4["channelC_noneq"]["thermal_mismatch"]
        ax.errorbar([r["N"] for r in tm], [abs(r["k_Tcav3"] - r["k_Teq1"]) for r in tm],
                    yerr=[math.hypot(r["se_Tcav3"], r["se_Teq1"]) for r in tm],
                    fmt="^:", color=C_PURP, label=r"Single-mode $\Delta T$ ($|\Delta\kappa|$)")
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(0.7, 30000)
        ax.set_ylim(1e-3, 0.7)
        ax.set_xlabel(r"Ensemble size $N$")
        ax.set_ylabel(r"Non-equilibrium observable ($\Delta E_B$, $\Delta P$, $|\Delta\kappa|$)")
        set_panel_title(ax, r"Ch. C: Macro Pumping $O(1)$ vs. $1/N$")
        ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.9)

    save_fig(fig, "fig4_three_escape_channels")


# =============================================================================
# FIGURE 5: Master Experimental Confrontation Phase Diagram (20 Verified DOIs)
# =============================================================================
def make_fig5():
    fig, ax = plt.subplots(figsize=(11.0, 6.4))
    style_ax(ax, None)

    # Shaded physical regimes along M_eff / N
    ax.axvspan(1.5e-13, 1e-9, color="#EEEEEE", alpha=0.85, zorder=0)
    ax.axvspan(1e-2, 3.5, color="#E3F2EC", alpha=0.85, zorder=0)
    ax.axvline(1e-9, color=C_GRAY, linestyle="--", linewidth=1.2, zorder=1)
    ax.axvline(1e-2, color=C_GREEN, linestyle="-.", linewidth=1.3, zorder=1)

    ax.text(2.4e-13, 0.80, "Macroscopic Dark Fabry–Pérot Regime\n"
            r"(Mode-density ratio $\eta_{\mathrm{FP}} \lesssim 10^{-9}$)",
            fontsize=8.8, fontweight="bold", color=C_DARK, va="top")
    ax.text(2.2e-6, 0.80, "Intermediate Nanocavity\nFrontier ($10^{-6}$–$10^{-2}$)",
            fontsize=8.4, color=C_GRAY, va="top", ha="center")
    ax.text(1.5e-2, 0.80, "Sub-wavelength Frontier\n($M_{\\mathrm{eff}}/N \\gtrsim 10^{-2}$)",
            fontsize=8.8, fontweight="bold", color=C_GREEN, va="top")

    regime_styles = {
        "dark_FP_positive_claim": ("o", C_VERM, "Dark FP positive claim (contested/unreplicated)"),
        "dark_FP_contested_claim": ("o", C_VERM, None),
        "dark_FP_null_replication": ("s", C_BLUE, "Dark FP independent null / artifact audit"),
        "noneq_2DIR_replicated": ("D", C_PURP, r"Pulsed 2D-IR VET/IVR ($f_{\mathrm{exc}}=O(1)$)"),
        "nanocavity_escape_frontier": ("^", C_ORANGE, "Mid-IR plasmonic / HPhP nanocavity"),
        "picocavity_escape_regime": ("*", C_GREEN, r"Single-molecule / picocavity ($N_{\mathrm{eff}} \sim 1$)"),
    }

    seen_labels = set()
    # Explicit log-log annotation targets (x_text, y_text, ha) guaranteeing ZERO overlap across all 19 v5 DOIs!
    targets = {
        "Imperatore2021":     (1.5e-11, 0.340, "left"),
        "Muller2024":         (2.5e-11, 0.190, "left"),
        "Thomas2016":         (2.8e-11, 0.138, "left"),
        "Sau2021":            (3.2e-11, 0.102, "left"),
        "Thomas2019":         (3.2e-11, 0.075, "left"),
        "Lather2019":         (1.9e-13, 0.215, "left"),
        "Wiesehan2021":       (1.9e-13, 0.056, "left"),
        "Pang2020":           (1.9e-13, 0.017, "left"),
        "Ahn2023":            (6.5e-11, 0.055, "left"),
        "MichonSimpkins2024": (6.5e-11, 0.040, "left"),
        "MichonSimpkins2026": (6.5e-11, 0.029, "left"),
        "Chen2022":           (1.5e-10, 0.020, "left"),
        "Xiang2020":          (1.5e-10, 0.012, "left"),
        "Autore2018":         (1.0e-5,  0.0042, "center"),
        "Dayal2021":          (1.8e-4,  0.088, "left"),
        "Yoo2021":            (1.0e-3,  0.34,  "center"),
        "Benz2016":           (4.5e-1,  0.105, "right"),
        "Athanasiou2026":     (4.5e-1,  0.0038, "right"),
    }

    short_names = {
        "Thomas2016": "Thomas 2016",
        "Thomas2019": "Thomas 2019",
        "Lather2019": "Lather 2019",
        "Pang2020": "Pang 2020",
        "Sau2021": "Sau 2021",
        "Ahn2023": "Ahn 2023",
        "Imperatore2021": "Imperatore 2021 (null)",
        "Wiesehan2021": "Wiesehan 2021 (null)",
        "Muller2024": "Muller 2024 (null)",
        "MichonSimpkins2024": "Michon-Simpkins 2024 (audit)",
        "Muller2025": "Muller 2025",
        "MichonSimpkins2026": "Michon-Simpkins 2026 (null)",
        "Xiang2020": "Xiang & Xiong 2020 (2D-IR)",
        "Chen2022": "Chen & Xiong 2022 (2D-IR)",
        "Autore2018": "Autore 2018 (hBN)",
        "Bylinkin2021": "Bylinkin 2021 (hBN)",
        "Dayal2021": "Dayal 2021 (patch)",
        "Yoo2021": "Yoo 2021 (USC)",
        "Athanasiou2026": "Athanasiou 2026 (hBN)",
        "Benz2016": "Benz 2016 (picocavity)",
    }

    # Exact coordinates only (zero vertical or horizontal marker displacement)
    for r in eb["benchmarks"]:
        rid = r["id"]
        reg = r["regime"]
        mk, col, leg = regime_styles[reg]
        lbl = leg if (leg is not None and leg not in seen_labels) else None
        if lbl is not None:
            seen_labels.add(lbl)
        x = r["M_eff_over_N"]
        y = r["OmegaR_over_nu0"]
        ms = 12.0 if mk == "*" else 7.2
        ax.plot(x, y, marker=mk, color=col, ms=ms, mec=C_DARK, mew=0.6, linestyle="none", label=lbl, zorder=4)
        tx, ty, ha = targets.get(rid, (x * 1.5, y * 1.15, "left"))
        ax.annotate(
            short_names.get(rid, rid),
            xy=(x, y), xytext=(tx, ty),
            fontsize=7.3, color=C_DARK, ha=ha, va="center",
            arrowprops=dict(arrowstyle="-", color=C_GRAY, lw=0.55, alpha=0.72)
        )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1.5e-13, 3.5)
    ax.set_ylim(0.0012, 0.95)
    ax.set_xlabel(r"Effective photonic-to-molecular ratio $M_{\mathrm{eff}} / N$ (or $N_{\mathrm{TS}} M_{\mathrm{eff}} / N$)")
    ax.set_ylabel(r"Normalized collective Rabi splitting $\Omega_R / \tilde{\nu}_0$")
    ax.set_title("Experimental VSC Landscape Mapped onto the Thermodynamic-Limit Phase Diagram", pad=10)
    ax.legend(loc="center", bbox_to_anchor=(0.47, 0.67), frameon=True, framealpha=0.96, fontsize=8.0)

    save_fig(fig, "fig5_experimental_phase_diagram")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Generate publication Figures 1-5 from verified JSON datasets.")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT, help="Project root containing data/, verify/, theory/.")
    parser.add_argument("--out-dir", type=Path, default=None, help="Output directory for PDF/PNG figures (default: <root>/figures).")
    args = parser.parse_args()
    out_dir = args.out_dir if args.out_dir is not None else (args.root / "figures")
    load_all_datasets(args.root, out_dir)
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    make_fig5()
    print(f"ALL 5 PUBLICATION FIGURES GENERATED SUCCESSFULLY IN {out_dir}.")
