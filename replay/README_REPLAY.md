# Self-Contained Replay Archive (v1)

## Software Environment
- Python: 3.12.3 (all verification scripts tested under `python3 -B -O`, zero bare `assert`s)
- NumPy: 1.26.4
- Matplotlib: 3.6.3
- GPU scripts (`code/*.py` and `verify/cleanroom_verify_part2_quantum_rpcmd_and_escape.py`): PyTorch 2.x (`torch.float64`, CUDA 12.x on NVIDIA L4/A100 GPUs). Primary `code/*.py` scripts emit JSON between `JSON_RESULT_BEGIN` and `JSON_RESULT_END`; `verify/cleanroom_verify_part2_quantum_rpcmd_and_escape.py` emits JSON between `===PART2_JSON_START===` and `===PART2_JSON_END===`.
- Independent CPU verification scripts (`verify/cleanroom_verify_part1*.py`): pure NumPy with `ProcessPoolExecutor` (note worker count sets chunk sizes and deterministic per-chunk seeds):
  - `part1_classical_mfpt_hygiene.json`: symplectic hygiene, classical PMF invariance, GH window $t\in[4,6]$, ED window $t\in[12,16]$, censored hazard $T_{\max}=250$ ($4{,}800$ trajectories/condition, `workers=191`).
  - `part1b_orthogonal_fp_modes.json`: $(N=256, M=64)$ orthogonal 2D plane-wave / Hadamard vs uniform ($t\in[12,16]$, $6{,}400$ trajectory pairs, 801 sampled steps, `workers=191`).
  - `part1c_matched_time_ed.json`: matched-time $t=40$ ED ($\Delta t=0.01, 0.005$, $8{,}192$ trajectory pairs, `workers=190`).
  - `part1d_precision_baselines.json`: precision ED ($t=20,30,40,60$, $32{,}768$ trajectory pairs) and exact $t=6.0$ GH ($16{,}384$ trajectory pairs, `workers=191`).

## Exact Read-Only Replay Sequence
Run all commands from this archive root (`replay/`) with zero mutations to frozen files:

1. **Verify frozen checksums:**
   ```bash
   sha256sum -c SHA256SUMS
   ```

2. **Verify representative numerical benchmark cases of the analytic identities, matrix-accretivity PGH bounds, degenerate & dispersive Hadamard screening ratios, and 3D Fabry-Perot lattice sums (~1 s):**
   ```bash
   python3 -B -O theory/verify_analytic_bounds.py --check-only
   ```

3. **Verify automated manuscript-to-JSON consistency (quantum slopes, all four M/N chi^2 values, and independent 18/18 + all-orders recalculation, <0.2 s):**
   ```bash
   python3 -B -O theory/verify_manuscript_consistency.py --root .
   ```

4. **Regenerate all 5 publication figures into an isolated temporary directory:**
   ```bash
   python3 -B -O figures/make_publication_figures.py --root . --out-dir /tmp/replay_figs_v1
   ```

5. **Confirm archive immutability post-replay:**
   ```bash
   sha256sum -c SHA256SUMS
   ```

## Full Simulation Replay Commands (Optional GPU / Multi-Core; Write Outputs Outside Frozen Archive)
- Primary GPU suites (`torch.float64`): `python3 code/<suite>.py` (extract JSON between `JSON_RESULT_BEGIN` / `JSON_RESULT_END` into `/tmp/<suite>.json`).
- Independent CPU suites (exact original worker counts):
  - `python3 verify/cleanroom_verify_part1_classical_mfpt_hygiene.py --workers 191 --out /tmp/part1_replay.json`
  - `python3 verify/cleanroom_verify_part1b_orthogonal_fp_modes.py --workers 191 --out /tmp/part1b_replay.json`
  - `python3 verify/cleanroom_verify_part1c_matched_time_ed.py --workers 190 --out /tmp/part1c_replay.json`
  - `python3 verify/cleanroom_verify_part1d_precision_baselines.py --workers 191 --out /tmp/part1d_replay.json`
- Independent quantum/escape GPU suite: `python3 verify/cleanroom_verify_part2_quantum_rpcmd_and_escape.py` (extract JSON between `===PART2_JSON_START===` / `===PART2_JSON_END===` from stdout into `/tmp/part2_replay.json`).
