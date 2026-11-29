# DUFT v5.4 — reproduction and verification package

Code, regression tests, validated-enclosure records and a reproduction runner for the paper
*"Damped Hamiltonian gauge dynamics on compact manifolds: slip-corrected strong-damping bounds, optimality of the error order and inertial barrier crossing versus settlement, with an SU(3) lattice application"* (author: Hazime Sendo, ORCID 0009-0007-3285-0308; independent researcher).
This subtree is **additive**: the earlier content of the repository (`src/`, `scripts/`, `validation/`, tags v1.0.0 and v1.0.1) is unchanged.

## What this package contains / does not contain
- `code/` numerical scripts and the pytest suite (16 tests); `results/` stored results of a full reference run; `data/` the 18-point enclosure table (CSV); `reproduction/` fixed-input runner, comparison/acceptance code, abnormal-case tests, Colab notebook; `environment/` pinned versions; `docs/` reproduction, verification status, fixed-input notes. `SHA256SUMS` lists every file of this subtree except itself.
- The manuscript text and figures are **not** included in this release (publisher-rights check pending; see `manuscript/README_MANUSCRIPT_NOT_INCLUDED.md`).

## Main mathematical results (scope and limits)
- Strong-damping limit of the damped geodesic–gradient system q̇=p, D_t p=−∇V−γp on closed manifolds with a slip correction (error order γ⁻² instead of γ⁻¹), an optimality statement for the order, and a barrier-crossing versus settlement analysis; an SU(3) lattice application with the Gauss-law momentum map.
- **Computer-assisted result:** for V=(q²−1)²/4, (q0,p0)=(−1/5, 3/2), the right-well settling set has **at least nine connected components and is not an interval**. It rests on validated enclosures (python-flint ball arithmetic, 400 bit, Taylor order 24, step 1/40, Lohner QR wrapping) at 18 friction values; sides alternate left/right and the final side is right (9 right points).
- Not claimed: exactly nine components; the structure between the 18 points; infinitely many settling boundaries; the asymptotic harmonic law (heuristic). A 4000-point scan with 17 observed switches is a numerical observation only.
- Not a formal-proof-assistant result (no Lean/Coq proof). The analytic proofs in the paper await independent mathematical checking. See `docs/VERIFICATION_STATUS.md` for what has and has not been verified, and by whom.

## Install
```
python3 -m venv .venv && . .venv/bin/activate
pip install -r duft_v5_4/environment/requirements.txt
```
Reference environment: Python 3.13.18; exact versions in `environment/requirements.txt`. Other Python versions may work but are not part of the reference record (a Google Colab execution of the A-006 package layout is documented in `results/colab_a006_evidence/`; it is a same-code, other-environment run).

## Reproduce (run from the repository root; the output directory must be NEW and OUTSIDE the repository)
| goal | command | time |
|---|---|---|
| everything below in one run (fixed gamma, ODE + pytest) | `python3 duft_v5_4/reproduction/run_reproduction.py --root duft_v5_4 --out ../duft_repro_out --ode run --pytest run` | ~6 min |
| 18-point validated enclosures from the **fixed** gamma input only | `... --ode run --pytest skip` | ~5 min |
| pytest (16 tests) only | `... --ode skip --pytest run` | ~20 s |
| audit of the stored reference record (not a new computation) | `... --ode stored --pytest skip` | seconds |
| original regression of the earlier pipeline (gamma regenerated; fast: ~2 min, full: ~20 min) | `bash duft_v5_4/code/scripts/run_all.sh <new output dir> [full]` | |
`run_reproduction.py` writes `integrated_verdict.json` (PASS only if every requested component was newly executed and passed; skipped parts give PARTIAL), the environment, command lines, run ID, timings, exit codes, stdout/stderr and a SHA-256 list of the outputs.
**Fixed input:** the 18 gamma values are stored as binary64 hex and as exact rationals in `reproduction/fixed_gamma_input.json`; they are checked against the stored reference before any run. Regenerating gamma by the original bisection (`run_all.sh full`) can differ in the last bits between environments (see `docs/FIXED_INPUT.md`); the strict acceptance uses the fixed values.
**Google Colab:** open `duft_v5_4/reproduction/DUFT_Colab_Reproduction.ipynb`, set `REF` to the release tag, run all cells; an evidence ZIP is downloaded.

## Reading the results
Acceptance (new ODE run, all required): fresh output; 18 gamma identical to the reference (exact); recorded side = certain sign of q_ball at all 18 points; gamma_hex = gamma_exact (exact rational); strictly positive energy margin 1/4 − H_upper at every point; sides alternate; 9 right points; non-negative radii; all five audit flags true (`pass_all_18`, `pass_robustness_same_sides`, `pass_soundness`, `pass_independent_agrees_where_certified`, `pass_nine_components`). The reported minimum energy margin 1.5056204276120389×10⁻⁵ is a reference value, not a pass criterion. pytest: exit code 0 and 16 passed.

## Citation and license
Cite the archived release by its **Version DOI** https://doi.org/10.5281/zenodo.24641515 (reproduction results). The **Concept DOI** https://doi.org/10.5281/zenodo.24096164 identifies all versions and always resolves to the latest one; use it only to refer to the software lineage.
Licenses (scope): source code (code/, reproduction/, tests) under Apache-2.0 (`LICENSE`); original research data, numerical results and verification records (data/, results/, including the stored enclosure records and the Colab execution evidence) under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/ ; see `LICENSE-DATA_NOTICE.txt` at the repository root. The manuscript is not part of this subtree or repository and no manuscript licence is granted here. (The release ZIP of v2.0.0 still contains the earlier sentence that the data licence was to be confirmed; this notice supersedes it.)
