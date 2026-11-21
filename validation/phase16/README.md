# validation/phase16 — verification scripts for a damped-Hamiltonian analysis of DUFT

Scripts and reference results that check, numerically, statements about the damped Hamiltonian system underlying DUFT
(conservative limit, dissipative relaxation, static set, strong-damping limit, and the lattice Gauss law). **Nothing outside
`validation/phase16/` is modified**; the existing code, data and results of this repository (tag `v1.0.1`) are untouched.
This directory is added next to them.

## What is checked
System: `q' = p`, `p' = -grad V(q) - gamma p`, `H = |p|^2/2 + V`; on the lattice `U' = iEU`, `E' = -F(U) - gamma E`.

| Script | Checks | Corresponding statement | Status of the statement |
|---|---|---|---|
| `p14_threeregimes_checks.py` | energy balance, Jacobian determinant and singular-value pairing (conformal symplecticity), saddle eigenvalues, zero-eigenvalue examples (`q^4/4`, `q^3/3`, `-q^4/4`, line of equilibria) | Energy balance; conformal symplecticity (known result); static set; zero-eigenvalue examples | proved (hypotheses in the paper); numerics = illustration |
| `p14_overdamped.py` | strong-damping error vs gamma on `[0,S]`, slopes, naive vs kappa bound, strong-convexity bound; potentials A, B, C | Strong-damping bound; strong convexity | proved for R^n; constants **estimated on a grid (not certified)** |
| `p14_slip_bound.py` | slip identity `d(q+p/gamma)/dt = -grad V(q)/gamma`, slip-shifted error `O(gamma^-2)` | Initial layer; slip-shifted variable | proved; numerics consistency check |
| `p15_tikhonov_scaling.py` | `p0 = v0/gamma` gives position error `O(gamma^-2)` | Initial-velocity scaling | derived from the bound; numerics confirm |
| `p16_layer_start.py` | layer-exit time, `|w| <= e^{-gamma^2 s/2} w0 + 2 Theta gamma^-2`, momentum residual, local slopes (model D) | Layer-exit time; error-order table | derived; numerics are pre-asymptotic (4 values of gamma) |
| `p14_gauss_audit.py` | lattice Gauss operator, Noether identity, `G' = -gamma G`, discrete Strang law (exact exponential vs Euler vs implicit damping), energy balance, horizontality, Gauss-surface invariance (SU(3), 2+1D, N=6) | Gauss law under friction; discrete Gauss law; invariance vs horizontality | **proved on the lattice**; numerics verify |
| `p14_su3_consistency.py` | at `gamma = 0` the damped Strang step equals the repository's conservative leapfrog **bitwise** (N=6, 8, 16); Gauss conservation | equivalence with the conservative dynamics at `gamma = 0` | numerical identity check |

**Not proved and not tested here:** the strong-damping theorem on the compact SU(3) group manifold (gauge zero modes, curvature) — only a formal picture;
the reduced-space version of conformal symplecticity; convergence to a single static solution (needs a KL-type hypothesis); certified (interval-arithmetic)
constants. The lattice strong-damping and static regimes are **not** tested numerically. Numerics are minimal models (2D potentials; N=6 lattice, one background seed),
not evidence for any physical claim.

## Environment and reproduction
Python 3.13.18 (Linux x86_64), numpy 2.5.3, scipy 1.18.1 (`requirements.txt`; matplotlib not needed). The lattice scripts import `src/gauge_su3.py`
and `src/gauge_su3_fast.py` of this repository read-only (repo root is found relative to the script location).

```bash
# the output directory is a REQUIRED argument and must be outside the repository
sh validation/phase16/scripts/run_all.sh /path/to/output_dir      # e.g. /tmp/duft_phase16_out
```
Total run time about 30 s on one CPU core. Called without an argument, or with a directory inside the repository, `run_all.sh` stops with an error and writes nothing. `run_all.sh` runs the scripts in the required order (`p14_slip_bound.py` reads the result of `p14_overdamped.py`),
writes `*_results.json` and `*.log` into the output directory, and finishes with `compare_to_reference.py`, which compares every JSON with
`reference_results/` (relative tolerance 1e-6, absolute 1e-12; booleans/strings exactly) and exits non-zero on mismatch.

Inputs and seeds are inside the scripts (no external data): lattice backgrounds `default_rng(seed)` with seeds 7 (N=6, amplitude 0.3), 5 (random-links test), `[7,11]` (Gauss-satisfying initial E),
(0.05, N=8, seed 42), (0.3, N=16, seed 42) for the `gamma=0` identity; dt = 0.01 unless scanned. ODE solvers: DOP853/LSODA/RK45 with the tolerances written in each script.

Expected headline values (full numbers in `reference_results/`, which are authoritative): position-error slopes vs gamma `-1.998` (A, p0=0), `-0.988` (A, p0 fixed),
`-1.998` (slip-shifted); B: `-2.000 / -0.992 / -2.011`; `p0 = v0/gamma`: `-1.998`; exact-exponential Strang Gauss ratio `1 +- 2.4e-9`; `gamma=0` damped step bitwise equal to leapfrog;
`p16_layer_start.py` local slopes of the momentum residual `-2.35, -2.77, -2.93` (approaching -3).

## History
`reference_results/` holds the results as produced in earlier verification runs. The block `zero_eig_v2` of `p14_threeregimes_checks.py` was run
interactively earlier and re-created for this publication; it reproduces all eight stored entries exactly.
`checksums/SHA256SUMS.txt` lists the SHA-256 of every file in this directory (verify with `cd validation/phase16 && sha256sum -c checksums/SHA256SUMS.txt`).
