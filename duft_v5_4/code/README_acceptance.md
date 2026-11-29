# Acceptance items and how to run

Run: `bash scripts/run_all.sh <output directory outside any git repository> [fast|full]`
- `fast` (default, about 2 minutes) runs the lightweight items; `full` (about 20 minutes) additionally regenerates the 18 validated enclosures and the audit.
- `scripts/compare_acceptance.py` checks that every `pass_*` flag in the produced JSON files is true; the run ends with `ACCEPTANCE: PASS` or a non-zero exit code.
- The test suite `pytest tests` has 16 tests.

| ID | Item | Acceptance criterion (fixed in advance) | Script |
|---|---|---|---|
| A1 | S² layer estimate | \|w\| ≤ e^{-γt}\|w0\| + (M2 P/γ)(1-e^{-γt}) at all times | d_c3_sphere.py |
| A2 | S² orders | slope −1±0.15 without correction, −2±0.3 with slip correction; explicit bound ≥ measured | same, d_bound.py |
| A3 | SU(3) 3×3 lattice | gradient check 1e-6; slopes −1±0.25 / < −1.6; unitarity, Gauss law < 1e-7; bound ≥ measured | d_c3_su3.py |
| A4 | Wilson Hessian bound | sampled Hess/\|X\|² ≤ (8/3)β(D−1) (Hypothesis search) | pytest |
| A5 | Ball arithmetic (finite examples) | 200-bit upper endpoint ≤ (8/3)β(D−1); not a substitute for the analytic proof | d_flint_hess.py |
| A6 | Gauss law | G(t)=e^{-γt}G(0), including G(0)≠0; G(0)=0 preserved | pytest, d_c3_su3.py |
| A7 | C2 quadratic potential | closed-form residual < 1e-3; minimax error > 0.05 and stable in γ | d_c2.py |
| A8 | C2 nonlinear 1D | slope −1±0.15 without, −2±0.2 with correction | d_c2.py |
| A9 | Barrier crossing (1D) | no counterexample to the interval structure and the upper bound; several settling intervals detected | d_c11.py, pytest |
| A10 | Z3 | negation of (Σa_i)² ≤ 4Σa_i² is unsat | pytest |
| A11 | Proof steps along true orbits | left/right ≤ 1 for the checked steps | c_steps.py |
| A12 | Settling-set precision audit | stopping reached, tolerance-independent classification, switching points agree to 1e-7, Γ_settle ⊂ Γ_cross, several intervals | c_settle.py |
| A13 | C2 on S¹ (V=1−cos q) | slope −1±0.15 / −2±0.2 | c_c2_circle.py |
| A14 | Three-way split on S² | (a) −2±0.2 (b) −1±0.15 (c) −2±0.25; distance equals length | c002_c3_split.py |
| A15 | C2 expansion and lower bound | SymPy match; m=0.168897; two-point bound ≤ m; local-quadratic S¹ limit m·q0 | c002_c2_c11.py |
| A16 | Harmonic law (heuristic) | I=∫dE/A(E) printed; not used for a verdict | same |
| A17 | 18-point enclosure | all 18 certified, agree with numerics, ≥ 2 right-well components (observed 9) | c2_settle_certificate.py (c2_validated_ode.py) |
| A18 | Settling set on a 1/γ grid | 4000 points: 17 switches, 9 right intervals, kγ_k ≈ 0.344±0.01 | c_settle.py |
| A19 | S¹ comparison over all initial points | minimum over A ≥ m·q0 − 0.02 at γ=40,80,160 | v53_circle_scan.py |
| A20 | Harmonic-law checks | A(1/4)=4/3 (SymPy); energy loss per passage within 8% of γA(E) | v53_harmonic_check.py |
| A21 | Audit of the 18 enclosures | rerun at order 30 / 600 bit gives the same sides; reference solutions contained; independent interval code agrees where it certifies | v53_cert_audit.py |
| A22 | Stored-evidence re-check | exact γ equals its hexadecimal value; upper end of H < 1/4; sign of q certain; sides alternate; 9 right points | v53_evidence_check.py |

Verification level: every item is a self-check by the code authors in one environment (Linux, Python 3.13). A separate-environment rerun and an independent third-party check are not part of this package. Items A5 and A21 use a second method/implementation but by the same authors. Limits: random seeds, lattices and potentials are single examples, not scans; the theoretical bounds are valid but conservative.
