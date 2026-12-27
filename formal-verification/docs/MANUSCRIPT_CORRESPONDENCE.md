# Correspondence between Lean assets and manuscript propositions

Levels: COND = formalized under stated hypotheses; PART = a component only. **FORMALIZED-EXACT = 0 for every row.**
Module paths refer to this folder.

| ID | Manuscript proposition | Lean modules / key declarations | Extra hypotheses in Lean | Remaining gap | Level |
|---|---|---|---|---|---|
| R2 | Reachable range of the displacement factor F; three branches; `F_max = 1/γmin`; closed forms for `F_min`; `γmax = ∞` not attained | `FV002/R2Control, R2Extremal, R2Reach, R2Theorem` (79 hand-written theorems), `FV001/R2Real` | `γmin ≤ c/2` (used in Lean; the admissible set is empty otherwise: `FV002.reach_empty`) | the manuscript statement must carry the hypothesis | COND |
| M1 | Two-kick telescoping closed form | `FV003/TwoKickLattice, ResourceQuotient`, `FV001/TwoKick*` | Gauss closure `[X2, Q2] = 0` (periodic boundary) | closure is used in the proof only in the manuscript; construction of B for constructible parameters not formalized | COND |
| I1 | `d = 0` iff `kA kB (|kA|−|kB|) = 0` | `FV003`: `dQuot_le_nonwrap`, `nonwrap_of_dQuot_eq`, `dNonWrap` | NonWrap domain | closed form is an upper bound; equality needs NonWrap; necessity near θ = 0 (`d = Cθ² + O(θ⁴)`) not fully formalized | PART |
| I2 | No interior zeros | none | — | numerical evidence only (labelled numerical in the manuscript) | not formalized |
| I3 | `d(θ) = d(−θ) = d(π−θ)` | `FV003.I3_class_invariance` | — | — | PART/COND |
| R1 | Local optimality `κ₁ρ < √2 − 1` | `FV004/R1Core, R1Final, Taylor` (18 theorems), `FV006/R1Link` | smoothness on a ball; slip/selection hypotheses | radius existence only; remark on `√2−1` vs `1/2` | COND (abstract normed-space level) |
| M2 | `M2 ≤ 8β(D−1)/3` | `FV005/Wilson` | flat Cartan only: `κ ≤ 4Dβ/3` | general bound not formalized | PART |
| G3 | Kernel dimension `8N + 6 + 3|Φ_sing|`; Hessian spectrum | `FV005/Hessian, Lattice, Spectrum` (kernel, symbol, `lagrange_identity`, `tangent_eq_ker`) | regular uniform Cartan | Betti-number input; real vs complex counting; signed singular roots enter the count | PART/COND |
| G2 | Ambient C^∞ asymptotic phase map | `FV006` abstract skeleton (`G2_abstract_conditional`, `tower_smooth`, `FV006/Assembly, Damped, Exchange, Geometry, Terminal, Transverse`) | G3 dimension, normal slice, a-priori finiteness (B5) | B2, B4, B5 not formalized; B0, B1, B3 partial; **Theorem not certified** | conditional skeleton only |
| G1, S1, S2 | slip = terminal; selection | none | — | out of scope | — |
| Cross-instance links S1→I1, I1→R1, R1→R2 | stated in the manuscript as *not* theorems | `FV006/R1Link`, `FV003.lattice_to_R2` give partial algebraic links only | — | open by design | n/a |

## Differences between the existing formal proofs and the corrected manuscript statements
| Item | Difference | Closed in this release? |
|---|---|---|
| R2 | Lean requires `γmin ≤ c/2`; the earlier statement had it only in the `F_max` clause | No (not required) |
| M1 | periodic Gauss closure is a Lean hypothesis; earlier text had it only inside the proof | No |
| I1 | Lean proves equality only under NonWrap; the closed form is an upper bound in general | No |
| G3 | Lean covers the regular uniform Cartan case; signed singular roots and the counting basis need the table in the proof | No |
| G2 | Lean has the abstract conditional skeleton only | No |
