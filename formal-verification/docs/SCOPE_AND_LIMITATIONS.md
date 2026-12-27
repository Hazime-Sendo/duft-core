# Scope, assumptions and limitations of the formalization

## Vocabulary (never mixed in this repository)
- **Complete formal verification** of the manuscript: *not provided*.
- **FORMALIZED-EXACT** (the Lean statement matches the manuscript statement): **0 propositions**.
- **Conditional formal proof (COND)**: the Lean theorem holds under hypotheses that are stated in Lean but absent from, or only implicit in, the manuscript statement.
- **Partial formal proof (PART)**: only a component (a special case, an inequality, one direction) is proved.
- **Analytic proof** (hand proof in the manuscript) and **numerical verification** (separate numerical assets) are different kinds of evidence and are not counted here.
- **Unformalized**: stated explicitly per proposition below.

## Axiom audit
All 331 theorem-kind declarations were audited with `collectAxioms`. Counts: 317 use `{propext, Classical.choice, Quot.sound}`, 2 use `{propext, Quot.sound}`, 9 use `{propext}`, 3 use none. `sorryAx`: 0. User-introduced axioms: 0. Standard axioms are distinguished from user axioms and `sorryAx` in `audit/axiom_audit_331.tsv`.

## Per-proposition scope (summary; details in MANUSCRIPT_CORRESPONDENCE.md)
| ID | Level | What the Lean assets cover | Main limitation |
|---|---|---|---|
| R2 | COND | reachable range, extremal controls, feedback form | requires `γmin ≤ c/2`; without it the admissible set is empty (proved in Lean) |
| M1 | COND | two-kick telescoping closed form in Banach-algebra form | periodic Gauss-closure condition is a hypothesis; construction of the matrix B for concrete parameters not formalized |
| I1 | PART | closed form is an upper bound on the class distance; equality under the NonWrap domain | applies on the NonWrap domain only; necessity direction near θ = 0 is not fully formalized |
| I3 | PART/COND | class-function invariance under the stated symmetries | — |
| R1 | COND | abstract normed-space level chain for local optimality | existence-only radius; smoothness on the ball is a hypothesis |
| M2 | PART | flat-Cartan bound κ ≤ 4Dβ/3 | general bound not formalized |
| G3 | PART/COND | kernel and symbol computations for the regular uniform Cartan case | Betti-number input and real/complex counting basis not separately proved |
| G2 | conditional (abstract skeleton only) | conditional implication skeleton in an abstract Banach setting | **not certified**; steps B2, B4, B5 not formalized; B0, B1, B3 partial |
| I2, G1, S1, S2, other parts of the manuscript | out of scope | — | not evaluated here |

## Not formalized (inherited open items)
Hadamard-chart / Lyapunov-matrix-equation steps, all higher variations, nonlinear derivation of the Lyapunov inequality, orbit confinement and continuation, existence of the normal slice and the dimension count `8N+6` for the concrete lattice, operator-level linearization spectrum, explicit constants in R1, and the SU(3) instance facts that rely on a Mathlib gap (e.g. `det exp = exp tr` in the needed form).

## Verification limits
1. **Cache-assisted build only.** The build used prebuilt Mathlib packages; a from-source rebuild of all dependencies was not performed (status: NOT RUN).
2. **No independent human review** of the formal statements. Lean checks that proofs are correct for the *stated* theorems; whether a stated theorem faithfully captures an intended manuscript statement is a separate human judgement documented in the correspondence table.
3. **Mathlib duplication** (whether some lemmas now exist in Mathlib) was not checked.
4. Mathlib `v4.37.1` is pinned; behaviour with other versions is not claimed.

## Relation to the manuscript corrections
The statement-level corrections identified during the formal audit (non-empty admissible control set for R2; periodic Gauss closure for M1; NonWrap domain and the applicability of the constant C for I1; signed singular roots and the dimension count for G3; conditional status of G2) are consistent with the Lean statements. The differences between the existing formal proofs and the corrected manuscript are listed, not closed, in this release; closing them is not claimed.
