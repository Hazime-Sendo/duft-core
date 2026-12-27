# DUFT–DMRM: Lean 4 Formal Verification Assets

Author: Hazime Sendo (Independent Researcher, ORCID 0009-0007-3285-0308)

This repository provides Lean 4 formal verification assets developed in connection with the DUFT–DMRM research program. The assets include formalized mathematical lemmas, conditional results, partial theorem correspondences, dependency records, and axiom audits.

These assets do not constitute a complete formal verification of the associated manuscript. The precise scope, assumptions, and limitations of the formalized results are documented in the accompanying verification records (`docs/SCOPE_AND_LIMITATIONS.md`, `docs/MANUSCRIPT_CORRESPONDENCE.md`).

## What is here

| Item | Value |
|---|---|
| Lean theorem-kind declarations (six module families FV001–FV006) | 331 |
| of which hand-written | 292 (290 substantive theorems/lemmas + 2 smoke tests) |
| of which compiler-generated equation/congruence lemmas | 39 |
| Axiom audit | 331 / 331 declarations audited |
| Dependence on `sorryAx` | 0 |
| Dependence on user-introduced axioms | 0 |
| Standard axioms used | `propext`, `Classical.choice`, `Quot.sound` only |
| Manuscript propositions with a conditional or partial Lean counterpart | 8 (R2, M1, I1, I3, R1, M2, G3, G2) |
| Manuscript propositions certified as an exact formalization (FORMALIZED-EXACT) | **0** |
| Theorem-level dependency edges recorded | 308 |

"331" is a count of Lean declarations, not a count of manuscript theorems. See `docs/COUNTS.md`.

Mathematical areas covered by selected structures: noncommutative algebra, real analysis, optimal control, nonlinear analysis, differential geometry, asymptotic analysis.

## Layout (this folder is the Lean project root)

- `FV001/ … FV006/`, `FV00n.lean` — Lean sources (cumulative project; later parts import earlier ones where indicated in `docs/MODULES.md`).
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — pinned environment (Lean 4.37.1, Mathlib v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- `audit/` — declaration ledger, axiom audit, theorem dependency edges, the audit script.
- `examples/reuse/` — three reuse examples (successful build); `examples/negative_control/` — a deliberately wrong claim that **must fail** (kept apart from the normal build).
- `docs/` — scope and limitations, manuscript correspondence, counts, modules, AI-use disclosure, changes relative to the internal source.
- `scripts/` — `build.sh`, `audit.sh`, `examples.sh`, `verify.sh`.
- `logs/` — build, audit and example logs from the verification run.
- `BUILD.md`, `CITATION.cff`, `LICENSE`, `LICENSE-DATA.md`, `NOTICE`, `SHA256SUMS`.

## Quick start

See `BUILD.md`. In short: install Lean via `elan`, run `lake exe cache get` (optional), `lake build`, then `bash scripts/audit.sh`, `bash scripts/examples.sh`, `bash scripts/verify.sh`.

## Relation to existing assets

This release complements the previously published DUFT–DMRM numerical verification and reproduction assets (Zenodo DOI 10.5281/zenodo.25652951; manuscript record 10.14293/PR2199.005240.v1). The numerical assets support numerical reproduction; the Lean assets here support independent inspection of selected analytic and algebraic steps. Neither replaces the other.

## What is *not* claimed

- No complete formal verification of the manuscript.
- Theorem G2 is not certified; only an abstract conditional skeleton is formalized.
- Several manuscript statements are formalized under extra hypotheses (listed in `docs/MANUSCRIPT_CORRESPONDENCE.md`).
- The formalization was produced with AI assistance and checked by the Lean kernel; it has not been independently reviewed by a human formal-methods expert (`docs/AI_USE_DISCLOSURE.md`).
- A from-scratch rebuild of all Mathlib dependencies was not performed (`docs/SCOPE_AND_LIMITATIONS.md`).

## Citation and license

See `CITATION.cff`. Lean source code: Apache-2.0 (`LICENSE`). Audit data, indices and documentation: CC BY 4.0 (`LICENSE-DATA.md`). Third-party assets (Mathlib, Batteries, Aesop, Qq, etc.) keep their own licenses and are not relicensed.
