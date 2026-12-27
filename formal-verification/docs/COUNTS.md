# Counting conventions

All figures were reproduced from the Lean environment by `audit/AuditAll331.lean` (selects constants with `isTheorem` and not `isInternal` whose name starts with `FV001`…`FV006`, each once).

| Quantity | Value | Note |
|---|---|---|
| theorem-kind declarations | 331 | FV001 62, FV002 87, FV003 70, FV004 18, FV005 61, FV006 33 |
| hand-written (`user-authored`) | 292 | includes 2 smoke tests in `FV001/Smoke` |
| substantive hand-written theorems/lemmas | 290 | 292 − 2 |
| compiler-generated equation/congruence lemmas | 39 | suffixes `.eq_N`, `.eq_def`, `.congr_simp`, `.congr_eq_N` |
| definitions (`def`) | 65 | listed separately, not in the 331 |
| theorem-level dependency edges | 308 | `audit/theorem_dependency_edges.tsv`: direct uses of one registered theorem by another |
| axiom audit coverage | 331 / 331 | |

The number 308 for dependency edges is unrelated to an older, non-reproduced figure of 308 theorems; only the 331 recount is reproducible.
331 is not "331 manuscript theorems" and does not measure the fraction of the manuscript that is verified.
