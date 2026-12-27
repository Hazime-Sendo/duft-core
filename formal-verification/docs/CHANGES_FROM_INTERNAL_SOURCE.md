# Changes between the internal working source and this public copy

Lean semantics are unchanged. Five `.lean` files had comment text edited to remove references to internal working documents (internal labels and one reference to an unrelated model name):

| File | Change (comment only) |
|---|---|
| `FV003/FlatLattice.lean` | removed a pointer to an internal table and an unrelated model name |
| `FV003/MatrixInstance.lean` | "see report" → "see the scope document" |
| `FV003/ResourceQuotient.lean` | removed an internal label |
| `FV004/R1Core.lean` | removed two internal labels |
| `FV005/Lattice.lean` | removed an internal label |

Evidence of unchanged mathematical content: after the edit, the full axiom audit was regenerated in a fresh directory. The regenerated table (331 rows: declaration name, kernel type hash, axiom set) is identical to the audit of the internal source (`audit/axiom_audit_331.tsv`). All other `.lean` files, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte-identical to the internal source.

Not included in this public copy: internal specifications, internal ledgers, working instructions and inter-assistant records.
