# Build, audit and reuse instructions

Pinned environment: Lean `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). The exact dependency revisions are in `lake-manifest.json`.

## 1. Install Lean (once)
1. Install `elan` (https://github.com/leanprover/elan). 
2. In this folder, `elan` reads `lean-toolchain` and installs Lean 4.37.1 automatically on first use.

## 2. Build
```
cd formal-verification
lake exe cache get      # optional: downloads prebuilt Mathlib; saves time
lake build
```
Success: `Build completed successfully`. Warnings about "designed for use with the module system" are expected and harmless.

Two build modes are distinguished in the verification record:
- **cache-assisted build**: Mathlib and other dependencies come prebuilt (as above). This was the mode verified (see `logs/`).
- **from-source build** of all dependencies (`lake build` without cache): not run for this release; expect several hours.

## 3. Axiom audit
```
bash scripts/audit.sh
```
Regenerates `axiom_audit_regenerated.tsv` and compares it with `audit/axiom_audit_331.tsv`. Expected: 331 rows, identical; only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.

## 4. Reuse examples and negative control
```
bash scripts/examples.sh
```
- `examples/reuse/Ex1…Ex3` must compile (10 theorems; each prints its axiom list).
- `examples/negative_control/Ex0_negative_control_MUST_FAIL.lean` must **fail** to compile: it states a wrong claim that Lean must reject. A failure here is the expected, correct outcome.

## 5. Hash check
```
bash scripts/verify.sh      # runs: sha256sum -c SHA256SUMS
```
`SHA256SUMS` does not list itself.
