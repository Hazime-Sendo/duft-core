# reproduction/
- `run_reproduction.py` runner (see top-level README of this subtree); `a004_fixed_gamma_cert.py` fixed-input 18-point certification driver; `fixed_gamma_input.json` the fixed input; `baseline_compare_release_v2.py` strict acceptance check.
- Tests of the checking code: `test_baseline_compare_v2.py` (27 abnormal cases), `test_fixed_gamma_input.py` (8), `test_run_reproduction.py` (8).
- `DUFT_Colab_Reproduction.ipynb` Google Colab notebook (clones the tagged release, verifies `SHA256SUMS`, runs the runner, downloads an evidence ZIP).
