# Reproduction guide (for non-specialists)
1. Install Python 3.12 or 3.13 and create an environment: `pip install -r duft_v5_4/environment/requirements.txt`.
2. From the repository root run
   `python3 duft_v5_4/reproduction/run_reproduction.py --root duft_v5_4 --out <NEW EMPTY FOLDER OUTSIDE THE REPOSITORY> --ode run --pytest run`
3. The last lines show `INTEGRATED VERDICT`. PASS means: the 18-point validated certification (fixed gamma) and all 16 pytest tests were executed in this run and passed. PARTIAL means some part was skipped or only audited from stored records. FAIL/BLOCKED means a check failed or a library is missing; do not edit results, report the folder.
4. Integrity: `cd duft_v5_4 && sha256sum -c SHA256SUMS` (all lines OK).
5. Abnormal-case tests of the checking code (no heavy computation): from `duft_v5_4`: `python3 reproduction/test_baseline_compare_v2.py results/v53_cert_audit.json`, `python3 reproduction/test_fixed_gamma_input.py reproduction/fixed_gamma_input.json .`, `python3 reproduction/test_run_reproduction.py .`
6. Older pipeline (gamma regenerated): `bash duft_v5_4/code/scripts/run_all.sh <new output dir> full` (about 20 min) ends with `ACCEPTANCE: PASS`.
7. Colab: notebook `reproduction/DUFT_Colab_Reproduction.ipynb`.
Runtime notes: ODE about 5 min; pytest about 20 s on a laptop-class CPU.
