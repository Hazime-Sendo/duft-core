#!/usr/bin/env bash
# DUFT reproduction.  usage: run_all.sh <outdir outside any git repo> [full]
set -euo pipefail
OUT="${1:?output directory required}"; MODE="${2:-fast}"
R="$(cd "$(dirname "$0")/.." && pwd)"; mkdir -p "$OUT"
python3 -I "$R/scripts/d_c3_sphere.py" "$OUT/c3_sphere.json" > "$OUT/c3_sphere.log"
python3 -I "$R/scripts/d_c3_su3.py"    "$OUT/c3_su3.json"    > "$OUT/c3_su3.log"
python3 -I "$R/scripts/d_flint_hess.py" "$OUT/flint_hess.json" 30 > "$OUT/flint_hess.log"
python3 -I "$R/scripts/d_c11.py"       "$OUT/c11.json"       > "$OUT/c11.log"
if [ "$MODE" = full ]; then
  python3 -I "$R/scripts/d_c2.py" "$OUT/c2.json" > "$OUT/c2.log"
  python3 -I "$R/scripts/c_steps.py" "$OUT/c_steps.json" > "$OUT/c_steps.log"
  python3 -I "$R/scripts/c_settle.py" "$OUT/c_settle.json" > "$OUT/c_settle.log"
  python3 -I "$R/scripts/c_c2_circle.py" "$OUT/c_c2_circle.json" > "$OUT/c_c2_circle.log"
  python3 -I "$R/scripts/c002_c3_split.py" "$OUT/c3_split.json" > "$OUT/c3_split.log"
  python3 -I "$R/scripts/c002_c2_c11.py" "$OUT/c2c11.json" > "$OUT/c2c11.log"
  python3 -I "$R/scripts/c2_settle_certificate.py" "$OUT/c2_settle_cert.json" > "$OUT/c2_settle_cert.log"
  python3 -I "$R/scripts/v53_circle_scan.py" "$OUT/v53_circle_scan.json" > "$OUT/v53_circle_scan.log"
  python3 -I "$R/scripts/v53_harmonic_check.py" "$OUT/v53_harmonic_check.json" "$OUT/c_settle.json" > "$OUT/v53_harmonic_check.log"
  python3 -I "$R/scripts/v53_cert_audit.py" "$OUT/c2_settle_cert.json" "$OUT/v53_cert_audit.json" > "$OUT/v53_cert_audit.log" 2>&1
  python3 -I "$R/scripts/v53_evidence_check.py" "$OUT/v53_cert_audit.json" "$OUT/v53_evidence_check.json" > "$OUT/v53_evidence_check.log"
fi
(cd "$R" && python3 -m pytest -q -p no:cacheprovider tests > "$OUT/pytest.log" 2>&1) || { cat "$OUT/pytest.log"; exit 1; }
python3 -I "$R/scripts/compare_acceptance.py" "$OUT" "$MODE"
