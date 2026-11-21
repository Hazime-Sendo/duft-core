#!/bin/sh
# Runs all validation scripts. USAGE: sh run_all.sh <output_dir>
# The output directory is REQUIRED and must lie outside the repository tree (results are never written into the repository).
# Order matters: p14_slip_bound reads p14_overdamped_results.json.
if [ $# -ne 1 ]; then echo "usage: sh run_all.sh <output_dir>   (required; must be outside the repository)" >&2; exit 2; fi
HERE="$(cd "$(dirname "$0")" && pwd)"; REPO="$(cd "$HERE/../../.." && pwd)"
OUT="$(python3 -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$1")"
case "$OUT/" in "$REPO"/*) echo "refusing: output directory $OUT is inside the repository $REPO" >&2; exit 2;; esac
mkdir -p "$OUT" || exit 2
cd "$OUT" || exit 1
for s in p14_overdamped p14_slip_bound p14_threeregimes_checks p14_su3_consistency p14_gauss_audit p15_tikhonov_scaling p16_layer_start; do
  t0=$(date +%s); echo "== $s"; PYTHONDONTWRITEBYTECODE=1 python3 "$HERE/$s.py" > "$s.log" 2>&1 || { echo "FAILED: $s (see $OUT/$s.log)"; exit 1; }
  echo "   $(($(date +%s)-t0)) s"
done
PYTHONDONTWRITEBYTECODE=1 python3 "$HERE/compare_to_reference.py" "$OUT" "$HERE/../reference_results"
