#!/usr/bin/env bash
cd "$(dirname "$0")/.."
ok=0
for f in examples/reuse/*.lean; do
  if lake env lean "$f"; then echo "PASS $f"; else echo "FAIL $f (unexpected)"; ok=1; fi
done
if lake env lean examples/negative_control/Ex0_negative_control_MUST_FAIL.lean >/dev/null 2>&1; then
  echo "NEGATIVE CONTROL DID NOT FAIL (unexpected)"; ok=1
else echo "PASS negative control failed as expected"; fi
exit $ok
