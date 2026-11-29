#!/usr/bin/env python3
"""acceptance gate: every pass_* flag in the result JSONs must be true."""
import json, sys, os
d, mode = sys.argv[1], sys.argv[2]
files = ["c3_sphere", "c3_su3", "flint_hess", "c11"] + (["c2", "c_steps", "c_settle", "c_c2_circle", "c3_split", "c2c11", "c2_settle_cert", "v53_circle_scan", "v53_harmonic_check", "v53_cert_audit", "v53_evidence_check"] if mode == "full" else [])
bad = []
for f in files:
    r = json.load(open(os.path.join(d, f + ".json")))
    for k, v in r.items():
        if k.startswith("pass") and v is not True: bad.append((f, k, v))
print("ACCEPTANCE:", "PASS" if not bad else f"FAIL {bad}")
sys.exit(1 if bad else 0)
