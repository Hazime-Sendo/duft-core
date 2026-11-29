#!/usr/bin/env python3
"""A-004 fixed-input 18-point certification driver (does NOT regenerate gamma).
usage: a004_fixed_gamma_cert.py <fixed_gamma_input.json> <duft_v5_4 root> <outdir>
1. verify the fixed input: 18 rows, gamma_hex == gamma_exact as exact rationals, value == baseline gamma_hex of the package
   (results/v53_cert_audit.json), expected sides alternate (left,right,...,right);
2. write <outdir>/fixed_cert_input.json in the format read by v53_cert_audit.py (rows[].gamma = float.fromhex(gamma_hex));
3. run the UNCHANGED package scripts v53_cert_audit.py and v53_evidence_check.py on it (18-point validated enclosures,
   robustness, soundness, independent mpmath.iv). No other computation is performed."""
import json, os, subprocess, sys
from fractions import Fraction
fx, root, out = sys.argv[1:4]
inp = json.load(open(fx)); base = json.load(open(root + "/results/v53_cert_audit.json"))["evidence_production"]
rows = inp["rows"]
assert inp["n"] == 18 and len(rows) == 18, "need exactly 18 gamma values"
for r, e in zip(rows, base):
    num, den = r["gamma_exact"].split("/"); x = float.fromhex(r["gamma_hex"])
    assert Fraction(x) == Fraction(int(num), int(den)), "gamma_hex != gamma_exact (exact rational) at index %d" % r["index"]
    assert r["gamma_hex"] == e["gamma_hex"] and r["gamma_exact"] == e["gamma_exact"], "fixed input differs from baseline at index %d" % r["index"]
assert [r["expected_side"] for r in rows] == [(-1) ** (i + 1) for i in range(18)], "expected sides must alternate left,right,...,right"
os.makedirs(out, exist_ok=True)
json.dump({"rows": [{"gamma": float.fromhex(r["gamma_hex"])} for r in rows], "source": "fixed_gamma_input.json (not regenerated)"}, open(out + "/fixed_cert_input.json", "w"), indent=1)
S = root + "/code/scripts"
for cmd in ([sys.executable, "-B", "-I", S + "/v53_cert_audit.py", out + "/fixed_cert_input.json", out + "/v53_cert_audit.json"],
            [sys.executable, "-B", "-I", S + "/v53_evidence_check.py", out + "/v53_cert_audit.json", out + "/v53_evidence_check.json"]):
    r = subprocess.run(cmd, capture_output=True, text=True); open(out + "/" + os.path.basename(cmd[2]).replace(".py", ".log"), "w").write(r.stdout + "\n--- stderr ---\n" + r.stderr)
    if r.returncode != 0: print(r.stderr[-1500:]); sys.exit(r.returncode)
for f in ("v53_cert_audit.json", "v53_evidence_check.json"):
    json.load(open(out + "/" + f))      # outputs must exist and parse
assert len(json.load(open(out + "/v53_cert_audit.json"))["evidence_production"]) == 18, "audit output incomplete"
print("fixed-gamma 18-point certification finished")
