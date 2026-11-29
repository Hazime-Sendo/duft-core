#!/usr/bin/env python3
"""A-004 local abnormal-case tests for the fixed-input driver's pre-checks (they must stop BEFORE any certification run).
usage: python3 test_fixed_gamma_input.py <fixed_gamma_input.json> <release_root>"""
import json, os, subprocess, sys, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); DRV = HERE + "/a004_fixed_gamma_cert.py"; FX, ROOT = sys.argv[1], sys.argv[2]
def mut_case(f):
    d = json.load(open(FX)); f(d); t = tempfile.mkdtemp(); p = t + "/fx.json"; json.dump(d, open(p, "w"))
    r = subprocess.run([sys.executable, "-I", DRV, p, ROOT, t + "/out"], capture_output=True, text=True, timeout=60)
    started = os.path.exists(t + "/out/fixed_cert_input.json"); shutil.rmtree(t); return r.returncode, started, r.stderr.strip().splitlines()[-1] if r.stderr.strip() else ""
def hexch(d): d["rows"][3]["gamma_hex"] = d["rows"][2]["gamma_hex"]
def exch(d): n, m = d["rows"][5]["gamma_exact"].split("/"); d["rows"][5]["gamma_exact"] = "%d/%s" % (int(n) + 1, m)
def hexulp(d): x = float.fromhex(d["rows"][7]["gamma_hex"]); import math; y = math.nextafter(x, 1.0); d["rows"][7]["gamma_hex"] = y.hex()
def bothulp(d):   # hex and exact both moved by 1 ulp consistently -> internally consistent but != baseline
    import math; from fractions import Fraction as F
    y = math.nextafter(float.fromhex(d["rows"][8]["gamma_hex"]), 1.0); fr = F(y); d["rows"][8]["gamma_hex"] = y.hex(); d["rows"][8]["gamma_exact"] = "%d/%d" % (fr.numerator, fr.denominator)
def n17(d): d["rows"].pop(); d["n"] = 17
def side(d): d["rows"][0]["expected_side"] = 1
def swap(d): d["rows"][0], d["rows"][1] = d["rows"][1], d["rows"][0]
def garbage(d): d["rows"][0]["gamma_exact"] = "x"
cases = [("hex duplicated from neighbour", hexch), ("exact off by one", exch), ("hex moved 1 ulp (exact not)", hexulp),
         ("hex+exact moved 1 ulp consistently (differs from baseline)", bothulp), ("17 rows", n17), ("expected side changed", side),
         ("rows swapped", swap), ("exact malformed", garbage)]
fails = 0
for name, f in cases:
    rc, started, err = mut_case(f); ok = rc != 0 and not started
    fails += (not ok); print(("OK   " if ok else "FAIL ") + name, "| rc=", rc, "| run started:", started, "|", err[:90])
print("TOTAL", len(cases), "FAILED", fails); sys.exit(1 if fails else 0)
