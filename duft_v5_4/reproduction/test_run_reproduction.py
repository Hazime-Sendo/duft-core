#!/usr/bin/env python3
"""Local abnormal-case tests of run_reproduction.py (no ODE/pytest execution needed). usage: python3 test_run_reproduction.py <path to duft_v5_4>"""
import json, os, shutil, subprocess, sys, tempfile, hashlib
PKG = os.path.abspath(sys.argv[1]); RUN = PKG + "/reproduction/run_reproduction.py"
def copy():
    t = tempfile.mkdtemp(); d = t + "/pkg"; shutil.copytree(PKG, d, ignore=shutil.ignore_patterns("__pycache__")); return t, d
def ledger(d):
    lines = []
    for r, _, fs in os.walk(d):
        for f in fs:
            p = os.path.join(r, f)
            if True: lines.append((os.path.relpath(p, d), hashlib.sha256(open(p, "rb").read()).hexdigest()))
    lines = [(n, h) for n, h in lines if n != "SHA256SUMS"]
    open(d + "/SHA256SUMS", "w").write("\n".join("%s  %s" % (h, n) for n, h in sorted(lines)) + "\n")
def run(d, t, extra=(), env=None, out="out"):
    e = dict(os.environ); e.update(env or {})
    p = subprocess.run([sys.executable, d + "/reproduction/run_reproduction.py", "--root", d, "--out", t + "/" + out, "--ode", "skip", "--pytest", "skip", *extra], capture_output=True, text=True, env=e)
    v = json.load(open(t + "/" + out + "/integrated_verdict.json")) if os.path.exists(t + "/" + out + "/integrated_verdict.json") else {}
    return p.returncode, v
res = []
# 1 package file tampered
t, d = copy(); open(d + "/README.md", "a").write("x"); rc, v = run(d, t); res.append(("tampered repository file", rc != 0 and v["overall"] == "FAIL" and v["components"]["tree_integrity"]["status"] == "FAIL")); shutil.rmtree(t)
# 2 fixed input tampered (ledger regenerated so that only the fixed-input check can catch it)
t, d = copy(); p = d + "/reproduction/fixed_gamma_input.json"; j = json.load(open(p)); j["rows"][1]["expected_side"] = -1; json.dump(j, open(p, "w"), sort_keys=True); ledger(d)
rc, v = run(d, t); res.append(("fixed input tampered (expected side)", rc != 0 and v["components"]["fixed_gamma_input"]["status"] == "FAIL")); shutil.rmtree(t)
# 3 gamma_hex 1 ulp consistent change
import math; from fractions import Fraction as F
t, d = copy(); j = json.load(open(p := d + "/reproduction/fixed_gamma_input.json")); y = math.nextafter(float.fromhex(j["rows"][4]["gamma_hex"]), 1.0); fr = F(y)
j["rows"][4]["gamma_hex"] = y.hex(); j["rows"][4]["gamma_exact"] = "%d/%d" % (fr.numerator, fr.denominator); json.dump(j, open(p, "w"), sort_keys=True); ledger(d)
rc, v = run(d, t); res.append(("gamma moved 1 ulp consistently", rc != 0 and v["components"]["fixed_gamma_input"]["status"] == "FAIL")); shutil.rmtree(t)
# 4 non-empty output dir
t, d = copy(); os.makedirs(t + "/out"); open(t + "/out/old.txt", "w").write("old")
rc, v = run(d, t); res.append(("non-empty output dir refused (rc 2, nothing written)", rc == 2 and not v and os.listdir(t + "/out") == ["old.txt"])); shutil.rmtree(t)
# 5 missing required library -> BLOCKED (shadow python-flint)
t, d = copy(); sh = t + "/shadow"; os.makedirs(sh); open(sh + "/flint.py", "w").write("raise ImportError('shadow')\n")
p5 = subprocess.run([sys.executable, d + "/reproduction/run_reproduction.py", "--root", d, "--out", t + "/out", "--ode", "run", "--pytest", "skip"], capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=sh))
v = json.load(open(t + "/out/integrated_verdict.json")); res.append(("missing python-flint -> BLOCKED", p5.returncode != 0 and v["overall"] == "BLOCKED")); shutil.rmtree(t)
# 6 skip never yields PASS
t, d = copy(); rc, v = run(d, t); res.append(("ode/pytest skipped -> PARTIAL, never PASS", v["overall"] == "PARTIAL")); shutil.rmtree(t)
# 7 output dir inside the repository is refused
t, d = copy(); p7 = subprocess.run([sys.executable, d + "/reproduction/run_reproduction.py", "--root", d, "--out", d + "/out_inside", "--ode", "skip", "--pytest", "skip"], capture_output=True, text=True); res.append(("output inside repository tree refused (rc 2)", p7.returncode == 2 and not os.path.exists(d + "/out_inside"))); shutil.rmtree(t)
# 8 stored audit is never a new execution
t, d = copy(); e = dict(os.environ); subprocess.run([sys.executable, d + "/reproduction/run_reproduction.py", "--root", d, "--out", t + "/o", "--ode", "stored", "--pytest", "skip"], capture_output=True, env=e)
v = json.load(open(t + "/o/integrated_verdict.json")); res.append(("stored audit -> STORED_AUDIT_ONLY, new_execution False, overall PARTIAL", v["components"]["ode_inclusion"]["status"] == "STORED_AUDIT_ONLY" and v["components"]["ode_inclusion"]["new_execution"] is False and v["overall"] == "PARTIAL")); shutil.rmtree(t)
f = 0
for n, ok in res: print(("OK   " if ok else "FAIL ") + n); f += (not ok)
print("TOTAL", len(res), "FAILED", f); sys.exit(1 if f else 0)
