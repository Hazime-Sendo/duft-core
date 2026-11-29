#!/usr/bin/env python3
"""Local abnormal-case tests of baseline_compare_release_v2.py (A-003 local fix). usage: python3 test_baseline_compare_v2.py <baseline v53_cert_audit.json> """
import json, os, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); SCRIPT = HERE + "/baseline_compare_release_v2.py"; BASE = sys.argv[1]
def run(mut=None, run_id="rid", start_off=-5, same_dir=False, write_id=True):
    d = tempfile.mkdtemp(); b = d + "/base"; n = d + "/new"; os.makedirs(b); os.makedirs(n)
    shutil.copy(BASE, b + "/v53_cert_audit.json"); data = json.load(open(BASE))
    if mut: mut(data)
    json.dump(data, open(n + "/v53_cert_audit.json", "w"))
    if write_id: open(n + "/RUN_ID.txt", "w").write(run_id + " t\n")
    if same_dir: shutil.copy(n + "/RUN_ID.txt", b + "/RUN_ID.txt")
    new = b if same_dir else n
    p = subprocess.run([sys.executable, "-I", SCRIPT, new, b, d + "/r.json", str(time.time() + start_off), run_id], capture_output=True, text=True)
    r = json.load(open(d + "/r.json")); shutil.rmtree(d); return r
ev = lambda d: d["evidence_production"]
def flip_q(d): ev(d)[4]["q_ball"] = ev(d)[4]["q_ball"].replace("[-", "[", 1) if ev(d)[4]["q_ball"].startswith("[-") else "[-" + ev(d)[4]["q_ball"][1:]
def flip_both(d): ev(d)[3]["side"] = -ev(d)[3]["side"]
def unc(d): ev(d)[2]["q_ball"] = "[0.0001 +/- 0.5]"
def ghex(d): ev(d)[7]["gamma_hex"] = ev(d)[6]["gamma_hex"]
def gex(d):
    n, m = ev(d)[9]["gamma_exact"].split("/"); ev(d)[9]["gamma_exact"] = "%d/%s" % (int(n) + 1, m)
def gex_bad_fmt(d): ev(d)[9]["gamma_exact"] = "garbage"
def flag(k, v):
    def f(d):
        if v == "DEL": d.pop(k, None)
        else: d[k] = v
    return f
def agg_inconsistent(d): d["pass_soundness"] = False   # aggregate pass_all_18 stays True -> inconsistent + flag false
cases = [  # (name, kwargs, expected PASS, field that must be False (None = only PASS False))
 ("normal", dict(), True, None),
 ("q-sign flipped vs side (side kept)", dict(mut=flip_q), False, "q_sign_equals_recorded_side_all18"),
 ("side flipped vs q sign (q kept)", dict(mut=flip_both), False, "q_sign_equals_recorded_side_all18"),
 ("q sign uncertain", dict(mut=unc), False, "q_sign_certain_all"),
 ("gamma_hex changed", dict(mut=ghex), False, "gamma_hex_equals_gamma_exact_all18"),
 ("gamma_exact off by one", dict(mut=gex), False, "gamma_hex_equals_gamma_exact_all18"),
 ("gamma_exact malformed", dict(mut=gex_bad_fmt), False, "gamma_hex_equals_gamma_exact_all18"),
 ("stale (start in future)", dict(start_off=100), False, "fresh_all"),
 ("same directory", dict(same_dir=True), False, "fresh_all"),
 ("run id mismatch", dict(run_id="x", write_id=True, mut=None), True, None),  # placeholder replaced below
 ("no RUN_ID file", dict(write_id=False), False, "fresh_all"),
 ("pass_soundness false", dict(mut=agg_inconsistent), False, "audit_flags_all_true"),
]
for k in ["pass_all_18", "pass_robustness_same_sides", "pass_soundness", "pass_independent_agrees_where_certified", "pass_nine_components"]:
    cases.append((k + " False", dict(mut=flag(k, False)), False, "audit_flags_all_true"))
    cases.append((k + " missing", dict(mut=flag(k, "DEL")), False, "audit_flags_all_true"))
cases.append(("pass_all_18 truthy-not-True (1)", dict(mut=flag("pass_all_18", 1)), False, "audit_flags_all_true"))
cases.append(("production_all_certified False", dict(mut=flag("production_all_certified", False)), False, "audit_flags_all_true"))
cases.append(("aggregate inconsistent (soundness false, all_18 true)", dict(mut=agg_inconsistent), False, "audit_aggregate_consistent"))
cases.append(("margin zero", dict(mut=lambda d: ev(d)[5].__setitem__("H_upper", "[0.25 +/- 0.0]")), False, "energy_margin_strictly_positive_all18"))
cases.append(("only 17 points", dict(mut=lambda d: ev(d).pop()), False, "n18"))
fails = 0
for name, kw, exp, field in cases:
    if name == "run id mismatch":   # RUN_ID.txt holds another id than the one passed to the checker
        d = tempfile.mkdtemp(); b = d + "/b"; n = d + "/n"; os.makedirs(b); os.makedirs(n); shutil.copy(BASE, b); shutil.copy(BASE, n)
        open(n + "/RUN_ID.txt", "w").write("other t\n")
        subprocess.run([sys.executable, "-I", SCRIPT, n, b, d + "/r.json", str(time.time() - 5), "rid"], capture_output=True)
        r = json.load(open(d + "/r.json")); exp = False; field = "fresh_all"
    else: r = run(**kw)
    ok = (r["PASS"] is exp) and (field is None or r.get(field) is False)
    fails += (not ok); print(("OK   " if ok else "FAIL ") + name, "| PASS=", r["PASS"], "|", field, "=", r.get(field) if field else "-")
print("TOTAL", len(cases), "FAILED", fails); sys.exit(1 if fails else 0)
