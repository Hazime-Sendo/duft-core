#!/usr/bin/env python3
"""DUFT v5.4 reproduction runner (repository layout).  Nothing here changes the mathematical/certification code:
it calls the unchanged scripts of this repository subtree and the fixed-input driver.
usage: run_reproduction.py --root <path to duft_v5_4> --out <NEW (absent or empty) output dir OUTSIDE the repository> [--ode run|stored|skip] [--pytest run|skip] [--run-id ID]
 ode=run     : new 18-point validated-enclosure certification with the FIXED baseline gamma_hex (about 5-20 min)  -> new execution evidence
 ode=stored  : audit of the STORED Ubuntu baseline record only (exact rational checks, no ODE integration)      -> NOT a new execution
 ode=skip    : not run (status NOT RUN)
 pytest=run  : full regression of the release package (16 tests expected); pytest=skip : NOT RUN
Verdict: PASS only if every component that was requested as 'run' passed AND none was skipped; otherwise PARTIAL/FAIL/BLOCKED. A stored-evidence
audit never counts as a new inclusion success."""
import argparse, datetime, hashlib, json, os, platform, re, shutil, subprocess, sys, time, uuid, zipfile
from fractions import Fraction
ap = argparse.ArgumentParser(); ap.add_argument("--root", required=True); ap.add_argument("--out", required=True)
ap.add_argument("--ode", choices=["run", "stored", "skip"], default="run"); ap.add_argument("--pytest", choices=["run", "skip"], default="run")
ap.add_argument("--run-id", default=None); A = ap.parse_args()
ROOT = os.path.abspath(A.root); OUT = os.path.abspath(A.out); RUN_ID = A.run_id or uuid.uuid4().hex
FIX = ROOT + "/reproduction"
EXPECTED_FIXED_CANON_SHA = "5e0f5968691af6311febb28992b77c2bdd973a56999d17edb3d1dd9555ca977e"
REF_MARGIN = 1.5056204276120389e-05; EXPECTED_PYTEST = 16
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
V = dict(run_id=RUN_ID, components={}, notes=[])
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
def finish(status, why=""):
    V["overall"] = status; V["why"] = why; V["end_utc"] = now(); V["elapsed_s"] = round(time.time() - T0, 1)
    json.dump(V, open(OUT + "/integrated_verdict.json", "w"), indent=1, ensure_ascii=False)
    # artefact manifest (excludes itself)
    lines = []
    for d, _, fs in os.walk(OUT):
        if os.path.relpath(d, OUT).split(os.sep)[0] == "work": continue          # extracted release copy is covered by its own ledger
        for f in fs:
            p = os.path.join(d, f)
            if f != "SHA256SUMS_outputs.txt": lines.append(sha(p) + "  " + os.path.relpath(p, OUT))
    open(OUT + "/SHA256SUMS_outputs.txt", "w").write("\n".join(sorted(lines, key=lambda s: s.split("  ", 1)[1])) + "\n")
    print("\n=== INTEGRATED VERDICT:", status, "|", why); 
    for k, c in V["components"].items(): print("  ", k, "->", c["status"], "|", c.get("detail", ""))
    sys.exit(0 if status in ("PASS", "PARTIAL") else 1)
T0 = time.time()
# ---- fresh output directory (freshness guard)
if OUT == ROOT or OUT.startswith(ROOT + os.sep): print("ERROR: output directory must be outside the repository tree"); sys.exit(2)
if os.path.exists(OUT) and os.listdir(OUT): print("ERROR: output directory must be new/empty:", OUT); sys.exit(2)
os.makedirs(OUT, exist_ok=True); START_EPOCH = time.time(); V["start_utc"] = now()
open(OUT + "/RUN_ID.txt", "w").write(RUN_ID + " " + V["start_utc"] + "\n")
V["requested"] = dict(ode=A.ode, pytest=A.pytest); V["gamma_mode"] = "fixed_input"
def comp(name, status, detail="", **kw): V["components"][name] = dict(status=status, detail=detail, **kw)
# ---- 1. environment readiness
env = dict(python=sys.version.split()[0], platform=platform.platform(), machine=platform.machine(), libs={}); missing = []
for m, d in [("numpy", "numpy"), ("scipy", "scipy"), ("mpmath", "mpmath"), ("flint", "python-flint"), ("pytest", "pytest"), ("sympy", "sympy"), ("hypothesis", "hypothesis"), ("z3", "z3-solver"), ("matplotlib", "matplotlib")]:
    try:
        __import__(m); from importlib.metadata import version; env["libs"][d] = version(d)
    except Exception as e: env["libs"][d] = "MISSING"; missing.append(d)
need_ode = A.ode == "run"; need_py = A.pytest == "run"
core = ["numpy", "scipy", "mpmath", "python-flint"]; pyt = ["pytest", "sympy", "hypothesis", "z3-solver", "matplotlib"]
blk = [x for x in missing if (need_ode and x in core) or (need_py and x in core + pyt)]
env["missing_required"] = blk; json.dump(env, open(OUT + "/environment.json", "w"), indent=1)
comp("environment", "PASS" if not blk else "BLOCKED", "missing: %s" % blk if blk else "python %s, flint %s" % (env["python"], env["libs"]["python-flint"]))
if blk: finish("BLOCKED", "required libraries missing: %s" % blk)
# ---- 2. repository-subtree integrity (SHA256SUMS of duft_v5_4; the ledger does not list itself)
bad = []; n_led = 0
for line in open(ROOT + "/SHA256SUMS"):
    h, n = line.rstrip("\n").split("  ", 1); n_led += 1
    p = os.path.join(ROOT, n)
    if not os.path.exists(p) or sha(p) != h: bad.append(n)
comp("tree_integrity", "PASS" if not bad else "FAIL", "SHA256SUMS entries %d, mismatches: %s" % (n_led, bad))
if bad: finish("FAIL", "repository subtree integrity")
# ---- 3. fixed gamma input (exact check; independent of whether ODE is run)
fx = json.load(open(FIX + "/fixed_gamma_input.json"))
canon = hashlib.sha256(json.dumps(fx, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
base = json.load(open(ROOT + "/results/v53_cert_audit.json"))["evidence_production"]
try:
    assert canon == EXPECTED_FIXED_CANON_SHA and fx["n"] == 18 and len(fx["rows"]) == 18
    for r_, e in zip(fx["rows"], base):
        n_, d_ = r_["gamma_exact"].split("/"); x = float.fromhex(r_["gamma_hex"])
        assert Fraction(x) == Fraction(int(n_), int(d_)) and r_["gamma_hex"] == e["gamma_hex"] and r_["gamma_exact"] == e["gamma_exact"]
    assert [r_["expected_side"] for r_ in fx["rows"]] == [(-1) ** (i + 1) for i in range(18)] == [e["side"] for e in base]
    comp("fixed_gamma_input", "PASS", "18 gamma: hex == exact rational == baseline; expected sides alternate L,R,...,R; canonical sha %s" % canon[:12])
except AssertionError as e:
    comp("fixed_gamma_input", "FAIL", "fixed input check failed (%r)" % (e,)); finish("FAIL", "fixed gamma input")
# ---- helpers
def parse_ball(s): m, r_ = s.strip("[]").split(" +/- "); return Fraction(m), Fraction(r_)
def acceptance(newdir, label):
    """strict A-003/A-004 criteria (baseline_compare_release_v2.py unchanged) + radius non-negativity + baseline consistency record"""
    rep = newdir + "/baseline_compare.json"
    p = subprocess.run([sys.executable, "-B", "-I", FIX + "/baseline_compare_release_v2.py", newdir, ROOT + "/results", rep, str(START_EPOCH), RUN_ID], capture_output=True, text=True)
    open(newdir + "/baseline_compare.stdout.log", "w").write(p.stdout + p.stderr)
    r = json.load(open(rep)); ev = json.load(open(newdir + "/v53_cert_audit.json"))["evidence_production"]
    rad_ok = all(parse_ball(e["q_ball"])[1] >= 0 and parse_ball(e["p_ball"])[1] >= 0 and parse_ball(e["H_upper"])[1] >= 0 and e["max_hull_radius"] >= 0 for e in ev)
    same_enclosure = all(a["q_ball"] == b["q_ball"] and a["p_ball"] == b["p_ball"] and a["H_upper"] == b["H_upper"] and a["steps"] == b["steps"] for a, b in zip(ev, base))
    r["radius_nonnegative_all18"] = bool(rad_ok); r["enclosures_identical_to_baseline_strings"] = bool(same_enclosure)
    r["min_margin_vs_reported_REFERENCE_ONLY"] = dict(new=r["min_energy_margin_new"], reported=REF_MARGIN, abs_diff=abs(r["min_energy_margin_new"] - REF_MARGIN),
        note="not an acceptance criterion; a nonzero difference would be recorded with its reason (different library/libm rounding); exact positivity and sides are the criteria")
    core_ok = all(r[k] is True for k in ["n18", "gammas_equal", "sides_equal_expected", "sides_equal_baseline", "alternate", "energy_margin_strictly_positive_all18",
                  "q_sign_certain_all", "q_sign_equals_recorded_side_all18", "gamma_hex_equals_gamma_exact_all18", "audit_flags_all_true", "audit_aggregate_consistent"]) and r["n_right"] == 9 and rad_ok
    r["core_ok_without_freshness"] = bool(core_ok); json.dump(r, open(rep, "w"), indent=1); return r, core_ok
# ---- 4. ODE
if A.ode == "run":
    od = OUT + "/ode"; os.makedirs(od); open(od + "/RUN_ID.txt", "w").write(RUN_ID + " " + V["start_utc"] + "\n"); t = time.time()
    cmd = [sys.executable, "-B", "-I", FIX + "/a004_fixed_gamma_cert.py", FIX + "/fixed_gamma_input.json", ROOT, od]
    p = subprocess.run(cmd, capture_output=True, text=True); open(od + "/ode_stdout_stderr.log", "w").write(p.stdout + "\n--- stderr ---\n" + p.stderr)
    V["ode_command"] = " ".join(cmd); V["ode_exit_code"] = p.returncode; V["ode_elapsed_s"] = round(time.time() - t, 1)
    if p.returncode != 0: comp("ode_inclusion", "FAIL", "driver exit code %d (see ode/ode_stdout_stderr.log)" % p.returncode)
    else:
        r, ok = acceptance(od, "run")
        comp("ode_inclusion", "PASS" if (ok and r["fresh_all"]) else "FAIL", "new 18-point certification with fixed gamma; strict criteria; fresh=%s; min margin %.16e (diff vs reported %.2e, reference only)" % (r["fresh_all"], r["min_energy_margin_new"], r["min_margin_vs_reported_REFERENCE_ONLY"]["abs_diff"]), new_execution=True)
elif A.ode == "stored":
    od = OUT + "/ode_stored_audit"; os.makedirs(od); shutil.copy(ROOT + "/results/v53_cert_audit.json", od + "/v53_cert_audit.json")
    open(od + "/RUN_ID.txt", "w").write(RUN_ID + " stored-audit\n"); r, ok = acceptance(od, "stored")
    comp("ode_inclusion", "STORED_AUDIT_ONLY" if ok else "FAIL", "stored baseline record audited (exact rational/sign/side/margin/radius); NO new ODE integration was executed", new_execution=False)
else: comp("ode_inclusion", "NOT RUN", "ode=skip")
# ---- 5. pytest
if A.pytest == "run":
    pd = OUT + "/pytest"; os.makedirs(pd); t = time.time()
    p = subprocess.run([sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider", "tests"], cwd=ROOT + "/code", capture_output=True, text=True)
    open(pd + "/pytest_stdout_stderr.log", "w").write(p.stdout + "\n--- stderr ---\n" + p.stderr)
    m = re.search(r"(\d+) passed", p.stdout); npass = int(m.group(1)) if m else 0; nfail = int(re.search(r"(\d+) failed", p.stdout).group(1)) if re.search(r"(\d+) failed", p.stdout) else 0
    res = dict(exit_code=p.returncode, passed=npass, failed=nfail, expected=EXPECTED_PYTEST, elapsed_s=round(time.time() - t, 1), command="python -m pytest -q -p no:cacheprovider tests (cwd code/)")
    json.dump(res, open(pd + "/pytest_result.json", "w"), indent=1)
    comp("pytest_regression", "PASS" if (p.returncode == 0 and npass == EXPECTED_PYTEST and nfail == 0) else "FAIL", "exit %d, %d passed, %d failed (expected %d passed)" % (p.returncode, npass, nfail, EXPECTED_PYTEST), new_execution=True)
else: comp("pytest_regression", "NOT RUN", "pytest=skip")
# ---- 6. integrated verdict
st = {k: c["status"] for k, c in V["components"].items() if k in ("ode_inclusion", "pytest_regression")}
if any(c["status"] == "FAIL" for c in V["components"].values()): finish("FAIL", "a component failed: " + ", ".join(k for k, c in V["components"].items() if c["status"] == "FAIL"))
elif all(s == "PASS" for s in st.values()): finish("PASS", "ODE inclusion (new run) and pytest 16/16 both executed and passed")
else: finish("PARTIAL", "not every verification was newly executed: " + ", ".join("%s=%s" % kv for kv in st.items()) + " (PASS is reserved for new execution of both)")
