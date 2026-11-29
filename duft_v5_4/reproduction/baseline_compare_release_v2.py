#!/usr/bin/env python3
"""A-003 acceptance check for the 18-point proof.
usage: baseline_compare_release_v2.py new_out baseline_results report.json start_epoch run_id
Mandatory (PASS): freshness (new output is a different directory, written after start_epoch, carries this run_id),
18 gammas == baseline, 18 sides == expected sides AND == baseline AND each recorded side == certain sign of q_ball,
gamma_hex == gamma_exact as exact rationals, strictly positive energy margin at every one of the 18
points (exact rational arithmetic), q sign certain at all 18, sides alternate, 9 right points, all five audit flags true (+ aggregate consistency).
Reference only (NOT part of PASS): relative difference of the minimum energy margin vs 1.5056204276e-5."""
import json, os, sys
from fractions import Fraction
new, base, rep, start_epoch, run_id = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), sys.argv[5]
EXPECTED_SIDES = [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]   # left,right,... final right (A-003 table)
fa, fb = new + "/v53_cert_audit.json", base + "/v53_cert_audit.json"
a = json.load(open(fa)); b = json.load(open(fb))
ea, eb = a["evidence_production"], b["evidence_production"]
def margin(e):
    mid, rad = e["H_upper"].strip("[]").split(" +/- "); return Fraction(1, 4) - (Fraction(mid) + Fraction(rad))
def qball(e):
    m, rr = e["q_ball"].strip("[]").split(" +/- "); return Fraction(m), Fraction(rr)
def sgn_ok(e):
    m, rr = qball(e); return abs(m) > rr
def q_sign(e):
    m, rr = qball(e); return (1 if m > 0 else -1) if abs(m) > rr else 0      # 0 = sign not certain
def gamma_exact_ok(e):
    try:
        num, den = e["gamma_exact"].split("/")
        ex = Fraction(int(num), int(den)); hx = Fraction(float.fromhex(e["gamma_hex"]))
        return ex == hx and float(ex) == e["gamma_float"]
    except Exception:
        return False
r = dict(run_id=run_id, n_new=len(ea), n_base=len(eb))
# --- freshness guard
rid_file = new + "/RUN_ID.txt"
r["fresh_distinct_dir"] = os.path.realpath(new) != os.path.realpath(base)
r["fresh_mtime_after_start"] = os.path.getmtime(fa) >= start_epoch
r["fresh_run_id_present"] = os.path.exists(rid_file) and open(rid_file).read().split()[0] == run_id
r["audit_json_sha256_equals_baseline"] = None
import hashlib
r["audit_json_sha256_equals_baseline"] = hashlib.sha256(open(fa, "rb").read()).hexdigest() == hashlib.sha256(open(fb, "rb").read()).hexdigest()  # information only
r["fresh_all"] = bool(r["fresh_distinct_dir"] and r["fresh_mtime_after_start"] and r["fresh_run_id_present"])
# --- mandatory mathematical acceptance
r["n18"] = len(ea) == 18
r["gammas_equal"] = [x["gamma_hex"] for x in ea] == [x["gamma_hex"] for x in eb]
r["sides_new"] = [x["side"] for x in ea]
r["sides_equal_expected"] = r["sides_new"] == EXPECTED_SIDES
r["sides_equal_baseline"] = r["sides_new"] == [x["side"] for x in eb]
r["alternate"] = all(ea[i]["side"] == -ea[i + 1]["side"] for i in range(len(ea) - 1))
r["n_right"] = sum(1 for x in ea if x["side"] == 1)
margins = [margin(x) for x in ea]
r["margins_new"] = [float(m) for m in margins]
r["energy_margin_strictly_positive_all18"] = len(margins) == 18 and all(m > 0 for m in margins)
r["q_sign_certain_all"] = all(sgn_ok(x) for x in ea)
r["q_sign_equals_recorded_side_all18"] = len(ea) == 18 and all(q_sign(x) == x["side"] != 0 for x in ea)   # certain sign of q_ball == recorded side
r["gamma_hex_equals_gamma_exact_all18"] = len(ea) == 18 and all(gamma_exact_ok(x) for x in ea)          # exact rational equality
# --- audit flags (five).  ALL FIVE ARE MANDATORY and must be the JSON value true (not merely truthy):
#   pass_all_18 (aggregate), pass_robustness_same_sides (sides unchanged under order 30 / h=1/64 / 600 bit),
#   pass_soundness (validated balls contain the mpmath reference at 3 gammas; float comparison with 1e-25 slack, so it is a
#   sanity check, but it is an input of pass_all_18 and therefore cannot be set aside),
#   pass_independent_agrees_where_certified (independent mpmath.iv implementation, where it certifies, gives the same side),
#   pass_nine_components (alternation and >= 9 right points).
# Reference-only fields (not part of PASS): independent_certified_points, REFERENCE_ONLY_margin_rel_diff_vs_ref.
FLAGS = ["pass_all_18", "pass_robustness_same_sides", "pass_soundness", "pass_independent_agrees_where_certified", "pass_nine_components"]
for k in FLAGS: r[k + "_new"] = a.get(k)
r["audit_flags_all_true"] = all(a.get(k) is True for k in FLAGS) and a.get("production_all_certified") is True
r["audit_aggregate_consistent"] = bool(a.get("pass_all_18") is (a.get("production_all_certified") is True and a.get("pass_robustness_same_sides") is True
                                   and a.get("pass_soundness") is True and a.get("pass_independent_agrees_where_certified") is True))
r["independent_certified_points_REFERENCE_ONLY"] = a.get("independent_certified_points")
# --- reference indicator only
r["min_energy_margin_new"] = float(min(margins)); r["min_energy_margin_ref"] = 1.5056204276e-5
r["REFERENCE_ONLY_margin_rel_diff_vs_ref"] = abs(r["min_energy_margin_new"] - r["min_energy_margin_ref"]) / r["min_energy_margin_ref"]
r["PASS"] = bool(r["fresh_all"] and r["n18"] and r["gammas_equal"] and r["sides_equal_expected"] and r["sides_equal_baseline"]
                 and r["alternate"] and r["n_right"] == 9 and r["energy_margin_strictly_positive_all18"] and r["q_sign_certain_all"]
                 and r["q_sign_equals_recorded_side_all18"] and r["gamma_hex_equals_gamma_exact_all18"]
                 and r["audit_flags_all_true"] and r["audit_aggregate_consistent"])
json.dump(r, open(rep, "w"), indent=1); print(json.dumps(r, indent=1))
