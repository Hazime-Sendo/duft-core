#!/usr/bin/env python3
"""Re-check of the saved 18-point evidence (no ODE solving): exact gamma rational == float hex, H upper end < 1/4 from the stored ball,
sign of q certain from the stored ball, sides alternate, 9 right points.  usage: v53_evidence_check.py cert_audit.json out.json"""
import json, sys
from fractions import Fraction
from flint import arb, ctx
ctx.prec = 400
d = json.load(open(sys.argv[1])); ev = d["evidence_production"]; res = []
for e in ev:
    g_hex = float.fromhex(e["gamma_hex"]); fr = Fraction(e["gamma_exact"])
    H = arb(e["H_upper"].replace("[", "").replace("]", "").replace("+/-", "+/-").split(" +/- ")[0]) if False else None
    s = e["H_upper"].strip("[]"); mid, rad = s.split(" +/- "); Hu = Fraction(mid) + Fraction(rad)
    qs = e["q_ball"].strip("[]"); qm, qr = qs.split(" +/- ")
    ok_q = abs(Fraction(qm)) > Fraction(qr)
    sign_ok = (Fraction(qm) > 0) == (e["side"] == 1)
    res.append(dict(gamma=e["gamma_float"], exact_matches_hex=bool(Fraction(g_hex) == fr), H_upper_lt_quarter=bool(Hu < Fraction(1, 4)),
                    H_margin=float(Fraction(1, 4) - Hu), q_sign_certain=bool(ok_q), side_matches_sign=bool(sign_ok)))
sides = [e["side"] for e in ev]
out = dict(rows=res, sides=sides, alternate=bool(all(sides[i] == -sides[i + 1] for i in range(len(sides) - 1))), n_right=sides.count(1))
out["pass"] = bool(all(r["exact_matches_hex"] and r["H_upper_lt_quarter"] and r["q_sign_certain"] and r["side_matches_sign"] for r in res) and out["alternate"] and out["n_right"] >= 9 and len(ev) == 18)
json.dump(out, open(sys.argv[2], "w"), indent=1); print(out["pass"], out["n_right"], min(r["H_margin"] for r in res))
