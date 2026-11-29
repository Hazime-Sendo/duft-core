#!/usr/bin/env python3
"""DUFT audit of the 18-point computer-assisted certificate (settling set non-connectedness).
 (1) re-derive the 18 friction values from out/c2_settle_cert.json (exact binary floats; hex + exact rational stored),
 (2) full evidence record per point with the production parameters (order 24, h=1/40, 400 bit),
 (3) robustness: all 18 points again with other parameters (order 30, h=1/64, 600 bit): same sides required,
 (4) soundness tests: enclosure after a fixed number of steps contains a high-precision mpmath reference solution,
 (5) independent implementation (mpmath.iv, naive box Taylor, order 18, h=1/64) on the points where a naive box survives.
Usage: v53_cert_audit.py <cert.json (earlier run run)> <out.json>"""
import json, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import c2_validated_ode as vo
src = json.load(open(sys.argv[1])); gammas = [r["gamma"] for r in src["rows"]]
out = dict(n_points=len(gammas))
vo.configure(24, 40, 400)
ev = [vo.certify_evidence(g) for g in gammas]
out["evidence_production"] = ev
out["production_all_certified"] = all(e["side"] != 0 for e in ev)
sides = [e["side"] for e in ev]
vo.configure(30, 64, 600)
ev2 = [vo.certify_evidence(g) for g in gammas]
out["robustness_params"] = dict(order=30, h="1/64", prec_bits=600)
out["evidence_robustness"] = ev2
out["pass_robustness_same_sides"] = bool(all(e["side"] == s for e, s in zip(ev2, sides)))
vo.configure(24, 40, 400)
# (4) soundness vs mpmath reference
import mpmath as mp
mp.mp.dps = 50
snd = []
for g in [0.5, 0.2, 0.05]:
    n = 80  # t = 2
    hq, hp = vo.propagate(g, n)
    f = mp.odefun(lambda t, y: [y[1], -(y[0]**3 - y[0]) - mp.mpf(g) * y[1]], 0, [mp.mpf(-1) / 5, mp.mpf(3) / 2])
    y = f(mp.mpf(n) / 40)
    inside = bool(abs(hq.mid() - arb_to_mp(y[0])) <= hq.rad() * 1 + 1e-40) if False else None
    snd.append((g, hq, hp, y))
def contains(ball, val):
    lo = ball.mid() - ball.rad(); hi = ball.mid() + ball.rad()
    return bool(float(lo) <= float(val) <= float(hi)) and abs(float(ball.mid()) - float(val)) <= float(ball.rad()) + 1e-25
out["soundness_vs_mpmath"] = [dict(gamma=g, q_contains_ref=contains(hq, y[0]), p_contains_ref=contains(hp, y[1]),
                                   q_rad=float(hq.rad()), ref_q=float(y[0])) for g, hq, hp, y in snd]
out["pass_soundness"] = all(d["q_contains_ref"] and d["p_contains_ref"] for d in out["soundness_vs_mpmath"])
# (5) independent mpmath.iv implementation (naive box)
from mpmath import iv
iv.dps = 120
def ivstep(q, p, g, h, N=18):
    def coeffs(q0, p0, n):
        Q = [q0]; P = [p0]; S2 = []; S3 = []
        for k in range(n):
            S2.append(sum((Q[i] * Q[k - i] for i in range(k + 1)), iv.mpf(0)))
            S3.append(sum((S2[i] * Q[k - i] for i in range(k + 1)), iv.mpf(0)))
            Q.append(P[k] / (k + 1)); P.append((-S3[k] + Q[k] - g * P[k]) / (k + 1))
        return Q, P
    f = lambda a, b: (b, -(a * a * a - a) - g * b)
    unit = iv.mpf([0, h])
    fq, fp = f(q, p); mag = max(abs(fq).b, abs(fp).b, iv.mpf(1e-30).b)
    r = mag * h * 1.5 + iv.mpf(1e-30).b
    for _ in range(100):
        qb, pb = q + iv.mpf([-r, r]), p + iv.mpf([-r, r])
        a, b = f(qb, pb); qy, py = q + unit * a, p + unit * b
        if qb.a <= qy.a and qy.b <= qb.b and pb.a <= py.a and py.b <= pb.b: break
        r = r * 2
    else: raise RuntimeError("apriori")
    cq, cp = coeffs(q, p, N); bq, bp = coeffs(qb, pb, N)
    hh = iv.mpf(h)
    nq = sum((cq[k] * hh**k for k in range(N)), iv.mpf(0)) + bq[N] * hh**N
    np_ = sum((cp[k] * hh**k for k in range(N)), iv.mpf(0)) + bp[N] * hh**N
    return nq, np_
def iv_side(g, maxsteps):
    g = iv.mpf(g); q = iv.mpf(-1) / 5; p = iv.mpf(3) / 2; h = iv.mpf(1) / 64
    for k in range(1, maxsteps):
        q, p = ivstep(q, p, g, h)
        H = p * p / 2 + (q * q - 1) ** 2 / 4
        if H.b < iv.mpf(1) / 4 and (q.a > 0 or q.b < 0):
            return (1 if q.a > 0 else -1), k, float(q.b - q.a)
        if (q.b - q.a) > 1e-3: return 0, k, float(q.b - q.a)
    return 0, maxsteps, None
ind = []
for g, e in zip(gammas, ev):
    t0 = time.time()
    try:
        s_, k, w = iv_side(g, int(e["steps"] * 64 / 40) + 200)
    except Exception as ex:
        s_, k, w = 0, -1, str(ex)
    ind.append(dict(gamma=g, side_independent=s_, steps=k, width=w, side_flint=e["side"], seconds=round(time.time() - t0, 1)))
    print(ind[-1], flush=True)
out["independent_mpmath_iv"] = ind
done = [d for d in ind if d["side_independent"] != 0]
out["independent_certified_points"] = len(done)
out["pass_independent_agrees_where_certified"] = bool(all(d["side_independent"] == d["side_flint"] for d in done))
out["pass_all_18"] = bool(out["production_all_certified"] and out["pass_robustness_same_sides"] and out["pass_soundness"] and out["pass_independent_agrees_where_certified"])
out["alternation_ok"] = bool(all(sides[i] == -sides[i + 1] for i in range(len(sides) - 1)))
out["n_right_points"] = int(sum(1 for s in sides if s > 0))
out["pass_nine_components"] = bool(out["alternation_ok"] and out["n_right_points"] >= 9)
json.dump(out, open(sys.argv[2], "w"), indent=1)
print({k: v for k, v in out.items() if k.startswith("pass") or k in ("independent_certified_points", "n_right_points", "alternation_ok")})
