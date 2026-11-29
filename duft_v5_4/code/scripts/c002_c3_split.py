#!/usr/bin/env python3
"""DUFT  C3 three-way split on S^2 (theta=1/gamma, comparison time s=t/gamma, T=1.5):
 (a) corrected variable  sup_{s in [0,T]} d(q~(gamma s), Phi_s(q~0))   ~ theta^2   (slope -2, whole interval)
 (b) original variable   sup_{s in [0,T]} d(q(gamma s),  Phi_s(q~0))   ~ theta     (slope -1, initial layer included)
 (c) original variable   sup_{s in [s_g,T]} same,  s_g=(2/g^2) ln(g^2 W0)  ~ theta^2 (slope -2, after layer)
Also d(q0,q~0)=theta|p0| (injectivity radius pi >> theta|p0|: minimizing geodesic, equality holds)."""
import json, sys, os
import numpy as np
from scipy.integrate import solve_ivp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import d_c3_sphere as S

def go(g, T=1.5):
    q0 = np.array([0.3, 0.5, 0.8]); q0 /= np.linalg.norm(q0)
    e1 = np.cross(q0, [0, 0, 1.0]); e1 /= np.linalg.norm(e1); p0 = 0.9 * e1
    th = 1.0 / g
    sol = solve_ivp(S.rhs_second, [0, g * T], np.concatenate([q0, p0]), args=(g,), method="DOP853",
                    rtol=1e-12, atol=1e-14, dense_output=True)
    qt0 = S.expmap(q0, th * p0)
    fl = solve_ivp(S.rhs_grad, [0, T], qt0, method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
    W0 = np.linalg.norm(g * p0 + S.tgrad(q0))
    sg = (2 / g**2) * np.log(g**2 * W0)
    ss = np.linspace(0, T, 1500)
    ea = eb = ec = 0.0
    for s in ss:
        y = sol.sol(g * s); q, p = y[:3], y[3:]
        qt = S.expmap(q, th * p); ref = fl.sol(s)
        ea = max(ea, S.dist(qt, ref)); d = S.dist(q, ref); eb = max(eb, d)
        if s >= sg: ec = max(ec, d)
    return ea, eb, ec, sg, S.dist(q0, qt0) - th * np.linalg.norm(p0)

gs = np.array([20, 40, 80, 160, 320.0]); R = [go(g) for g in gs]
sl = lambda i: float(np.polyfit(np.log(gs), np.log([r[i] for r in R]), 1)[0])
res = dict(gammas=gs.tolist(), err_corrected=[r[0] for r in R], err_original_all=[r[1] for r in R],
           err_original_after_layer=[r[2] for r in R], s_gamma=[r[3] for r in R],
           slope_a=sl(0), slope_b=sl(1), slope_c=sl(2), dist_minus_length=[r[4] for r in R])
# earlier run: the three end-time conventions s_gamma(delta)=2 gamma^-2 ln max(1, W0/delta), delta = 1, 1/gamma, 1/gamma^2 (W0 of this run)
res["end_times_note"] = "s_gamma(1)=2g^-2 ln max(1,W0), s_gamma(1/g)=2g^-2 ln max(1,g W0), s_gamma(1/g^2)=2g^-2 ln(g^2 W0) (used above)"
res["pass_a"] = abs(res["slope_a"] + 2) < 0.2
res["pass_b"] = abs(res["slope_b"] + 1) < 0.15
res["pass_c"] = abs(res["slope_c"] + 2) < 0.25
res["pass_dist_eq_length"] = bool(max(abs(x) for x in res["dist_minus_length"]) < 1e-12)
json.dump(res, open(sys.argv[1], "w"), indent=1); print(json.dumps(res, indent=1))
