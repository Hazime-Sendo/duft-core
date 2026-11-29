#!/usr/bin/env python3
"""scan over ALL initial points A of the circle for the comparison gradient flow (A and A+2pi identified).
min_A sup_{s in [s0,T]} d_S1(q(gamma s), Phi_s(A)) / theta^2 compared with m*q0 (Prop. B2).  usage: v53_circle_scan.py out.json"""
import json, sys, numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar
a_, bb = 1.5, 2.6
def chi(x):
    if x <= a_: return 1.0
    if x >= bb: return 0.0
    u = (x - a_) / (bb - a_); h = lambda y: np.exp(-1 / y) if y > 0 else 0.0
    return h(1 - u) / (h(1 - u) + h(u))
def wrap(q): return (q + np.pi) % (2 * np.pi) - np.pi
def dV(q):
    qq = wrap(q); return qq * chi(abs(qq))
s0, T = 0.5, 2.0; q0, p0 = 0.5, 1.0
ss = np.linspace(s0, T, 301)
# m for lam=1, [s0,T]; weights w=exp(-s), a(s)=q0*(1-s)
aa = q0 * (1 - ss); ww = np.exp(-ss)
m_q0 = minimize_scalar(lambda b: np.max(ww * np.abs(aa - b)), bounds=(-3, 3), method="bounded", options=dict(xatol=1e-13)).fun
out = dict(m_times_q0=float(m_q0), rows=[])
As = np.linspace(-np.pi, np.pi, 1441, endpoint=False)
for gam in [40, 80, 160]:
    th = 1 / gam
    sol = solve_ivp(lambda t, y: [y[1], -dV(y[0]) - gam * y[1]], [0, gam * T], [q0, p0], method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
    qs = np.array([sol.sol(gam * x)[0] for x in ss])
    best = (1e9, None)
    vals = []
    for A in As:
        g = solve_ivp(lambda s, y: [-dV(y[0])], [0, T], [A], method="DOP853", rtol=1e-11, atol=1e-13, t_eval=ss)
        d = np.abs(wrap(qs - g.y[0])).max()
        vals.append(d)
        if d < best[0]: best = (d, float(A))
    vals = np.array(vals)
    # coarse grid cannot resolve O(theta^2) minimum: refine locally (the error is piecewise smooth, quasi-convex near the minimiser)
    step = As[1] - As[0]
    def sup_at(A):
        g = solve_ivp(lambda s, y: [-dV(y[0])], [0, T], [A], method="DOP853", rtol=1e-12, atol=1e-14, t_eval=ss)
        return np.abs(wrap(qs - g.y[0])).max()
    rr = minimize_scalar(sup_at, bounds=(best[1] - 2 * step, best[1] + 2 * step), method="bounded", options=dict(xatol=1e-15))
    best = (min(best[0], rr.fun), float(rr.x))
    # also periodic identification: A and A+2pi give the same flow by construction (wrap in dV)
    far = vals[np.abs(As) > a_]
    out["rows"].append(dict(gamma=gam, min_over_A_over_theta2=float(best[0] * gam**2), argmin_A=best[1],
                            min_over_A_outside_quadratic_region=float(far.min()), min_outside_over_theta2=float(far.min() * gam**2)))
r = out["rows"]
out["pass"] = bool(all(x["min_over_A_over_theta2"] >= out["m_times_q0"] - 0.02 for x in r)
                   and r[-1]["min_over_A_over_theta2"] < out["m_times_q0"] + 0.01
                   and all(x["min_outside_over_theta2"] > 10 * x["min_over_A_over_theta2"] for x in r))
json.dump(out, open(sys.argv[1], "w"), indent=1); print(json.dumps(out, indent=1))
