#!/usr/bin/env python3
"""DUFT  C3 on S^2: damped geodesic-gradient system vs. gradient flow.
Checks (i) |w| layer bound, (ii) O(1/g) error without slip correction,
(iii) O(1/g^2) with geometric slip q~ = exp_q(p/g).  Writes JSON to argv[1]."""
import json, sys
import os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from d_bound import c3_bound
from scipy.integrate import solve_ivp

rng = np.random.default_rng(20261127)
a = np.array([0.7, -0.4, 0.5])
B = np.array([[0.6, 0.2, 0.0], [0.2, -0.3, 0.1], [0.0, 0.1, 0.4]])
Bop = np.linalg.norm(B, 2)
M2 = 2 * Bop + np.linalg.norm(a)            # analytic bound on |Hess V|


def gradamb(x):
    return a + B @ x


def tgrad(x):
    g = gradamb(x)
    return g - (x @ g) * x


def rhs_second(t, y, g):
    x, v = y[:3], y[3:]
    acc = -g * v - tgrad(x) - (v @ v) * x       # damped geodesic eq. on unit S^2
    return np.concatenate([v, acc])


def rhs_grad(s, x):
    return -tgrad(x)


def expmap(x, u):
    n = np.linalg.norm(u)
    return x if n < 1e-300 else x * np.cos(n) + u / n * np.sin(n)


def dist(x, y):
    return float(np.arctan2(np.linalg.norm(np.cross(x, y)), x @ y))


def run(g, q0, p0, T):
    # q(t), t=g*s ;  compare at s=T  (t = g*T)
    sol = solve_ivp(rhs_second, [0, g * T], np.concatenate([q0, p0]), args=(g,),
                    method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
    qT = sol.y[:3, -1]
    # layer bound for w = g p + grad V (tangent)
    ts = np.linspace(0, min(g * T, 40.0 / g * 6), 400)
    Y = sol.sol(ts)
    P = max(np.linalg.norm(Y[3:], axis=0).max(), np.linalg.norm(p0))
    w = np.array([g * Y[3:, i] + tgrad(Y[:3, i]) for i in range(len(ts))])
    wn = np.linalg.norm(w, axis=1)
    w0 = wn[0]
    bound = w0 * np.exp(-g * ts) + (M2 * P / g) * (1 - np.exp(-g * ts))
    return qT, float(np.max(wn - bound)), P


def flow(x0, T):
    s = solve_ivp(rhs_grad, [0, T], x0, method="DOP853", rtol=1e-13, atol=1e-15)
    return s.y[:, -1]


def main(out):
    T = 1.5
    q0 = np.array([0.3, 0.5, 0.8]); q0 /= np.linalg.norm(q0)
    e1 = np.cross(q0, [0, 0, 1.0]); e1 /= np.linalg.norm(e1)
    p0 = 0.9 * e1                                  # fixed O(1) initial momentum
    gams = [10, 20, 40, 80, 160, 320]
    rows = []
    for g in gams:
        qT, viol, P = run(g, q0, p0, T)
        Qu = flow(q0, T)                           # uncorrected base point
        Qc = flow(expmap(q0, p0 / g), T)           # slip-corrected base point
        M1 = np.linalg.norm(a) + Bop
        Vmin = -(np.linalg.norm(a) + Bop / 2)
        Pbar = float(np.sqrt(2 * (0.5 * p0 @ p0 + (a @ q0 + 0.5 * q0 @ B @ q0) - Vmin)))
        W0 = float(np.linalg.norm(g * p0 + tgrad(q0)))
        bnd = c3_bound(g, T, M1, M2, 1.0, Pbar, W0)
        rows.append(dict(gamma=g, err_uncorr=dist(qT, Qu), err_slip=dist(qT, Qc),
                         w_bound_violation=viol, Pmax=P, theorem_bound=bnd, ratio_err_over_bound=dist(qT, Qc) / bnd))
    g = np.array(gams, float)
    s_u = np.polyfit(np.log(g), np.log([r["err_uncorr"] for r in rows]), 1)[0]
    s_c = np.polyfit(np.log(g[:-1]), np.log([r["err_slip"] for r in rows[:-1]]), 1)[0]
    res = dict(rows=rows, slope_uncorrected=s_u, slope_slip_corrected=s_c, M2_bound=M2,
               pass_slope_uncorr=bool(abs(s_u + 1) < 0.15),
               pass_slope_slip=bool(abs(s_c + 2) < 0.3),
               pass_theorem_bound=bool(all(r['err_slip'] <= r['theorem_bound'] for r in rows)),
               pass_w_bound=bool(max(r["w_bound_violation"] for r in rows) <= 1e-9))
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "rows"}, indent=1))
    for r in rows:
        print(r)
    return res


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "c3_sphere.json")
