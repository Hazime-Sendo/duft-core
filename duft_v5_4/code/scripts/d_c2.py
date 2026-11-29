#!/usr/bin/env python3
"""DUFT  C2: lower bound for the order of the slow-manifold error.
(1) exact quadratic V=lam q^2/2 (mpmath, 60 digits): for EVERY base-point correction
    b = q0 + p0/g + c/g^2 the sup-error over s in [s0,T] is >= m*/g^2 with m*>0
    (minimax over c, Chebyshev argument), so order 2 cannot be improved by shifting the base point.
(2) p0=0 closed form xi(s)=lam q0 e^{-lam s}(1-lam s) checked against exact solution.
(3) nonlinear 1D (V=q^4/4+q^2/2): scan of c, slope -2 at best c; fixed p0 uncorrected slope -1.
Usage: d_c2.py out.json"""
import json, sys
import numpy as np
import mpmath as mp
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar

mp.mp.dps = 60
lam, q0, T, s0 = mp.mpf(1), mp.mpf(1), mp.mpf(2), mp.mpf("0.5")


def exact(g, p0, t):
    d = mp.sqrt(g * g - 4 * lam)
    r1, r2 = (-g + d) / 2, (-g - d) / 2
    return ((p0 - r2 * q0) * mp.e ** (r1 * t) - (p0 - r1 * q0) * mp.e ** (r2 * t)) / (r1 - r2)


def sup_err(g, p0, c, n=41):
    b = q0 + p0 / g + c / g**2
    ss = [s0 + (T - s0) * i / (n - 1) for i in range(n)]
    return max(abs(exact(g, p0, g * s) - b * mp.e ** (-lam * s)) for s in ss) * g**2


def main(out):
    res = {}
    # (2) closed form for p0 = 0
    g = mp.mpf(10) ** 4
    errs = [abs(g**2 * (exact(g, 0, g * s) - q0 * mp.e ** (-lam * s)) - lam * q0 * mp.e ** (-lam * s) * (1 - lam * s)) for s in (mp.mpf("0.5"), 1, 2)]
    res["p0=0_closed_form_residual"] = float(max(errs)); res["pass_closed_form"] = bool(max(errs) < 1e-3)
    # (1) minimax over c
    rows = []
    for p0v in (0, 1):
        for gv in (50, 200, 1000):
            f = lambda c: float(sup_err(mp.mpf(gv), mp.mpf(p0v), mp.mpf(c)))
            r = minimize_scalar(f, bounds=(-5, 5), method="bounded", options=dict(xatol=1e-6))
            rows.append(dict(p0=p0v, gamma=gv, c_opt=float(r.x), minimax_g2_err=float(r.fun), at_c0=f(0.0)))
            print(rows[-1], flush=True)
    res["minimax"] = rows
    res["pass_lower_bound_positive"] = bool(all(r["minimax_g2_err"] > 0.05 for r in rows))
    res["pass_stable_in_gamma"] = bool(all(abs(rows[i]["minimax_g2_err"] - rows[i + 1]["minimax_g2_err"]) < 0.05
                                           for i in (0, 1, 3, 4)))
    # analytic Chebyshev value for p0=0:  min_c max_s |lam q0 e^{-lam s}(1-lam s) - c e^{-lam s}|
    ss = np.linspace(float(s0), float(T), 4001)
    xi = np.exp(-ss) * (1 - ss)
    r = minimize_scalar(lambda c: np.max(np.abs(xi - c * np.exp(-ss))), bounds=(-5, 5), method="bounded", options=dict(xatol=1e-9))
    res["analytic_minimax_p0=0"] = float(r.fun)
    # (3) nonlinear
    V1 = lambda q: q**3 + q  # V'
    def sim(g, p0, c, qq0=1.0, TT=2.0):
        sol = solve_ivp(lambda t, y: [y[1], -V1(y[0]) - g * y[1]], [0, g * TT], [qq0, p0], method="DOP853", rtol=1e-13, atol=1e-15)
        b = qq0 + p0 / g + c / g**2
        fl = solve_ivp(lambda s, y: [-V1(y[0])], [0, TT], [b], method="DOP853", rtol=1e-13, atol=1e-15)
        return abs(sol.y[0, -1] - fl.y[0, -1])
    gs = np.array([20, 40, 80, 160, 320.0])
    e_unc = [sim(g, 1.0, 0, ) for g in gs]
    e_noslip = []
    for g in gs:
        sol = solve_ivp(lambda t, y: [y[1], -V1(y[0]) - g * y[1]], [0, g * 2.0], [1.0, 1.0], method="DOP853", rtol=1e-13, atol=1e-15)
        fl = solve_ivp(lambda s, y: [-V1(y[0])], [0, 2.0], [1.0], method="DOP853", rtol=1e-13, atol=1e-15)
        e_noslip.append(abs(sol.y[0, -1] - fl.y[0, -1]))
    res["nl_slope_no_slip"] = float(np.polyfit(np.log(gs), np.log(e_noslip), 1)[0])
    res["nl_slope_slip_c0"] = float(np.polyfit(np.log(gs), np.log(e_unc), 1)[0])
    res["pass_nl_no_slip_order1"] = bool(abs(res["nl_slope_no_slip"] + 1) < 0.15)
    res["pass_nl_slip_order2"] = bool(abs(res["nl_slope_slip_c0"] + 2) < 0.2)
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "c2.json")
