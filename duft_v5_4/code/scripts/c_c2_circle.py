#!/usr/bin/env python3
"""DUFT  C2 on the circle S^1 (compact, flat): V=1-cos q, V'=sin q, (q0,p0)=(1,1), T=2.
slope without slip -1, with slip -2; plus the uniform-in-time vs fixed-time distinction on [s0,T] vs s=1/lambda-type zero."""
import json, sys
import numpy as np
from scipy.integrate import solve_ivp
def run(g, slip, T=2.0, q0=1.0, p0=1.0):
    sol = solve_ivp(lambda t, y: [y[1], -np.sin(y[0]) - g * y[1]], [0, g * T], [q0, p0], method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
    b = q0 + (p0 / g if slip else 0.0)
    fl = solve_ivp(lambda s, y: [-np.sin(y[0])], [0, T], [b], method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
    ss = np.linspace(0.5, T, 80)
    err = np.abs(np.array([sol.sol(g * s)[0] for s in ss]) - fl.sol(ss)[0])
    return err.max(), err[-1]
gs = np.array([20, 40, 80, 160, 320.0])
u = [run(g, False) for g in gs]; c = [run(g, True) for g in gs]
res = dict(slope_noslip_unif=float(np.polyfit(np.log(gs), np.log([x[0] for x in u]), 1)[0]),
           slope_slip_unif=float(np.polyfit(np.log(gs), np.log([x[0] for x in c]), 1)[0]),
           slope_slip_fixedT=float(np.polyfit(np.log(gs), np.log([x[1] for x in c]), 1)[0]))
res["pass_noslip_order1"] = abs(res["slope_noslip_unif"] + 1) < 0.15
res["pass_slip_order2"] = abs(res["slope_slip_unif"] + 2) < 0.2
json.dump(res, open(sys.argv[1], "w"), indent=1); print(json.dumps(res, indent=1))
