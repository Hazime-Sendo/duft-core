#!/usr/bin/env python3
"""check of the heuristic harmonic law (NOT a theorem).  V=(q^2-1)^2/4, (q0,p0)=(-1/5,3/2).
 (a) SymPy: A(1/4)=4/3 with A(E)=int_{-qt}^{qt} p dq = 2 int_0^{qt} sqrt(2(E-V)) dq  (one traversal between turning points = HALF period)
 (b) I = int_{1/4}^{H0} dE/A(E)
 (c) measured energy loss per traversal (between successive q=0 crossings) vs gamma*A(E)
 (d) fit of observed switching values gamma_k (k=1 largest) to I/(k+delta); observation and estimate kept apart.  usage: out.json [switch json]"""
import json, sys, numpy as np, sympy as sp
from scipy.integrate import quad, solve_ivp
V = lambda x: (x * x - 1) ** 2 / 4
H0 = 0.5 * 1.5**2 + V(-0.2)
out = {}
q, E = sp.symbols("q E", positive=True)
Asym = 2 * sp.integrate(sp.sqrt(sp.Rational(1, 2) * q**2 * (2 - q**2)), (q, 0, sp.sqrt(2)))
out["A_quarter_symbolic"] = str(sp.simplify(Asym)); out["pass_A_quarter"] = bool(sp.simplify(Asym - sp.Rational(4, 3)) == 0)
def A(Ev):
    qt = np.sqrt(1 + 2 * np.sqrt(Ev))
    return 2 * quad(lambda x: np.sqrt(max(2 * (Ev - V(x)), 0)), 0, qt, epsabs=1e-13, epsrel=1e-13, limit=200)[0]
I = quad(lambda Ev: 1 / A(Ev), 0.25, H0, epsabs=1e-12, epsrel=1e-12, limit=200)[0]
out["H0"] = float(H0); out["I"] = float(I)
# (c) energy loss per traversal
rows = []
for gam in [0.02, 0.05, 0.1]:
    ev = lambda t, y: y[0]; ev.direction = 0
    sol = solve_ivp(lambda t, y: [y[1], -y[0] * (y[0]**2 - 1) - gam * y[1]], [0, 400], [-0.2, 1.5], method="DOP853", rtol=1e-12, atol=1e-14, events=ev)
    te = sol.t_events[0]; ye = sol.y_events[0]
    En = 0.5 * ye[:, 1]**2 + V(ye[:, 0])   # q=0: V=1/4
    # use only passages while H>1/4 (both wells shared)
    k = [i for i in range(len(En) - 1) if En[i] > 0.25 and En[i + 1] > 0.25]
    pred = [gam * A(0.5 * (En[i] + En[i + 1])) for i in k]
    meas = [En[i] - En[i + 1] for i in k]
    # relative discrepancy: q=0 crossing energies are measured at q=0 so the traversal is between q=0 crossings = one HALF period
    rel = [abs(m_ - p_) / p_ for m_, p_ in zip(meas, pred)]
    rows.append(dict(gamma=gam, n_traversals=len(k), max_rel_dev=float(max(rel)) if rel else None, first_rel_dev=float(rel[0]) if rel else None))
out["energy_loss_check"] = rows
out["pass_energy_loss"] = bool(all(r["n_traversals"] > 0 and r["max_rel_dev"] < 0.08 for r in rows))
# (d) fit observed switches
sw = json.load(open(sys.argv[2]))["switch_points"]
g = np.array(sorted(sw, reverse=True))      # k=1 .. 17
k = np.arange(1, len(g) + 1)
out["observed_k_gamma_k"] = [float(x) for x in k * g]
# gamma_k = I/(k+delta): fit delta by least squares of 1/gamma_k = (k+delta)/I
slope, icpt = np.polyfit(k, 1 / g, 1)
out["fit"] = dict(I_fit=float(1 / slope), delta_fit=float(icpt / slope), I_theory=float(I))
out["fit"]["max_rel_dev_fit"] = float(max(abs(g - 1 / (slope * k + icpt)) / g))
out["status"] = "heuristic; observation (switch_points) and theoretical estimate (I/(k+delta)) kept separate; infinitely many boundaries, rigorous asymptotics, separatrix error estimates, higher-dim/gauge generalisation: OPEN"
json.dump(out, open(sys.argv[1], "w"), indent=1); print(json.dumps(out, indent=1))
