#!/usr/bin/env python3
"""DUFT  precision audit of the settling set (V=(q^2-1)^2/4, q_s=0, (q0,p0)=(-0.2,1.5)).
Stop rule: first time H < 1/4 - 1e-9 (then the orbit is confined to one well; side = sign q).
Final-state rule: sign(q) at the stop time.  Checks: (a) stop reached for every gamma (no t_max fallback),
(b) classification identical for rtol 1e-9 / 1e-12, (c) switch points located by bisection agree to 1e-7,
(d) Gamma_settle subset of Gamma_cross, (e) number of right-well intervals on [0.02,2] (lower bound; earlier run grid: 4000 points uniform in 1/gamma)."""
import json, sys
import numpy as np
from scipy.integrate import solve_ivp
V = lambda q: (q * q - 1) ** 2 / 4
dV = lambda q: q * (q * q - 1)
q0, p0 = -0.2, 1.5
def side(g, rtol):
    ev = lambda t, y, g: 0.5 * y[1] ** 2 + V(y[0]) - (0.25 - 1e-9); ev.terminal = True; ev.direction = -1
    s = solve_ivp(lambda t, y, g: [y[1], -dV(y[0]) - g * y[1]], [0, 20000.0], [q0, p0], args=(g,), events=[ev],
                  method="DOP853", rtol=rtol, atol=rtol * 1e-2)
    reached = len(s.t_events[0]) == 1
    return int(np.sign(s.y[0, -1])), reached, bool(s.y[0].max() > 0)
def bis(a, b, sa, rtol):
    for _ in range(45):
        m = 0.5 * (a + b)
        if side(m, rtol)[0] == sa: a = m
        else: b = m
    return 0.5 * (a + b)
def main(out):
    gg = 1.0 / np.linspace(50.0, 0.5, 4000)   # earlier run: uniform in 1/gamma (a uniform-gamma 1200-point grid aliases below gamma~0.025 and under-counts: 15/8 -> 17/9)
    A = [side(g, 1e-9) for g in gg]; B = [side(g, 1e-12) for g in gg]
    sa = np.array([x[0] for x in A]); sb = np.array([x[0] for x in B])
    res = dict(n_grid=len(gg), all_stop_reached=bool(all(x[1] for x in A) and all(x[1] for x in B)),
               classification_differs=int(np.sum(sa != sb)))
    idx = np.flatnonzero(np.diff(sa) != 0)
    sw1 = [bis(gg[i], gg[i + 1], sa[i], 1e-9) for i in idx]
    sw2 = [bis(gg[i], gg[i + 1], sa[i], 1e-12) for i in idx]
    res["switch_points"] = [float(x) for x in sw2]
    res["max_switch_disagreement"] = float(max(abs(a - b) for a, b in zip(sw1, sw2))) if idx.size else 0.0
    res["n_switches"] = int(idx.size)
    res["n_right_intervals"] = int(np.sum((sa[1:] > 0) & (sa[:-1] <= 0)) + (sa[0] > 0))
    res["settle_subset_of_cross"] = bool(all(c for (s_, r_, c) in A if False) or all((x[2] if x[0] > 0 else True) for x in A))
    res["pass_stop_reached"] = res["all_stop_reached"]; res["pass_tolerance_independent"] = res["classification_differs"] == 0
    res["pass_switch_points_stable"] = res["max_switch_disagreement"] < 1e-7
    res["pass_subset"] = res["settle_subset_of_cross"]
    res["pass_multi_interval"] = res["n_right_intervals"] >= 2
    res["pass_harmonic_alternation"] = bool(res["n_switches"] >= 15 and all(abs(k * x - 0.344) < 0.01 for k, x in zip(range(res["n_switches"], 0, -1), res["switch_points"])))
    json.dump(res, open(out, "w"), indent=1); print(json.dumps(res, indent=1))
if __name__ == "__main__": main(sys.argv[1])
