#!/usr/bin/env python3
"""DUFT  C11: inertial barrier crossing and dissipative settling.
1D double well V=(q^2-1)^2/4, barrier q_s=0, V_s=1/4, start q0 in (-1,0), p0>0.
 T1 no crossing if H0<V_s;  T2 Gamma_cross is [0,g_c);  T3 g_c < p0/(q_s-q0);
 T4 Gamma_settle (final well = right) can be a union of several intervals.
2D curved-valley search for a non-interval Gamma_cross.  Usage: d_c11.py out.json"""
import json, sys
import numpy as np
from scipy.integrate import solve_ivp

V = lambda q: (q * q - 1) ** 2 / 4
dV = lambda q: q * (q * q - 1)


def traj1(g, q0, p0, tmax=400.0):
    ev = lambda t, y, g: y[0] - 0.0
    ev.terminal = False; ev.direction = 1
    def trapped(t, y, g):  # energy below barrier => no further crossing
        return 0.5 * y[1] ** 2 + V(y[0]) - (0.25 - 1e-9)
    trapped.terminal = True; trapped.direction = -1
    return solve_ivp(lambda t, y, g: [y[1], -dV(y[0]) - g * y[1]], [0, tmax], [q0, p0], args=(g,),
                     events=[ev, trapped], method="DOP853", rtol=1e-11, atol=1e-13)


def crosses(g, q0, p0):
    s = traj1(g, q0, p0)
    return len(s.t_events[0]) > 0 or (s.y[0].max() > 0)


def final_side(g, q0, p0):
    s = traj1(g, q0, p0, tmax=2000.0)
    if g == 0: return 0
    return int(np.sign(s.y[0, -1])) if s.t[-1] < 2000.0 else int(np.sign(s.y[0, -1]))


def bisect_gc(q0, p0, hi=50.0):
    lo = 1e-6
    if not crosses(lo, q0, p0): return 0.0
    if crosses(hi, q0, p0): return float("inf")
    for _ in range(50):
        m = 0.5 * (lo + hi)
        lo, hi = (m, hi) if crosses(m, q0, p0) else (lo, m)
    return 0.5 * (lo + hi)


def main(out):
    res = {}
    q0, p0 = -0.8, 1.0
    H0 = 0.5 * p0**2 + V(q0)
    # T1: below mountain pass, any g
    res["T1"] = dict(H0_below=0.5 * 0.4**2 + V(q0), any_cross=any(crosses(g, q0, 0.4) for g in np.linspace(1e-3, 3, 60)))
    # T2/T3: interval structure, bound
    gc = bisect_gc(q0, p0)
    gs = np.linspace(1e-3, 3 * gc, 200)
    flags = [crosses(g, q0, p0) for g in gs]
    changes = int(np.sum(np.diff(np.array(flags, int)) != 0))
    res["T2"] = dict(H0=H0, gamma_c=gc, sign_changes_on_grid=changes, interval=bool(changes <= 1 and flags[0]))
    bound = p0 / (0 - q0)
    res["T3"] = dict(bound_p0_over_distance=bound, gamma_c=gc, holds=bool(gc < bound))
    # scan over initial data for T2/T3
    viol, nint = 0, 0
    rng = np.random.default_rng(7)
    for _ in range(40):
        a = rng.uniform(-0.98, -0.05); b = rng.uniform(0.05, 2.5)
        if 0.5 * b * b + V(a) <= 0.25: continue
        g_c = bisect_gc(a, b); nint += 1
        gg = np.linspace(1e-3, 1.5 * max(g_c, 0.1), 60)
        f = np.array([crosses(g, a, b) for g in gg], int)
        if np.sum(np.abs(np.diff(f))) > 1 or g_c >= b / (0 - a) + 1e-9: viol += 1
    res["T2T3_random"] = dict(tested=nint, violations=viol)
    # T4: settling pattern
    q0b, p0b = -0.2, 1.5
    gg = np.linspace(0.02, 2.0, 400)
    side = np.array([final_side(g, q0b, p0b) for g in gg])
    ch = np.flatnonzero(np.diff(side) != 0)
    res["T4"] = dict(q0=q0b, p0=p0b, n_sign_changes=int(len(ch)), change_gammas=[float(gg[i]) for i in ch][:12],
                     n_right_intervals=int(np.sum((side[1:] > 0) & (side[:-1] <= 0)) + (side[0] > 0)))
    # 2D curved valley: V=(x^2-1)^2/4 + k (y - c x^2)^2 ; barrier at x=0: min_y V = 1/4 -> same level
    k, cc = 3.0, 1.0
    V2 = lambda x, y: (x * x - 1) ** 2 / 4 + k * (y - cc * x * x) ** 2
    def f2(t, z, g):
        x, y, px, py = z
        r = (y - cc * x * x)
        return [px, py, -(x * (x * x - 1) - 4 * k * cc * x * r) - g * px, -(2 * k * r) - g * py]
    def cross2(g, z0):
        ev = lambda t, z, g: z[0]; ev.terminal = True; ev.direction = 1
        tr = lambda t, z, g: 0.5 * (z[2] ** 2 + z[3] ** 2) + V2(z[0], z[1]) - 0.25 + 1e-9; tr.terminal = True; tr.direction = -1
        s = solve_ivp(f2, [0, 200], z0, args=(g,), events=[ev, tr], method="DOP853", rtol=1e-10, atol=1e-12)
        return len(s.t_events[0]) > 0
    best = None; rng = np.random.default_rng(11)
    nonint = 0; tested = 0
    gg2 = np.linspace(0.02, 3.0, 60)
    for _ in range(120):
        z0 = [rng.uniform(-1.3, -0.3), rng.uniform(-0.5, 1.2), rng.uniform(-1, 2.5), rng.uniform(-2, 2)]
        if 0.5 * (z0[2] ** 2 + z0[3] ** 2) + V2(z0[0], z0[1]) <= 0.25: continue
        tested += 1
        f = np.array([cross2(g, z0) for g in gg2], int)
        runs = int(np.sum(np.diff(f) == 1) + (f[0] == 1))
        if runs >= 2 and best is None:
            best = dict(z0=[float(v) for v in z0], runs=runs, pattern="".join(map(str, f)))
        nonint += runs >= 2
    res["2D_search"] = dict(tested=tested, with_multiple_intervals=int(nonint), example=best)
    res["pass_T1"] = not res["T1"]["any_cross"]
    res["pass_T2"] = res["T2"]["interval"] and res["T2T3_random"]["violations"] == 0
    res["pass_T3"] = res["T3"]["holds"]
    res["pass_T4_multi_interval_found"] = res["T4"]["n_right_intervals"] >= 2
    json.dump(res, open(out, "w"), indent=1, default=float)
    print(json.dumps(res, indent=1, default=float))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "c11.json")
