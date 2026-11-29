#!/usr/bin/env python3
"""DUFT  stage-wise check of the proof of Theorem C3-B (Steps 2 and 4), evaluated along true trajectories.
Step 2: |qtilde' + e grad V(qtilde)| <= e^2 [M2 |p| + K (|p|^2)(2|p| + e M1)]  (qtilde = exp_q(e p)), all t incl. initial layer
Step 4 (S^2 only): D+ d(qtilde, Y) <= e M2 d + |R|  with Y the gradient flow from qtilde(0).
Usage: c_steps.py out.json"""
import json, sys, os
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib
sph = importlib.import_module("d_c3_sphere")
su3 = importlib.import_module("d_c3_su3")


def sphere(out):
    a, B = sph.a, sph.B
    M1 = np.linalg.norm(a) + sph.Bop; M2 = sph.M2; K = 1.0
    q0 = np.array([0.3, 0.5, 0.8]); q0 /= np.linalg.norm(q0)
    e1 = np.cross(q0, [0, 0, 1.0]); e1 /= np.linalg.norm(e1); p0 = 0.9 * e1
    rows = []
    for g in (10, 20, 40, 80):
        e = 1 / g
        sol = solve_ivp(sph.rhs_second, [0, 1.0 * g * 0 + 6.0], np.concatenate([q0, p0]), args=(g,), method="DOP853",
                        rtol=1e-13, atol=1e-15, dense_output=True)
        qt = lambda t: sph.expmap(sol.sol(t)[:3], e * sol.sol(t)[3:])
        Yf = solve_ivp(lambda t, y: -e * sph.tgrad(y), [0, 6.0], qt(0.0), method="DOP853", rtol=1e-13, atol=1e-15, dense_output=True)
        h = 1e-5 / g
        r2, r4 = 0.0, 0.0
        for t in np.concatenate([np.linspace(1e-4, 6 * 0.2 / g * 5, 60), np.linspace(0.5, 5.9, 60)]):
            y = sol.sol(t); p = np.linalg.norm(y[3:])
            qdot = (qt(t + h) - qt(t - h)) / (2 * h)
            R = np.linalg.norm(qdot + e * sph.tgrad(qt(t)))
            bR = e * e * (M2 * p + K * p * p * (2 * p + e * M1))
            r2 = max(r2, R / bR)
            d = lambda tt: sph.dist(qt(tt), Yf.sol(tt))
            dd = (d(t + h) - d(t - h)) / (2 * h)
            if d(t) > 1e-6:
                r4 = max(r4, (dd) / (e * M2 * d(t) + R + 1e-300))
        rows.append(dict(gamma=g, max_ratio_step2=r2, max_ratio_step4=r4))
    ok = all(r["max_ratio_step2"] <= 1 and r["max_ratio_step4"] <= 1 for r in rows)
    return dict(rows=rows, pass_steps=bool(ok))


def lattice():
    rng = np.random.default_rng(20261127)
    beta, D = su3.beta, su3.D
    NL = su3.NL
    M1 = np.sqrt(NL) * 2 * (D - 1) * beta / np.sqrt(3); M2 = 8 / 3 * beta * (D - 1); K = 0.5
    U0 = np.array([su3.rand_su3(rng, 0.8) for _ in range(NL)])
    P0, _ = su3.project_G0(U0, np.array([su3.rand_su3_alg(rng) * 0.5 for _ in range(NL)]))
    nm = lambda Z: float(np.sqrt(-sum(np.trace(Z[l] @ Z[l]).real for l in range(NL))))
    rows = []
    for g in (10, 20, 40):
        e = 1 / g
        sol = solve_ivp(su3.rhs, [0, 4.0], su3.pack(U0, P0), args=(g,), method="DOP853", rtol=1e-12, atol=1e-14, dense_output=True)
        def qt(t):
            U, P = su3.unpack(sol.sol(t)); return np.array([expm(e * P[l]) @ U[l] for l in range(NL)])
        h = 2e-5 / g; worst = 0.0
        for t in np.concatenate([np.linspace(1e-3, 8 / g, 12), np.linspace(0.3, 3.9, 12)]):
            U, P = su3.unpack(sol.sol(t)); p = nm(P)
            Ut = qt(t); dUt = (qt(t + h) - qt(t - h)) / (2 * h)
            vel = np.array([dUt[l] @ np.conj(Ut[l].T) for l in range(NL)])     # left-trivialised velocity
            R = nm(vel + e * su3.grad(Ut))
            bR = e * e * (M2 * p + K * p * p * (2 * p + e * M1))
            worst = max(worst, R / bR)
        rows.append(dict(gamma=g, max_ratio_step2=worst))
    return dict(rows=rows, pass_steps=bool(all(r["max_ratio_step2"] <= 1 for r in rows)))


if __name__ == "__main__":
    res = dict(sphere=sphere(None), su3=lattice())
    res["pass_step2_step4_sphere"] = res["sphere"]["pass_steps"]; res["pass_step2_su3"] = res["su3"]["pass_steps"]
    json.dump(res, open(sys.argv[1], "w"), indent=1, default=float); print(json.dumps(res, indent=1, default=float))
