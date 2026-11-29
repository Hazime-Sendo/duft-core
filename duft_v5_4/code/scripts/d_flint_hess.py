#!/usr/bin/env python3
"""DUFT  ball-arithmetic (python-flint, 200 bit) enclosure of the SU(3)^L Wilson Hessian
along bi-invariant geodesics:  V''(X) = -(beta/3) sum_p Re Tr W_p''  for U_l -> exp(eps X_l) U_l.
Acceptance (finite examples only; NOT a proof of the analytic bound):
   upper endpoint of enclosure of  V''(X)/|X|^2  <=  (8/3) beta (D-1).
Usage: d_flint_hess.py out.json [n]"""
import json, sys
import numpy as np
from flint import acb, acb_mat, arb, ctx

ctx.prec = 200
Ls, beta, D = 3, 2.0, 2
sites = [(x, y) for x in range(Ls) for y in range(Ls)]
sid = {s: i for i, s in enumerate(sites)}
links = [(s, mu) for s in sites for mu in (0, 1)]
lid = {l: i for i, l in enumerate(links)}
NL = len(links)
sh = lambda s, mu: tuple((s[i] + (1 if i == mu else 0)) % Ls for i in range(2))
plaq = []
for s in sites:
    plaq.append([(lid[(s, 0)], 1), (lid[(sh(s, 0), 1)], 1), (lid[(sh(s, 1), 0)], -1), (lid[(s, 1)], -1)])


def to_acb(M):
    return acb_mat([[acb(float(M[i, j].real), float(M[i, j].imag)) for j in range(3)] for i in range(3)])


def dag(A):
    return acb_mat([[A[j, i].conjugate() for j in range(3)] for i in range(3)])


def lie(rng):
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); X = (X - X.conj().T) / 2
    return X - np.trace(X) / 3 * np.eye(3)


def trace(A): return A[0, 0] + A[1, 1] + A[2, 2]


def one(rng, Unp=None, Xnp=None):
    # exact-as-ball group elements U=exp(Y), tangent X (floats are taken as exact dyadic rationals)
    if Unp is None:
        Ys = [to_acb(0.7 * lie(rng)) for _ in range(NL)]
        Us = [Y.exp() for Y in Ys]
        Xs = [lie(rng) for _ in range(NL)]
    else:
        Us = [to_acb(u) for u in Unp]; Xs = list(Xnp)
    Xa = [to_acb(x) for x in Xs]
    nrm2 = sum((-trace(x * x)).real for x in Xa)
    Vpp = arb(0)
    I = acb_mat(3, 3, [1, 0, 0, 0, 1, 0, 0, 0, 1])
    for p in plaq:
        # factor value and first/second derivative at eps=0
        F, F1, F2 = [], [], []
        for l, sg in p:
            U, X = Us[l], Xa[l]
            if sg > 0:
                F.append(U); F1.append(X * U); F2.append(X * X * U)
            else:
                Ud = dag(U); F.append(Ud); F1.append(-(Ud * X)); F2.append(Ud * X * X)
        n = 4
        def prod(sel):
            M = I
            for k in range(n): M = M * sel[k]
            return M
        tot = acb(0)
        for i in range(n):
            sel = list(F); sel[i] = F2[i]; tot += trace(prod(sel))
        for i in range(n):
            for j in range(i + 1, n):
                sel = list(F); sel[i] = F1[i]; sel[j] = F1[j]; tot += 2 * trace(prod(sel))
        Vpp += -(beta / 3) * tot.real
    return Vpp / nrm2


def main(out, n=40):
    rng = np.random.default_rng(20261127)
    ub = 8 / 3 * beta * (D - 1)
    rows = []
    for _ in range(n):
        r = one(rng)
        rows.append((float(r.mid()), float(r.rad()), float((r.mid() + r.rad()))))
    mx = max(r[2] for r in rows)
    res = dict(n=n, prec_bits=200, max_upper_endpoint=mx, analytic_bound=ub, max_ball_radius=max(r[1] for r in rows),
               pass_enclosure_below_bound=bool(mx <= ub), samples=rows[:5])
    json.dump(res, open(out, "w"), indent=1); print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "flint_hess.json", int(sys.argv[2]) if len(sys.argv) > 2 else 40)
