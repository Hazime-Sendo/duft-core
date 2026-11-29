#!/usr/bin/env python3
"""DUFT  C3 on SU(3)^L (3x3 periodic, D=2, Wilson action).
Right-trivialised (P=U_dot U^-1) damped geodesic system on a group with bi-invariant metric <X,Y>=-Tr XY:
   U' = P U ,  P' = -g P - grad V(U).
Checks: unitarity drift, Gauss momentum G_x(t)=e^{-g t}G_x(0) (=0 for G(0)=0),
Hessian bound  Hess V <= (8/3)*beta*(D-1)  (sampled),  slip-corrected order O(g^-2).
Usage: d_c3_su3.py out.json [quick]"""
import json, sys, time
import os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from d_bound import c3_bound
from scipy.integrate import solve_ivp
from scipy.linalg import expm, logm

Ls, beta, D = 3, 2.0, 2
sites = [(x, y) for x in range(Ls) for y in range(Ls)]
sid = {s: i for i, s in enumerate(sites)}
links = [(s, mu) for s in sites for mu in (0, 1)]
lid = {l: i for i, l in enumerate(links)}
NL = len(links)


def sh(s, mu, k=1):
    t = list(s); t[mu] = (t[mu] + k) % Ls; return tuple(t)


def tail(l):  # (source site, target site)
    s, mu = links[l]; return sid[s], sid[sh(s, mu)]


plaq = []   # each: list of (link index, +1/-1) in order
for s in sites:
    a = lid[(s, 0)]; b = lid[(sh(s, 0), 1)]; c = lid[(sh(s, 1), 0)]; d = lid[(s, 1)]
    plaq.append([(a, 1), (b, 1), (c, -1), (d, -1)])


def dag(M): return np.conj(np.swapaxes(M, -1, -2))
def ah_tl(R):
    A = (R - dag(R)) / 2
    tr = np.trace(A, axis1=-2, axis2=-1)
    return A - tr[..., None, None] * np.eye(3) / 3


def Vfun(U):
    v = 0.0
    for p in plaq:
        W = np.eye(3, dtype=complex)
        for l, sg in p: W = W @ (U[l] if sg > 0 else dag(U[l]))
        v += beta * (1 - np.trace(W).real / 3)
    return v


def grad(U):
    R = np.zeros_like(U)
    for p in plaq:
        n = len(p)
        for i, (l, sg) in enumerate(p):
            # W = A  U^{sg}  B  with cyclic rotation: B A = product of remaining factors after l
            M = np.eye(3, dtype=complex)
            for k in range(1, n):
                l2, s2 = p[(i + k) % n]
                M = M @ (U[l2] if s2 > 0 else dag(U[l2]))
            R[l] += (U[l] @ M) if sg > 0 else -(M @ dag(U[l]))
    A = R - dag(R)
    return (beta / 6) * (A - np.trace(A, axis1=-2, axis2=-1)[:, None, None] * np.eye(3) / 3)


def gauss(U, P):
    G = np.zeros((len(sites), 3, 3), dtype=complex)
    for l in range(NL):
        a, b = tail(l)
        G[a] += P[l]; G[b] -= dag(U[l]) @ P[l] @ U[l]
    return G


def project_G0(U, P):
    """remove component of P that carries Gauss charge (least squares on su(3)^L)."""
    # linear map P -> G ; solve min |dP| s.t. G(P+dP)=0 via pseudo-inverse on real coords
    basis = []
    lam = np.zeros((8, 3, 3), dtype=complex)
    g = [np.array(m, dtype=complex) for m in (
        [[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], [[1, 0, 0], [0, -1, 0], [0, 0, 0]],
        [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, -1j], [0, 0, 0], [1j, 0, 0]],
        [[0, 0, 0], [0, 0, 1], [0, 1, 0]], [[0, 0, 0], [0, 0, -1j], [0, 1j, 0]],
        np.diag([1, 1, -2]) / np.sqrt(3))]
    T = [1j * m / np.sqrt(2) for m in g]  # orthonormal: -Tr(T T)=1
    def gauss_c(Pc):
        Pm = np.einsum("lk,kab->lab", Pc.reshape(NL, 8), np.array(T))
        G = gauss(U, Pm)
        return np.array([[-np.trace(G[x] @ T[k]).real for k in range(8)] for x in range(len(sites))]).ravel()
    n = NL * 8
    A = np.zeros((len(sites) * 8, n))
    for j in range(n):
        e = np.zeros(n); e[j] = 1; A[:, j] = gauss_c(e)
    Pc = np.array([[-np.trace(P[l] @ T[k]).real for k in range(8)] for l in range(NL)]).ravel()
    Pc = Pc - np.linalg.pinv(A) @ (A @ Pc)
    return np.einsum("lk,kab->lab", Pc.reshape(NL, 8), np.array(T)), T


def rand_su3_alg(rng):
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); X = (X - X.conj().T) / 2
    return X - np.trace(X) / 3 * np.eye(3)


def rand_su3(rng, scale):
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); X = (X - X.conj().T) / 2
    X -= np.trace(X) / 3 * np.eye(3); return expm(scale * X)


def pack(U, P): return np.concatenate([U.ravel().view(float), P.ravel().view(float)])
def unpack(y):
    n = NL * 9 * 2
    return y[:n].view(complex).reshape(NL, 3, 3).copy(), y[n:].view(complex).reshape(NL, 3, 3).copy()


def rhs(t, y, g):
    U, P = unpack(y)
    return pack(P @ U, -g * P - grad(U))


def flow_rhs(s, y):
    U = y.view(complex).reshape(NL, 3, 3)
    return (-grad(U) @ U).ravel().view(float)


def dist(U1, U2):
    return float(np.sqrt(sum(-np.trace(logm(U1[l] @ dag(U2[l])) @ logm(U1[l] @ dag(U2[l]))).real for l in range(NL))))


def hess_ratio_max(rng, n=300):
    best = 0
    for _ in range(n):
        U = np.array([rand_su3(rng, 1.5) for _ in range(NL)])
        Xa = np.array([rand_su3_alg(rng) for _ in range(NL)]); nrm = np.sqrt(-sum(np.trace(a @ a).real for a in Xa)); Xa /= nrm
        h = 1e-3
        f = [Vfun(np.array([expm(e * Xa[l]) @ U[l] for l in range(NL)])) for e in (-h, 0, h)]
        best = max(best, abs((f[0] - 2 * f[1] + f[2]) / h**2))
    return best


def main(out, quick=False):
    rng = np.random.default_rng(20261127)
    res = {}
    # Hessian bound
    hm = hess_ratio_max(rng, 60 if quick else 300)
    res["hess_sup_sampled"] = hm; res["hess_bound_analytic_8/3*beta*(D-1)"] = 8 / 3 * beta * (D - 1)
    res["pass_hess"] = bool(hm <= 8 / 3 * beta * (D - 1) * (1 + 1e-6))
    # gradient check by finite difference
    U = np.array([rand_su3(rng, 1.2) for _ in range(NL)])
    Xa = np.array([rand_su3_alg(rng) * 0.3 for _ in range(NL)])
    h = 1e-6
    fd = (Vfun(np.array([expm(h * Xa[l]) @ U[l] for l in range(NL)])) - Vfun(np.array([expm(-h * Xa[l]) @ U[l] for l in range(NL)]))) / (2 * h)
    gr = grad(U); an = sum(-np.trace(Xa[l] @ gr[l]).real for l in range(NL)) * 1.0
    res["grad_fd_vs_analytic"] = [fd, an]; res["pass_grad"] = bool(abs(fd - an) < 1e-6 * max(1, abs(fd)))
    # dynamics
    U0 = np.array([rand_su3(rng, 0.8) for _ in range(NL)])
    Praw = np.array([rand_su3_alg(rng) for _ in range(NL)]) * 0.5
    P0, T = project_G0(U0, Praw)
    res["G0_norm_after_projection"] = float(np.abs(gauss(U0, P0)).max())
    Tend = 0.6
    gams = [5, 10, 20] if quick else [5, 10, 20, 40]
    rows = []
    for g in gams:
        t0 = time.time()
        sol = solve_ivp(rhs, [0, g * Tend], pack(U0, P0), args=(g,), method="DOP853", rtol=1e-10, atol=1e-12)
        UT, PT = unpack(sol.y[:, -1])
        unit = float(max(np.abs(dag(UT[l]) @ UT[l] - np.eye(3)).max() for l in range(NL)))
        Gmax = float(np.abs(gauss(UT, PT)).max())
        fl = lambda Ub: solve_ivp(flow_rhs, [0, Tend], Ub.ravel().view(float), method="DOP853", rtol=1e-11, atol=1e-13).y[:, -1].view(complex).reshape(NL, 3, 3)
        Uu = fl(U0)
        Uc = fl(np.array([expm(P0[l] / g) @ U0[l] for l in range(NL)]))
        nm = lambda Z: float(np.sqrt(-sum(np.trace(Z[l] @ Z[l]).real for l in range(NL))))
        M1 = float(np.sqrt(NL) * 2 * (D - 1) * beta / np.sqrt(3)); M2 = 8 / 3 * beta * (D - 1)
        Pbar = float(np.sqrt(2 * (0.5 * nm(P0) ** 2 + Vfun(U0))))
        W0 = nm(g * P0 + grad(U0))
        bnd = c3_bound(g, Tend, M1, M2, 0.5, Pbar, W0)
        rows.append(dict(gamma=g, theorem_bound=bnd, ratio_err_over_bound=dist(UT, Uc) / bnd, err_uncorr=dist(UT, Uu), err_slip=dist(UT, Uc),
                         unitarity_drift=unit, Gauss_max=Gmax, seconds=round(time.time() - t0, 1)))
        print(rows[-1], flush=True)
    g = np.array(gams, float)
    res["rows"] = rows
    res["slope_uncorr"] = float(np.polyfit(np.log(g), np.log([r["err_uncorr"] for r in rows]), 1)[0])
    res["slope_slip"] = float(np.polyfit(np.log(g), np.log([r["err_slip"] for r in rows]), 1)[0])
    res["pass_slope_uncorr"] = bool(abs(res["slope_uncorr"] + 1) < 0.25)
    res["pass_slope_slip"] = bool(res["slope_slip"] < -1.6)
    res["pass_theorem_bound"] = bool(all(r["err_slip"] <= r["theorem_bound"] for r in rows))
    res["pass_gauss"] = bool(max(r["Gauss_max"] for r in rows) < 1e-7)
    res["pass_unitarity"] = bool(max(r["unitarity_drift"] for r in rows) < 1e-7)
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "rows"}, indent=1))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "c3_su3.json", len(sys.argv) > 2)
