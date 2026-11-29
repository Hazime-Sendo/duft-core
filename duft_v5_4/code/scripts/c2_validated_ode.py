#!/usr/bin/env python3
"""DUFT  validated (rigorous) enclosure of orbits of  q'=p, p'=-(q^3-q)-g p  (V=(q^2-1)^2/4)
with python-flint ball arithmetic (400 bit): Taylor method (order N, Lagrange remainder from an a-priori Picard
enclosure) with Lohner's QR wrapping control, state = m + A r (m centre, A exact 2x2 matrix, r interval vector).
certify_side(g): returns (side, t, H_upper, radius) when at a node H<1/4 (certain) and sign(q) is certain; then, since H is
non-increasing and V(0)=1/4>H, the orbit is confined to one well and converges to (+-1,0)."""
import sys
import numpy as np
from flint import arb, arb_mat, ctx
from scipy.integrate import solve_ivp

ctx.prec = 400
N = 24
HSTEP = arb(1) / 40

def conv(a, b, k):
    return sum((a[i] * b[k - i] for i in range(k + 1)), arb(0))

def coeffs(q0, p0, g, n):
    q = [q0]; p = [p0]; s2 = []; s3 = []
    for k in range(n):
        s2.append(conv(q, q, k)); s3.append(conv(s2, q, k))
        q.append(p[k] / (k + 1)); p.append((-s3[k] + q[k] - g * p[k]) / (k + 1))
    return q, p, s2

def var_coeffs(s2, u0, v0, g, n):
    """linearised system u'=v, v'=-(3 q^2-1) u - g v ; s2 = series of q^2"""
    u = [u0]; v = [v0]; w = [3 * s2[0] - 1]
    for k in range(n):
        wk = (3 * s2[k] - (1 if k == 0 else 0))
        # series of (3q^2-1)u at order k
        t = sum(((3 * s2[i] - (1 if i == 0 else 0)) * u[k - i] for i in range(k + 1)), arb(0))
        u.append(v[k] / (k + 1)); v.append((-t - g * v[k]) / (k + 1))
    return u, v

def horner(c, h):
    r = arb(0)
    for ck in reversed(c): r = r * h + ck
    return r

def fvec(q, p, g): return p, -(q * q * q - q) - g * p

def apriori(qx, px, g, h):
    unit = arb(0).union(h)
    fq0, fp0 = fvec(qx, px, g)
    mag = max(float(abs(fq0).upper()), float(abs(fp0).upper()), 1e-30)
    r = arb(mag * float(h.mid()) * 1.5 + 1e-30)
    for _ in range(100):
        qb, pb = qx + arb(0, r), px + arb(0, r)
        fq, fp = fvec(qb, pb, g)
        qy, py = qx + unit * fq, px + unit * fp
        if qb.contains(qy) and pb.contains(py): return qb, pb
        r = r * 2
    raise RuntimeError("a-priori enclosure failed")

def var_apriori(qb, h, g, col):
    unit = arb(0).union(h)
    e = [arb(1), arb(0)] if col == 0 else [arb(0), arb(1)]
    R = arb(float(h.mid()) * 3 + 1e-30)
    for _ in range(100):
        ub, vb = e[0] + arb(0, R), e[1] + arb(0, R)
        du, dv = vb, -(3 * qb * qb - 1) * ub - g * vb
        uy, vy = e[0] + unit * du, e[1] + unit * dv
        if ub.contains(uy) and vb.contains(vy): return ub, vb
        R = R * 2
    raise RuntimeError("variational a-priori enclosure failed")

def step(m, A, r, g, h):
    # hull of the current state set
    X = [m[0] + A[0, 0] * r[0] + A[0, 1] * r[1], m[1] + A[1, 0] * r[0] + A[1, 1] * r[1]]
    qb, pb = apriori(X[0], X[1], g, h)
    # centre map with remainder
    cq, cp, _ = coeffs(m[0], m[1], g, N)
    cqb, cpb, _ = coeffs(qb, pb, g, N)
    yq = horner(cq[:N], h) + cqb[N] * h ** N
    yp = horner(cp[:N], h) + cpb[N] * h ** N
    # Jacobian over the hull
    hq, hp, hs2 = coeffs(X[0], X[1], g, N)
    bq, bp, bs2 = coeffs(qb, pb, g, N)
    cols = []
    for col in range(2):
        u0, v0 = (arb(1), arb(0)) if col == 0 else (arb(0), arb(1))
        uc, vc = var_coeffs(hs2, u0, v0, g, N)
        ub, vb = var_apriori(qb, h, g, col)
        ubc, vbc = var_coeffs(bs2, ub, vb, g, N)
        cols.append((horner(uc[:N], h) + ubc[N] * h ** N, horner(vc[:N], h) + vbc[N] * h ** N))
    J = arb_mat([[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]])
    M = J * A
    Mm = np.array([[float(M[i, j].mid()) for j in range(2)] for i in range(2)])
    Qf, _ = np.linalg.qr(Mm)
    An = arb_mat([[arb(float(Qf[i, j])) for j in range(2)] for i in range(2)])
    Ai = An.inv()
    c = [yq.mid(), yp.mid()]
    z = [yq - c[0] + 0, yp - c[1] + 0]
    z = [yq - c[0], yp - c[1]]
    Bm = Ai * M
    rn = [Bm[0, 0] * r[0] + Bm[0, 1] * r[1] + Ai[0, 0] * z[0] + Ai[0, 1] * z[1],
          Bm[1, 0] * r[0] + Bm[1, 1] * r[1] + Ai[1, 0] * z[0] + Ai[1, 1] * z[1]]
    return c, An, rn

def hull(m, A, r):
    return [m[0] + A[0, 0] * r[0] + A[0, 1] * r[1], m[1] + A[1, 0] * r[0] + A[1, 1] * r[1]]

def energy(q, p): return p * p / 2 + (q * q - 1) ** 2 / 4

def first_time_below(g, margin=1e-3):
    ev = lambda t, y: 0.5 * y[1] ** 2 + (y[0] ** 2 - 1) ** 2 / 4 - (0.25 - margin)
    ev.terminal = True; ev.direction = -1
    s = solve_ivp(lambda t, y: [y[1], -(y[0] ** 3 - y[0]) - g * y[1]], [0, 4000.0], [-0.2, 1.5], events=ev,
                  method="DOP853", rtol=1e-12, atol=1e-14)
    return s.t[-1], int(np.sign(s.y[0, -1]))

def configure(order=24, hstep_den=40, prec=400):
    """change the integrator parameters (used by the robustness audit)"""
    global N, HSTEP
    N = order; HSTEP = arb(1) / hstep_den; ctx.prec = prec

def propagate(g_float, nsteps):
    """validated enclosure of the state after nsteps steps (for soundness tests)"""
    g = arb(g_float); q0, p0 = arb(-1) / 5, arb(3) / 2
    m = [q0.mid(), p0.mid()]; r = [arb(0, q0.rad()), arb(0, p0.rad())]
    A = arb_mat([[arb(1), arb(0)], [arb(0), arb(1)]])
    for _ in range(nsteps): m, A, r = step(m, A, r, g, HSTEP)
    return hull(m, A, r)

def certify_evidence(g_float, margin=1e-3):
    """as certify_side, but returns the full evidence record"""
    from fractions import Fraction
    g = arb(g_float); t_est, _ = first_time_below(g_float, margin)
    q0, p0 = arb(-1) / 5, arb(3) / 2
    m = [q0.mid(), p0.mid()]; r = [arb(0, q0.rad()), arb(0, p0.rad())]
    A = arb_mat([[arb(1), arb(0)], [arb(0), arb(1)]])
    maxrad = 0.0; nsteps = int(t_est * 40) + 80
    for k in range(1, nsteps * 3):
        m, A, r = step(m, A, r, g, HSTEP)
        qx, px = hull(m, A, r)
        maxrad = max(maxrad, float(qx.rad()), float(px.rad()))
        H = energy(qx, px)
        if H < arb(1) / 4 and (qx > 0 or qx < 0):
            fr = Fraction(float(g_float))
            return dict(gamma_float=float(g_float), gamma_hex=float(g_float).hex(), gamma_exact=f"{fr.numerator}/{fr.denominator}",
                        side=(+1 if qx > 0 else -1), steps=k, t_node=float((HSTEP * k).mid()), q_ball=qx.str(30, radius=True), p_ball=px.str(30, radius=True),
                        H_upper=H.upper().str(30), H_less_than_quarter=True, sign_q_certain=True, max_hull_radius=maxrad,
                        order=N, h=f"1/{int(round(1/float(HSTEP.mid())))}", prec_bits=ctx.prec)
    return dict(gamma_float=float(g_float), side=0)

def certify_side(g_float, margin=1e-3, verbose=False):
    g = arb(g_float)
    t_est, _ = first_time_below(g_float, margin)
    q0, p0 = arb(-1) / 5, arb(3) / 2
    m = [q0.mid(), p0.mid()]
    r = [arb(0, q0.rad()), arb(0, p0.rad())]
    A = arb_mat([[arb(1), arb(0)], [arb(0), arb(1)]])
    t = arb(0); nsteps = int(t_est * 40) + 80
    for k in range(nsteps):
        m, A, r = step(m, A, r, g, HSTEP)
        t += HSTEP
        qx, px = hull(m, A, r)
        H = energy(qx, px)
        if H < arb(1) / 4:
            rad = float(qx.rad() + px.rad())
            if qx > 0: return +1, float(t.mid()), float(H.upper()), rad
            if qx < 0: return -1, float(t.mid()), float(H.upper()), rad
        if verbose and k % 400 == 0:
            print(k, float(t.mid()), float(qx.rad()), flush=True)
    return 0, float(t.mid()), None, None

if __name__ == "__main__":
    g = float(sys.argv[1]); print(certify_side(g, verbose=True), first_time_below(g))
