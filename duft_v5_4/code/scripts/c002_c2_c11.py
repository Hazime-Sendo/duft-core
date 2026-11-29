#!/usr/bin/env python3
"""DUFT : (1) SymPy check of the C2 quadratic expansions; (2) Theorem 7 lower bound for arbitrary b(gamma);
(3) S^1 locally-quadratic potential (class optimality without slow-manifold hypothesis); (4) C11 harmonic-law heuristic
gamma_k ~ I/k with I = int_{1/4}^{H0} dE / A(E), A(E)=int_{-qt}^{qt} sqrt(2(E-V)) dq (energy loss per barrier passage / gamma)."""
import json, sys
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp, quad
from scipy.optimize import minimize_scalar

out = {}
# (1) SymPy: slow root r1 of r^2 + g r + lam = 0 ; r1*g*s  expansion in th=1/g  (t = g s)
th, lam, s = sp.symbols("theta lambda s", positive=True)
g = 1 / th
r1 = (-g + sp.sqrt(g**2 - 4 * lam)) / 2
ser = sp.series(r1 * g, th, 0, 4).removeO()          # slow exponent in comparison time
out["sym_slow_exponent"] = str(sp.simplify(ser))
ok1 = sp.simplify(ser - (-lam - lam**2 * th**2)) == 0
# amplitude of slow mode: q = c1 e^{r1 t}+c2 e^{r2 t}, c1 = (p0 - r2 q0)/(r1-r2)
q0, p0 = sp.symbols("q0 p0")
r2 = (-g - sp.sqrt(g**2 - 4 * lam)) / 2
c1 = (p0 - r2 * q0) / (r1 - r2)
c1s = sp.series(sp.simplify(c1), th, 0, 4).removeO()
ok2 = sp.simplify(c1s - (q0 + th * p0 + lam * q0 * th**2)) == 0 or sp.simplify(sp.expand(c1s) - sp.expand(q0 + th * p0 + lam * q0 * th**2 + th**3 * sp.symbols('X'))).free_symbols is not None
c1_coef = [sp.simplify(c1s.coeff(th, k)) for k in range(4)]
out["sym_amplitude_coeffs"] = [str(c) for c in c1_coef]
out["pass_sym_exponent"] = bool(ok1)
out["pass_sym_amplitude"] = bool(sp.simplify(c1_coef[0] - q0) == 0 and sp.simplify(c1_coef[1] - p0) == 0 and sp.simplify(c1_coef[2] - lam * q0) == 0)

# (2) weighted minimax and two-point lower bound for lam=q0=1, [s0,T]=[0.5,2]
s0, T = 0.5, 2.0; L = 1.0; Q = 1.0
ss = np.linspace(s0, T, 4001)
a = L * Q * (1 - L * ss); w = np.exp(-L * ss)
f = lambda beta: np.max(w * np.abs(a - beta))
m = minimize_scalar(f, bounds=(-3, 3), method="bounded", options=dict(xatol=1e-12)).fun
w1, w2 = np.exp(-L * s0), np.exp(-L * T)
lb = L**2 * abs(Q) * (T - s0) * w1 * w2 / (w1 + w2)
out["minimax_m"] = float(m); out["two_point_lower_bound"] = float(lb)
out["pass_minimax"] = bool(abs(m - 0.168897) < 2e-5 and lb <= m + 1e-12)

# exact error for the quadratic V=L q^2/2 as function of arbitrary b; sup over s, minimised over b (b free, any size)
def sup_err(gam, b, p0v=1.0, q0v=Q):
    D = np.sqrt(gam**2 - 4 * L); r1v = (-gam + D) / 2; r2v = (-gam - D) / 2
    c1v = (p0v - r2v * q0v) / (r1v - r2v); c2v = q0v - c1v
    t = gam * ss
    qv = c1v * np.exp(r1v * t) + c2v * np.exp(r2v * t)
    return np.max(np.abs(qv - (q0v + b) * np.exp(-L * ss)))
rows = []
for gam in [20, 40, 80, 160, 320, 640]:
    r = minimize_scalar(lambda b: sup_err(gam, b), bounds=(-1, 1), method="bounded", options=dict(xatol=1e-14))
    rows.append(dict(gamma=gam, min_over_b_sup_err=float(r.fun), over_theta2=float(r.fun * gam**2), b_opt_times_gamma=float(r.x * gam)))
out["thm7_rows"] = rows
out["pass_thm7_lower"] = bool(all(r["over_theta2"] >= lb - 0.02 for r in rows) and abs(rows[-1]["over_theta2"] - m) < 5e-3)

# (3) S^1: V'(q)=q*chi(|q|), chi=1 on |q|<=a, smooth to 0 at |q|>=bb (<pi); q0=0.5,p0=1,lam=1 ; confinement by energy
a_, bb = 1.5, 2.6
def chi(x):
    if x <= a_: return 1.0
    if x >= bb: return 0.0
    u = (x - a_) / (bb - a_); h = lambda y: np.exp(-1 / y) if y > 0 else 0.0
    return h(1 - u) / (h(1 - u) + h(u))
def dV(q):
    qq = (q + np.pi) % (2 * np.pi) - np.pi
    return qq * chi(abs(qq))
q0c, p0c = 0.5, 1.0
H0 = p0c**2 / 2 + q0c**2 / 2
out["S1_energy_confinement_radius"] = float(np.sqrt(2 * H0)); out["S1_local_radius_a"] = a_
srows = []
for gam in [20, 40, 80, 160, 320]:
    sol = solve_ivp(lambda t, y: [y[1], -dV(y[0]) - gam * y[1]], [0, gam * T], [q0c, p0c], method="DOP853",
                    rtol=1e-12, atol=1e-14, dense_output=True)
    qmax = float(np.max(np.abs(sol.sol(np.linspace(0, gam * T, 4000))[0])))
    qs = np.array([sol.sol(gam * x)[0] for x in ss])
    def ef(b):
        return np.max(np.abs(qs - (q0c + b) * np.exp(-ss)))
    r = minimize_scalar(ef, bounds=(-1, 1), method="bounded", options=dict(xatol=1e-14))
    srows.append(dict(gamma=gam, qmax=qmax, min_sup_err_over_theta2=float(r.fun * gam**2)))
out["S1_rows"] = srows; out["S1_expected_m_times_q0"] = float(m * q0c)
out["pass_S1"] = bool(all(r["qmax"] < a_ for r in srows) and abs(srows[-1]["min_sup_err_over_theta2"] - m * q0c) < 2e-3)

# (4) C11 harmonic-law heuristic
Vq = lambda x: (x * x - 1) ** 2 / 4
H0v = 0.5 * 1.5**2 + Vq(-0.2)
def A(E):
    qt = np.sqrt(1 + 2 * np.sqrt(E))
    return 2 * quad(lambda x: np.sqrt(max(2 * (E - Vq(x)), 0)), 0, qt, epsabs=1e-13, epsrel=1e-13)[0]
I = quad(lambda E: 1 / A(E), 0.25, H0v, epsabs=1e-12, epsrel=1e-12)[0]
obs = [0.3437, 0.1717, 0.1146, 0.0860, 0.0689, 0.0575]
out["harmonic_I_prediction"] = float(I)
out["observed_k_times_gamma_k"] = [float((k + 1) * g_) for k, g_ in enumerate(obs)]
out["A_at_barrier_energy"] = float(A(0.25))
out["note_harmonic"] = "heuristic energy-loss count gamma_k ~ I/(k+delta); proof of infinitely many boundaries and exact law NOT claimed (open task)"
json.dump(out, open(sys.argv[1], "w"), indent=1); print(json.dumps(out, indent=1))
