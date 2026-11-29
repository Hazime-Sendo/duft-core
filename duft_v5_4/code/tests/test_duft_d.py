"""DUFT pytest suite (fast).  Run: pytest -q tests  (from the package root)."""
import importlib.util, os, json, tempfile
import numpy as np
import pytest
from hypothesis import given, settings, strategies as st
from scipy.linalg import expm

R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def load(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(R, "scripts", name + ".py"))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m
su3 = load("d_c3_su3"); sph = load("d_c3_sphere"); c11 = load("d_c11"); fl = load("d_flint_hess")


@settings(max_examples=25, deadline=None)
@given(st.integers(0, 10**6))
def test_wilson_gradient_matches_finite_difference(seed):
    rng = np.random.default_rng(seed)
    U = np.array([su3.rand_su3(rng, 1.2) for _ in range(su3.NL)])
    X = np.array([su3.rand_su3_alg(rng) * 0.3 for _ in range(su3.NL)])
    h = 1e-6
    f = lambda e: su3.Vfun(np.array([expm(e * X[l]) @ U[l] for l in range(su3.NL)]))
    fd = (f(h) - f(-h)) / (2 * h)
    an = sum(-np.trace(X[l] @ g).real for l, g in enumerate(su3.grad(U)))
    assert abs(fd - an) < 1e-6 * max(1, abs(fd))


@settings(max_examples=25, deadline=None)
@given(st.integers(0, 10**6))
def test_hessian_ratio_below_analytic_bound(seed):
    """counterexample search against Hess V <= (8/3) beta (D-1) |X|^2"""
    rng = np.random.default_rng(seed)
    U = np.array([su3.rand_su3(rng, 1.5) for _ in range(su3.NL)])
    Xa = np.array([su3.rand_su3_alg(rng) for _ in range(su3.NL)])
    Xa /= np.sqrt(-sum(np.trace(a @ a).real for a in Xa))
    h = 1e-3
    f = [su3.Vfun(np.array([expm(e * Xa[l]) @ U[l] for l in range(su3.NL)])) for e in (-h, 0, h)]
    assert abs((f[0] - 2 * f[1] + f[2]) / h**2) <= 8 / 3 * su3.beta * (su3.D - 1)


def test_flint_enclosure_agrees_with_float_second_difference():
    rng = np.random.default_rng(5)
    U = np.array([su3.rand_su3(rng, 1.0) for _ in range(su3.NL)])
    X = [su3.rand_su3_alg(rng) for _ in range(su3.NL)]
    r = fl.one(rng, U, X)
    n2 = -sum(np.trace(x @ x).real for x in X)
    h = 1e-3
    f = [su3.Vfun(np.array([expm(e * X[l]) @ U[l] for l in range(su3.NL)])) for e in (-h, 0, h)]
    assert abs(float(r.mid()) - (f[0] - 2 * f[1] + f[2]) / h**2 / n2) < 1e-5


def test_flint_enclosures_below_bound():
    out = os.path.join(tempfile.mkdtemp(), "o.json"); fl.main(out, 10)
    assert json.load(open(out))["pass_enclosure_below_bound"]


def test_plaquette_multiplicity_is_2_D_minus_1():
    cnt = np.zeros(su3.NL, int)
    for p in su3.plaq:
        for l, _ in p: cnt[l] += 1
    assert set(cnt) == {2 * (su3.D - 1)}


def test_z3_cauchy_schwarz_step():
    """(a1+..+a4)^2 <= 4 (a1^2+..+a4^2) for all reals: negation unsatisfiable"""
    import z3
    a = z3.Reals("a1 a2 a3 a4"); s = z3.Solver()
    s.add(sum(a) ** 2 > 4 * sum(x * x for x in a))
    assert s.check() == z3.unsat


def test_gauss_law_decay_with_nonzero_charge():
    rng = np.random.default_rng(3)
    U0 = np.array([su3.rand_su3(rng, 0.8) for _ in range(su3.NL)])
    P0 = np.array([su3.rand_su3_alg(rng) * 0.5 for _ in range(su3.NL)])
    g, t = 3.0, 1.0
    from scipy.integrate import solve_ivp
    s = solve_ivp(su3.rhs, [0, t], su3.pack(U0, P0), args=(g,), method="DOP853", rtol=1e-11, atol=1e-13)
    U1, P1 = su3.unpack(s.y[:, -1])
    assert np.abs(su3.gauss(U1, P1) - np.exp(-g * t) * su3.gauss(U0, P0)).max() < 1e-8


def test_sphere_slip_improves_order():
    res = sph.main(os.path.join(tempfile.mkdtemp(), "o.json"))
    assert res["pass_slope_uncorr"] and res["pass_slope_slip"] and res["pass_w_bound"]


@settings(max_examples=30, deadline=None)
@given(st.floats(-0.95, -0.05), st.floats(0.05, 2.0), st.floats(0.05, 3.0))
def test_c11_energy_necessary_condition_and_distance_bound(q0, p0, g):
    if c11.V(q0) + 0.5 * p0**2 < 0.25 - 1e-6:
        assert not c11.crosses(g, q0, p0)                   # T1
    if g >= p0 / (0 - q0) + 1e-9:
        assert not c11.crosses(g, q0, p0)                   # T3 (uphill monotone region)


def test_c11_gamma_cross_is_interval_example():
    q0, p0 = -0.8, 1.0
    gc = c11.bisect_gc(q0, p0)
    assert 0 < gc < p0 / (0 - q0)
    assert c11.crosses(0.5 * gc, q0, p0) and not c11.crosses(1.05 * gc, q0, p0)


# ---- earlier run additions (fast) ----
def test_c002_two_point_lower_bound_is_below_minimax():
    import numpy as np
    from scipy.optimize import minimize_scalar
    s0, T, L, Q = 0.5, 2.0, 1.0, 1.0
    ss = np.linspace(s0, T, 2001); a = L * Q * (1 - L * ss); w = np.exp(-L * ss)
    m = minimize_scalar(lambda b: np.max(w * np.abs(a - b)), bounds=(-3, 3), method="bounded", options=dict(xatol=1e-12)).fun
    w1, w2 = np.exp(-L * s0), np.exp(-L * T)
    assert L**2 * Q * (T - s0) * w1 * w2 / (w1 + w2) <= m + 1e-12


@settings(max_examples=40, deadline=None)
@given(st.floats(0.2, 3.0), st.floats(0.1, 2.0), st.floats(0.05, 0.9), st.floats(1.0, 4.0))
def test_two_point_bound_property(lam, q0, s0, dT):
    import numpy as np
    T = s0 + dT
    ss = np.linspace(s0, T, 801); a = lam * q0 * (1 - lam * ss); w = np.exp(-lam * ss)
    from scipy.optimize import minimize_scalar
    m = minimize_scalar(lambda b: np.max(w * np.abs(a - b)), bounds=(-50, 50), method="bounded", options=dict(xatol=1e-12)).fun
    w1, w2 = np.exp(-lam * s0), np.exp(-lam * T)
    assert lam**2 * q0 * (T - s0) * w1 * w2 / (w1 + w2) <= m * (1 + 1e-6) + 1e-12


def test_c002_tangent_hessian_length_estimate_on_sphere():
    """|P grad V(q) - grad V(q~)| <= M2 * length(carrying geodesic) (no injectivity-radius condition)."""
    import numpy as np
    rng = np.random.default_rng(5)
    for _ in range(200):
        q = rng.normal(size=3); q /= np.linalg.norm(q)
        u = rng.normal(size=3); u -= (u @ q) * q; u *= rng.uniform(0.1, 6.0) / np.linalg.norm(u)   # length up to 6 > pi
        n = np.linalg.norm(u); e = u / n
        qt = q * np.cos(n) + e * np.sin(n)
        Pv = lambda v: v - (v @ e) * (e) + (v @ e) * (-q * np.sin(n) + e * np.cos(n)) if False else None
        # parallel transport along great circle: component along e rotates, orthogonal-to-plane stays
        def P(v):
            a = v @ e; b = v @ q                      # tangent v has b=0
            return v - a * e + a * (-q * np.sin(n) + e * np.cos(n))
        g1 = sph.tgrad(q); g2 = sph.tgrad(qt)
        assert np.linalg.norm(P(g1) - g2) <= sph.M2 * n + 1e-12
