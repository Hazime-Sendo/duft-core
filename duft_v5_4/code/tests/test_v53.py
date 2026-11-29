"""Additional tests (fast)."""
import importlib.util, os
from fractions import Fraction
import numpy as np
from scipy.integrate import quad
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def load(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(R, "scripts", name + ".py"))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m

def test_A_quarter_is_four_thirds():
    V = lambda x: (x * x - 1) ** 2 / 4
    A = 2 * quad(lambda x: np.sqrt(max(2 * (0.25 - V(x)), 0)), 0, np.sqrt(2), epsabs=1e-13)[0]
    assert abs(A - 4 / 3) < 1e-9

def test_validated_enclosure_largest_gamma():
    ode = load("c2_validated_ode")
    ode.configure(24, 40, 400)
    e = ode.certify_evidence(0.5866098372899677)
    assert e["side"] == 1
    assert Fraction(e["gamma_exact"]) == Fraction(0.5866098372899677)
    mid, rad = e["H_upper"].strip("[]").split(" +/- ")
    assert Fraction(mid) + Fraction(rad) < Fraction(1, 4)

def test_enclosure_contains_float_reference():
    """soundness: the validated hull at gamma=0.5, t=2 contains a high-precision scipy reference"""
    from scipy.integrate import solve_ivp
    ode = load("c2_validated_ode")
    ode.configure(24, 40, 400)
    q, p = ode.propagate(0.5, 80)
    ref = solve_ivp(lambda t, y: [y[1], -y[0] * (y[0]**2 - 1) - 0.5 * y[1]], [0, 2], [-0.2, 1.5], method="DOP853", rtol=1e-13, atol=1e-15).y[:, -1]
    assert abs(float(q.mid()) - ref[0]) < 1e-9 and abs(float(p.mid()) - ref[1]) < 1e-9
    assert float(q.rad()) < 1e-6
