"""Shared helpers for the Phase-16 validation scripts. Imports the lattice dynamics READ-ONLY from the repository's src/ (duft-core v1.0.1).
Contains only small self-written helpers (SU(3) algebra, su(3) basis); no other unpublished code is required."""
import os, sys
import numpy as np
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
if REPO not in sys.path: sys.path.insert(0, REPO)
from src.gauge_su3 import generate_background, covariant_gauss_field          # noqa: E402
from src.gauge_su3_fast import leapfrog_step_fast, compute_energy_fast, _force, _expi   # noqa: E402,F401
I3 = np.eye(3, dtype=complex)
def dag(M): return np.swapaxes(M.conj(), -1, -2)
def expi(H, s, order=10):
    """exp(i s H) by series (s*H small)."""
    X = 1j * s * H; R = I3 + 0 * X; P = I3 + 0 * X
    for k in range(1, order + 1):
        P = P @ X / k; R = R + P
    return R
def rand_herm(rng, shape):
    M = rng.normal(size=shape + (3, 3)) + 1j * rng.normal(size=shape + (3, 3)); H = 0.5 * (M + dag(M))
    return H - (np.trace(H, axis1=-2, axis2=-1)[..., None, None] / 3.0) * I3
# su(3) orthonormal basis Tr(T_a T_b)=delta_ab (Gell-Mann/sqrt2)
_l = np.zeros((8, 3, 3), complex)
_l[0][0, 1] = _l[0][1, 0] = 1; _l[1][0, 1] = -1j; _l[1][1, 0] = 1j; _l[2][0, 0] = 1; _l[2][1, 1] = -1
_l[3][0, 2] = _l[3][2, 0] = 1; _l[4][0, 2] = -1j; _l[4][2, 0] = 1j; _l[5][1, 2] = _l[5][2, 1] = 1
_l[6][1, 2] = -1j; _l[6][2, 1] = 1j; _l[7] = np.diag([1, 1, -2]) / np.sqrt(3)
T = _l / np.sqrt(2.0)
def coords(M): return np.real(np.einsum('aij,...ji->...a', T, M))
def mats(c): return np.einsum('...a,aij->...ij', c, T)
