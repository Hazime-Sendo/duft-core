"""Explicit finite-time bound of Theorem C3-B (DUFT):
 d(q(gT), Phi_T(q~0)) <= e^2 { M1(1+2 M2 e^2) + e^{-g^2 T/2} W0
                         + e^{M2 T} [ 2 M2 M1 T + 2 M2 e^2 W0 + 0.5 K e P^2 (2P + e M1) ] },  e=1/g
valid if g^2 >= 2 M2 and K P^2 e^2 <= 1 (P^2 = 2(H0 - min V))."""
import math
def c3_bound(g, T, M1, M2, K, P, W0):
    e = 1.0 / g
    assert g * g >= 2 * M2 and K * P * P * e * e <= 1, "hypotheses of Theorem C3-B violated"
    return e * e * (M1 * (1 + 2 * M2 * e * e) + math.exp(-g * g * T / 2) * W0
                    + math.exp(M2 * T) * (2 * M2 * M1 * T + 2 * M2 * e * e * W0 + 0.5 * K * e * P * P * (2 * P + e * M1)))
