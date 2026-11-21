"""Phase-14 Gauss-law audit on the SU(3) lattice (2+1D, unit coupling), N=6 unless stated.
Dynamics (duft-core v1.0.1 conventions): U_mu(x) <- exp(i dt E_mu(x)) U_mu(x);  E_mu <- E_mu - dt F_mu(U);  friction on E only.
Gauss:  G(x) = sum_mu [E_mu(x) - U_mu(x-mu)^dag E_mu(x-mu) U_mu(x-mu)]  (independent loop implementation below).
Checks: (1) independent G vs library; (2) gauge covariance; (3) Noether identity G(F(U))=0 (force is Gauss-neutral) for random links;
(4) horizontality <F, K alpha> = 0 (V gauge invariant) by finite differences; (5) Gauss ratio vs gamma, dt, initial residual, damping implementation
(exact exponential Strang / explicit Euler / implicit);  (6) energy balance vs dt;  (7) G(0)=0 surface stays G=0 under friction;
(8) slow-manifold identity G(F)=0 => E=-F/gamma lies in Gauss surface.  Run: python3 p14_gauss_audit.py -> p14_gauss_results.json"""
import sys, json, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _common as bv
from _common import dag, expi, rand_herm, covariant_gauss_field, leapfrog_step_fast, compute_energy_fast, _force, _expi
I3 = np.eye(3, dtype=complex); R = {}
def gauss_loop(Ex, Ey, Ux, Uy):
    N = Ux.shape[0]; G = np.zeros((N, N, 3, 3), complex)
    for i in range(N):
        for j in range(N):
            a = Ux[(i-1) % N, j]; b = Uy[i, (j-1) % N]
            G[i, j] = Ex[i, j] - a.conj().T @ Ex[(i-1) % N, j] @ a + Ey[i, j] - b.conj().T @ Ey[i, (j-1) % N] @ b
    return G
def gmax(G): return float(np.max(np.abs(G)))
def haar_like(rng, shape, amp):  # links near identity but random: exp(i amp H)
    return expi(rand_herm(rng, shape), amp, order=14)
def rand_su3(rng, shape):
    M = rng.normal(size=shape+(3,3)) + 1j*rng.normal(size=shape+(3,3)); Q, Rr = np.linalg.qr(M)
    d = np.diagonal(Rr, axis1=-2, axis2=-1); Q = Q * (d/np.abs(d))[..., None, :]; det = np.linalg.det(Q)
    return Q / (det ** (1/3))[..., None, None]
rng = np.random.default_rng(5); N = 6
# (1) library vs independent
Ux, Uy = rand_su3(rng, (N, N)), rand_su3(rng, (N, N)); Ex, Ey = rand_herm(rng, (N, N)), rand_herm(rng, (N, N))
R['unitarity_err_random_links'] = float(np.max(np.abs(dag(Ux) @ Ux - I3)))
R['G_lib_vs_loop'] = float(np.max(np.abs(covariant_gauss_field(Ex, Ey, Ux, Uy) - gauss_loop(Ex, Ey, Ux, Uy))))
# (2) gauge covariance: g(x) random; U_x(x)->g(x)U_x(x)g(x+x)^dag ; E(x)->g E g^dag ; G(x)->g G g^dag
g = rand_su3(rng, (N, N)); gd = dag(g)
Ux2 = g @ Ux @ dag(np.roll(g, -1, axis=0)); Uy2 = g @ Uy @ dag(np.roll(g, -1, axis=1)); Ex2 = g @ Ex @ gd; Ey2 = g @ Ey @ gd
G1 = gauss_loop(Ex, Ey, Ux, Uy); G2 = gauss_loop(Ex2, Ey2, Ux2, Uy2)
R['G_gauge_covariance_err'] = float(np.max(np.abs(G2 - g @ G1 @ gd)))
Fx, Fy = _force(Ux, Uy)
F2x, F2y = _force(Ux2, Uy2); R['F_gauge_covariance_err'] = float(max(np.max(np.abs(F2x - g @ Fx @ gd)), np.max(np.abs(F2y - g @ Fy @ gd))))
# (3) Noether identity: G(F)=0 for random (non-small) links
R['noether_G_of_F_max'] = gmax(gauss_loop(Fx, Fy, Ux, Uy)); R['noether_scale_|F|max'] = float(max(np.max(np.abs(Fx)), np.max(np.abs(Fy))))
# (4) horizontality by finite differences:  dH(K alpha) = d/ds H(U_s) , U_s = exp(i s alpha(x)) U exp(-i s alpha(x+mu))
alpha = rand_herm(rng, (N, N)); hs = 1e-4
def Hmag(Ux, Uy): return compute_energy_fast(0*Ux, 0*Uy, Ux, Uy)
def gauge_move(Ux, Uy, alpha, s):
    gg = expi(alpha, s, order=14); return gg @ Ux @ dag(np.roll(gg, -1, axis=0)), gg @ Uy @ dag(np.roll(gg, -1, axis=1))
dH = (Hmag(*gauge_move(Ux, Uy, alpha, hs)) - Hmag(*gauge_move(Ux, Uy, alpha, -hs))) / (2*hs)
# generic direction for scale
Hx = rand_herm(rng, (N, N)); Hy = rand_herm(rng, (N, N))
dH_gen = (Hmag(expi(Hx, hs, 14) @ Ux, expi(Hy, hs, 14) @ Uy) - Hmag(expi(Hx, -hs, 14) @ Ux, expi(Hy, -hs, 14) @ Uy)) / (2*hs)
R['horizontality_dH_gauge_direction'] = float(dH); R['horizontality_dH_generic_direction'] = float(dH_gen)
# dH(Hx,Hy) = <F, H> pairing check: F is the gradient w.r.t. link coordinates in  U -> exp(i s H) U :  dH = sum Tr(F_mu H_mu)
R['gradient_pairing_check'] = float(dH_gen - np.real(np.sum(np.trace(Fx @ Hx, axis1=-2, axis2=-1)) + np.sum(np.trace(Fy @ Hy, axis1=-2, axis2=-1))))
# (5) evolution
from scipy.sparse import csr_matrix
def background(N, amp, seed):
    r = np.random.default_rng(seed); return bv.generate_background(N, N, amp, r)
def gauss_operator_matrix(Ux, Uy, N):
    """dense linear map  E (2*N*N*8 coords) -> G (N*N*8 coords) at fixed links"""
    from _common import T, coords, mats
    n = N*N*8; cols = []
    Z = np.zeros((N, N, 3, 3), complex)
    for k in range(2*n):
        c = np.zeros(2*n); c[k] = 1.0; Ex_ = mats(c[:n].reshape(N, N, 8)); Ey_ = mats(c[n:].reshape(N, N, 8))
        cols.append(coords(gauss_loop(Ex_, Ey_, Ux, Uy)).ravel())
    return np.array(cols).T
def project_to_gauss(Ex, Ey, Ux, Uy, N):
    from _common import coords, mats
    n = N*N*8; A = gauss_operator_matrix(Ux, Uy, N); e = np.concatenate([coords(Ex).ravel(), coords(Ey).ravel()])
    de = np.linalg.lstsq(A, A @ e, rcond=1e-10)[0]; e2 = e - de
    return mats(e2[:n].reshape(N, N, 8)), mats(e2[n:].reshape(N, N, 8)), A
def evolve(X0, gam, dt, T, scheme='exp', every=None):
    Ux, Uy, Ex, Ey = [x.copy() for x in X0]; n = int(round(T/dt)); every = every or max(1, n//20)
    G0 = gauss_loop(Ex, Ey, Ux, Uy); g0 = gmax(G0); H0 = compute_energy_fast(Ex, Ey, Ux, Uy); kin = [np.sum(np.abs(Ex)**2)+np.sum(np.abs(Ey)**2)]
    rec = [(0.0, g0)]
    for k in range(n):
        if scheme == 'exp': c = np.exp(-gam*dt/2); half = (lambda: (Ex.__imul__(c), Ey.__imul__(c)))
        elif scheme == 'euler': c = 1 - gam*dt/2; half = (lambda: (Ex.__imul__(c), Ey.__imul__(c)))
        else: c = 1/(1 + gam*dt/2); half = (lambda: (Ex.__imul__(c), Ey.__imul__(c)))
        half(); leapfrog_step_fast(Ux, Uy, Ex, Ey, dt); half()
        kin.append(np.sum(np.abs(Ex)**2) + np.sum(np.abs(Ey)**2))   # = 2 K ... sum Tr E^2
        if (k+1) % every == 0: rec.append(((k+1)*dt, gmax(gauss_loop(Ex, Ey, Ux, Uy))))
    kin = np.array(kin); integ = np.trapezoid(kin, dx=dt)   # int sum Tr E^2 dt
    H1 = compute_energy_fast(Ex, Ey, Ux, Uy)
    # decay ratio against exp(-gam t)
    ratios = [gg/(g0*np.exp(-gam*tt)) for tt, gg in rec if g0*np.exp(-gam*tt) > 1e-9]
    return dict(g0=g0, g_end=rec[-1][1], ratio_dev=(float(max(abs(r-1) for r in ratios)) if (g0 > 1e-9 and ratios) else None), gmax_over_time=float(max(gg for _, gg in rec)), dH=float(H1-H0), minus_gam_int=float(-gam*integ), bal_resid=float(abs(H1-H0+gam*integ)), unit_err=float(max(np.max(np.abs(dag(Ux)@Ux-I3)), np.max(np.abs(dag(Uy)@Uy-I3)))))
rng2 = np.random.default_rng(7); Ux0, Uy0, Ex0, Ey0 = bv.generate_background(N, N, 0.3, rng2)
prng = np.random.default_rng([7, 11]); Ex0 = 0.3*bv.rand_herm(prng, (N, N)); Ey0 = 0.3*bv.rand_herm(prng, (N, N))   # same as phase-13 lattice_run
X13 = [Ux0, Uy0, Ex0, Ey0]
R['G0_phase13_state'] = gmax(gauss_loop(Ex0, Ey0, Ux0, Uy0)); R['G_lib_vs_loop_phase13_state'] = float(np.max(np.abs(covariant_gauss_field(Ex0, Ey0, Ux0, Uy0) - gauss_loop(Ex0, Ey0, Ux0, Uy0))))
R['gamma_scan'] = {}
for gam in (0.0, 0.1, 0.5, 2.0, 5.0): R['gamma_scan'][str(gam)] = evolve(X13, gam, 0.01, 10.0)
R['dt_scan'] = {}
for dt in (0.04, 0.02, 0.01, 0.005): R['dt_scan'][str(dt)] = evolve(X13, 2.0, dt, 10.0)
# initial Gauss residual scan: scale E part violating Gauss: E = P E (G=0) + s * (E - P E)
Exp, Eyp, Amat = project_to_gauss(Ex0, Ey0, Ux0, Uy0, N)
R['projected_G0'] = gmax(gauss_loop(Exp, Eyp, Ux0, Uy0)); R['gauss_operator_rank'] = int(np.linalg.matrix_rank(Amat, tol=1e-9)); R['gauss_operator_shape'] = list(Amat.shape)
R['resid_scan'] = {}
for s in (0.0, 0.01, 0.1, 1.0):
    Ex_s = Exp + s*(Ex0-Exp); Ey_s = Eyp + s*(Ey0-Eyp); R['resid_scan'][str(s)] = evolve([Ux0, Uy0, Ex_s, Ey_s], 2.0, 0.01, 10.0)
# (7) G=0 surface invariance under friction (absolute residual)
R['G0_surface'] = {str(gm): evolve([Ux0, Uy0, Exp, Eyp], gm, 0.01, 10.0) for gm in (0.0, 0.5, 5.0)}
# (5b) damping implementation comparison at gamma=2, dt=0.01 and 0.04
R['scheme'] = {sc: {str(dt): evolve(X13, 2.0, dt, 10.0, scheme=sc) for dt in (0.04, 0.01)} for sc in ('exp', 'euler', 'implicit')}
# (8) slow manifold: G(F)=0 => E = -F/gamma has zero Gauss residual; and relative size vs |F|
R['slow_manifold_G_of_minusF'] = gmax(gauss_loop(-Fx/50, -Fy/50, Ux, Uy)); 
# E gauge-equivariance of one friction-step: Gauss of rescaled E scales exactly
R['G_linear_in_E_check'] = float(np.max(np.abs(gauss_loop(0.37*Ex, 0.37*Ey, Ux, Uy) - 0.37*gauss_loop(Ex, Ey, Ux, Uy))))
json.dump(R, open('p14_gauss_results.json', 'w'), indent=1, default=float)
for k in ('unitarity_err_random_links','G_lib_vs_loop','G_gauge_covariance_err','F_gauge_covariance_err','noether_G_of_F_max','noether_scale_|F|max','horizontality_dH_gauge_direction','horizontality_dH_generic_direction','gradient_pairing_check','G0_phase13_state','projected_G0','gauss_operator_rank','gauss_operator_shape','slow_manifold_G_of_minusF','G_linear_in_E_check'): print(k, R[k])
for grp in ('gamma_scan','dt_scan','resid_scan','G0_surface'):
    print(grp)
    for k, v in R[grp].items(): print('  ', k, {a: (None if b is None else float('%.3g' % b)) for a, b in v.items()})
print('scheme')
for sc, d in R['scheme'].items():
    for dt, v in d.items(): print('  ', sc, dt, {a: (None if b is None else float('%.3g' % b)) for a, b in v.items()})
