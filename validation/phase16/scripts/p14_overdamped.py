"""Phase-14 independent re-verification of the strong-damping limit (own code, not the 13th-phase script).
Differences from phase 13: (i) integrator LSODA/BDF instead of Radau for the damped system, RK45/DOP853 for gradient flow, different tolerances;
(ii) second potential B (tilted 2D double well) and third potential C (strongly convex, uniform-in-time test);
(iii) constants M, kappa, Lambda, Theta computed on the bounding box of the sublevel set by a grid (NOT rigorous interval arithmetic);
(iv) improved bound with one-sided Lipschitz constant kappa; (v) initial-slip-corrected comparison (q0 + p0/gamma).
Run: python3 p14_overdamped.py   -> p14_overdamped_results.json"""
import json, numpy as np
from scipy.integrate import solve_ivp
R = {}
def mkpot(name):
    if name == 'A':   # phase-13 potential
        V = lambda q: 0.25*(q[0]**2-1)**2 + 0.5*q[1]**2 + 0.1*q[0]**2*q[1]**2
        g = lambda q: np.array([q[0]*(q[0]**2-1)+0.2*q[0]*q[1]**2, q[1]+0.2*q[0]**2*q[1]])
        h = lambda q: np.array([[3*q[0]**2-1+0.2*q[1]**2, 0.4*q[0]*q[1]],[0.4*q[0]*q[1], 1+0.2*q[0]**2]])
        q0 = np.array([0.3,1.0]); p0 = np.array([0.5,-0.3]); box = 2.5
    elif name == 'B': # new: tilted ring-type potential (Mexican hat + tilt), different geometry
        V = lambda q: 0.25*(q@q-1.0)**2 + 0.15*q[0] + 0.05*q[1]**3
        g = lambda q: (q@q-1.0)*q + np.array([0.15, 0.15*q[1]**2])
        def h(q):
            r2 = q@q-1.0
            return r2*np.eye(2) + 2*np.outer(q,q) + np.array([[0,0],[0,0.3*q[1]]])
        q0 = np.array([0.2,0.7]); p0 = np.array([-0.4,0.35]); box = 2.0
    else:             # C: strongly convex, m=1, M<=~ 4
        V = lambda q: 0.5*q@q + 0.25*(q[0]**4+q[1]**4)*0.5 + 0.2*q[0]*q[1]
        g = lambda q: q + 0.5*np.array([q[0]**3, q[1]**3]) + 0.2*np.array([q[1], q[0]])
        h = lambda q: np.array([[1+1.5*q[0]**2, 0.2],[0.2, 1+1.5*q[1]**2]])
        q0 = np.array([1.2,-0.8]); p0 = np.array([0.6,0.4]); box = 3.0
    return V, g, h, q0, p0, box
def consts(V, g, h, H0, box, n=161):
    xs = np.linspace(-box, box, n); M=0.0; kap=0.0; Lam=0.0; Th=0.0; lmin_all=1e9; inside=0
    xmin=np.inf; xmax=-np.inf
    for a in xs:
        for b in xs:
            q = np.array([a,b])
            if V(q) <= H0:
                inside += 1; ev = np.linalg.eigvalsh(h(q)); M = max(M, np.max(np.abs(ev))); lmin_all=min(lmin_all, ev[0])
                Lam = max(Lam, np.linalg.norm(g(q))); Th = max(Th, np.linalg.norm(h(q)@g(q)))
                xmin=min(xmin,a); xmax=max(xmax,a)
    # bounding box of sublevel set (hull superset): recompute extremes of Hessian on the box of the sublevel set
    ext = []
    for a in xs:
        for b in xs:
            q = np.array([a,b])
            if V(q) <= H0: ext.append(q)
    ext = np.array(ext); lo = ext.min(0); hi = ext.max(0)
    X = np.linspace(lo[0],hi[0],81); Y = np.linspace(lo[1],hi[1],81); Mb=0.0; lm=1e9
    for a in X:
        for b in Y:
            ev = np.linalg.eigvalsh(h(np.array([a,b]))); Mb=max(Mb,np.max(np.abs(ev))); lm=min(lm,ev[0])
    return dict(M_sublevel=M, M_box=Mb, kappa=max(0.0,-lm), lam_min_box=lm, Lambda=Lam, Theta=Th, box_lo=lo.tolist(), box_hi=hi.tolist())
def slopes(gs, es, k=4): return float(np.polyfit(np.log(gs[-k:]), np.log(es[-k:]), 1)[0])
S = 3.0
for name in ('A','B'):
    V,g,h,q0,p0,box = mkpot(name); R[name] = {}
    for label, pp in (('p0=0', np.zeros(2)), ('p0!=0', p0)):
        H0 = V(q0)+0.5*pp@pp; C = consts(V,g,h,H0,box)
        sg = np.linspace(0,S,601)
        gb = solve_ivp(lambda s,Q:-g(Q),(0,S),q0,method='RK45',rtol=1e-12,atol=1e-14,t_eval=sg).y
        rows=[]
        for gam in (3,10,30,100,300,1000):
            gam=float(gam)
            f = lambda t,y: np.concatenate([y[2:], -g(y[:2])-gam*y[2:]])
            so = solve_ivp(f,(0,gam*S),np.concatenate([q0,pp]),method='LSODA',rtol=1e-11,atol=1e-13,dense_output=True)
            Y = so.sol(sg*gam); Q = Y[:2]; P = Y[2:]
            eq = float(np.max(np.linalg.norm(Q-gb,axis=0)))
            # rescaled velocity Q' = gamma p ; compare with -grad V(Qbar)
            gv = np.array([g(gb[:,i]) for i in range(gb.shape[1])]).T
            ev = np.linalg.norm(gam*P + gv,axis=0)
            mask = sg > 0.05
            e_vel_all = float(np.max(ev)); e_vel_out = float(np.max(ev[mask]))
            # momentum p error relative to -gradV/gamma (absolute)
            e_p_abs = float(np.max(np.linalg.norm(P + gv/gam,axis=0)))
            # slip-corrected comparison
            gb2 = solve_ivp(lambda s,Q:-g(Q),(0,S),q0+pp/gam,method='RK45',rtol=1e-12,atol=1e-14,t_eval=sg).y
            eq_slip = float(np.max(np.linalg.norm(Q-gb2,axis=0)[mask]))
            ok = (C['M_box']/gam**2 <= 0.5)
            M=C['M_box']; kap=C['kappa']; Th=C['Theta']; Lam=C['Lambda']
            b13 = 2*np.exp(M*S)*(np.linalg.norm(pp)/gam + Lam*(1+M*S)/gam**2) if ok else None
            gn0 = np.linalg.norm(g(q0))
            b14 = np.exp(kap*S)*(2*np.linalg.norm(pp)/gam + 2*(gn0 + Th*S)/gam**2) if ok else None
            rows.append(dict(gamma=gam,err_q=eq,err_q_slip=eq_slip,err_vel_all=e_vel_all,err_vel_after_layer=e_vel_out,err_p_abs=e_p_abs,bound13=b13,bound14=b14))
        gs=np.array([r['gamma'] for r in rows]); 
        R[name][label]=dict(consts=C,rows=rows,
            slope_q_last4=slopes(gs,np.array([r['err_q'] for r in rows])),
            slope_q_last3=slopes(gs,np.array([r['err_q'] for r in rows]),3),
            slope_q_slip_last4=slopes(gs,np.array([r['err_q_slip'] for r in rows])),
            slope_vel_after_layer_last4=slopes(gs,np.array([r['err_vel_after_layer'] for r in rows])),
            slope_p_abs_last4=slopes(gs,np.array([r['err_p_abs'] for r in rows])))
# phase-13 reproduction on potential A with Radau (as in 13) for the headline slopes is done in p14_reproduce13.py
# Potential C: uniform-in-time (strongly convex, m=1)
V,g,h,q0,p0,box = mkpot('C'); R['C']={}
H0 = V(q0)+0.5*p0@p0; C = consts(V,g,h,H0,box); R['C']['consts']=C
m=1.0
Sbig = 40.0; sg=np.linspace(0,Sbig,2001); rows=[]
gb = solve_ivp(lambda s,Q:-g(Q),(0,Sbig),q0,method='RK45',rtol=1e-12,atol=1e-14,t_eval=sg).y
for label,pp in (('p0=0',np.zeros(2)),('p0!=0',p0)):
    rows=[]
    for gam in (10.,30.,100.,300.):
        f = lambda t,y: np.concatenate([y[2:], -g(y[:2])-gam*y[2:]])
        so = solve_ivp(f,(0,gam*Sbig),np.concatenate([q0,pp]),method='LSODA',rtol=1e-11,atol=1e-13,dense_output=True)
        Q = so.sol(sg*gam)[:2]; eq=float(np.max(np.linalg.norm(Q-gb,axis=0)))
        H0 = V(q0)+0.5*pp@pp; Cc = consts(V,g,h,H0,box); M=Cc['M_box']
        w0 = np.linalg.norm(gam*pp+g(q0))
        bound = (2*w0/gam**2 + 2*Cc['Theta']/(m*gam**2)) if M/gam**2<=0.5 else None
        rows.append(dict(gamma=gam,sup_err_s_le_40=eq,uniform_bound=bound,M=M))
    R['C'][label]=rows
json.dump(R,open('p14_overdamped_results.json','w'),indent=1)
for n in ('A','B'):
    for l,d in R[n].items():
        print(n,l,'kappa=%.3f M=%.2f Th=%.2f'%(d['consts']['kappa'],d['consts']['M_box'],d['consts']['Theta']),'slopes q',round(d['slope_q_last4'],3),'q_slip',round(d['slope_q_slip_last4'],3),'vel_after_layer',round(d['slope_vel_after_layer_last4'],3),'p',round(d['slope_p_abs_last4'],3))
        for r in d['rows']: print('   ',r['gamma'],'%.2e %.2e | vel_all %.2e vel_out %.2e | b13 %s b14 %s'%(r['err_q'],r['err_q_slip'],r['err_vel_all'],r['err_vel_after_layer'],None if r['bound13'] is None else '%.2e'%r['bound13'],None if r['bound14'] is None else '%.2e'%r['bound14']))
for l in ('p0=0','p0!=0'):
    print('C',l,[(r['gamma'],'%.2e'%r['sup_err_s_le_40'],None if r['uniform_bound'] is None else '%.2e'%r['uniform_bound']) for r in R['C'][l]])
