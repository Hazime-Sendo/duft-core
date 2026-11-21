"""Check of the slip-shifted strong-damping theorem (Phase 14, new):  qt = q + p/gamma satisfies  d qt/dt = -gradV(q)/gamma EXACTLY.
Bound: sup_s |Qt(s)-Qbar(s)| <= e^{kappa S} * M * [Lam*S/g^2 + 2(|w0|+Theta*S)/g^4],  Qt(s)=qt(g s), Qbar = gradient flow from q0+p0/g.
Uses constants from p14_overdamped_results.json (box-grid constants; not rigorous interval arithmetic)."""
import json, numpy as np
from scipy.integrate import solve_ivp
R = json.load(open('p14_overdamped_results.json')); import os; exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'p14_overdamped.py')).read().split("def consts")[0].split("R = {}")[1])  # mkpot
S=3.0; out={}
for name in ('A','B'):
    V,g,h,q0,p0,box=mkpot(name); C=R[name]['p0!=0']['consts']; M=C['M_box']+0.0; kap=C['kappa']; Lam=C['Lambda']; Th=C['Theta']; rows=[]
    sg=np.linspace(0,S,601)
    for gam in (10.,30.,100.,300.,1000.):
        f=lambda t,y: np.concatenate([y[2:],-g(y[:2])-gam*y[2:]])
        so=solve_ivp(f,(0,gam*S),np.concatenate([q0,p0]),method='LSODA',rtol=1e-11,atol=1e-13,dense_output=True)
        Y=so.sol(sg*gam); Qt=Y[:2]+Y[2:]/gam
        gb=solve_ivp(lambda s,Q:-g(Q),(0,S),q0+p0/gam,method='RK45',rtol=1e-12,atol=1e-14,t_eval=sg).y
        e=float(np.max(np.linalg.norm(Qt-gb,axis=0)))
        w0=np.linalg.norm(gam*p0+g(q0))
        # exact identity check: d qt/dt + gradV(q)/gamma  (finite-difference on dense output)
        t=np.linspace(0,5,5); h_=1e-6; resid=0
        for tt in t[1:]:
            ya=so.sol(tt-h_); yb=so.sol(tt+h_); qa=ya[:2]+ya[2:]/gam; qb=yb[:2]+yb[2:]/gam
            resid=max(resid,float(np.linalg.norm((qb-qa)/(2*h_)+g(so.sol(tt)[:2])/gam)))
        b=np.exp(kap*S)*M*(Lam*S/gam**2+2*(w0+Th*S)/gam**4)
        rows.append(dict(gamma=gam,err_shifted=e,bound=float(b),ratio=float(b/e),identity_resid=resid))
    out[name]=rows
    print(name,[(r['gamma'],'%.2e'%r['err_shifted'],'%.2e'%r['bound'],'%.0f'%r['ratio'],'%.1e'%r['identity_resid']) for r in rows])
    gs=np.array([r['gamma'] for r in rows]); es=np.array([r['err_shifted'] for r in rows]); print(' slope',np.polyfit(np.log(gs[-4:]),np.log(es[-4:]),1)[0])
json.dump(out,open('p14_slip_bound_results.json','w'),indent=1)
