"""Phase 15: bounded rescaled initial velocity Q'(0)=gamma*p0=v0 fixed (AGR/Tikhonov scaling, p0=v0/gamma). Potential A of phase 13/14.
Expect position error O(gamma^-2) (bound 2|p0|/gamma = O(gamma^-2)). Own check; frozen Phase-14 values untouched."""
import json, numpy as np
from scipy.integrate import solve_ivp
g=lambda q: np.array([q[0]*(q[0]**2-1)+0.2*q[0]*q[1]**2, q[1]+0.2*q[0]**2*q[1]])
q0=np.array([0.3,1.0]); v0=np.array([0.5,-0.3]); S=3.0; sg=np.linspace(0,S,601)
gb=solve_ivp(lambda s,Q:-g(Q),(0,S),q0,method='RK45',rtol=1e-12,atol=1e-14,t_eval=sg).y
rows=[]
for gam in (10.,30.,100.,300.,1000.):
    p0=v0/gam; f=lambda t,y: np.concatenate([y[2:],-g(y[:2])-gam*y[2:]])
    so=solve_ivp(f,(0,gam*S),np.concatenate([q0,p0]),method='LSODA',rtol=1e-11,atol=1e-13,dense_output=True)
    Q=so.sol(sg*gam)[:2]; rows.append((gam,float(np.max(np.linalg.norm(Q-gb,axis=0)))))
gs=np.array([r[0] for r in rows]); es=np.array([r[1] for r in rows]); sl=float(np.polyfit(np.log(gs[-4:]),np.log(es[-4:]),1)[0])
json.dump(dict(rows=rows,slope_last4=sl),open('p15_tikhonov_scaling_results.json','w'),indent=1); print(rows,sl)
