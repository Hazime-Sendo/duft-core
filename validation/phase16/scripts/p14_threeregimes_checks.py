"""Phase-14 checks for Section 3 (three regimes): volume/symplectic structure, energy balance, static set, Hessian & zero-eigenvalue cases, LaSalle. Own code."""
import json, numpy as np
from scipy.integrate import solve_ivp
R={}
# potential A of phase 13 (2D) used for flow-map Jacobian
g=lambda q: np.array([q[0]*(q[0]**2-1)+0.2*q[0]*q[1]**2, q[1]+0.2*q[0]**2*q[1]])
V=lambda q: 0.25*(q[0]**2-1)**2+0.5*q[1]**2+0.1*q[0]**2*q[1]**2
def flow(y0,gam,T): 
    f=lambda t,y: np.concatenate([y[2:],-g(y[:2])-gam*y[2:]]); return solve_ivp(f,(0,T),y0,method='DOP853',rtol=1e-13,atol=1e-15).y[:,-1]
def jac(y0,gam,T,h=1e-6):
    J=np.zeros((4,4))
    for k in range(4):
        e=np.zeros(4); e[k]=h; J[:,k]=(flow(y0+e,gam,T)-flow(y0-e,gam,T))/(2*h)
    return J
y0=np.array([0.3,1.0,0.5,-0.3]); Om=np.block([[np.zeros((2,2)),np.eye(2)],[-np.eye(2),np.zeros((2,2))]])
R['volume']={}
for gam in (0.0,0.7,2.0):
    J=jac(y0,gam,3.0); R['volume'][str(gam)]=dict(det=float(np.linalg.det(J)),expected=float(np.exp(-2*gam*3.0)),symplectic_defect=float(np.max(np.abs(J.T@Om@J-Om))) if gam==0 else None,
        conformal_defect=float(np.max(np.abs(J.T@Om@J-np.exp(-gam*3.0)*Om))))
# conformal symplectic: J^T Om J = e^{-gamma T} Om  (check)
# Hessian instability at saddle for gamma>=0: linearization eigenvalues and numerical escape
R['saddle']={}
hs=np.array([[-1.0,0],[0,1.0]])  # Hessian at (0,0) of V_A:  (3q1^2-1, 1) -> diag(-1,1)
for gam in (0.0,0.3,3.0):
    A=np.block([[np.zeros((2,2)),np.eye(2)],[-hs,-gam*np.eye(2)]]); ev=np.linalg.eigvals(A)
    R['saddle'][str(gam)]=dict(max_real=float(ev.real.max()),predicted=float((-gam+np.sqrt(gam**2+4))/2))
# zero-eigenvalue 1-D examples (Hessian = 0 at q=0)
def traj(gf,q0,gam,T): 
    f=lambda t,y:[y[1],-gf(y[0])-gam*y[1]]; s=solve_ivp(f,(0,T),[q0,0.0],method='DOP853',rtol=1e-11,atol=1e-13,dense_output=True,events=lambda t,y: abs(y[0])-1e3); return s
R['zero_eig']={}
for name,gf in (('q^4/4 (min)',lambda q:q**3),('q^3/3 (inflection)',lambda q:q**2),('-q^4/4 (max)',lambda q:-q**3)):
    for gam in (0.0,0.5):
        s=traj(gf,1e-3,gam,2000.0); q=s.y[0]
        R['zero_eig'][f'{name}|g={gam}']=dict(max_abs_q=float(np.max(np.abs(q))),final_abs_q=float(abs(q[-1])),t_end=float(s.t[-1]))
# zero-eigenvalue examples, larger initial displacement / T=3000 (key zero_eig_v2). NOTE: in Phase 14 this block was run interactively; it was
# re-created in the Phase-16 publication step and reproduces all 8 stored reference entries exactly (compare_to_reference.py).
R['zero_eig_v2']={}
for name,gf,q0s in (('q^4/4 min, q0=0.2',lambda q:q**3,[0.2]),('q^3/3 inflection',lambda q:q**2,[-0.05,0.05]),('-q^4/4 max, q0=0.2',lambda q:-q**3,[0.2])):
    for q0 in q0s:
        for gam in (0.0,0.5):
            nm=name if 'q0=' in name else f'{name}, q0={q0:+.2f}'
            s=traj(gf,q0,gam,3000.0); q=s.y[0]
            R['zero_eig_v2'][f'{nm}|g={gam}']=dict(max_abs_q=float(np.max(np.abs(q))),final_abs_q=float(abs(q[-1])),t_end=float(s.t[-1]),escaped=bool(s.t[-1]<3000.0-1e-9))
# line of equilibria (flat direction): V = 1/2 q1^2, q2 free -> zero Hessian eigenvalue, critical set connected, convergence to a point of the line
for gam in (0.5,):
    f=lambda t,y:[y[2],y[3],-y[0]-gam*y[2],-gam*y[3]]; s=solve_ivp(f,(0,60),[1.0,0.0,0.0,0.5],rtol=1e-11,atol=1e-13)
    R['flat_line']=dict(gamma=gam,final=s.y[:,-1].tolist(),predicted_q2=0.5/gam)
# Heavy ball (1D) algebraic rate for q^4/4, gamma=0.5: |q(t)| ~ t^{-1/2}?  (gradient flow q'=-q^3 gives t^{-1/2}); fit
s=traj(lambda q:q**3,1.0,0.5,1e5); tt=np.logspace(2,5,20); q=s.sol(tt)[0]; R['q4_decay_exponent']=float(np.polyfit(np.log(tt),np.log(np.abs(q)),1)[0])
# energy balance for several gamma and conservation for gamma=0 with DOP853
R['energy']={}
for gam in (0.0,0.5):
    f=lambda t,y: np.concatenate([y[2:4],-g(y[:2])-gam*y[2:4],[gam*(y[2:4]@y[2:4])]]); s=solve_ivp(f,(0,50),np.concatenate([y0,[0]]),method='DOP853',rtol=1e-13,atol=1e-15)
    H=lambda y:0.5*y[2:4]@y[2:4]+V(y[:2]); R['energy'][str(gam)]=dict(dH=float(H(s.y[:,-1])-H(y0)),minus_int=float(-s.y[4,-1]),resid=float(abs(H(s.y[:,-1])-H(y0)+s.y[4,-1])))
json.dump(R,open('p14_threeregimes_results.json','w'),indent=1)
print(json.dumps(R,indent=1))
# --- conformal symplectic pairing of singular values: sigma_i * sigma_{2n+1-i} = exp(-gamma T)
R['sv_pairing']={}
for gam in (0.0,0.7,2.0):
    J=jac(y0,gam,3.0); sv=np.linalg.svd(J,compute_uv=False); R['sv_pairing'][str(gam)]=dict(products=[float(sv[i]*sv[3-i]) for i in range(2)],expected=float(np.exp(-gam*3.0)))
json.dump(R,open('p14_threeregimes_results.json','w'),indent=1)
print(R['sv_pairing'])
