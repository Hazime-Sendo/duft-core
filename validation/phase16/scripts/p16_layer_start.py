"""Phase 16: initial-layer start-time check. w=Q'+grad V(Q)=gamma*p+grad V(q) (exact, no gradient-flow reference).
Checks (a) |w(s)| <= exp(-g^2 s/2)|w0| + 2*Theta/g^2 (Theta grid-estimated), (b) which start times make
|w|/g (momentum residual) O(g^-3) and position error vs slip-shifted gradient flow O(g^-2)."""
import numpy as np, json
from scipy.integrate import solve_ivp
def V(q): return 0.25*(q[0]**2-1)**2+0.5*q[1]**2+0.2*q[0]*q[1]
def gV(q): return np.array([q[0]*(q[0]**2-1)+0.2*q[1], q[1]+0.2*q[0]])
def H2(q): return np.array([[3*q[0]**2-1,0.2],[0.2,1.0]])
q0=np.array([1.5,0.8]); p0=np.array([0.5,-0.3]); S=2.0
# Theta estimate on a box (grid, NOT certified)
xs=np.linspace(-2.5,2.5,81); Th=max(np.linalg.norm(H2(np.array([a,b]))@gV(np.array([a,b]))) for a in xs for b in xs)
out={'Theta_grid_estimate':Th,'rows':[]}
def run(g,p0):
    f=lambda t,z: np.r_[z[2:], -gV(z[:2])-g*z[2:]]
    s=np.linspace(0,S,4001)
    r=solve_ivp(f,[0,g*S],np.r_[q0,p0],t_eval=g*s,method='DOP853',rtol=1e-11,atol=1e-13)
    return s,r.y[:2],r.y[2:]
def grad(q0_,s):
    r=solve_ivp(lambda t,x:-gV(x),[0,S],q0_,t_eval=s,method='DOP853',rtol=1e-12,atol=1e-14); return r.y
for g in [10,20,40,80]:
    s,Q,P=run(g,p0)
    w=np.array([g*P[:,i]+gV(Q[:,i]) for i in range(len(s))]).T
    wn=np.linalg.norm(w,axis=0); w0=wn[0]
    bound=np.exp(-g**2*s/2)*w0+2*Th/g**2
    ok=bool(np.all(wn<=bound*(1+1e-9)))
    sg=2/g**2*np.log(g**2*w0)          # log start time: exp term <= g^-2
    Qb=grad(q0+p0/g,s)
    Qt=Q+P/g                            # slip variable
    row={'gamma':g,'w0':w0,'bound_holds':ok,'s_gamma_log':sg,'s_gamma_fixed_c4':4/g**2}
    for name,s0 in [('c4',4/g**2),('log',sg),('fixed0.1',0.1)]:
        m=s>=s0
        row[name]={'mom_resid_max':float(np.max(wn[m])/g),'pos_err_slip_start':float(np.max(np.linalg.norm(Q[:,m]-Qb[:,m],axis=0))),
                   'pos_err_uncorrected_start':float(np.max(np.linalg.norm(Q[:,m]-grad(q0,s)[:,m],axis=0)))}
    row['corrected_var_err_all']=float(np.max(np.linalg.norm(Qt-Qb,axis=0)))
    out['rows'].append(row)
    print(g,ok,{k:(round(v['mom_resid_max'],8),round(v['pos_err_slip_start'],7),round(v['pos_err_uncorrected_start'],6)) for k,v in row.items() if isinstance(v,dict)},round(sg,5))
g=np.array([r['gamma'] for r in out['rows']],float)
for nm,key in [('log','mom_resid_max'),('c4','mom_resid_max'),('log','pos_err_slip_start'),('log','pos_err_uncorrected_start'),('fixed0.1','pos_err_slip_start')]:
    y=np.array([r[nm][key] for r in out['rows']]); print(nm,key,'slope',np.polyfit(np.log(g),np.log(y),1)[0])
    out[f'slope_{nm}_{key}']=float(np.polyfit(np.log(g),np.log(y),1)[0])
json.dump(out,open('p16_layer_start_results.json','w'),indent=1)
