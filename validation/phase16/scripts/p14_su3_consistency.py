"""Phase-14: consistency of the conservative duft-core leapfrog dynamics with the gamma=0 member of the damped family (bitwise), and Gauss conservation at gamma=0."""
import sys, json, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import _common as bv
from _common import leapfrog_step_fast, compute_energy_fast, covariant_gauss_field
res={}
for amp,N,seed in ((0.3,6,7),(0.05,8,42),(0.3,16,42)):
    rng=np.random.default_rng(seed); Ux,Uy,Ex,Ey=bv.generate_background(N,N,amp,rng)
    G0=float(np.max(np.abs(covariant_gauss_field(Ex,Ey,Ux,Uy))))
    A=[x.copy() for x in (Ux,Uy,Ex,Ey)]; B=[x.copy() for x in (Ux,Uy,Ex,Ey)]; c=np.exp(-0.0*0.01/2)
    for k in range(2000):
        leapfrog_step_fast(*A,0.01)                      # duft-core leapfrog (conservative)
        B[2]*=c; B[3]*=c; leapfrog_step_fast(*B,0.01); B[2]*=c; B[3]*=c   # damped family at gamma=0
    ident=all(np.array_equal(a,b) for a,b in zip(A,B))
    Gt=float(np.max(np.abs(covariant_gauss_field(A[2],A[3],A[0],A[1]))))
    H0=compute_energy_fast(Ex,Ey,Ux,Uy); H1=compute_energy_fast(A[2],A[3],A[0],A[1])
    res[f'amp{amp}_N{N}_seed{seed}']=dict(G0=G0,G_T20=Gt,bitwise_identical=bool(ident),dH_rel=float(abs(H1-H0)/abs(H0)))
json.dump(res,open('p14_su3_consistency_results.json','w'),indent=1); print(json.dumps(res,indent=1))
