#!/usr/bin/env python3
"""DUFT  computer-assisted certificate that Gamma_settle(z0) is NOT an interval.
z0=(-1/5, 3/2), V=(q^2-1)^2/4.  For representative gamma (exact dyadic floats: midpoints of the numerically located
segments between switching values) a validated Taylor enclosure (ball arithmetic, 400 bit) shows at a certified
time node: H < 1/4 (= V(0)) and sign(q) certain  =>  the orbit stays in one well for all later times and converges
to (+-1,0).  Alternating certified sides at gamma_1<gamma_2<...  give that many separate components (lower bound).
Usage: c2_settle_certificate.py out.json"""
import json, sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c_settle, c2_validated_ode as vo

def main(out):
    gg = 1.0 / np.linspace(50.0, 0.5, 4000)   # uniform in 1/gamma: resolves the harmonic switch pattern near gamma=0.02 (a uniform-gamma grid aliases there)
    sa = np.array([c_settle.side(g, 1e-12)[0] for g in gg])
    idx = np.flatnonzero(np.diff(sa) != 0)
    sw = [c_settle.bis(gg[i], gg[i + 1], sa[i], 1e-12) for i in idx]
    edges = [0.02] + sw + [2.0]
    mids = [2.0 / (1.0 / edges[i] + 1.0 / edges[i + 1]) for i in range(len(edges) - 1)]   # harmonic midpoints
    rows = []
    for g in mids:
        side_c, t, Hup, rad = vo.certify_side(float(g))
        side_n = c_settle.side(g, 1e-12)[0]
        rows.append(dict(gamma=float(g), certified_side=side_c, numeric_side=int(side_n), t_cert=t, H_upper=Hup, ball_radius=rad))
        print(rows[-1], flush=True)
    sides = [r["certified_side"] for r in rows]
    right_idx = [i for i, s in enumerate(sides) if s == 1]
    comps = 0; prev = 0
    for s in sides:
        if s == 1 and prev != 1: comps += 1
        prev = s
    gaps_between = all(any(sides[j] == -1 for j in range(a + 1, b)) for a, b in zip(right_idx[:-1], right_idx[1:]) if b - a > 1)
    res = dict(n_points=len(rows), switch_values=[float(x) for x in sw], rows=rows,
               certified_right_components_lower_bound=comps,
               pass_all_certified=bool(all(s != 0 for s in sides)),
               pass_agrees_with_numeric=bool(all(r["certified_side"] == r["numeric_side"] for r in rows)),
               pass_not_an_interval=bool(comps >= 2 and gaps_between))
    json.dump(res, open(out, "w"), indent=1); print({k: v for k, v in res.items() if k not in ("rows", "switch_values")})

if __name__ == "__main__":
    main(sys.argv[1])
