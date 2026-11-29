#!/usr/bin/env python3
"""DUFT figures. usage: v53_figures.py cert_audit.json c_settle.json v53_harmonic_check.json outdir"""
import json, sys, numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
ev = json.load(open(sys.argv[1]))["evidence_production"]; sw = json.load(open(sys.argv[2]))["switch_points"]
hc = json.load(open(sys.argv[3])); out = sys.argv[4]
g = np.array([e["gamma_float"] for e in ev]); side = np.array([e["side"] for e in ev])
fig, ax = plt.subplots(figsize=(7.2, 3.2), dpi=200)
ax.scatter(1 / g[side == 1], np.ones((side == 1).sum()), marker="o", s=34, c="#1f4e79", label="verified: right well (9 points)", zorder=3)
ax.scatter(1 / g[side == -1], -np.ones((side == -1).sum()), marker="s", s=34, c="#b5651d", label="verified: left well (9 points)", zorder=3)
ax.plot(1 / np.array(sw), np.zeros(len(sw)), "|", ms=16, mew=1.3, c="0.35", label="numerical switch values (17, not verified)")
ax.set_xscale("log"); ax.set_yticks([-1, 0, 1]); ax.set_yticklabels(["left", "", "right"]); ax.set_ylim(-1.6, 1.6)
ax.set_xlabel(r"$1/\gamma$"); ax.set_ylabel("certified final well")
ax.legend(fontsize=7, loc="upper center", ncol=3, frameon=False, bbox_to_anchor=(0.5, -0.28))
ax.grid(alpha=0.25, lw=0.5); fig.tight_layout(); fig.savefig(out + "/fig-settle18.png"); plt.close(fig)
# harmonic law: observation vs theoretical estimate
k = np.arange(1, len(hc["observed_k_gamma_k"]) + 1); obs = np.array(hc["observed_k_gamma_k"]); I = hc["I"]; f = hc["fit"]
fig, ax = plt.subplots(figsize=(5.2, 3.0), dpi=200)
ax.plot(k, obs, "o", c="#1f4e79", ms=4, label=r"observed $k\,\gamma_k$ (numerical)")
ax.plot(k, k * f["I_fit"] / (k + f["delta_fit"]), "--", c="0.3", lw=1, label=r"fit $kI_{\rm fit}/(k+\delta)$, $I_{\rm fit}=0.3464$")
ax.axhline(I, c="#b5651d", lw=1, label=r"$I=\int dE/A(E)=0.3470$ (heuristic)")
ax.set_xlabel("$k$ (switch index, 1 = largest $\\gamma$)"); ax.set_ylabel(r"$k\,\gamma_k$"); ax.set_ylim(0.340, 0.350)
ax.legend(fontsize=7, frameon=False, loc="lower right"); ax.grid(alpha=0.25, lw=0.5); fig.tight_layout(); fig.savefig(out + "/fig-harmonic.png")
