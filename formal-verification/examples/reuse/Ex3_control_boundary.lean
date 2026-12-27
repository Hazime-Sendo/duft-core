/- Reuse example 3 (optimal control / validity-boundary management).
   The R2 reach set with c = Pcap/K0.  The corrected manuscript statement requires the boundary γmin = c/2. -/
import FV001
import FV002

/-- Above the boundary (γmin > c/2) the admissible set is empty: FV002.reach_empty with c = 1, γmin = 1. -/
theorem ex3_1 : FV002.Reach 1 1 none = ∅ :=
  FV002.reach_empty (by norm_num) (by norm_num) (by norm_num)

/-- At/below the boundary the reach set is the explicit interval: FV002.reach_C with c = 1, γmin = 1/4. -/
theorem ex3_2 : FV002.Reach 1 (1/4) none = Set.Ioc (2 / (3 * 1)) (1 / (1/4)) :=
  FV002.reach_C (by norm_num) (by norm_num) (by norm_num)

/-- Boundary dichotomy as a corollary of two existing lemmas (derived here for illustration; NOT registered as a new asset):
    for c, γmin > 0 the unbounded-γ reach set is non-empty iff γmin ≤ c/2. -/
theorem ex3_3 {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    (FV002.Reach c g none).Nonempty ↔ g ≤ c / 2 := by
  constructor
  · intro h
    by_contra hlt
    have hlt := not_le.mp hlt
    rw [FV002.reach_empty hc hg hlt] at h
    exact Set.not_nonempty_empty h
  · intro h
    rw [FV002.reach_C hc hg h]
    exact Set.nonempty_Ioc.2 (by
      have : 2 / (3 * c) < 1 / g := by
        have h1 : 2 / (3 * c) < 4 / (3 * c) := by gcongr; norm_num
        have h2 : 4 / (3 * c) ≤ 1 / g := by
          rw [div_le_div_iff₀ (by positivity) hg]; nlinarith
        linarith
      exact this)
#print axioms ex3_1
#print axioms ex3_2
#print axioms ex3_3
