import FV002.R2Reach

/-!
# FV-002, Task 3: Theorem 16.2 (R2) as a Lean theorem, and the feedback form of the extremal

Correspondence with the frozen statement (chapter 16, `thm:R2`), parameters `c = P_cap/K₀ > 0`,
`0 < γmin`, `γmax ∈ [γmin, ∞]` (`some a` / `none`), controls measurable, locally integrable, with the
bounds and the cap `γ s ≤ c/2`:

1. `F_max = 1/γmin`, attained by `γ ≡ γmin` when `γmin ≤ c/2`           → `R2_upper`
2. `γmax ≤ c/2`: `F_min = 1/γmax`, attained                              → `R2_branchA`
3. `c/2 < γmax < ∞`: `F_min = 2/(3c)(1-s₁^{3/2}) + √s₁/γmax`, attained by `γ* = min(γmax, c/(2s))`
                                                                         → `R2_branchB`, `gStar_feedback`
4. `γmax = ∞`: `inf F = 2/(3c)`, not attained                            → `R2_branchC`
and the full reachable ranges (intermediate values)                      → `Reach` lemmas in `R2Reach`.

Tacit hypothesis made explicit: `γmin ≤ c/2` (otherwise `Reach = ∅`, `reach_empty`).
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section
variable {c γmin : ℝ} {ub : Option ℝ}

/-- feedback form `γ* = min(γmax, c/(2s))` of the extremal control (on `t ≥ 0`) -/
theorem gStar_feedback (hc : 0 < c) {a : ℝ} (ha : c / 2 < a) {t : ℝ} (ht : 0 ≤ t) :
    gStar c a t = min a (c / (2 * sOf (gStar c a) t)) := by
  have hs := s1_facts hc ha
  have ha0 : 0 < a := by linarith
  by_cases h : t ≤ tcap c a
  · rw [sOf_gStar_left hc ha ht h, gStar_left hc ha h]
    have := (gStar_bounds hc ha ht).2
    rw [gStar_left hc ha h] at this
    exact (min_eq_right this).symm
  · have h' := le_of_not_ge h
    rw [sOf_gStar_right hc ha h', gStar_right hc ha h']
    have he : Real.exp (-2 * a * (t - tcap c a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr h'])
    have hpos : 0 < FV001.s1 c a * Real.exp (-2 * a * (t - tcap c a)) :=
      mul_pos hs.1 (Real.exp_pos _)
    have : a ≤ c / (2 * (FV001.s1 c a * Real.exp (-2 * a * (t - tcap c a)))) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : a * (2 * FV001.s1 c a) = c := by unfold FV001.s1; field_simp
      nlinarith [Real.exp_pos (-2 * a * (t - tcap c a))]
    exact (min_eq_left this).symm

variable (hc : 0 < c) (hγ : 0 < γmin) (hmin : γmin ≤ c / 2)
include hc hγ hmin

/-- (1) the upper end: attained by the constant control `γmin`, and an upper bound for all -/
theorem R2_upper (hub : UpOK ub γmin) :
    IsGreatest (Reach c γmin ub) (1 / γmin) := by
  refine ⟨⟨fun _ => γmin, const_adm hmin hγ le_rfl hub, fFlat_const hγ⟩, ?_⟩
  rintro F ⟨γ, hA, rfl⟩
  exact fFlat_le_max hA hγ

/-- (2) branch A -/
theorem R2_branchA {a : ℝ} (ha : a ≤ c / 2) (hγa : γmin ≤ a) :
    IsLeast (Reach c γmin (some a)) (1 / a) := by
  rw [reach_A hc hγ hmin ha hγa]
  exact isLeast_Icc (one_div_le_one_div_of_le hγ hγa)

/-- (3) branch B: attained, with the extremal control and its feedback form -/
theorem R2_branchB {a : ℝ} (ha : c / 2 < a) :
    IsLeast (Reach c γmin (some a)) (FV001.Fmin c a) ∧
      (Adm c γmin (some a) (gStar c a) ∧ fFlat (gStar c a) = FV001.Fmin c a) := by
  have ha0 : 0 < a := by linarith
  refine ⟨?_, gStar_adm (ub := some a) hc ha hmin (le_refl a), fFlat_gStar (ub := some a) hc ha hmin hγ (le_refl a)⟩
  rw [reach_B hc hγ hmin ha]
  exact isLeast_Icc (FV001.Fmin_lt_Fmax hc hγ hmin ha0 ha).le

/-- (4) branch C: greatest lower bound `2/(3c)`, strict for every admissible control, not attained -/
theorem R2_branchC :
    IsGLB (Reach c γmin none) (2 / (3 * c)) ∧ 2 / (3 * c) ∉ Reach c γmin none ∧
      (∀ γ : ℝ → ℝ, Adm c γmin none γ → 2 / (3 * c) < fFlat γ) := by
  have hlt : 2 / (3 * c) < 1 / γmin := by
    have h1 : 2 / c ≤ 1 / γmin := by rw [div_le_div_iff₀ hc hγ]; linarith
    have h2 : 2 / (3 * c) < 2 / c := by
      apply div_lt_div_of_pos_left (by norm_num) hc (by linarith)
    linarith
  refine ⟨?_, ?_, fun γ hA => inf_lt_fFlat hA hγ rfl hc⟩
  · rw [reach_C hc hγ hmin]; exact isGLB_Ioc hlt
  · rw [reach_C hc hγ hmin]; simp

end
end FV002

#print axioms FV002.cap_integrated
#print axioms FV002.sOf_hasDerivAt_ae
#print axioms FV002.integrableOn_sqrt_sOf
#print axioms FV002.Fmin_le_fFlat
#print axioms FV002.inf_lt_fFlat
#print axioms FV002.fFlat_gStar
#print axioms FV002.gStar_adm
#print axioms FV002.gStar_feedback
#print axioms FV002.reach_empty
#print axioms FV002.reach_A
#print axioms FV002.reach_B
#print axioms FV002.reach_C
#print axioms FV002.R2_upper
#print axioms FV002.R2_branchA
#print axioms FV002.R2_branchB
#print axioms FV002.R2_branchC
