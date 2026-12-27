import FV002.R2Control

/-!
# FV-002, Task 1 (continued): state equation and integrated power constraint

* `Gam_hasDerivAt_ae`, `sOf_hasDerivAt_ae`: for locally integrable `γ` (Lebesgue differentiation theorem),
  `Γ' = γ` and `s' = -2 γ s` at almost every `t`.
* `sOf_ac`: `s = e^{-2Γ}` is absolutely continuous on every `[0,T]` (no differentiability of `γ` is assumed).
* `cap_integrated`: from the a.e. power constraint `γ s ≤ c/2` and the fundamental theorem of calculus for
  absolutely continuous functions: `s(t) ≥ 1 - c t` for all `t ≥ 0` (the comparison `s' ≥ -c`).
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section
variable {cCap γmin : ℝ} {ub : Option ℝ} {γ : ℝ → ℝ}

theorem Gam_hasDerivAt_ae (hA : Adm cCap γmin ub γ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x, x ∈ uIcc 0 T → HasDerivAt (Gam γ) (γ x) x := by
  filter_upwards [(hA.ii0 hT).ae_hasDerivAt_integral] with x hx hxT
  exact hx hxT 0 (by simp [uIcc_of_le hT, hT])

/-- state equation `s' = -2 γ s` a.e. -/
theorem sOf_hasDerivAt_ae (hA : Adm cCap γmin ub γ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x, x ∈ uIcc 0 T → HasDerivAt (sOf γ) (-2 * γ x * sOf γ x) x := by
  filter_upwards [Gam_hasDerivAt_ae hA hT] with x hx hxT
  have := ((hx hxT).const_mul (-2)).exp
  have h2 : sOf γ = fun x => Real.exp (-2 * Gam γ x) := rfl
  rw [h2]
  convert this using 1
  show -2 * γ x * Real.exp (-2 * Gam γ x) = _
  ring

/-- `P(t) = e^{-Γ}P₀` solves `Ṗ = -γ P` a.e. (scalar factor) -/
theorem expNegGam_hasDerivAt_ae (hA : Adm cCap γmin ub γ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x, x ∈ uIcc 0 T →
      HasDerivAt (fun t => Real.exp (-Gam γ t)) (-γ x * Real.exp (-Gam γ x)) x := by
  filter_upwards [Gam_hasDerivAt_ae hA hT] with x hx hxT
  have := (hx hxT).neg.exp
  convert this using 1
  simp [Pi.neg_apply]; ring

theorem Gam_ac (hA : Adm cCap γmin ub γ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (Gam γ) 0 T :=
  (hA.ii0 hT).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [uIcc_of_le hT, hT])

theorem sOf_ac (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (sOf γ) 0 T := by
  have hlip : LipschitzOnWith 2 (fun x : ℝ => Real.exp (-2 * x)) (Ici 0) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (f := fun x : ℝ => Real.exp (-2 * x))
      (s := Ici (0:ℝ)) (C := 2)
    · intro x _; fun_prop
    · intro x hx
      have hd : deriv (fun x : ℝ => Real.exp (-2 * x)) x = -2 * Real.exp (-2 * x) := by
        have : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * (-2 * 1)) x :=
          ((hasDerivAt_id x).const_mul (-2)).exp
        rw [this.deriv]; ring
      rw [hd]
      have hx' : (0:ℝ) ≤ x := hx
      have : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnNorm, norm_mul, norm_neg, Real.norm_eq_abs, abs_two,
        abs_of_pos (Real.exp_pos _), NNReal.coe_ofNat]
      nlinarith [Real.exp_pos (-2 * x)]
    · exact convex_Ici 0
  have hmaps : MapsTo (Gam γ) (uIcc 0 T) (Ici 0) := by
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact Gam_nonneg hA hγ hx.1
  exact hlip.comp_absolutelyContinuousOnInterval hmaps (Gam_ac hA hT)

/-- Integrated power constraint: `s(t) ≥ 1 - c t`. -/
theorem cap_integrated (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {t : ℝ} (ht : 0 ≤ t) :
    1 - cCap * t ≤ sOf γ t := by
  have hac := sOf_ac hA hγ ht
  have hFTC := hac.integral_deriv_eq_sub
  rw [sOf_zero] at hFTC
  have hint : IntegrableOn (deriv (sOf γ)) (Ioc 0 t) := by
    have := hac.intervalIntegrable_deriv
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp this
  have hmono : ∫ x in Ioc 0 t, (-cCap) ≤ ∫ x in Ioc 0 t, deriv (sOf γ) x := by
    apply setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint
    have h1 := ae_Ioc_of_Ioi (v := t) hA.cap le_rfl
    have h2 : ∀ᵐ x ∂(volume.restrict (Ioc 0 t)), HasDerivAt (sOf γ) (-2 * γ x * sOf γ x) x := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [sOf_hasDerivAt_ae hA ht] with x hx hxm
      exact hx (by rw [uIcc_of_le ht]; exact ⟨hxm.1.le, hxm.2⟩)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx2.deriv]; linarith
  rw [integral_of_le ht] at hFTC
  simp [Measure.real, ENNReal.toReal_ofReal ht] at hmono
  linarith [hmono, hFTC]

end
end FV002
