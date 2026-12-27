import FV002.R2Dynamics

/-!
# FV-002, Task 2 (integrals): closed forms used by the three branches of R2

* `integral_sqrt_lin`  : `∫₀^{t₁} √(1 - c t) dt = (2/(3c)) (1 - (1 - c t₁)^{3/2})`   (cap-active phase)
* `integral_tail_exp`  : `∫_{t₁}^∞ √s₁ e^{-a(t-t₁)} dt = √s₁ / a`                   (damping-bound phase)
* `fFlat_split`        : `F = ∫_{(0,t₁]} √s + ∫_{(t₁,∞)} √s` for every admissible control.
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section

theorem integral_sqrt_lin {c t1 : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t1) (hct : c * t1 ≤ 1) :
    ∫ t in Ioc (0:ℝ) t1, Real.sqrt (1 - c * t)
      = 2 / (3 * c) * (1 - (1 - c * t1) ^ ((3 : ℝ) / 2)) := by
  rw [← integral_of_le ht0]
  have hderiv : ∀ x ∈ uIcc (0:ℝ) t1,
      HasDerivAt (fun t : ℝ => -(2 / (3 * c)) * (1 - c * t) ^ ((3 : ℝ) / 2))
        (Real.sqrt (1 - c * x)) x := by
    intro x hx
    rw [uIcc_of_le ht0] at hx
    have h1 : HasDerivAt (fun t : ℝ => 1 - c * t) (-c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_sub 1
    have h2 := (h1.rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))).const_mul (-(2 / (3 * c)))
    convert h2 using 1
    have hnn : 0 ≤ 1 - c * x := by nlinarith [hx.2]
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2 - 1) = 1 / 2 by norm_num]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt.intervalIntegrable _ _)]
  simp only [mul_zero, sub_zero, Real.one_rpow]
  ring

theorem integral_tail_exp {a t1 s1 : ℝ} (ha : 0 < a) :
    ∫ t in Ioi t1, Real.sqrt s1 * Real.exp (-a * (t - t1)) = Real.sqrt s1 / a := by
  have h : ∀ t : ℝ, Real.sqrt s1 * Real.exp (-a * (t - t1))
      = (Real.sqrt s1 * Real.exp (a * t1)) * Real.exp (-a * t) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0)]
  rw [mul_assoc]
  have : Real.exp (a * t1) * (-Real.exp (-a * t1) / -a) = 1 / a := by
    rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]; simp
  rw [this]; ring

theorem integrableOn_tail_exp {a t1 s1 : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => Real.sqrt s1 * Real.exp (-a * (t - t1))) (Ioi t1) := by
  have h : ∀ t : ℝ, Real.sqrt s1 * Real.exp (-a * (t - t1))
      = (Real.sqrt s1 * Real.exp (a * t1)) * Real.exp (-a * t) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  exact (integrableOn_exp_mul_Ioi (by linarith : -a < 0) t1).const_mul _

variable {cCap γmin : ℝ} {ub : Option ℝ} {γ : ℝ → ℝ}

theorem fFlat_split (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {t1 : ℝ} (ht1 : 0 ≤ t1) :
    fFlat γ = (∫ t in Ioc (0:ℝ) t1, Real.sqrt (sOf γ t)) + ∫ t in Ioi t1, Real.sqrt (sOf γ t) := by
  unfold fFlat
  have hI := integrableOn_sqrt_sOf hA hγ
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hI.mono_set (fun x hx => hx.1)) (hI.mono_set (fun x hx => lt_of_le_of_lt ht1 hx)),
    Ioc_union_Ioi_eq_Ioi ht1]

end
end FV002
