import FV002.R2Extremal

/-!
# FV-002, Task 2: comparison principle and optimal boundary (necessity direction)

For every admissible control:
* `F ≤ 1/γ_min`                                     (`fFlat_le_max`)
* `ub = some a`:  `F ≥ 1/a`                         (`one_div_le_fFlat`)  — branch A bound
* `ub = some a`, `a > c/2`: `F ≥ F_min(c,a)`        (`Fmin_le_fFlat`)     — branch B bound
* any `ub` (incl. none = ∞): `F > 2/(3c)`           (`inf_lt_fFlat`)      — branch C strict bound.
The comparison principle is the pair of integral inequalities `s ≥ 1 - c t` (`cap_integrated`) and
`s(t) ≥ s(t₁) e^{-2a(t-t₁)}` (`sOf_tail_lower`), combined at `t₁`.
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section
variable {cCap γmin : ℝ} {ub : Option ℝ} {γ : ℝ → ℝ}

theorem sqrt_sOf_tail_lower (hA : Adm cCap γmin ub γ) {a : ℝ} (hub : ub = some a) {t1 t : ℝ}
    (h0 : 0 ≤ t1) (h : t1 ≤ t) :
    Real.sqrt (sOf γ t1) * Real.exp (-a * (t - t1)) ≤ Real.sqrt (sOf γ t) := by
  rw [sqrt_sOf, sqrt_sOf]
  have := Gam_upper hA hub h0 h
  rw [show -Gam γ t = -Gam γ t1 + (-(Gam γ t - Gam γ t1)) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

/-- `s` is bounded below by the exponential from the origin -/
theorem sqrt_sOf_lower_exp (hA : Adm cCap γmin ub γ) {a : ℝ} (hub : ub = some a) {t : ℝ}
    (ht : 0 ≤ t) : Real.exp (-a * t) ≤ Real.sqrt (sOf γ t) := by
  have := sqrt_sOf_tail_lower hA hub le_rfl ht
  simpa [sOf_zero] using this

theorem sqrt_sOf_upper_exp (hA : Adm cCap γmin ub γ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (sOf γ t) ≤ Real.exp (-γmin * t) := by
  rw [sqrt_sOf]; apply Real.exp_le_exp.mpr
  have := Gam_lower hA le_rfl ht; simp [Gam_zero] at this; nlinarith

/-- upper end: `F ≤ 1/γ_min` -/
theorem fFlat_le_max (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) : fFlat γ ≤ 1 / γmin := by
  unfold fFlat
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-γmin * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  calc ∫ t in Ioi (0:ℝ), Real.sqrt (sOf γ t)
      ≤ ∫ t in Ioi (0:ℝ), Real.exp (-γmin * t) :=
        setIntegral_mono_on (integrableOn_sqrt_sOf hA hγ) hexp measurableSet_Ioi
          (fun t ht => sqrt_sOf_upper_exp hA (le_of_lt ht))
    _ = 1 / γmin := by
        rw [integral_exp_mul_Ioi (by linarith : -γmin < 0)]; simp [neg_div_neg_eq]

/-- branch A bound: with `γ ≤ a`, `F ≥ 1/a` -/
theorem one_div_le_fFlat (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {a : ℝ} (ha : 0 < a)
    (hub : ub = some a) : 1 / a ≤ fFlat γ := by
  unfold fFlat
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  calc 1 / a = ∫ t in Ioi (0:ℝ), Real.exp (-a * t) := by
        rw [integral_exp_mul_Ioi (by linarith : -a < 0)]; simp [neg_div_neg_eq]
    _ ≤ ∫ t in Ioi (0:ℝ), Real.sqrt (sOf γ t) :=
        setIntegral_mono_on hexp (integrableOn_sqrt_sOf hA hγ) measurableSet_Ioi
          (fun t ht => sqrt_sOf_lower_exp hA hub (le_of_lt ht))

/-- branch B bound (comparison principle + closed-form integrals) -/
theorem Fmin_le_fFlat (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {c a : ℝ} (hcc : cCap = c)
    (hc : 0 < c) (ha : c / 2 < a) (hub : ub = some a) : FV001.Fmin c a ≤ fFlat γ := by
  subst hcc
  have hs := s1_facts hc ha
  have ha0 : 0 < a := by linarith
  have hT := tcap_pos hc ha
  have hI := integrableOn_sqrt_sOf hA hγ
  rw [fFlat_split hA hγ hT.le]
  have h1 : ∫ t in Ioc (0:ℝ) (tcap cCap a), Real.sqrt (1 - cCap * t)
      ≤ ∫ t in Ioc (0:ℝ) (tcap cCap a), Real.sqrt (sOf γ t) := by
    apply setIntegral_mono_on _ (hI.mono_set (fun x (hx : x ∈ Ioc (0:ℝ) _) => hx.1)) measurableSet_Ioc
    · intro x hx
      exact Real.sqrt_le_sqrt (cap_integrated hA hγ hx.1.le)
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h2 : ∫ t in Ioi (tcap cCap a), Real.sqrt (FV001.s1 cCap a) * Real.exp (-a * (t - tcap cCap a))
      ≤ ∫ t in Ioi (tcap cCap a), Real.sqrt (sOf γ t) := by
    apply setIntegral_mono_on (integrableOn_tail_exp ha0)
      (hI.mono_set (fun x hx => lt_of_le_of_lt hT.le hx)) measurableSet_Ioi
    intro x hx
    have hx' : tcap cCap a ≤ x := le_of_lt hx
    have h3 := sqrt_sOf_tail_lower hA hub hT.le hx'
    have h4 : Real.sqrt (FV001.s1 cCap a) ≤ Real.sqrt (sOf γ (tcap cCap a)) := by
      apply Real.sqrt_le_sqrt
      have := cap_integrated hA hγ hT.le
      rwa [one_sub_c_tcap hc ha] at this
    calc Real.sqrt (FV001.s1 cCap a) * Real.exp (-a * (x - tcap cCap a))
        ≤ Real.sqrt (sOf γ (tcap cCap a)) * Real.exp (-a * (x - tcap cCap a)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ ≤ _ := h3
  have e1 := integral_sqrt_lin hc hT.le (by rw [c_mul_tcap hc ha]; linarith [hs.1])
  have e2 := integral_tail_exp (t1 := tcap cCap a) (s1 := FV001.s1 cCap a) ha0
  rw [one_sub_c_tcap hc ha] at e1
  have : FV001.Fmin cCap a = 2 / (3 * cCap) * (1 - FV001.s1 cCap a ^ ((3:ℝ) / 2))
      + Real.sqrt (FV001.s1 cCap a) / a := by unfold FV001.Fmin; ring
  rw [this, ← e1, ← e2]
  exact add_le_add h1 h2

/-- branch C: strict inequality `F > 2/(3c)` for EVERY admissible control (any upper bound) -/
theorem inf_lt_fFlat (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {c : ℝ} (hcc : cCap = c)
    (hc : 0 < c) : 2 / (3 * c) < fFlat γ := by
  subst hcc
  have hT : (0:ℝ) < 1 / cCap := by positivity
  have hI := integrableOn_sqrt_sOf hA hγ
  rw [fFlat_split hA hγ hT.le]
  have h1 : ∫ t in Ioc (0:ℝ) (1 / cCap), Real.sqrt (1 - cCap * t)
      ≤ ∫ t in Ioc (0:ℝ) (1 / cCap), Real.sqrt (sOf γ t) := by
    apply setIntegral_mono_on _ (hI.mono_set (fun x (hx : x ∈ Ioc (0:ℝ) _) => hx.1)) measurableSet_Ioc
    · intro x hx
      exact Real.sqrt_le_sqrt (cap_integrated hA hγ hx.1.le)
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have e1 := integral_sqrt_lin hc hT.le (by rw [mul_one_div_cancel hc.ne'])
  rw [mul_one_div_cancel hc.ne', sub_self, Real.zero_rpow (by norm_num), sub_zero, mul_one] at e1
  have h2 : 0 < ∫ t in Ioi (1 / cCap), Real.sqrt (sOf γ t) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hI.mono_set
      (fun x hx => lt_trans hT hx))).mpr ?_
    · exact Filter.Eventually.of_forall (fun t => Real.sqrt_nonneg _)
    · have : Function.support (fun t => Real.sqrt (sOf γ t)) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]
        exact (Real.sqrt_pos.mpr (sOf_pos γ t)).ne'
      rw [this, univ_inter, Real.volume_Ioi]; simp
  linarith

end
end FV002
