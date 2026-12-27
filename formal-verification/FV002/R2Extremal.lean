import FV002.R2Integrals

/-!
# FV-002, Task 2 (extremal controls): admissibility and attainment

* constant controls `γ ≡ g` (`0 < g ≤ c/2`): `Adm`, `fFlat = 1/g`      (branch A and `F_max`)
* bang–singular control `γ*(t) = c/(2(1-ct))` for `t ≤ t₁`, `γ* = a` afterwards, `a > c/2`
  (branch B): admissible, with `s = 1 - ct` then `s₁ e^{-2a(t-t₁)}`, and `F = F_min(a)`.
All bounds hold EVERYWHERE on `t ≥ 0` (the pointwise reading of the manuscript).
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section
variable {cCap γmin : ℝ} {ub : Option ℝ}

theorem Adm.of_forall {γ : ℝ → ℝ} (hm : Measurable γ) (hl : ∀ T : ℝ, IntegrableOn γ (Icc 0 T))
    (h1 : ∀ t, 0 < t → γmin ≤ γ t) (h2 : ∀ t, 0 < t → UpOK ub (γ t))
    (h3 : ∀ t, 0 < t → γ t * sOf γ t ≤ cCap / 2) : Adm cCap γmin ub γ where
  meas := hm
  locInt := hl
  lower := (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall h1)
  upper := (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall h2)
  cap := (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall h3)

/-! ### constant controls -/
theorem Gam_const (g t : ℝ) : Gam (fun _ => g) t = g * t := by
  simp [Gam, mul_comm]

theorem sOf_const (g t : ℝ) : sOf (fun _ => g) t = Real.exp (-2 * g * t) := by
  simp [sOf, Gam_const]; ring_nf

theorem const_adm {g : ℝ} (hcap : g ≤ cCap / 2) (hg0 : 0 < g) (hmin : γmin ≤ g) (hub : UpOK ub g) :
    Adm cCap γmin ub (fun _ => g) := by
  refine Adm.of_forall measurable_const (fun T => integrableOn_const (by simp)) (fun _ _ => hmin)
    (fun _ _ => hub) (fun t ht => ?_)
  rw [sOf_const]
  have : Real.exp (-2 * g * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

theorem fFlat_const {g : ℝ} (hg : 0 < g) : fFlat (fun _ => g) = 1 / g := by
  unfold fFlat
  have : ∀ t : ℝ, Real.sqrt (sOf (fun _ => g) t) = Real.exp (-g * t) := by
    intro t; rw [sqrt_sOf, Gam_const]; congr 1; ring
  simp_rw [this]
  rw [integral_exp_mul_Ioi (by linarith : -g < 0)]
  simp [neg_div_neg_eq]

/-! ### the bang–singular extremal control, `a > c/2` -/
section Extremal
variable {c a : ℝ}

/-- end time `t₁` of the cap-active phase: `1 - c t₁ = s₁ = c/(2a)` -/
def tcap (c a : ℝ) : ℝ := (1 - FV001.s1 c a) / c

/-- extremal control `γ* = min(a, c/(2s))` expressed in time -/
def gStar (c a : ℝ) (u : ℝ) : ℝ := if u ≤ tcap c a then c / (2 * (1 - c * u)) else a

variable (hc : 0 < c) (ha : c / 2 < a)
include hc ha

theorem s1_facts : 0 < FV001.s1 c a ∧ FV001.s1 c a < 1 := by
  have ha0 : 0 < a := by linarith
  exact ⟨FV001.s1_pos hc ha0, (FV001.s1_lt_one_iff hc ha0).mpr ha⟩

theorem tcap_pos : 0 < tcap c a := by
  have := s1_facts hc ha
  unfold tcap; apply div_pos (by linarith [this.2]) hc

theorem c_mul_tcap : c * tcap c a = 1 - FV001.s1 c a := by
  unfold tcap; field_simp

theorem one_sub_c_tcap : 1 - c * tcap c a = FV001.s1 c a := by
  rw [c_mul_tcap hc ha]; ring

theorem gStar_at_tcap : c / (2 * (1 - c * tcap c a)) = a := by
  have ha0 : 0 < a := by linarith
  rw [one_sub_c_tcap hc ha]; unfold FV001.s1; field_simp

theorem gStar_left {u : ℝ} (hu : u ≤ tcap c a) : gStar c a u = c / (2 * (1 - c * u)) := by
  simp [gStar, hu]

theorem gStar_right {u : ℝ} (hu : tcap c a ≤ u) : gStar c a u = a := by
  rcases hu.eq_or_lt with h | h
  · rw [gStar_left hc ha h.ge, ← h, gStar_at_tcap hc ha]
  · simp [gStar, not_le.mpr h]

theorem one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ tcap c a) :
    FV001.s1 c a ≤ 1 - c * u := by
  have := one_sub_c_tcap hc ha
  nlinarith

theorem gStar_bounds {u : ℝ} (hu0 : 0 ≤ u) : c / 2 ≤ gStar c a u ∧ gStar c a u ≤ a := by
  have hs := s1_facts hc ha
  have ha0 : 0 < a := by linarith
  by_cases hu : u ≤ tcap c a
  · rw [gStar_left hc ha hu]
    have h1 := one_sub_ge hc ha hu0 hu
    have h2 : 1 - c * u ≤ 1 := by nlinarith
    have hpos : 0 < 1 - c * u := lt_of_lt_of_le hs.1 h1
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]
      have : a * (2 * FV001.s1 c a) = c := by unfold FV001.s1; field_simp
      nlinarith
  · rw [gStar_right hc ha (le_of_not_ge hu)]; exact ⟨ha.le, le_rfl⟩

theorem gStar_measurable : Measurable (gStar c a) := by
  unfold gStar
  refine Measurable.ite measurableSet_Iic ?_ measurable_const
  fun_prop

theorem gStar_locInt (T : ℝ) : IntegrableOn (gStar c a) (Icc 0 T) := by
  refine Measure.integrableOn_of_bounded (M := a) (by simp) (gStar_measurable hc ha).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall (fun x hx => ?_)
  have := gStar_bounds hc ha hx.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [this.1, hc])]
  exact this.2

theorem gStar_ii {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable (gStar c a) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
  exact (gStar_locInt hc ha v).mono_set (Icc_subset_Icc hu le_rfl)

/-- `Γ` of the extremal control, cap-active phase -/
theorem Gam_gStar_left {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ tcap c a) :
    Gam (gStar c a) t = -(1 / 2) * Real.log (1 - c * t) := by
  have hs := s1_facts hc ha
  unfold Gam
  have hcongr : ∫ u in (0:ℝ)..t, gStar c a u = ∫ u in (0:ℝ)..t, c / (2 * (1 - c * u)) := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le ht0] at hu
    exact gStar_left hc ha (hu.2.trans ht)
  rw [hcongr]
  have hpos : ∀ u ∈ uIcc (0:ℝ) t, 0 < 1 - c * u := by
    intro u hu
    rw [uIcc_of_le ht0] at hu
    exact lt_of_lt_of_le hs.1 (one_sub_ge hc ha hu.1 (hu.2.trans ht))
  have hd : ∀ u ∈ uIcc (0:ℝ) t,
      HasDerivAt (fun u : ℝ => -(1 / 2) * Real.log (1 - c * u)) (c / (2 * (1 - c * u))) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => 1 - c * u) (-c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).const_sub 1
    have h2 := (h1.log (hpos u hu).ne').const_mul (-(1 / 2))
    convert h2 using 1
    have := (hpos u hu).ne'
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    have := (hpos u hu).ne'
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_const.mul continuousAt_id))) (mul_ne_zero two_ne_zero this)).continuousWithinAt

theorem Gam_gStar_right {t : ℝ} (ht : tcap c a ≤ t) :
    Gam (gStar c a) t = -(1 / 2) * Real.log (FV001.s1 c a) + a * (t - tcap c a) := by
  have hT := tcap_pos hc ha
  have hs := s1_facts hc ha
  have h1 := Gam_gStar_left hc ha hT.le le_rfl
  rw [one_sub_c_tcap hc ha] at h1
  unfold Gam at h1 ⊢
  rw [← integral_add_adjacent_intervals (b := tcap c a) (gStar_ii hc ha le_rfl hT.le)
    (gStar_ii hc ha hT.le ht), h1]
  have : ∫ u in tcap c a..t, gStar c a u = ∫ u in tcap c a..t, a := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le ht] at hu
    exact gStar_right hc ha hu.1
  rw [this]; simp [mul_comm]

theorem sOf_gStar_left {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ tcap c a) : sOf (gStar c a) t = 1 - c * t := by
  have hs := s1_facts hc ha
  unfold sOf
  rw [Gam_gStar_left hc ha ht0 ht]
  have hpos : 0 < 1 - c * t := lt_of_lt_of_le hs.1 (one_sub_ge hc ha ht0 ht)
  rw [show -2 * (-(1 / 2) * Real.log (1 - c * t)) = Real.log (1 - c * t) by ring, Real.exp_log hpos]

theorem sOf_gStar_right {t : ℝ} (ht : tcap c a ≤ t) :
    sOf (gStar c a) t = FV001.s1 c a * Real.exp (-2 * a * (t - tcap c a)) := by
  have hs := s1_facts hc ha
  unfold sOf
  rw [Gam_gStar_right hc ha ht,
    show -2 * (-(1 / 2) * Real.log (FV001.s1 c a) + a * (t - tcap c a))
      = Real.log (FV001.s1 c a) + (-2 * a * (t - tcap c a)) by ring,
    Real.exp_add, Real.exp_log hs.1]

theorem gStar_adm (hγ : γmin ≤ c / 2) (hub : UpOK ub a) : Adm c γmin ub (gStar c a) := by
  have hs := s1_facts hc ha
  have ha0 : 0 < a := by linarith
  refine Adm.of_forall (gStar_measurable hc ha) (gStar_locInt hc ha)
    (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · exact hγ.trans (gStar_bounds hc ha ht.le).1
  · cases ub with
    | none => trivial
    | some g =>
      have : a ≤ g := hub
      exact (gStar_bounds hc ha ht.le).2.trans this
  · by_cases h : t ≤ tcap c a
    · rw [sOf_gStar_left hc ha ht.le h, gStar_left hc ha h]
      have hpos : 0 < 1 - c * t := lt_of_lt_of_le hs.1 (one_sub_ge hc ha ht.le h)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · have h' := le_of_not_ge h
      rw [sOf_gStar_right hc ha h', gStar_right hc ha h']
      have he : Real.exp (-2 * a * (t - tcap c a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr h'])
      have : a * FV001.s1 c a = c / 2 := by unfold FV001.s1; field_simp
      nlinarith [hs.1]

/-- the extremal control attains `F_min(a)` -/
theorem fFlat_gStar (hγ : γmin ≤ c / 2) (hγ0 : 0 < γmin) (hub : UpOK ub a) :
    fFlat (gStar c a) = FV001.Fmin c a := by
  have hs := s1_facts hc ha
  have ha0 : 0 < a := by linarith
  have hA := gStar_adm (ub := ub) hc ha hγ hub
  have hT := tcap_pos hc ha
  rw [fFlat_split hA hγ0 hT.le]
  have e1 : ∫ t in Ioc (0:ℝ) (tcap c a), Real.sqrt (sOf (gStar c a) t)
      = ∫ t in Ioc (0:ℝ) (tcap c a), Real.sqrt (1 - c * t) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht; simp only [sOf_gStar_left hc ha ht.1.le ht.2]
  have e2 : ∫ t in Ioi (tcap c a), Real.sqrt (sOf (gStar c a) t)
      = ∫ t in Ioi (tcap c a), Real.sqrt (FV001.s1 c a) * Real.exp (-a * (t - tcap c a)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only
    rw [sOf_gStar_right hc ha (le_of_lt ht), Real.sqrt_mul hs.1.le]
    congr 1
    rw [← Real.exp_half]; congr 1; ring
  rw [e1, e2, integral_sqrt_lin hc hT.le (by rw [c_mul_tcap hc ha]; linarith [hs.1]),
    integral_tail_exp ha0, one_sub_c_tcap hc ha]
  unfold FV001.Fmin; ring

end Extremal
end
end FV002
