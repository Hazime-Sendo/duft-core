import FV002.R2Optimal

/-!
# FV-002, Task 3: full reachable range of F and the statement of Theorem 16.2 (R2)

`Reach c γmin ub = { F | ∃ admissible γ, fFlat γ = F }` is the set of terminal displacements.
Both inclusions are proved separately:

* necessity  (`Reach ⊆ interval`):   `Fmin_le_fFlat`, `one_div_le_fFlat`, `inf_lt_fFlat`, `fFlat_le_max`
* sufficiency (`interval ⊆ Reach`): explicit controls — constants `γ ≡ 1/F` for `F ≥ 2/c`, and the
  bang–singular family `gStar c a'` for `F ≤ 2/c`, with the parameter `a'` found by the intermediate
  value theorem applied to the explicit closed form `a' ↦ F_min(c,a')` (continuity PROVED, not assumed;
  no connectedness of the control set, interpolated control or continuity of the functional `F` is used).

Degenerate condition recorded: if `γmin > c/2` there is NO admissible control (`reach_empty`).
In that case the printed formulas of Theorem 16.2 for the lower end have no admissible control that
attains them; the statement of the theorem therefore tacitly assumes `γmin ≤ c/2`.
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section

/-- reachable set of the terminal displacement `F` -/
def Reach (c γmin : ℝ) (ub : Option ℝ) : Set ℝ :=
  {F | ∃ γ : ℝ → ℝ, Adm c γmin ub γ ∧ fFlat γ = F}

variable {c γmin : ℝ} {ub : Option ℝ}

theorem UpOK_mono {x y : ℝ} (h : UpOK ub y) (hxy : x ≤ y) : UpOK ub x := by
  cases ub with
  | none => trivial
  | some g => exact hxy.trans h

/-- infeasibility: `γmin > c/2` leaves no admissible control -/
theorem reach_empty (hc : 0 < c) (hγ : 0 < γmin) (h : c / 2 < γmin) : Reach c γmin ub = ∅ := by
  ext F
  simp only [Reach, mem_setOf_eq, mem_empty_iff_false, iff_false]
  rintro ⟨γ, hA, -⟩
  set q := c / (2 * γmin) with hq
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  set δ := (1 - q) / c with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hc
  have hmeas : volume (Ioo (0:ℝ) δ) ≠ 0 := by
    rw [Real.volume_Ioo]; simp [hδ0]
  apply hmeas
  rw [measure_eq_zero_iff_ae_notMem]
  have h1 := ae_restrict_of_ae_restrict_of_subset (s := Ioo 0 δ) (t := Ioi (0:ℝ))
    (fun x (hx : x ∈ Ioo (0:ℝ) δ) => hx.1) hA.lower
  have h2 := ae_restrict_of_ae_restrict_of_subset (s := Ioo 0 δ) (t := Ioi (0:ℝ))
    (fun x (hx : x ∈ Ioo (0:ℝ) δ) => hx.1) hA.cap
  rw [ae_restrict_iff' measurableSet_Ioo] at h1 h2
  filter_upwards [h1, h2] with t ht1 ht2 htm
  have a1 := ht1 htm
  have a2 := ht2 htm
  have hs := cap_integrated hA hγ htm.1.le
  have hct : c * t < 1 - q := by
    have := htm.2; rw [hδ, lt_div_iff₀ hc] at this; linarith
  have hspos := sOf_pos γ t
  have : γmin * sOf γ t ≤ c / 2 := by nlinarith
  have hq' : sOf γ t ≤ q := by
    rw [hq, le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-! ### interval characterisations -/
theorem Fmin_continuousOn (hc : 0 < c) {a : ℝ} :
    ContinuousOn (FV001.Fmin c) (Icc (c / 2) a) := by
  have hxpos : ∀ x ∈ Icc (c / 2) a, 0 < x := fun x hx => lt_of_lt_of_le (half_pos hc) hx.1
  have heq : ∀ x ∈ Icc (c / 2) a,
      FV001.Fmin c x = 2 / (3 * c) + 2 * Real.sqrt (c / (2 * x)) / (3 * x) :=
    fun x hx => FV001.Fmin_eq hc (hxpos x hx)
  refine ContinuousOn.congr ?_ heq
  apply ContinuousOn.add continuousOn_const
  apply ContinuousOn.div
  · exact continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) (fun x hx => by
        have := hxpos x hx; simp only [id]; exact (mul_pos two_pos this).ne')))
  · exact continuousOn_const.mul continuousOn_id
  · intro x hx; have := hxpos x hx; exact (mul_pos (by norm_num : (0:ℝ) < 3) this).ne'

section Intervals
variable (hc : 0 < c) (hγ : 0 < γmin) (hmin : γmin ≤ c / 2)
include hc hγ hmin

/-- the constant control reaches every `F ≥ 2/c` below `1/γmin` -/
theorem const_reach {F : ℝ} (hF1 : 2 / c ≤ F) (hF2 : F ≤ 1 / γmin)
    (hub : ∀ x, 0 < x → x ≤ c / 2 → UpOK ub x) : F ∈ Reach c γmin ub := by
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hg1 : 2 ≤ F * c := (div_le_iff₀ hc).mp hF1
  have hg2 : F * γmin ≤ 1 := (le_div_iff₀ hγ).mp hF2
  have hcap : 1 / F ≤ c / 2 := by rw [div_le_iff₀ hF0]; nlinarith
  have hlow : γmin ≤ 1 / F := by rw [le_div_iff₀ hF0]; nlinarith
  exact ⟨fun _ => 1 / F, const_adm hcap (by positivity) hlow (hub _ (by positivity) hcap),
    by rw [fFlat_const (by positivity)]; simp⟩

/-- branch A: `γmax = a ≤ c/2` -/
theorem reach_A {a : ℝ} (ha : a ≤ c / 2) (hγa : γmin ≤ a) :
    Reach c γmin (some a) = Icc (1 / a) (1 / γmin) := by
  have ha0 : 0 < a := lt_of_lt_of_le hγ hγa
  ext F
  constructor
  · rintro ⟨γ, hA, rfl⟩
    exact ⟨one_div_le_fFlat hA hγ ha0 rfl, fFlat_le_max hA hγ⟩
  · rintro ⟨h1, h2⟩
    have hF0 : 0 < F := lt_of_lt_of_le (by positivity) h1
    have hFa : 1 ≤ F * a := (div_le_iff₀ ha0).mp h1
    have hg2 : F * γmin ≤ 1 := (le_div_iff₀ hγ).mp h2
    have hup : 1 / F ≤ a := by rw [div_le_iff₀ hF0]; nlinarith
    have hlow : γmin ≤ 1 / F := by rw [le_div_iff₀ hF0]; nlinarith
    exact ⟨fun _ => 1 / F, const_adm (hup.trans ha) (by positivity) hlow hup,
      by rw [fFlat_const (by positivity)]; simp⟩

/-- intermediate values: every `F ∈ [F_min(c,a), 2/c]` is reached by some `γ*_{a'}` with `a' ≤ a` -/
theorem reach_mid {a F : ℝ} (ha : c / 2 < a) (hF1 : FV001.Fmin c a ≤ F) (hF2 : F ≤ 2 / c)
    (hub : ∀ x, c / 2 ≤ x → x ≤ a → UpOK ub x) : F ∈ Reach c γmin ub := by
  have hivt := intermediate_value_Icc' (le_of_lt ha) (Fmin_continuousOn hc (a := a))
  have hb : FV001.Fmin c (c / 2) = 2 / c := by
    rw [FV001.Fmin_at_boundary hc]; field_simp
  have hmem : F ∈ Icc (FV001.Fmin c a) (FV001.Fmin c (c / 2)) := ⟨hF1, by rw [hb]; exact hF2⟩
  obtain ⟨a', ha', hFa⟩ := hivt hmem
  rcases ha'.1.eq_or_lt with h | h
  · have hF : F = 2 / c := by rw [← hFa, ← h, hb]
    refine const_reach hc hγ hmin hF.ge ?_ (fun x hx hx2 => UpOK_mono (hub (c / 2) le_rfl ha.le) hx2)
    rw [hF, div_le_div_iff₀ hc hγ]; linarith
  · refine ⟨gStar c a', gStar_adm hc h hmin (hub a' ha'.1 ha'.2), ?_⟩
    rw [fFlat_gStar hc h hmin hγ (hub a' ha'.1 ha'.2)]; exact hFa

/-- branch B: `c/2 < γmax = a < ∞` -/
theorem reach_B {a : ℝ} (ha : c / 2 < a) :
    Reach c γmin (some a) = Icc (FV001.Fmin c a) (1 / γmin) := by
  ext F
  constructor
  · rintro ⟨γ, hA, rfl⟩
    exact ⟨Fmin_le_fFlat hA hγ rfl hc ha rfl, fFlat_le_max hA hγ⟩
  · rintro ⟨h1, h2⟩
    by_cases hF : F ≤ 2 / c
    · exact reach_mid hc hγ hmin ha h1 hF (fun x _ hx => hx)
    · exact const_reach hc hγ hmin (le_of_not_ge hF) h2
        (fun x _ hx => by show x ≤ a; linarith)

/-- branch C: `γmax = ∞` -/
theorem reach_C : Reach c γmin none = Ioc (2 / (3 * c)) (1 / γmin) := by
  ext F
  constructor
  · rintro ⟨γ, hA, rfl⟩
    exact ⟨inf_lt_fFlat hA hγ rfl hc, fFlat_le_max hA hγ⟩
  · rintro ⟨h1, h2⟩
    by_cases hF : F ≤ 2 / c
    · set ε := F - 2 / (3 * c) with hε
      have hε0 : 0 < ε := by linarith
      set a := max (2 / (3 * ε) + 1) (c / 2 + 1) with ha
      have ha1 : 2 / (3 * ε) < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha2 : c / 2 < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hlt := FV001.Fmin_tendsto_bound hc hε0 ha1 ha2
      exact reach_mid hc hγ hmin ha2 (by rw [hε] at hlt; linarith) hF (fun _ _ _ => trivial)
    · exact const_reach hc hγ hmin (le_of_not_ge hF) h2 (fun _ _ _ => trivial)

end Intervals
end
end FV002
