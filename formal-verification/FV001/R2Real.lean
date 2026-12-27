import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# FV-001, task 3: real-algebra core of the R2 reachable range (manuscript Theorem 16.2 / R2)

Notation (manuscript, chapter 16, A-005b): `c = P_cap / K₀ > 0` (not the `c` of chapter 12),
`γmax` the damping bound, `s₁ = c / (2 γmax)`, and for `c/2 < γmax < ∞`
`Fmin = 2(1 - s₁^(3/2))/(3c) + √s₁ / γmax`.

Only the real-number algebra of the three branches is formalised here. The ODE comparison
principle, the integrals, local integrability and the full reachable interval are NOT formalised
(see the TODO list).  `γmax = ∞` is never substituted into a real number: it is treated through
the limit statements `Fmin_gap_lt` / `Fmin_tendsto_bound`.
-/
namespace FV001
open Real

/-- `s₁ = c / (2 γmax)` -/
noncomputable def s1 (c γ : ℝ) : ℝ := c / (2 * γ)

/-- the middle-branch value `Fmin` of Theorem 16.2 -/
noncomputable def Fmin (c γ : ℝ) : ℝ :=
  2 * (1 - (s1 c γ) ^ ((3 : ℝ) / 2)) / (3 * c) + Real.sqrt (s1 c γ) / γ

section
variable {c γ : ℝ}

/-- `s₁ ∈ (0,1)` exactly in the middle branch `c/2 < γmax`. -/
theorem s1_pos (hc : 0 < c) (hγ : 0 < γ) : 0 < s1 c γ := by
  unfold s1; positivity

theorem s1_lt_one_iff (hc : 0 < c) (hγ : 0 < γ) : s1 c γ < 1 ↔ c / 2 < γ := by
  unfold s1
  rw [div_lt_one (by positivity)]
  constructor <;> intro h <;> linarith

theorem s1_le_one_iff (hc : 0 < c) (hγ : 0 < γ) : s1 c γ ≤ 1 ↔ c / 2 ≤ γ := by
  unfold s1
  rw [div_le_one (by positivity)]
  constructor <;> intro h <;> linarith

/-- `s₁^(3/2) = s₁ √s₁` for `s₁ ≥ 0`. -/
theorem rpow_three_halves {s : ℝ} (hs : 0 ≤ s) : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add' hs (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Simplification of the closed form: `Fmin = 2/(3c) + 2 √s₁ / (3 γmax)`. -/
theorem Fmin_eq (hc : 0 < c) (hγ : 0 < γ) :
    Fmin c γ = 2 / (3 * c) + 2 * Real.sqrt (s1 c γ) / (3 * γ) := by
  have hs : 0 ≤ s1 c γ := (s1_pos hc hγ).le
  have h1 : s1 c γ = c / (2 * γ) := rfl
  unfold Fmin
  rw [rpow_three_halves hs]
  have : (2 * (1 - s1 c γ * Real.sqrt (s1 c γ)) / (3 * c)) =
      2 / (3 * c) - 2 * s1 c γ * Real.sqrt (s1 c γ) / (3 * c) := by ring
  rw [this, h1]
  field_simp
  ring

/-- The gap above the infimum `2/(3c)` is strictly positive: the infimum is not attained at any
finite `γmax` (the real-number part of the non-attainment statement). -/
theorem Fmin_gap_pos (hc : 0 < c) (hγ : 0 < γ) : 0 < Fmin c γ - 2 / (3 * c) := by
  rw [Fmin_eq hc hγ]
  have : 0 < Real.sqrt (s1 c γ) := Real.sqrt_pos.mpr (s1_pos hc hγ)
  have : 0 < 2 * Real.sqrt (s1 c γ) / (3 * γ) := by positivity
  linarith

/-- In the middle branch the gap is below `2/(3γmax)`. -/
theorem Fmin_gap_lt (hc : 0 < c) (hγ : 0 < γ) (hmid : c / 2 < γ) :
    Fmin c γ - 2 / (3 * c) < 2 / (3 * γ) := by
  rw [Fmin_eq hc hγ]
  have h1 : s1 c γ < 1 := (s1_lt_one_iff hc hγ).mpr hmid
  have hsq : Real.sqrt (s1 c γ) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using h1
  have : 2 * Real.sqrt (s1 c γ) / (3 * γ) < 2 / (3 * γ) := by
    apply div_lt_div_of_pos_right _ (by positivity); linarith
  linarith

/-- Approach to the infimum along `γmax → ∞` (as an explicit epsilon statement; no `∞` is
substituted): for every `ε > 0`, `γmax ≥ max (c/2+...)`, `γmax > 2/(3ε)` gives `Fmin < 2/(3c) + ε`. -/
theorem Fmin_tendsto_bound (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) (hγ : 2 / (3 * ε) < γ)
    (hmid : c / 2 < γ) : Fmin c γ < 2 / (3 * c) + ε := by
  have hγ0 : 0 < γ := lt_trans (by positivity) hγ
  have h := Fmin_gap_lt hc hγ0 hmid
  have : 2 / (3 * γ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 3 * ε)).mp hγ
    nlinarith
  linarith

/-- The gap is antitone in `γmax`: larger `γmax` gives a smaller `Fmin` (middle branch). -/
theorem Fmin_antitone (hc : 0 < c) {γ γ' : ℝ} (hγ : 0 < γ) (hle : γ ≤ γ') :
    Fmin c γ' ≤ Fmin c γ := by
  have hγ' : 0 < γ' := lt_of_lt_of_le hγ hle
  rw [Fmin_eq hc hγ, Fmin_eq hc hγ']
  have hs : s1 c γ' ≤ s1 c γ := by
    unfold s1; apply div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  have hsq : Real.sqrt (s1 c γ') ≤ Real.sqrt (s1 c γ) := Real.sqrt_le_sqrt hs
  have hq : 0 ≤ Real.sqrt (s1 c γ') := Real.sqrt_nonneg _
  have h3 : 2 * Real.sqrt (s1 c γ') / (3 * γ') ≤ 2 * Real.sqrt (s1 c γ) / (3 * γ) := by
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  linarith

/-- Continuity of the branches at `γmax = c/2` (there `s₁ = 1` and `Fmin = 1/γmax`). -/
theorem Fmin_at_boundary (hc : 0 < c) : Fmin c (c / 2) = 1 / (c / 2) := by
  have hs : s1 c (c / 2) = 1 := by unfold s1; field_simp
  unfold Fmin; rw [hs]; simp

/-- For `c/2 < γmax` the middle-branch value stays below the left-branch value `1/γ = 2/c` at the
junction, i.e. below `2/c`. -/
theorem Fmin_lt_two_div (hc : 0 < c) (hγ : 0 < γ) (hmid : c / 2 < γ) : Fmin c γ < 2 / c := by
  have h := Fmin_gap_lt hc hγ hmid
  have h2 : 2 / (3 * γ) < 2 / (3 * (c / 2)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  have : 2 / (3 * (c / 2)) = 4 / (3 * c) := by field_simp; ring
  have h4 : 2 / c = 2 / (3 * c) + 4 / (3 * c) := by field_simp; ring
  linarith

/-- Ordering of the two ends: if `γmin ≤ c/2 < γmax` then `Fmin < Fmax = 1/γmin`. -/
theorem Fmin_lt_Fmax (hc : 0 < c) (hmin : 0 < γ) (hγmin : γ ≤ c / 2) {g : ℝ}
    (hg : 0 < g) (hmid : c / 2 < g) : Fmin c g < 1 / γ := by
  have h1 := Fmin_lt_two_div hc hg hmid
  have h2 : 2 / c ≤ 1 / γ := by
    rw [div_le_div_iff₀ hc hmin]; linarith
  linarith

/-- Left branch: `γmax ≤ c/2` gives `1/γmax ≥ 2/c`, so `Fmin` is on or above the middle branch. -/
theorem left_branch_ge (hc : 0 < c) {g : ℝ} (hg : 0 < g) (hle : g ≤ c / 2) : 2 / c ≤ 1 / g := by
  rw [div_le_div_iff₀ hc hg]; linarith

/-- Extremal control: the cap is the active constraint exactly when `s ≥ s₁`:
`c/(2s) ≤ γmax ↔ s₁ ≤ s` for `s > 0`, so `γ* = min(γmax, c/(2s))` switches at `s₁`. -/
theorem cap_active_iff (hc : 0 < c) (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) :
    c / (2 * s) ≤ γ ↔ s1 c γ ≤ s := by
  unfold s1
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- Pointwise infeasibility: at `s = 1` (the initial instant) the power cap `2γ s ≤ c` (after
division by `K₀`: `γ s ≤ c/2`) forces `γ ≤ c/2`; hence `γmin > c/2` is infeasible at that instant.
(Only the pointwise algebra; the a.e. / continuity argument is not formalised.) -/
theorem cap_infeasible_at_start {γ : ℝ} (hγ : c / 2 < γ) : ¬ (γ * 1 ≤ c / 2) := by
  intro h; linarith

/-- For finite `Γ`, `s = exp(-2Γ) > 0`: no finite-time zero of `s`. -/
theorem s_pos_of_finite (Γ : ℝ) : 0 < Real.exp (-2 * Γ) := Real.exp_pos _

end
end FV001

#print axioms FV001.Fmin_eq
#print axioms FV001.Fmin_gap_pos
#print axioms FV001.Fmin_gap_lt
#print axioms FV001.Fmin_tendsto_bound
#print axioms FV001.Fmin_antitone
#print axioms FV001.Fmin_at_boundary
#print axioms FV001.Fmin_lt_two_div
#print axioms FV001.Fmin_lt_Fmax
#print axioms FV001.cap_active_iff
