import FV006.Exchange
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# FV-006 Task 3B: terminal map (continuity, flow invariance), finite-time pull-back, R1 slots

* `terminal_map_continuousOn`: uniform exponential rate + continuous time-`n` maps ⇒ continuous limit map;
* `limit_shift`, `limit_const`: `Π∘Φ_t = Π` (tail invariance) and `Π = id` on equilibria;
* `pullback_contDiffOn`: `π = π_loc ∘ Φ_T` with `T` locally chosen ⇒ `C^∞` on the basin (B7), given a smooth flow map;
* R1 slots: finite `M₂` exists on compacts from `C²` (existence only, not a numerical bound); the radius
  quantifier of EC-R1-1.  NOT done: smoothness of `f(H,Q)` from `Π` (observation map / phase lift).
-/
namespace FV006
open Filter Topology Set
open scoped ContDiff

universe u

section Terminal
variable {E : Type u} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem terminal_map_continuousOn (S : Set E) [TopologicalSpace E] {g g' : ℝ → E → F} {K η : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K)
    (hx : ∀ z ∈ S, ∀ t, HasDerivAt (fun t => g t z) (g' t z) t)
    (hb : ∀ z ∈ S, ∀ t, 0 ≤ t → ‖g' t z‖ ≤ K * Real.exp (-η * t))
    (hcont : ∀ n : ℕ, ContinuousOn (g n) S) :
    ∃ ξ : E → F, ContinuousOn ξ S ∧ (∀ z ∈ S, Tendsto (fun t => g t z) atTop (𝓝 (ξ z))) := by
  obtain ⟨ξ, h1, _, h3⟩ := uniform_limit_of_exp_rate S hη hK hx hb
  exact ⟨ξ, h3.continuousOn (Eventually.of_forall hcont).frequently, h1⟩

end Terminal

section Shift
variable {E : Type*} [TopologicalSpace E]

theorem limit_shift {x : ℝ → E} {ξ : E} (h : Tendsto x atTop (𝓝 ξ)) (t : ℝ) :
    Tendsto (fun s => x (s + t)) atTop (𝓝 ξ) :=
  h.comp (tendsto_atTop_add_const_right _ t tendsto_id)

theorem limit_const (p : E) : Tendsto (fun _ : ℝ => p) atTop (𝓝 p) := tendsto_const_nhds

/-- tail invariance: if the trajectory is `x(t) = Φ_t z` with flow property `Φ_{s}(Φ_t z) = Φ_{s+t} z`,
the limit of the trajectory started at `Φ_t z` equals the limit started at `z` (unique limits, T2). -/
theorem terminal_flow_invariant [T2Space E] {Φ : ℝ → E → E} (hflow : ∀ s t z, Φ s (Φ t z) = Φ (s + t) z)
    {z : E} {ξ : E} (h : Tendsto (fun s => Φ s z) atTop (𝓝 ξ)) (t : ℝ) :
    Tendsto (fun s => Φ s (Φ t z)) atTop (𝓝 ξ) := by
  have : (fun s => Φ s (Φ t z)) = fun s => Φ (s + t) z := funext fun s => hflow s t z
  rw [this]; exact limit_shift h t

end Shift

section Pullback
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- B7: `π = π_loc ∘ Φ_T` with `T` chosen locally (finite entrance time) ⇒ `π` is `C^∞` on the basin, given that
every `Φ_T` is `C^∞` and `π_loc` is `C^∞` on the open set `V`.  Nothing is claimed about points that never enter `V`. -/
theorem pullback_contDiffOn {B V : Set E} (hV : IsOpen V) {Φ : ℝ → E → E} {πl π : E → E}
    (hΦ : ∀ T, ContDiff ℝ ∞ (Φ T)) (hπl : ContDiffOn ℝ ∞ πl V)
    (hB : ∀ z ∈ B, ∃ T : ℝ, ∃ N : Set E, IsOpen N ∧ z ∈ N ∧ (∀ w ∈ B ∩ N, Φ T w ∈ V ∧ π w = πl (Φ T w))) :
    ContDiffOn ℝ ∞ π B := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨T, N, hN, hzN, hTN⟩ := hB z hz
  refine ⟨N, hN, hzN, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fun w => πl (Φ T w)) (B ∩ N) :=
    hπl.comp (hΦ T).contDiffOn (fun w hw => (hTN w hw).1)
  exact h1.congr (fun w hw => (hTN w hw).2)

end Pullback

section R1
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- existence (not a numerical value) of a finite second-derivative bound on a compact set -/
theorem exists_M2_bound {f : E → F} (hf : ContDiff ℝ 2 f) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M := by
  have hc : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M, hM⟩

end R1

section Radius
/-- EC-R1-1, existence part: for given `κ₁ ≥ 0` there is some `ρ > 0` with `κ₁ρ < √2 − 1`. -/
theorem radius_exists {κ : ℝ} (hκ : 0 ≤ κ) : ∃ ρ : ℝ, 0 < ρ ∧ κ * ρ < Real.sqrt 2 - 1 := by
  have h2 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨(Real.sqrt 2 - 1) / (2 * (κ + 1)), by apply div_pos <;> linarith, ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

/-- EC-R1-1, quantifier part: a FIXED target radius `ρ` need not satisfy the condition. -/
theorem radius_fixed_can_fail : ∃ κ ρ : ℝ, 0 ≤ κ ∧ 0 < ρ ∧ ¬ (κ * ρ < Real.sqrt 2 - 1) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  have : Real.sqrt 2 < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- shrinking the radius preserves the condition (the local-neighbourhood statement) -/
theorem radius_shrink {κ ρ ρ' : ℝ} (hκ : 0 ≤ κ) (h : κ * ρ < Real.sqrt 2 - 1) (h' : ρ' ≤ ρ) :
    κ * ρ' < Real.sqrt 2 - 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h' hκ) h

end Radius
end FV006
