import FV006.R1Link
import FV006.Transverse
import FV006.Geometry

/-!
# FV-006 assembly: abstract (layer-1) conditional statement of the G2 conclusion

Hypotheses (all explicit, none derived for DUFT here):
 (R) uniform exponential bound on the time derivative of the trajectory map `g t z` (output of B3 + the factorisation B4),
 (C) continuity of the time-`n` maps,
 (T) the derivative towers of every depth (output of the B5 induction).
Conclusions: existence of the terminal map, its rate, continuity, and `C^∞` of the terminal map on the open set `S`.
-/
namespace FV006
open Filter Topology Set
open scoped ContDiff
universe u

theorem G2_abstract_conditional {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set E} (hS : IsOpen S) {g g' : ℝ → E → F} {K η : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hx : ∀ z ∈ S, ∀ t, HasDerivAt (fun t => g t z) (g' t z) t)
    (hb : ∀ z ∈ S, ∀ t, 0 ≤ t → ‖g' t z‖ ≤ K * Real.exp (-η * t))
    (hcont : ∀ n : ℕ, ContinuousOn (g n) S) :
    ∃ ξ : E → F, (∀ z ∈ S, Tendsto (fun t => g t z) atTop (𝓝 (ξ z))) ∧
      (∀ z ∈ S, ∀ t, 0 ≤ t → ‖ξ z - g t z‖ ≤ K / η * Real.exp (-η * t)) ∧ ContinuousOn ξ S ∧
      ((∀ k, TowerP S k F (fun n : ℕ => g n) ξ) → ContDiffOn ℝ ∞ ξ S) := by
  obtain ⟨ξ, h1, h2, h3⟩ := uniform_limit_of_exp_rate S hη hK hx hb
  exact ⟨ξ, h1, h2, h3.continuousOn (Eventually.of_forall hcont).frequently,
    fun hT => tower_smooth hS (fun n : ℕ => g n) ξ hT⟩

end FV006
