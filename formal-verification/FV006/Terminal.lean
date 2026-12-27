import FV006.Damped
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# FV-006 Task 2B: integrable tangential drift ⇒ terminal point with exponential rate

`x : ℝ → E` (E complete) with `‖x'(t)‖ ≤ K e^{−ηt}` has a limit `x∞` and `‖x∞ − x(t)‖ ≤ (K/η)e^{−ηt}`.
Then the abstract version of the frozen B3 step: a Lyapunov inequality for the transverse part `y`
(hypotheses `H1–H3`, which are the OUTPUT of the nonlinear Lyapunov computation of B3 and are NOT derived
here) gives `‖y(t)‖ ≤ C e^{−ct/2}‖y(0)‖`, hence `‖x'(t)‖ ≤ C_a C e^{−ct/2}‖y(0)‖`, hence the terminal point.
-/
namespace FV006
open Filter Topology Set

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem increment_bound {x x' : ℝ → E} {K η : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hb : ∀ t, 0 ≤ t → ‖x' t‖ ≤ K * Real.exp (-η * t))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖x t - x s‖ ≤ K / η * (Real.exp (-η * s) - Real.exp (-η * t)) := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun u => x u - x s) (f' := x') (a := s) (b := t)
    (B := fun u => K / η * (Real.exp (-η * s) - Real.exp (-η * u))) (B' := fun u => K * Real.exp (-η * u))
    (fun u _ => ((hx u).sub_const (x s)).continuousAt.continuousWithinAt)
    (fun u _ => ((hx u).sub_const (x s)).hasDerivWithinAt)
    (by simp)
    (fun u => by
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-η * u)) (Real.exp (-η * u) * (-η)) u := by
        simpa using (((hasDerivAt_id u).const_mul (-η))).exp
      have h2 := ((h1.const_sub (Real.exp (-η * s))).const_mul (K / η))
      exact h2.congr_deriv (by first | (field_simp; ring) | field_simp))
    (fun u hu => hb u (le_trans hs hu.1))
  simpa using this ⟨hst, le_rfl⟩

variable [CompleteSpace E]

theorem terminal_point {x x' : ℝ → E} {K η : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hb : ∀ t, 0 ≤ t → ‖x' t‖ ≤ K * Real.exp (-η * t)) :
    ∃ xi : E, Tendsto x atTop (𝓝 xi) ∧ ∀ t, 0 ≤ t → ‖xi - x t‖ ≤ K / η * Real.exp (-η * t) := by
  have hKη : 0 ≤ K / η := div_nonneg hK hη.le
  -- Cauchy along ℕ
  have hcs : CauchySeq (fun n : ℕ => x (n : ℝ)) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => K / η * Real.exp (-η * N)) ?_ ?_
    · intro n m N hn hm
      rcases le_total n m with h | h
      · rw [dist_comm, dist_eq_norm]
        have := increment_bound hη hK hx hb (s := (n : ℝ)) (t := (m : ℝ)) (Nat.cast_nonneg n) (by exact_mod_cast h)
        have hN : Real.exp (-η * n) ≤ Real.exp (-η * N) := Real.exp_le_exp.2 (by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith)
        have hp := Real.exp_pos (-η * m)
        nlinarith [mul_le_mul_of_nonneg_left hN hKη, mul_nonneg hKη hp.le]
      · rw [dist_eq_norm]
        have := increment_bound hη hK hx hb (s := (m : ℝ)) (t := (n : ℝ)) (Nat.cast_nonneg m) (by exact_mod_cast h)
        have hN : Real.exp (-η * m) ≤ Real.exp (-η * N) := Real.exp_le_exp.2 (by
          have : (N : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith)
        have hp := Real.exp_pos (-η * n)
        nlinarith [mul_le_mul_of_nonneg_left hN hKη, mul_nonneg hKη hp.le]
    · have h0 : Tendsto (fun N : ℕ => Real.exp (-η * N)) atTop (𝓝 0) := by
        have : Tendsto (fun N : ℕ => -η * (N : ℝ)) atTop atBot := by
          apply Tendsto.const_mul_atTop_of_neg (by linarith)
          exact tendsto_natCast_atTop_atTop
        exact Real.tendsto_exp_atBot.comp this
      simpa using h0.const_mul (K / η)
  obtain ⟨xi, hxi⟩ := cauchySeq_tendsto_of_complete hcs
  have hbound : ∀ t, 0 ≤ t → ‖xi - x t‖ ≤ K / η * Real.exp (-η * t) := by
    intro t ht
    have hlim : Tendsto (fun n : ℕ => ‖x (n : ℝ) - x t‖) atTop (𝓝 ‖xi - x t‖) :=
      (hxi.sub_const (x t)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    have htn : t ≤ (n : ℝ) := le_trans (Nat.le_ceil t) (by exact_mod_cast hn)
    have := increment_bound hη hK hx hb ht htn
    have hp := Real.exp_pos (-η * (n : ℝ))
    nlinarith [mul_nonneg hKη hp.le]
  refine ⟨xi, ?_, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun t : ℝ => K / η * Real.exp (-η * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -η * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (K / η)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_sub_rev]; exact hbound t ht

end
end FV006
