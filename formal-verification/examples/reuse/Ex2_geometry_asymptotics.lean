/- Reuse example 2 (differential-geometry counting / asymptotic analysis). -/
import FV005
import FV006

/-- FV005.kernel_count_singular instantiated at the D=4, L=3 table of the manuscript (N = 3^4 = 81, |Φ_sing| = 6):
    the kernel dimension 8N+6+3|Φ_sing| = 672. -/
theorem ex2_1 : 6 * 81 + 2 * (81 - 1) + 8 + 3 * 6 = 672 := by
  have h := FV005.kernel_count_singular 81 6 (by norm_num)
  omega

/-- FV006.exp_decay_of_deriv_le on a concrete damped scalar system: W(t) = e^{-2t}, W' = -2W. -/
theorem ex2_2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-2 * t) ≤ Real.exp (-2 * 0) * Real.exp (-2 * t) := by
  have hW : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-2 * t)) (-2 * Real.exp (-2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) t := by simpa using (hasDerivAt_id t).const_mul (-2:ℝ)
    simpa [mul_comm] using h1.exp
  exact FV006.exp_decay_of_deriv_le (W := fun t => Real.exp (-2 * t)) (W' := fun t => -2 * Real.exp (-2 * t)) (c := 2) hW
    (fun t _ => by nlinarith [Real.exp_pos (-2 * t)])

/-- FV006.char_root_re_neg: every root of r² + γ r + λ = 0 (γ, λ > 0) has negative real part; instance γ = 3, λ = 2. -/
theorem ex2_3 (r : ℂ) (h : r ^ 2 + (3:ℝ) * r + (2:ℝ) = 0) : r.re < 0 :=
  FV006.char_root_re_neg (by norm_num) (by norm_num) r h
#print axioms ex2_1
#print axioms ex2_2
#print axioms ex2_3
