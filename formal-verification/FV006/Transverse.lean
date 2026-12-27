import FV006.Terminal

/-!
# FV-006 Task 2C: abstract transverse-stability ⇒ terminal point (the skeleton of B3)

Given the OUTPUT of the nonlinear Lyapunov computation of B3 as hypotheses
 (H1) `W' ≤ −cW`, (H2) `m‖y‖² ≤ W ≤ M‖y‖²`, (H3) `‖ẋ‖ ≤ C_a‖y‖`,
we prove: `‖y(t)‖ ≤ √(M/m)‖y(0)‖ e^{−ct/2}`, the integrable drift, and the terminal point `x∞` with
`‖x∞ − x(t)‖ ≤ C e^{−ct/2}`.  H1–H3 are NOT derived for the DUFT field (that is the content of B2/B3:
Lyapunov matrix equation + absorption of the cubic remainder), and are reported as such.
-/
namespace FV006
open Filter Topology

theorem transverse_decay {F : Type*} [NormedAddCommGroup F] {y : ℝ → F} {W W' : ℝ → ℝ} {c m M : ℝ}
    (hm : 0 < m) (hMpos : 0 ≤ M) (hW : ∀ t, HasDerivAt W (W' t) t) (hle : ∀ t, 0 ≤ t → W' t ≤ -c * W t)
    (h2 : ∀ t, m * ‖y t‖ ^ 2 ≤ W t ∧ W t ≤ M * ‖y t‖ ^ 2) :
    ∀ t, 0 ≤ t → ‖y t‖ ≤ Real.sqrt (M / m) * ‖y 0‖ * Real.exp (-(c / 2) * t) := by
  intro t ht
  have hd := exp_decay_of_deriv_le hW hle t ht
  have hMM : m * ‖y t‖ ^ 2 ≤ M * ‖y 0‖ ^ 2 * Real.exp (-c * t) := by
    have e0 := Real.exp_pos (-c * t)
    calc m * ‖y t‖ ^ 2 ≤ W t := (h2 t).1
      _ ≤ W 0 * Real.exp (-c * t) := hd
      _ ≤ M * ‖y 0‖ ^ 2 * Real.exp (-c * t) := mul_le_mul_of_nonneg_right (h2 0).2 e0.le
  have hsq : ‖y t‖ ^ 2 ≤ (Real.sqrt (M / m) * ‖y 0‖ * Real.exp (-(c / 2) * t)) ^ 2 := by
    have : (Real.sqrt (M / m) * ‖y 0‖ * Real.exp (-(c / 2) * t)) ^ 2
        = (M / m) * ‖y 0‖ ^ 2 * Real.exp (-c * t) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hMpos hm.le), ← Real.exp_nat_mul]
      congr 2
      ring_nf
    rw [this]
    have e2 : M / m * ‖y 0‖ ^ 2 * Real.exp (-c * t) = (M * ‖y 0‖ ^ 2 * Real.exp (-c * t)) / m := by ring
    rw [e2, le_div_iff₀ hm]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- terminal point of the tangential component, from H1–H3 -/
theorem transverse_terminal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] {x x' : ℝ → E} {y : ℝ → F} {W W' : ℝ → ℝ} {c m M Ca : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hMpos : 0 ≤ M) (hCa : 0 ≤ Ca)
    (hW : ∀ t, HasDerivAt W (W' t) t) (hle : ∀ t, 0 ≤ t → W' t ≤ -c * W t)
    (h2 : ∀ t, m * ‖y t‖ ^ 2 ≤ W t ∧ W t ≤ M * ‖y t‖ ^ 2)
    (hx : ∀ t, HasDerivAt x (x' t) t) (h3 : ∀ t, 0 ≤ t → ‖x' t‖ ≤ Ca * ‖y t‖) :
    ∃ xi : E, Tendsto x atTop (𝓝 xi) ∧ ∀ t, 0 ≤ t →
      ‖xi - x t‖ ≤ (Ca * Real.sqrt (M / m) * ‖y 0‖) / (c / 2) * Real.exp (-(c / 2) * t) := by
  have hy := transverse_decay hm hMpos hW hle h2
  refine terminal_point (K := Ca * Real.sqrt (M / m) * ‖y 0‖) (η := c / 2) (by positivity) (by positivity) hx ?_
  intro t ht
  calc ‖x' t‖ ≤ Ca * ‖y t‖ := h3 t ht
    _ ≤ Ca * (Real.sqrt (M / m) * ‖y 0‖ * Real.exp (-(c / 2) * t)) := mul_le_mul_of_nonneg_left (hy t ht) hCa
    _ = Ca * Real.sqrt (M / m) * ‖y 0‖ * Real.exp (-(c / 2) * t) := by ring

end FV006
