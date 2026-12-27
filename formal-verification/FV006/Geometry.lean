import FV005.Wilson
import FV005.Hessian
import FV005.Spectrum

/-!
# FV-006 Task 1: general smooth flat families have tangent in `ker d = ker Hess` (EC-H-4)

Banach-algebra level.  Four link curves `U₁..U₄ : ℝ → 𝔸ˣ`, flat: `U₁U₂U₃⁻¹U₄⁻¹ = 1` for all `s`
(equivalently `U₁U₂ = U₄U₃`).  With velocities `W_i = U_i'(s₀)` and the left-trivialised tangent
`X_i = W_i U_i⁻¹` (the convention of the frozen G3 proof, perturbation `e^{εX}U`), the derivative of the
flatness relation is exactly the vanishing covariant curl `curlY U₁ U₄ X₁ X₂ X₃ X₄ = 0`.
This covers ALL smooth flat curves, not only exponential ones.
NOT claimed: existence of a regular flat manifold, surjectivity (tangent = kernel).
-/
namespace FV006
open FV005

section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem flat_curve_curl_zero (U1 U2 U3 U4 : ℝ → 𝔸ˣ) (W1 W2 W3 W4 : 𝔸) (s : ℝ)
    (hflat : ∀ t, U1 t * U2 t = U4 t * U3 t)
    (h1 : HasDerivAt (fun t => ((U1 t : 𝔸ˣ) : 𝔸)) W1 s) (h2 : HasDerivAt (fun t => ((U2 t : 𝔸ˣ) : 𝔸)) W2 s)
    (h3 : HasDerivAt (fun t => ((U3 t : 𝔸ˣ) : 𝔸)) W3 s) (h4 : HasDerivAt (fun t => ((U4 t : 𝔸ˣ) : 𝔸)) W4 s) :
    curlY (U1 s) (U4 s) (W1 * ((U1 s)⁻¹ : 𝔸ˣ)) (W2 * ((U2 s)⁻¹ : 𝔸ˣ))
      (W3 * ((U3 s)⁻¹ : 𝔸ˣ)) (W4 * ((U4 s)⁻¹ : 𝔸ˣ)) = 0 := by
  have hL := h1.mul h2
  have hR := h4.mul h3
  have hfun : ((fun t => ((U1 t : 𝔸ˣ) : 𝔸)) * (fun t => ((U2 t : 𝔸ˣ) : 𝔸)))
      = ((fun t => ((U4 t : 𝔸ˣ) : 𝔸)) * (fun t => ((U3 t : 𝔸ˣ) : 𝔸))) := by
    funext t; simp only [Pi.mul_apply]; rw [← Units.val_mul, ← Units.val_mul, hflat t]
  rw [hfun] at hL
  have key := hL.unique hR
  -- key : W1 * U2 + U1 * W2 = W4 * U3 + U4 * W3
  set a := U1 s; set b := U2 s; set c := U3 s; set d := U4 s
  have hab : a * b = d * c := hflat s
  have e : ((b⁻¹ * a⁻¹ : 𝔸ˣ) : 𝔸) = ((c⁻¹ * d⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [← mul_inv_rev, ← mul_inv_rev, hab]
  have L : (W1 * (b : 𝔸) + (a : 𝔸) * W2) * ((b⁻¹ * a⁻¹ : 𝔸ˣ) : 𝔸)
      = W1 * ((a⁻¹ : 𝔸ˣ) : 𝔸) + (a : 𝔸) * (W2 * ((b⁻¹ : 𝔸ˣ) : 𝔸)) * ((a⁻¹ : 𝔸ˣ) : 𝔸) := by
    simp only [Units.val_mul, add_mul, mul_assoc, Units.mul_inv_cancel_left, mul_one]
  have R : (W4 * (c : 𝔸) + (d : 𝔸) * W3) * ((c⁻¹ * d⁻¹ : 𝔸ˣ) : 𝔸)
      = W4 * ((d⁻¹ : 𝔸ˣ) : 𝔸) + (d : 𝔸) * (W3 * ((c⁻¹ : 𝔸ˣ) : 𝔸)) * ((d⁻¹ : 𝔸ˣ) : 𝔸) := by
    simp only [Units.val_mul, add_mul, mul_assoc, Units.mul_inv_cancel_left, mul_one]
  have step : W1 * ((a⁻¹ : 𝔸ˣ) : 𝔸) + (a : 𝔸) * (W2 * ((b⁻¹ : 𝔸ˣ) : 𝔸)) * ((a⁻¹ : 𝔸ˣ) : 𝔸)
      = W4 * ((d⁻¹ : 𝔸ˣ) : 𝔸) + (d : 𝔸) * (W3 * ((c⁻¹ : 𝔸ˣ) : 𝔸)) * ((d⁻¹ : 𝔸ˣ) : 𝔸) := by
    rw [← L, ← R, e, key]
  unfold curlY
  have : W1 * ((a⁻¹ : 𝔸ˣ) : 𝔸) + (a : 𝔸) * (W2 * ((b⁻¹ : 𝔸ˣ) : 𝔸)) * ((a⁻¹ : 𝔸ˣ) : 𝔸)
      - (d : 𝔸) * (W3 * ((c⁻¹ : 𝔸ˣ) : 𝔸)) * ((d⁻¹ : 𝔸ˣ) : 𝔸) - W4 * ((d⁻¹ : 𝔸ˣ) : 𝔸) = 0 := by
    rw [step]; abel
  exact this

end

section MorseBott
open scoped InnerProductSpace
variable {𝒳 𝔤 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳] [FiniteDimensional ℝ 𝒳]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {P : Type*} [Fintype P]

/-- a tangent vector of ANY smooth flat family whose curl-map `Y_p` evaluates to the vanishing curl
(`hY`, the identification of the operator layer with `curlY`, a hypothesis here) lies in `ker Hess`. -/
theorem tangent_in_kerHess {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (X : 𝒳) (hX : ∀ p, Y p X = 0) :
    Hess β Y X = 0 := (ker_Hess hβ Y X).2 hX

/-- abstract Morse–Bott local structure at a point: `T ≤ ker Hess` (tangent inclusion) and equal finrank
give `T = ker Hess`, hence a positive gap on the normal space `Tᗮ`. Dimension match alone is NOT used:
the inclusion `hle` is an explicit hypothesis. -/
theorem morse_bott_point {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (T : Submodule ℝ 𝒳)
    (hle : T ≤ LinearMap.ker (Hess β Y)) (hdim : Module.finrank ℝ T = Module.finrank ℝ (LinearMap.ker (Hess β Y))) :
    T = LinearMap.ker (Hess β Y) ∧ ∃ c : ℝ, 0 < c ∧ ∀ X ∈ Tᗮ, c * ‖X‖ ^ 2 ≤ ⟪X, Hess β Y X⟫_ℝ := by
  have hT : T = LinearMap.ker (Hess β Y) := tangent_eq_ker T _ hle hdim
  exact ⟨hT, FV005.transversal_positive hβ Y T hT⟩

/-- local persistence of a gap under a small perturbation, on a FIXED normal subspace `W`
(the frame/continuity of `W` in the base point is a hypothesis; not derived). -/
theorem local_gap_perturb (A B : 𝒳 →ₗ[ℝ] 𝒳) (W : Submodule ℝ 𝒳) {m ε : ℝ}
    (hA : ∀ x ∈ W, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) (hε : ∀ x, |⟪x, (B - A) x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) :
    ∀ x ∈ W, (m - ε) * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ := by
  intro x hx
  have h1 := hA x hx
  have h2 := hε x
  have h3 : ⟪x, B x⟫_ℝ = ⟪x, A x⟫_ℝ + ⟪x, (B - A) x⟫_ℝ := by
    simp [inner_sub_right]
  have h4 := (abs_le.1 h2).1
  nlinarith

end MorseBott
end FV006
