import FV004.Taylor
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FV-004: Proposition 15.1 (R1) — threshold, energy minimality, residual lemma, assembled theorem

Typed setting: `E` real inner-product space of Gauss-admissible momenta (lattice `L²`),
`Hs ≤ E` the harmonic subspace, `Hsᗮ` its orthogonal complement (the non-harmonic part), `F` the target
phase space (`ℝ⁸`), `f : E → F` the terminal-phase map, `A : E →L F` its linearisation on `Hs`,
`Ainv` a left inverse of `A` on `Hs`.

Hypotheses standing in for UNFORMALISED manuscript inputs (nothing is an axiom):
* `hf : ContDiffOn ℝ 2 f U`, `closedBall 0 r₀ ⊆ U`, `U` open — the smooth lift of Theorem 7.1/G2
  (smoothness on an OPEN neighbourhood of the closed ball; added reading of "smooth on the ball");
* `S2 : f h = A h` on `Hs`; `S1 : ∂_Q f(h) = 0` on `Hs`;
* `hM2 : ‖D²f(p)[v,v]‖ ≤ M₂‖v‖²` for `p` in the ball, `v ∈ Hsᗮ`.
-/
namespace FV004
open Set

/-! ## Threshold -/
theorem threshold_iff {x : ℝ} (hx : 0 ≤ x) : 0 < 1 - 2 * x - x ^ 2 ↔ x < Real.sqrt 2 - 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h
    nlinarith

/-- the threshold is a SUFFICIENT range only: at `x = √2-1` the factor vanishes -/
theorem threshold_boundary : 1 - 2 * (Real.sqrt 2 - 1) - (Real.sqrt 2 - 1) ^ 2 = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ## Energy minimality, conditional on the quadratic residual estimate -/
section Energy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem R1_energy {H Q Hs : E} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (horth : inner ℝ H Q = 0) (hres : ‖H - Hs‖ ≤ κ * ‖Q‖ ^ 2)
    (hK : ‖H + Q‖ ^ 2 ≤ ‖Hs‖ ^ 2) (hthr : κ * ‖Hs‖ < Real.sqrt 2 - 1) :
    (1 / 2 : ℝ) * ‖Q‖ ^ 2 * (1 - 2 * (κ * ‖Hs‖) - (κ * ‖Hs‖) ^ 2)
      ≤ (1 / 2) * ‖H + Q‖ ^ 2 - (1 / 2) * ‖Hs‖ ^ 2
    ∧ 0 < 1 - 2 * (κ * ‖Hs‖) - (κ * ‖Hs‖) ^ 2 := by
  set ρ := ‖Hs‖ with hρ
  set q := ‖Q‖ with hq
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hsq : ‖H + Q‖ ^ 2 = ‖H‖ ^ 2 + q ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  have hqρ : q ≤ ρ := by
    have : q ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg ‖H‖]
    exact abs_le_of_sq_le_sq' this hρ0 |>.2
  have hx0 : 0 ≤ κ * ρ := mul_nonneg hκ0 hρ0
  have hpos := (threshold_iff hx0).2 hthr
  refine ⟨?_, hpos⟩
  have hx1 : κ * ρ < 1 := by
    have : Real.sqrt 2 - 1 ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    linarith
  -- reverse triangle: ‖H‖ ≥ ρ - κ q²
  have hrev : ρ - κ * q ^ 2 ≤ ‖H‖ := by
    have := norm_sub_norm_le Hs H
    have h2 : ‖Hs - H‖ = ‖H - Hs‖ := norm_sub_rev _ _
    linarith
  have hκq : κ * q ^ 2 ≤ ρ := by
    have : κ * q ^ 2 ≤ κ * ρ * ρ := by
      have : q ^ 2 ≤ ρ * ρ := by nlinarith
      nlinarith
    nlinarith
  have hH2 : (ρ - κ * q ^ 2) ^ 2 ≤ ‖H‖ ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) hrev
  rw [hsq]
  have hq2 : q ^ 2 ≤ ρ ^ 2 := by nlinarith
  have key : (1 / 2 : ℝ) * q ^ 2 * (1 - 2 * (κ * ρ) - (κ * ρ) ^ 2)
      ≤ (1 / 2) * q ^ 2 * (1 - 2 * (κ * ρ) + κ ^ 2 * q ^ 2) := by
    have : -(κ * ρ) ^ 2 ≤ κ ^ 2 * q ^ 2 := by nlinarith [sq_nonneg (κ * ρ), sq_nonneg (κ * q)]
    nlinarith [sq_nonneg q]
  nlinarith [key, hH2]

/-- strict local minimality and uniqueness: a competitor with `K ≤ K*` is the optimum itself -/
theorem R1_unique {H Q Hs : E} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (horth : inner ℝ H Q = 0) (hres : ‖H - Hs‖ ≤ κ * ‖Q‖ ^ 2)
    (hK : ‖H + Q‖ ^ 2 ≤ ‖Hs‖ ^ 2) (hthr : κ * ‖Hs‖ < Real.sqrt 2 - 1) :
    Q = 0 ∧ H = Hs := by
  obtain ⟨h1, h2⟩ := R1_energy hκ0 horth hres hK hthr
  have hle : (1 / 2 : ℝ) * ‖Q‖ ^ 2 * (1 - 2 * (κ * ‖Hs‖) - (κ * ‖Hs‖) ^ 2) ≤ 0 := by linarith
  have hq : ‖Q‖ ^ 2 = 0 := by
    by_contra hne
    have : 0 < ‖Q‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have : 0 < (1 / 2 : ℝ) * ‖Q‖ ^ 2 * (1 - 2 * (κ * ‖Hs‖) - (κ * ‖Hs‖) ^ 2) := by positivity
    linarith
  have hQ : Q = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hq)
  refine ⟨hQ, ?_⟩
  have : ‖H - Hs‖ ≤ 0 := by simpa [hQ] using hres
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- contrapositive form: every competitor other than the optimum has `K > K*` -/
theorem R1_strict {H Q Hs : E} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (horth : inner ℝ H Q = 0) (hres : ‖H - Hs‖ ≤ κ * ‖Q‖ ^ 2)
    (hthr : κ * ‖Hs‖ < Real.sqrt 2 - 1) (hne : Q ≠ 0 ∨ H ≠ Hs) :
    ‖Hs‖ ^ 2 < ‖H + Q‖ ^ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := R1_unique hκ0 horth hres hc hthr
  rcases hne with h | h <;> contradiction

end Energy

/-! ## Residual lemma (R1a) from Taylor + linearisation -/
section Residual
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem R1a {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {r0 : ℝ} (hball : Metric.closedBall (0 : E) r0 ⊆ U)
    (Hs : Submodule ℝ E) (A : E →L[ℝ] F) (Ainv : F →L[ℝ] E)
    (hinv : ∀ h ∈ Hs, Ainv (A h) = h) (S2 : ∀ h ∈ Hs, f h = A h)
    (S1 : ∀ h ∈ Hs, ∀ v ∈ Hsᗮ, fderiv ℝ f h v = 0) {M2 : ℝ}
    (hM2 : ∀ p ∈ Metric.closedBall (0 : E) r0, ∀ v ∈ Hsᗮ,
      ‖fderiv ℝ (fderiv ℝ f) p v v‖ ≤ M2 * ‖v‖ ^ 2)
    {H Hstar Q : E} (hH : H ∈ Hs) (hHs : Hstar ∈ Hs) (hQ : Q ∈ Hsᗮ)
    (hb : ‖H + Q‖ ≤ r0) (htarget : f (H + Q) = f Hstar) :
    ‖H - Hstar‖ ≤ (1 / 2 * M2 * ‖Ainv‖) * ‖Q‖ ^ 2 := by
  have horth : inner ℝ H Q = 0 := Submodule.inner_right_of_mem_orthogonal hH hQ
  have hnorm : ∀ s ∈ Icc (0:ℝ) 1, ‖H + s • Q‖ ≤ r0 := by
    intro s hs
    have e : ∀ t : ℝ, ‖H + t • Q‖ ^ 2 = ‖H‖ ^ 2 + t ^ 2 * ‖Q‖ ^ 2 := by
      intro t
      rw [norm_add_sq_real, inner_smul_right, horth, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have e1 := e s
    have e2 := e 1
    have : ‖H + s • Q‖ ^ 2 ≤ ‖H + (1:ℝ) • Q‖ ^ 2 := by
      rw [e1, e2]
      have hs2 : s ^ 2 ≤ 1 ^ 2 := by nlinarith [hs.1, hs.2]
      nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖Q‖)]
    have h3 : ‖H + s • Q‖ ≤ ‖H + (1:ℝ) • Q‖ := by
      by_contra hc
      push_neg at hc
      nlinarith [norm_nonneg (H + (1:ℝ) • Q), norm_nonneg (H + s • Q)]
    simpa using h3.trans (by simpa using hb)
  have hseg : ∀ s ∈ Icc (0:ℝ) 1, H + s • Q ∈ U := fun s hs =>
    hball (by simpa using hnorm s hs)
  have h0 : fderiv ℝ f H Q = 0 := S1 H hH Q hQ
  have hM : ∀ s ∈ Icc (0:ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (H + s • Q) Q Q‖ ≤ M2 * ‖Q‖ ^ 2 :=
    fun s hs => hM2 _ (by simpa using hnorm s hs) Q hQ
  have tay := taylor2_along_segment hU hf hseg h0 hM
  rw [htarget, S2 Hstar hHs, S2 H hH] at tay
  have e : H - Hstar = Ainv (A H - A Hstar) := by
    rw [map_sub, hinv H hH, hinv Hstar hHs]
  rw [e]
  have h1 : ‖A H - A Hstar‖ ≤ M2 * ‖Q‖ ^ 2 / 2 := by
    rw [norm_sub_rev]; exact tay
  calc ‖Ainv (A H - A Hstar)‖ ≤ ‖Ainv‖ * ‖A H - A Hstar‖ := Ainv.le_opNorm _
    _ ≤ ‖Ainv‖ * (M2 * ‖Q‖ ^ 2 / 2) := by gcongr
    _ = _ := by ring

end Residual
end FV004
