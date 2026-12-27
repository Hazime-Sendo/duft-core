import FV004.R1Core
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# FV-004 Task 1/3: assembled R1 theorem (conditional), norm convention, dissipation link
-/
namespace FV004
open Set

/-! ## Assembled Proposition 15.1 (FORMALIZED-CONDITIONAL: Theorem 7.1/G2 smoothness, S1, S2, M₂-bound are hypotheses) -/
section Assembled
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem R1_proposition {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {r0 : ℝ} (hball : Metric.closedBall (0 : E) r0 ⊆ U)
    (Hs : Submodule ℝ E) (A : E →L[ℝ] F) (Ainv : F →L[ℝ] E)
    (hinv : ∀ h ∈ Hs, Ainv (A h) = h) (S2 : ∀ h ∈ Hs, f h = A h)
    (S1 : ∀ h ∈ Hs, ∀ v ∈ Hsᗮ, fderiv ℝ f h v = 0) {M2 : ℝ} (hM2pos : 0 ≤ M2)
    (hM2 : ∀ p ∈ Metric.closedBall (0 : E) r0, ∀ v ∈ Hsᗮ,
      ‖fderiv ℝ (fderiv ℝ f) p v v‖ ≤ M2 * ‖v‖ ^ 2)
    {Hstar : E} (hHs : Hstar ∈ Hs) (hρ : ‖Hstar‖ ≤ r0)
    (hthr : (1 / 2 * M2 * ‖Ainv‖) * ‖Hstar‖ < Real.sqrt 2 - 1)
    {H Q : E} (hH : H ∈ Hs) (hQ : Q ∈ Hsᗮ)
    (htarget : f (H + Q) = f Hstar) (hK : ‖H + Q‖ ^ 2 ≤ ‖Hstar‖ ^ 2) :
    ‖H + Q‖ ≤ ‖Hstar‖
    ∧ ‖H - Hstar‖ ≤ (1 / 2 * M2 * ‖Ainv‖) * ‖Q‖ ^ 2
    ∧ (1 / 2 : ℝ) * ‖Q‖ ^ 2 * (1 - 2 * ((1 / 2 * M2 * ‖Ainv‖) * ‖Hstar‖)
          - ((1 / 2 * M2 * ‖Ainv‖) * ‖Hstar‖) ^ 2)
        ≤ (1 / 2) * ‖H + Q‖ ^ 2 - (1 / 2) * ‖Hstar‖ ^ 2
    ∧ Q = 0 ∧ H = Hstar := by
  have hκ0 : 0 ≤ 1 / 2 * M2 * ‖Ainv‖ := by positivity
  have hb : ‖H + Q‖ ≤ ‖Hstar‖ := abs_le_of_sq_le_sq' hK (norm_nonneg _) |>.2
  have horth : inner ℝ H Q = 0 := Submodule.inner_right_of_mem_orthogonal hH hQ
  have hres := R1a hU hf hball Hs A Ainv hinv S2 S1 hM2 hH hHs hQ (hb.trans hρ) htarget
  obtain ⟨h1, h2⟩ := R1_energy hκ0 horth hres hK hthr
  obtain ⟨hq, hh⟩ := R1_unique hκ0 horth hres hK hthr
  exact ⟨hb, hres, h1, hq, hh⟩

/-- strict version: every competitor of the same target class other than the optimum has `K > K*`
(no lower bound on `K - K*` is claimed beyond this for competitors with `K > K*`). -/
theorem R1_strict_minimum {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {r0 : ℝ} (hball : Metric.closedBall (0 : E) r0 ⊆ U)
    (Hs : Submodule ℝ E) (A : E →L[ℝ] F) (Ainv : F →L[ℝ] E)
    (hinv : ∀ h ∈ Hs, Ainv (A h) = h) (S2 : ∀ h ∈ Hs, f h = A h)
    (S1 : ∀ h ∈ Hs, ∀ v ∈ Hsᗮ, fderiv ℝ f h v = 0) {M2 : ℝ} (hM2pos : 0 ≤ M2)
    (hM2 : ∀ p ∈ Metric.closedBall (0 : E) r0, ∀ v ∈ Hsᗮ,
      ‖fderiv ℝ (fderiv ℝ f) p v v‖ ≤ M2 * ‖v‖ ^ 2)
    {Hstar : E} (hHs : Hstar ∈ Hs) (hρ : ‖Hstar‖ ≤ r0)
    (hthr : (1 / 2 * M2 * ‖Ainv‖) * ‖Hstar‖ < Real.sqrt 2 - 1)
    {H Q : E} (hH : H ∈ Hs) (hQ : Q ∈ Hsᗮ)
    (htarget : f (H + Q) = f Hstar) (hne : Q ≠ 0 ∨ H ≠ Hstar) :
    ‖Hstar‖ ^ 2 < ‖H + Q‖ ^ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨-, -, -, hq, hh⟩ := R1_proposition hU hf hball Hs A Ainv hinv S2 S1 hM2pos hM2 hHs hρ hthr
    hH hQ htarget hc
  rcases hne with h | h <;> contradiction

end Assembled

/-! ## Norm convention `‖A⁻¹‖ = √N γ / L_min` (uniform sector) -/
section NormConv
/-- Euclidean norm on `ℝ^n` -/
noncomputable def nrm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- `A⁻¹` on the phase space: componentwise division by `a_i = L_i/γ`, times the lattice factor `√N`
(`‖H‖_{L²} = √N |H̄|`, so `H = √N · H̄`). Upper bound `√N γ/L_min`. -/
theorem Ainv_norm_le {n : ℕ} (N γ Lmin : ℝ) (_hN : 0 ≤ N) (hγ : 0 < γ) (hL : 0 < Lmin)
    (L : Fin n → ℝ) (hLm : ∀ i, Lmin ≤ L i) (w : Fin n → ℝ) :
    nrm (fun i => Real.sqrt N * (γ / L i * w i)) ≤ Real.sqrt N * γ / Lmin * nrm w := by
  unfold nrm
  have hLi : ∀ i, 0 < L i := fun i => hL.trans_le (hLm i)
  have hc : 0 ≤ Real.sqrt N * γ / Lmin := by positivity
  rw [show Real.sqrt N * γ / Lmin * Real.sqrt (∑ i, w i ^ 2)
      = Real.sqrt ((Real.sqrt N * γ / Lmin) ^ 2 * ∑ i, w i ^ 2) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 : γ / L i ≤ γ / Lmin := div_le_div_of_nonneg_left hγ.le hL (hLm i)
  have h2 : 0 ≤ γ / L i := by have := hLi i; positivity
  calc (Real.sqrt N * (γ / L i * w i)) ^ 2 = (Real.sqrt N * (γ / L i)) ^ 2 * w i ^ 2 := by ring
    _ ≤ (Real.sqrt N * γ / Lmin) ^ 2 * w i ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      calc Real.sqrt N * (γ / L i) ≤ Real.sqrt N * (γ / Lmin) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = _ := by ring

/-- the bound is attained at the index realising `L_min` (so the operator norm equals `√N γ/L_min`) -/
theorem Ainv_norm_attained {n : ℕ} (N γ : ℝ) (hN : 0 ≤ N) (hγ : 0 < γ)
    (L : Fin n → ℝ) (hLpos : ∀ i, 0 < L i) (i0 : Fin n) :
    nrm (fun i => Real.sqrt N * (γ / L i * ((Pi.single i0 (1:ℝ) : Fin n → ℝ) i)))
      = Real.sqrt N * γ / L i0 * nrm (Pi.single i0 (1:ℝ) : Fin n → ℝ) := by
  unfold nrm
  have h1 : (∑ i, (Pi.single i0 (1:ℝ) : Fin n → ℝ) i ^ 2) = 1 := by
    simp [Pi.single_apply]
  rw [h1, Real.sqrt_one, mul_one]
  have : (∑ i, (Real.sqrt N * (γ / L i * (Pi.single i0 (1:ℝ) : Fin n → ℝ) i)) ^ 2)
      = (Real.sqrt N * (γ / L i0)) ^ 2 := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [this, Real.sqrt_sq (by have := hLpos i0; positivity)]
  ring
end NormConv

/-! ## Energy balance and the dissipation link -/
section Dissipation
/-- finite-time energy balance: if `h' = -2γK` then `∫₀ᵀ 2γK = h(0) - h(T)` -/
theorem dissipation_finite_time {h γ K : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (-(2 * γ t * K t)) t)
    (hc : Continuous (fun t => 2 * γ t * K t)) (T : ℝ) :
    ∫ t in (0:ℝ)..T, 2 * γ t * K t = h 0 - h T := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (f := h)
    (f' := fun t => -(2 * γ t * K t)) (fun t _ => hd t) (hc.neg.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- `D_∞ := H₀ - H_∞ = K₀ + V(U₀) - V(U_∞)` once `K_∞ = 0` -/
theorem D_inf_eq {K0 V0 Kinf Vinf : ℝ} (hK : Kinf = 0) :
    (K0 + V0) - (Kinf + Vinf) = K0 + V0 - Vinf := by subst hK; ring

/-- `D_∞ = K₀` iff `V(U₀) = V(U_∞)` -/
theorem D_inf_eq_K0_iff {K0 V0 Vinf : ℝ} : K0 + V0 - Vinf = K0 ↔ V0 = Vinf := by
  constructor <;> intro h <;> linarith

/-- flat start `V(U₀)=0` and flat end `V(U_∞)=0` give `D_∞ = K₀` -/
theorem D_inf_flat {K0 : ℝ} : K0 + 0 - 0 = K0 := by ring

/-- if the terminal configuration is not flat (`V(U_∞) > 0`) and the start is flat, `D_∞ < K₀` -/
theorem D_inf_lt {K0 Vinf : ℝ} (h : 0 < Vinf) : K0 + 0 - Vinf < K0 := by linarith

/-- R1 ↔ dissipation, ONLY for competitors with flat start and flat end: `D = K₀`, so
`K > K*` and `D* = K*` give `D > D*`.  No statement for competitors with `V(U_∞) > 0`. -/
theorem R1_dissipation_flat_ends {K Kstar D Dstar : ℝ} (hD : D = K) (hDs : Dstar = Kstar)
    (h : Kstar < K) : Dstar < D := by rw [hD, hDs]; exact h

end Dissipation
end FV004
