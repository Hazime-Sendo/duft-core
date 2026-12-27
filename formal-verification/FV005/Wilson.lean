import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# FV-005, Task 2A: second variation of the Wilson plaquette potential, DERIVED

Setting: a complete normed algebra `𝔸` (3×3 complex matrices are the intended instance) and a continuous
real-linear functional `τ : 𝔸 →L ℝ` with `τ(ab) = τ(ba)` (take `τ = Re tr`).  Links are units `U_i : 𝔸ˣ`,
perturbed as `e^{εX_i} U_i` (convention of the frozen G3 proof).  The plaquette product is
`P(ε) = (e₁U₁)(e₂U₂)(e₃U₃)⁻¹(e₄U₄)⁻¹`; flatness is `U₁U₂U₃⁻¹U₄⁻¹ = 1`.

Results: (1) FLAT transport `P(ε) = e^{εA₁}e^{εA₂}e^{εA₃}e^{εA₄}` with `A₁=X₁`, `A₂=Ad_{U₁}X₂`,
`A₃=−Ad_{U₄}X₃`, `A₄=−X₄`; (2) `d²/dε² τ(P) = τ(Y²)`, `Y = ΣA_i` (trace cyclicity kills commutators);
(3) first variation vanishes for traceless-type `X` (`τ X = 0`).  The identification of `Y` with the covariant
curl `D_μX_ν − D_νX_μ` is by the definition of the covariant shift (see `Hessian`).
-/
namespace FV005
open NormedSpace

noncomputable section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- second-order jet at `0` of a curve `ψ : ℝ → 𝔸` with `ψ 0 = 1`: `ψ' (0) = a`, `ψ'' (0) = b` -/
def Jet2 (ψ : ℝ → 𝔸) (a b : 𝔸) : Prop :=
  ∃ ψ' : ℝ → 𝔸, (∀ ε, HasDerivAt ψ (ψ' ε) ε) ∧ ψ 0 = 1 ∧ ψ' 0 = a ∧ HasDerivAt ψ' b 0

theorem jet2_exp (A : 𝔸) : Jet2 (fun ε : ℝ => exp (ε • A)) A (A * A) := by
  refine ⟨fun ε => A * exp (ε • A), fun ε => hasDerivAt_exp_smul_const' A ε, by simp, by simp, ?_⟩
  have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (0:ℝ)).const_mul A
  simpa using this

theorem jet2_mul {ψ φ : ℝ → 𝔸} {a b c d : 𝔸} (hψ : Jet2 ψ a b) (hφ : Jet2 φ c d) :
    Jet2 (fun ε => ψ ε * φ ε) (a + c) (b + a * c + a * c + d) := by
  obtain ⟨ψ', h1, h0, ha, h2⟩ := hψ
  obtain ⟨φ', k1, k0, kc, k2⟩ := hφ
  refine ⟨fun ε => ψ' ε * φ ε + ψ ε * φ' ε, fun ε => (h1 ε).mul (k1 ε), by simp [h0, k0], by simp [ha, kc, h0, k0], ?_⟩
  have e1 := h2.mul (k1 0)
  have e2 := (h1 0).mul k2
  exact (HasDerivAt.add e1 e2).congr_deriv (by simp only [h0, k0, ha, kc, mul_one, one_mul]; abel)


/-- the four-factor jet -/
theorem jet2_four (A1 A2 A3 A4 : 𝔸) :
    Jet2 (fun ε : ℝ => exp (ε • A1) * exp (ε • A2) * exp (ε • A3) * exp (ε • A4))
      (A1 + A2 + A3 + A4)
      (((A1 * A1 + A1 * A2 + A1 * A2 + A2 * A2) + (A1 + A2) * A3 + (A1 + A2) * A3 + A3 * A3)
        + (A1 + A2 + A3) * A4 + (A1 + A2 + A3) * A4 + A4 * A4) :=
  jet2_mul (jet2_mul (jet2_mul (jet2_exp A1) (jet2_exp A2)) (jet2_exp A3)) (jet2_exp A4)

/-- trace cyclicity turns the second-order coefficient into `τ(Y²)` -/
theorem trace_second_order (τ : 𝔸 →L[ℝ] ℝ) (hc : ∀ a b : 𝔸, τ (a * b) = τ (b * a)) (A1 A2 A3 A4 : 𝔸) :
    τ (((A1 * A1 + A1 * A2 + A1 * A2 + A2 * A2) + (A1 + A2) * A3 + (A1 + A2) * A3 + A3 * A3)
        + (A1 + A2 + A3) * A4 + (A1 + A2 + A3) * A4 + A4 * A4)
      = τ ((A1 + A2 + A3 + A4) * (A1 + A2 + A3 + A4)) := by
  have h12 := hc A1 A2
  have h13 := hc A1 A3
  have h14 := hc A1 A4
  have h23 := hc A2 A3
  have h24 := hc A2 A4
  have h34 := hc A3 A4
  simp only [mul_add, add_mul, map_add]
  linarith

/-- unit exponential and inverse -/
def eU (x : 𝔸) : 𝔸ˣ := @unitOfInvertible 𝔸 _ (exp x) (invertibleExp x)
@[simp] theorem val_eU (x : 𝔸) : (eU x : 𝔸) = exp x := rfl

theorem eU_neg (x : 𝔸) : (eU x)⁻¹ = eU (-x) := by
  apply Units.ext
  have h : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute (Commute.neg_right (Commute.refl x)), add_neg_cancel, exp_zero]
  have h2 : (eU x : 𝔸) * (eU (-x) : 𝔸) = 1 := h
  exact (Units.inv_eq_of_mul_eq_one_right h2)

/-- conjugation of an exponential: `U e^{x} U⁻¹ = e^{U x U⁻¹}` -/
theorem conj_eU (U : 𝔸ˣ) (x : 𝔸) : U * eU x * U⁻¹ = eU ((U : 𝔸) * x * ((U⁻¹ : 𝔸ˣ) : 𝔸)) := by
  apply Units.ext
  simp only [Units.val_mul, val_eU]
  exact (NormedSpace.exp_units_conj U x).symm

/-- FLAT transport of the perturbed plaquette:
`(e₁U₁)(e₂U₂)(e₃U₃)⁻¹(e₄U₄)⁻¹ = e^{A₁}e^{A₂}e^{A₃}e^{A₄}` when `U₁U₂U₃⁻¹U₄⁻¹ = 1`. -/
theorem plaquette_transport (U1 U2 U3 U4 : 𝔸ˣ) (hflat : U1 * U2 * U3⁻¹ * U4⁻¹ = 1)
    (x1 x2 x3 x4 : 𝔸) :
    (eU x1 * U1) * (eU x2 * U2) * (eU x3 * U3)⁻¹ * (eU x4 * U4)⁻¹
      = eU x1 * eU ((U1 : 𝔸) * x2 * ((U1⁻¹ : 𝔸ˣ) : 𝔸))
        * eU (-((U4 : 𝔸) * x3 * ((U4⁻¹ : 𝔸ˣ) : 𝔸))) * eU (-x4) := by
  have h4 : U4 = U1 * U2 * U3⁻¹ := by
    have := hflat
    rw [mul_inv_eq_one] at this
    exact this.symm
  have key : ∀ e1 e2 e3 e4 : 𝔸ˣ, (e1 * U1) * (e2 * U2) * (e3 * U3)⁻¹ * (e4 * U4)⁻¹
      = e1 * (U1 * e2 * U1⁻¹) * (U4 * e3 * U4⁻¹)⁻¹ * e4⁻¹ := by
    intro e1 e2 e3 e4
    subst h4
    group
  rw [key, conj_eU, conj_eU, eU_neg, eU_neg]


/-- curl combination of one plaquette (flat): `Y = X₁ + Ad_{U₁}X₂ − Ad_{U₄}X₃ − X₄`
(the covariant curl `D_μX_ν − D_νX_μ` at the base site, with `T_μ f(x) = Ad_{U_μ(x)} f(x+μ̂)`) -/
def curlY (U1 U4 : 𝔸ˣ) (x1 x2 x3 x4 : 𝔸) : 𝔸 :=
  x1 + (U1 : 𝔸) * x2 * ((U1⁻¹ : 𝔸ˣ) : 𝔸) - (U4 : 𝔸) * x3 * ((U4⁻¹ : 𝔸ˣ) : 𝔸) - x4

/-- **second variation of one Wilson plaquette, derived**: with `v(ε) = β(1 − ⅓ τ(P(ε)))`,
`v'' (0) = −(β/3) τ(Y²)`, i.e. `(β/3)‖Y‖²` for `‖Y‖² := −τ(Y²)`. -/
theorem plaquette_second_variation (τ : 𝔸 →L[ℝ] ℝ) (hc : ∀ a b : 𝔸, τ (a * b) = τ (b * a))
    (hτ1 : τ 1 = 3) (β : ℝ) (U1 U2 U3 U4 : 𝔸ˣ) (hflat : U1 * U2 * U3⁻¹ * U4⁻¹ = 1)
    (x1 x2 x3 x4 : 𝔸) :
    ∃ v' : ℝ → ℝ,
      (∀ ε, HasDerivAt (fun ε : ℝ => β * (1 - (1 / 3) * τ (((eU (ε • x1) * U1) * (eU (ε • x2) * U2)
          * (eU (ε • x3) * U3)⁻¹ * (eU (ε • x4) * U4)⁻¹ : 𝔸ˣ) : 𝔸))) (v' ε) ε)
      ∧ v' 0 = -(β / 3) * τ (curlY U1 U4 x1 x2 x3 x4)
      ∧ HasDerivAt v' (-(β / 3) * τ (curlY U1 U4 x1 x2 x3 x4 * curlY U1 U4 x1 x2 x3 x4)) 0 := by
  -- exponent bookkeeping: ε • (Ad x) = Ad (ε • x), signs
  set A2 : 𝔸 := (U1 : 𝔸) * x2 * ((U1⁻¹ : 𝔸ˣ) : 𝔸)
  set A3 : 𝔸 := -((U4 : 𝔸) * x3 * ((U4⁻¹ : 𝔸ˣ) : 𝔸))
  set A4 : 𝔸 := -x4
  have hY : curlY U1 U4 x1 x2 x3 x4 = x1 + A2 + A3 + A4 := by unfold curlY; simp only [A2, A3, A4]; abel
  have hAd : ∀ (U : 𝔸ˣ) (x : 𝔸) (ε : ℝ), ε • ((U : 𝔸) * x * ((U⁻¹ : 𝔸ˣ) : 𝔸)) = (U : 𝔸) * (ε • x) * ((U⁻¹ : 𝔸ˣ) : 𝔸) := by
    intro U x ε; simp [mul_smul_comm, smul_mul_assoc]
  have hP : ∀ ε : ℝ, (((eU (ε • x1) * U1) * (eU (ε • x2) * U2) * (eU (ε • x3) * U3)⁻¹
        * (eU (ε • x4) * U4)⁻¹ : 𝔸ˣ) : 𝔸)
      = exp (ε • x1) * exp (ε • A2) * exp (ε • A3) * exp (ε • A4) := by
    intro ε
    rw [plaquette_transport U1 U2 U3 U4 hflat]
    simp only [Units.val_mul, val_eU]
    simp only [A2, A3, A4, smul_neg, hAd]
  obtain ⟨ψ', h1, h0, ha, h2⟩ := jet2_four x1 A2 A3 A4
  have hτd : ∀ ε, HasDerivAt (fun ε : ℝ => τ (exp (ε • x1) * exp (ε • A2) * exp (ε • A3) * exp (ε • A4))) (τ (ψ' ε)) ε :=
    fun ε => τ.hasFDerivAt.comp_hasDerivAt ε (h1 ε)
  have hτ2 : HasDerivAt (fun ε => τ (ψ' ε)) (τ (((x1 * x1 + x1 * A2 + x1 * A2 + A2 * A2) + (x1 + A2) * A3 + (x1 + A2) * A3 + A3 * A3)
        + (x1 + A2 + A3) * A4 + (x1 + A2 + A3) * A4 + A4 * A4)) 0 :=
    τ.hasFDerivAt.comp_hasDerivAt 0 h2
  refine ⟨fun ε => -(β / 3) * τ (ψ' ε), ?_, ?_, ?_⟩
  · intro ε
    have := ((hτd ε).const_mul (-(β/3))) 
    have h3 := (this.const_add β)
    convert h3 using 1
    funext ε'; rw [hP]; ring
  · show -(β / 3) * τ (ψ' 0) = _
    rw [ha, hY]
  · have := hτ2.const_mul (-(β / 3))
    rw [trace_second_order τ hc] at this
    simpa [hY] using this

/-- the first variation vanishes at a flat plaquette when `τ` kills the perturbations
(`τ x = 0`, as `Re tr` does on `𝔰𝔲(3)`) -/
theorem plaquette_first_variation_zero (τ : 𝔸 →L[ℝ] ℝ) (hc : ∀ a b : 𝔸, τ (a * b) = τ (b * a))
    (U1 U4 : 𝔸ˣ) {x1 x2 x3 x4 : 𝔸} (h1 : τ x1 = 0) (h2 : τ x2 = 0) (h3 : τ x3 = 0) (h4 : τ x4 = 0) :
    τ (curlY U1 U4 x1 x2 x3 x4) = 0 := by
  have conj : ∀ (U : 𝔸ˣ) (x : 𝔸), τ ((U : 𝔸) * x * ((U⁻¹ : 𝔸ˣ) : 𝔸)) = τ x := by
    intro U x
    rw [hc, ← mul_assoc, Units.inv_mul, one_mul]
  unfold curlY
  simp only [map_add, map_sub, conj, h1, h2, h3, h4]; ring

end
end FV005
