import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# FV-001, task 2 (exponential layer): from `E^L u^L` to the closed forms of M1

In a complete normed algebra `𝔸` (the complex 3×3 matrices are an instance; the instance itself is
NOT constructed here), with `X₁ X₂ : 𝔸`, `E = exp((cX₁+X₂)/γ)`, `u = exp(F X₁)`:

* `Q_formula`     : `E^L u^L = exp((L/γ)(cX₁+X₂)) · exp(L F X₁)` (so with `X₁ = A, X₂ = B`,
                    `F = F₂` this is `Q_AB = exp((L/γ)(cA+B)) Q₂(A)`, `Q₂(X) = exp(L F₂ X)`).
* `commuting_Q_eq`: if `A B` commute and `F = (1-c)/γ` then `Q_AB = Q_BA` (exactly).
* `Q2_commutes`   : a sufficient condition for the periodic Gauss closure `[X₂, Q₂] = 0`.

The Gauss closure itself is a HYPOTHESIS of M1 in the manuscript (it holds in the example because of
the choice of `amp`); it is not derived here.  The step `U_x(∞) = u^(-x) E u^(x+1)` (which needs the
ODE solution) is not formalised.
-/
namespace FV001
open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] [NormedAlgebra ℝ 𝔸]

theorem exp_smul_nat (L : ℕ) (Y : 𝔸) : exp ((L : ℝ) • Y) = exp Y ^ L := by
  rw [← exp_nsmul]; congr 1; simp [Nat.cast_smul_eq_nsmul]

/-- `E^L u^L` in exponential form (the right-hand side of the telescoped product of M1). -/
theorem Q_formula (X₁ X₂ : 𝔸) (γ c F : ℝ) (L : ℕ) :
    exp ((1 / γ) • (c • X₁ + X₂)) ^ L * exp (F • X₁) ^ L
      = exp (((L : ℝ) / γ) • (c • X₁ + X₂)) * exp (((L : ℝ) * F) • X₁) := by
  have h1 : exp (((L : ℝ) / γ) • (c • X₁ + X₂)) = exp ((1 / γ) • (c • X₁ + X₂)) ^ L := by
    rw [← exp_smul_nat]; congr 1; module
  have h2 : exp (((L : ℝ) * F) • X₁) = exp (F • X₁) ^ L := by
    rw [← exp_smul_nat]; congr 1; module
  rw [h1, h2]

/-- commuting case: the two orders give the same terminal element (`F = (1-c)/γ`). -/
theorem commuting_Q_eq (A B : 𝔸) (hAB : Commute A B) (γ c : ℝ) (L : ℕ) :
    exp (((L : ℝ) / γ) • (c • A + B)) * exp (((L : ℝ) * ((1 - c) / γ)) • A)
      = exp (((L : ℝ) / γ) • (A + c • B)) * exp (((L : ℝ) * ((1 - c) / γ)) • B) := by
  have key : ∀ X Y : 𝔸, Commute X Y →
      exp (((L : ℝ) / γ) • (c • X + Y)) * exp (((L : ℝ) * ((1 - c) / γ)) • X)
        = exp (((L : ℝ) / γ) • (X + Y)) := by
    intro X Y hXY
    have hc : Commute (((L : ℝ) / γ) • (c • X + Y)) (((L : ℝ) * ((1 - c) / γ)) • X) := by
      refine Commute.smul_left (Commute.smul_right ?_ _) _
      exact (((Commute.refl X).smul_left c).add_left hXY.symm).symm.symm
    rw [← exp_add_of_commute hc]; congr 1; module
  have k1 := key A B hAB
  have k2 := key B A hAB.symm
  rw [add_comm B A, add_comm (c • B) A] at k2
  rw [k1, k2]

/-- A sufficient condition for the periodic Gauss closure `[X₂, Q₂(X₁)] = 0`: `X₂` commutes with `X₁`. -/
theorem Q2_commutes (X₁ X₂ : 𝔸) (h : Commute X₂ X₁) (t : ℝ) :
    Commute X₂ (exp (t • X₁)) := (h.smul_right t).exp_right

end FV001

#print axioms FV001.Q_formula
#print axioms FV001.commuting_Q_eq
#print axioms FV001.Q2_commutes
