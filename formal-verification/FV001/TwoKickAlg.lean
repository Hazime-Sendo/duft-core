import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FV-001, task 2 (algebraic cores): M2, I1, I2, I3 of manuscript chapter 12

Formalised here (each a SUBLEMMA with the stated hypotheses; none is the full manuscript statement):

* `work_core` / `energy_balance_core` (M2): inner-product core of equal kinetic energy, work of the
  second kick and total dissipation for the two orders.
* `I1_sufficient_core` / `I1_coeff_zero_iff` (I1): the algebra of the non-wrap closed form and of the
  quadratic coefficient `C`; the actual quotient class distance (Weyl group, coroot lattice) is NOT
  formalised.
* `I3_neg`, `I3_pi` (I3): the two matrix identities; invariance of the class distance under them is
  NOT formalised.
* `I2_diag_*` : `B(θ)` is diagonal (hence commutes with the diagonal `A`) at θ = 0, π/2, π.
-/
namespace FV001
open Real

/-! ## M2 : inner-product core -/
section M2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-site kinetic energy after the second kick minus the decayed energy before it:
`‖c a + w‖² - c²‖a‖² = ‖w‖² + 2c⟨a,w⟩`, where `w = W† b W` is the transported second kick. -/
theorem work_site (a w : E) (c : ℝ) :
    ‖c • a + w‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2 = ‖w‖ ^ 2 + 2 * c * inner ℝ a w := by
  have h : ‖c • a + w‖ ^ 2 = ‖c • a‖ ^ 2 + 2 * inner ℝ (c • a) w + ‖w‖ ^ 2 := norm_add_sq_real _ _
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left]
  simp; ring

/-- If the transport `w_x` of `b` preserves the norm and the inner product with `a`
(`W_x` commutes with the first kick, `Ad` is an isometry), the site work does not depend on `x`
and equals `‖b‖² + 2c⟨a,b⟩`. -/
theorem work_site_transport (a b w : E) (c : ℝ) (hn : ‖w‖ = ‖b‖) (hi : inner ℝ a w = inner ℝ a b) :
    ‖c • a + w‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2 = ‖b‖ ^ 2 + 2 * c * inner ℝ a b := by
  rw [work_site, hn, hi]

/-- Total work over `L` sites, order `AB` (first kick `a`, second kick `b`), with the same
hypotheses at every site; the factor `1/2` of the kinetic energy is included. -/
theorem work_total (a b : E) (c : ℝ) (L : ℕ) (w : ℕ → E)
    (hn : ∀ x, ‖w x‖ = ‖b‖) (hi : ∀ x, inner ℝ a (w x) = inner ℝ a b) :
    (∑ x ∈ Finset.range L, (1 / 2 : ℝ) * (‖c • a + w x‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2))
      = L * ((1 / 2) * ‖b‖ ^ 2 + c * inner ℝ a b) := by
  have : ∀ x ∈ Finset.range L, (1 / 2 : ℝ) * (‖c • a + w x‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2)
      = (1 / 2) * ‖b‖ ^ 2 + c * inner ℝ a b := by
    intro x _
    rw [work_site_transport a b (w x) c (hn x) (hi x)]; ring
  rw [Finset.sum_congr rfl this]; simp; ring

/-- Energy balance core (flat sector, `V ≡ 0`, terminal energy zero): the total dissipation
`D = K₀ + W` is the same for the orders `AB` and `BA` (no norm hypothesis needed). -/
theorem dissipation_symmetric (a b : E) (c : ℝ) (L : ℕ) :
    (L : ℝ) * ((1 / 2) * ‖a‖ ^ 2) + L * ((1 / 2) * ‖b‖ ^ 2 + c * inner ℝ a b)
      = (L : ℝ) * ((1 / 2) * ‖b‖ ^ 2) + L * ((1 / 2) * ‖a‖ ^ 2 + c * inner ℝ b a) := by
  rw [real_inner_comm a b]; ring

/-- Equal initial kinetic energy `K₀` iff equal norms; then also the works agree. -/
theorem K0_work_equal (a b : E) (c : ℝ) (L : ℕ) (hL : 0 < L) (hnorm : ‖a‖ = ‖b‖) :
    (L : ℝ) * ((1 / 2) * ‖a‖ ^ 2) = L * ((1 / 2) * ‖b‖ ^ 2) ∧
    (L : ℝ) * ((1 / 2) * ‖b‖ ^ 2 + c * inner ℝ a b) = L * ((1 / 2) * ‖a‖ ^ 2 + c * inner ℝ b a) := by
  rw [real_inner_comm a b, hnorm]; exact ⟨rfl, rfl⟩

theorem K0_equal_iff (a b : E) (L : ℕ) (hL : 0 < L) :
    (L : ℝ) * ((1 / 2) * ‖a‖ ^ 2) = L * ((1 / 2) * ‖b‖ ^ 2) ↔ ‖a‖ = ‖b‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  constructor
  · intro h
    have h2 : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  · intro h; rw [h]
end M2

/-! ## I1 : algebra of the closed form and of the coefficient -/
section I1
/-- `|v₁|² = c²a² + b² + 2 c a b t`, `|v₂|² = a² + c²b² + 2 c a b t`, with `t = cos 2θ` and `n` a
unit vector (`a = k_A`, `b = k_B`).  `S(t) = |v₁| - |v₂|`. -/
noncomputable def S (c a b t : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 * a ^ 2 + b ^ 2 + 2 * c * a * b * t) -
    Real.sqrt (a ^ 2 + c ^ 2 * b ^ 2 + 2 * c * a * b * t)

/-- Sufficiency (non-wrap closed form): if `a b (|a| - |b|) = 0` then `S` does not depend on `t`.
All three degenerate branches `a = 0`, `b = 0`, `|a| = |b|` are treated separately. -/
theorem I1_sufficient_core (c a b : ℝ) (h : a * b * (|a| - |b|) = 0) (t t' : ℝ) :
    S c a b t = S c a b t' := by
  rcases mul_eq_zero.mp h with hab | habs
  · rcases mul_eq_zero.mp hab with ha | hb
    · subst ha; simp [S]
    · subst hb; simp [S]
  · have : |a| = |b| := by linarith
    have h2 : a ^ 2 = b ^ 2 := by
      have := congrArg (· ^ 2) this; simpa [sq_abs] using this
    have e : ∀ s, c ^ 2 * a ^ 2 + b ^ 2 + 2 * c * a * b * s = a ^ 2 + c ^ 2 * b ^ 2 + 2 * c * a * b * s := by
      intro s; rw [← h2]; ring
    simp only [S, e]; simp

/-- In the case `|a| = |b|` the value is `0` for every `t` (not only constant). -/
theorem I1_abs_eq_zero (c a b : ℝ) (h : a ^ 2 = b ^ 2) (t : ℝ) : S c a b t = 0 := by
  have e : c ^ 2 * a ^ 2 + b ^ 2 + 2 * c * a * b * t = a ^ 2 + c ^ 2 * b ^ 2 + 2 * c * a * b * t := by
    rw [← h]; ring
  simp [S, e]

/-- Necessity algebra (coefficient `C` of the expansion `d = Cθ² + O(θ⁴)`): for `0 < c < 1`
and the non-degenerate case `ca + b ≠ 0`, `a + cb ≠ 0`, `a b ≠ 0`:
`1/|ca+b| = 1/|a+cb|  ↔  |a| = |b|`.  This is the algebraic content of "C = 0 iff |k_A| = |k_B|". -/
theorem I1_coeff_zero_iff (c a b : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (h1 : c * a + b ≠ 0) (h2 : a + c * b ≠ 0) :
    1 / |c * a + b| = 1 / |a + c * b| ↔ |a| = |b| := by
  have hc2 : c ^ 2 - 1 ≠ 0 := by nlinarith
  rw [one_div, one_div, inv_inj, ← sq_eq_sq_iff_abs_eq_abs, ← sq_eq_sq_iff_abs_eq_abs]
  constructor
  · intro h
    have h' : (c ^ 2 - 1) * (a ^ 2 - b ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hc2
    · nlinarith [h0]
  · intro h
    have h' : a ^ 2 = b ^ 2 := h
    linear_combination (c ^ 2 - 1) * h'
end I1

/-! ## I3 and I2 : matrix identities (3×3, real entries) -/
section Matrices
open Matrix

/-- real rotation in the 0–1 plane -/
noncomputable def Rm (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

def Dm : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
def Rpi : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem diag3_eq (b0 b1 b2 : ℝ) :
    diagonal ![b0, b1, b2] = !![b0, 0, 0; 0, b1, 0; 0, 0, b2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- transpose of `Rm θ`, written out (`Rm_transpose` shows it is the transpose) -/
noncomputable def Rt (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem Rm_transpose (θ : ℝ) : (Rm θ)ᵀ = Rt θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, Rt]

theorem Rpi_transpose : Rpiᵀ = Rpi := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rpi]

/-- `B(θ) = R(θ) B_d R(θ)ᵀ` with `B_d = diag(b0,b1,b2)` -/
noncomputable def Bth (b0 b1 b2 θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Rm θ * !![b0, 0, 0; 0, b1, 0; 0, 0, b2] * Rt θ

/-- (I3, first identity) `B(-θ) = D B(θ) D`. -/
theorem I3_neg (b0 b1 b2 θ : ℝ) : Bth b0 b1 b2 (-θ) = Dm * Bth b0 b1 b2 θ * Dm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bth, Rm, Rt, Dm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- (I3, second identity) `B(π-θ) = R(π) B(-θ) R(π)ᵀ`, `R(π) = diag(-1,-1,1)`. -/
theorem I3_pi (b0 b1 b2 θ : ℝ) :
    Bth b0 b1 b2 (Real.pi - θ) = Rpi * Bth b0 b1 b2 (-θ) * Rpiᵀ := by
  rw [Rpi_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bth, Rm, Rt, Rpi, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_sub, Real.sin_pi_sub] <;> ring

/-- (I2) `B(0) = B_d`, `B(π) = B_d`, `B(π/2) = diag(b1,b0,b2)`: all diagonal. -/
theorem Bth_zero (b0 b1 b2 : ℝ) : Bth b0 b1 b2 0 = diagonal ![b0, b1, b2] := by
  rw [diag3_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Bth, Rm, Rt, Matrix.mul_apply, Fin.sum_univ_three]

theorem Bth_pi (b0 b1 b2 : ℝ) : Bth b0 b1 b2 Real.pi = diagonal ![b0, b1, b2] := by
  rw [diag3_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Bth, Rm, Rt, Matrix.mul_apply, Fin.sum_univ_three]

theorem Bth_half_pi (b0 b1 b2 : ℝ) : Bth b0 b1 b2 (Real.pi / 2) = diagonal ![b1, b0, b2] := by
  rw [diag3_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Bth, Rm, Rt, Matrix.mul_apply, Fin.sum_univ_three]

/-- diagonal matrices commute: so at θ = 0, π/2, π the second momentum commutes with any diagonal
first momentum `A` (the commuting case of M1). -/
theorem commute_diagonal (a b : Fin 3 → ℝ) : Commute (diagonal a) (diagonal b) := by
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; ring

theorem I2_commute_zero (a : Fin 3 → ℝ) (b0 b1 b2 : ℝ) :
    Commute (diagonal a) (Bth b0 b1 b2 0) := by
  rw [Bth_zero]; exact commute_diagonal _ _
theorem I2_commute_half_pi (a : Fin 3 → ℝ) (b0 b1 b2 : ℝ) :
    Commute (diagonal a) (Bth b0 b1 b2 (Real.pi / 2)) := by
  rw [Bth_half_pi]; exact commute_diagonal _ _
theorem I2_commute_pi (a : Fin 3 → ℝ) (b0 b1 b2 : ℝ) :
    Commute (diagonal a) (Bth b0 b1 b2 Real.pi) := by
  rw [Bth_pi]; exact commute_diagonal _ _
end Matrices
end FV001

#print axioms FV001.work_site
#print axioms FV001.work_total
#print axioms FV001.dissipation_symmetric
#print axioms FV001.K0_equal_iff
#print axioms FV001.I1_sufficient_core
#print axioms FV001.I1_abs_eq_zero
#print axioms FV001.I1_coeff_zero_iff
#print axioms FV001.I3_neg
#print axioms FV001.I3_pi
#print axioms FV001.I2_commute_zero
#print axioms FV001.I2_commute_half_pi
#print axioms FV001.I2_commute_pi
