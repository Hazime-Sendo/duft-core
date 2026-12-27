import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # FV-005: minimal SU(3)-side facts needed by the Hessian derivation (3×3 complex matrices)
Proved: `A† = −A ⇒ (e^A)† e^A = 1` and `Re tr A = 0` (the hypothesis `τ X = 0` of the first-variation lemma).
NOT proved (library gap, searched): `det (e^A) = e^{tr A}` ⇒ `e^A ∈ SU(3)`; only `U(3)` membership is obtained. -/
namespace FV005
open Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

theorem exp_skew_unitary (A : M3) (h : Aᴴ = -A) : (exp A)ᴴ * exp A = 1 := by
  have e : (exp A)ᴴ = exp (-A) := by
    rw [← Matrix.exp_conjTranspose, h]
  rw [e, ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left (Commute.refl A))]
  simp

theorem re_trace_skew (A : M3) (h : Aᴴ = -A) : (Matrix.trace A).re = 0 := by
  have h1 : Matrix.trace Aᴴ = star (Matrix.trace A) := Matrix.trace_conjTranspose A
  rw [h, Matrix.trace_neg] at h1
  have := congrArg Complex.re h1
  simp at this
  linarith

end FV005
