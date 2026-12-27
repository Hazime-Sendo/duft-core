import FV003.TwoKickLattice
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed

/-! Instantiation in the 3×3 complex matrix algebra (the ambient algebra of SU(3)).
SU(3)-membership of `exp` of traceless skew-Hermitian matrices (needs `det (exp A) = exp (tr A)`,
not found in Mathlib) is NOT proved: library gap, see the scope document. -/
namespace FV003
open Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- the general derivation applies verbatim to `M₃(ℂ)` with the operator norm: terminal links -/
theorem terminal_link_M3 {γ t2 : ℝ} {L : ℕ} {X1 X2 : M3} {U : ℕ → ℝ → M3}
    (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ} (hx : x < L) :
    Filter.Tendsto (U x) Filter.atTop
      (nhds ((FV001.link (EU γ t2 X1 X2) (uU γ t2 X1) x : M3ˣ) : M3)) :=
  terminal_link_formula hγ ht2 h hx

end FV003
