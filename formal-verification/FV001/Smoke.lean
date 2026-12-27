import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Smoke test (Task 1): a group-theory lemma and a real inequality, kernel-checked.
    Success here certifies the toolchain only, not any manuscript statement. -/
namespace FV001

theorem smoke_group {G : Type*} [Group G] (g h : G) :
    g * h = h⁻¹ * (h * g) * h := by group

theorem smoke_real (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

end FV001

#print axioms FV001.smoke_group
#print axioms FV001.smoke_real
