import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# FV-001, task 2 (group-theoretic core): manuscript chapter 12, Theorem 12.1 (M1)

* `conj_barrier`      : `g h` and `h g` are always conjugate (the conjugation barrier).
* `noncomm_same_class`: a concrete non-commuting pair whose two products are different elements
                        of one conjugacy class (non-commutativity alone does not separate classes).
* `fwdProd_eq`        : for ANY group and ANY natural `L`, the ordered product
                        `ℓ₀ ℓ₁ ⋯ ℓ_{L-1}` of the links `ℓ_x = u^(-x) E u^(x+1)` equals `E^L u^L`
                        (the telescoping step of the proof of M1).
* `Q4_eq`             : the explicit `L = 4` case used in the manuscript.
* `rev_prod_not_E4u4` : the reversed order does not telescope in general (counterexample in S₃).

NOT formalised here: the passage from `U_x(∞) = exp(P_x/γ) u` to `u^(-x) E u^(x+1)`, the SU(3)
exponential, the class distance.
-/
namespace FV001

section Group
variable {G : Type*} [Group G]

theorem conj_barrier (g h : G) : IsConj (g * h) (h * g) := by
  rw [isConj_iff]
  exact ⟨h, by group⟩

theorem conj_barrier_class (g h : G) : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (conj_barrier g h)

/-- link `ℓ_x = u^(-x) E u^(x+1)` -/
def link (E u : G) (x : ℕ) : G := u ^ (-(x : ℤ)) * E * u ^ ((x : ℤ) + 1)

/-- forward ordered product `ℓ₀ ℓ₁ ⋯ ℓ_{n-1}` -/
def fwdProd (E u : G) : ℕ → G
  | 0 => 1
  | n + 1 => fwdProd E u n * link E u n

theorem fwdProd_eq (E u : G) (n : ℕ) : fwdProd E u n = E ^ n * u ^ n := by
  induction n with
  | zero => simp [fwdProd]
  | succ n ih =>
    rw [fwdProd, ih, link]
    group

/-- same statement with the product written as a `List.prod` over `[0, L)` in increasing order. -/
theorem list_prod_links (E u : G) (L : ℕ) :
    ((List.range L).map (link E u)).prod = E ^ L * u ^ L := by
  rw [← fwdProd_eq]
  induction L with
  | zero => simp [fwdProd]
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, fwdProd]; simp

/-- the manuscript case `L = 4`, written out link by link. -/
theorem Q4_eq (E u : G) :
    link E u 0 * link E u 1 * link E u 2 * link E u 3 = E ^ 4 * u ^ 4 := by
  have := fwdProd_eq E u 4
  simpa [fwdProd, mul_assoc] using this

end Group

section Counterexamples
open Equiv

/-- Degeneracy/counterexample check: in `S₃` there are `g, h` with `g h ≠ h g` but
`g h` and `h g` conjugate. Non-commutativity does not distinguish classes. -/
theorem noncomm_same_class :
    ∃ g h : Perm (Fin 3), g * h ≠ h * g ∧ IsConj (g * h) (h * g) :=
  ⟨swap 0 1, swap 1 2, by decide, conj_barrier _ _⟩

/-- The reversed product order does not telescope to `E^L u^L` in general (here `L = 2`, in `S₃`). -/
theorem rev_prod_not_telescoping :
    ∃ (E u : Perm (Fin 3)),
      link E u 1 * link E u 0 ≠ E ^ 2 * u ^ 2 := by
  decide

end Counterexamples

end FV001

#print axioms FV001.conj_barrier
#print axioms FV001.fwdProd_eq
#print axioms FV001.list_prod_links
#print axioms FV001.Q4_eq
#print axioms FV001.noncomm_same_class
#print axioms FV001.rev_prod_not_telescoping
