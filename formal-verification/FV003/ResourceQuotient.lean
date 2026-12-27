import FV003.TwoKickLattice
import FV001.TwoKickAlg
import FV001.TwoKickExp
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# FV-003, Task 2: M2 (resource identity), I3 (class-function invariance), quotient distance

Three separated layers: (A) resource identity (energy/work), (B) algebraic/conjugation facts,
(C) quotient distance on the eigenphase torus.  Nothing here derives a class difference from
non-commutativity, and the non-wrap value is never identified with the true quotient distance
without the explicit hypothesis `NonWrap`.
-/
namespace FV003
open NormedSpace

noncomputable section

/-! ## A. M2: adjoint transport preserves the resource data (feeds FV-001 `work_total`) -/
section M2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- if the per-site impulse is `w x = Ad_x b` with `Ad_x` a linear isometry fixing `a`
(adjoint action of `W_x = u^x`, which commutes with the first kick `a`), the total kick work is
`L (½‖b‖² + c⟨a,b⟩)` — the same value as for the untransported `w x = b`. -/
theorem M2_total_work (a b : E) (c : ℝ) (L : ℕ) (Ad : ℕ → E ≃ₗᵢ[ℝ] E)
    (hfix : ∀ x, Ad x a = a) :
    (∑ x ∈ Finset.range L, (1 / 2 : ℝ) * (‖c • a + Ad x b‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2))
      = L * ((1 / 2) * ‖b‖ ^ 2 + c * inner ℝ a b) := by
  apply FV001.work_total a b c L (fun x => Ad x b)
  · intro x; exact (Ad x).norm_map b
  · intro x
    have := LinearIsometryEquiv.inner_map_map (Ad x) a b
    rw [hfix x] at this
    exact this

/-- equal-norm kicks: total kick work is symmetric under exchanging the order (inherited core) -/
theorem M2_order_symmetric (a b : E) (c : ℝ) (L : ℕ) (_hL : 0 < L) (hnorm : ‖a‖ = ‖b‖)
    (Ad : ℕ → E ≃ₗᵢ[ℝ] E) (Ad' : ℕ → E ≃ₗᵢ[ℝ] E) (hfix : ∀ x, Ad x a = a) (hfix' : ∀ x, Ad' x b = b) :
    (∑ x ∈ Finset.range L, (1 / 2 : ℝ) * (‖c • a + Ad x b‖ ^ 2 - c ^ 2 * ‖a‖ ^ 2))
      = (∑ x ∈ Finset.range L, (1 / 2 : ℝ) * (‖c • b + Ad' x a‖ ^ 2 - c ^ 2 * ‖b‖ ^ 2)) := by
  rw [M2_total_work a b c L Ad hfix, M2_total_work b a c L Ad' hfix', real_inner_comm, hnorm]

end M2

/-! ## B. conjugation covariance of the holonomy expression (I3 mechanism) -/
section Conj
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- the closed-form holonomy of a kick pair -/
def Qexpr (γ c F : ℝ) (L : ℕ) (X1 X2 : 𝔸) : 𝔸 :=
  exp (((L : ℝ) / γ) • (c • X1 + X2)) * exp (((L : ℝ) * F) • X1)

/-- conjugating both kicks by a unit conjugates the holonomy -/
theorem Qexpr_conj (γ c F : ℝ) (L : ℕ) (X1 X2 : 𝔸) (D : 𝔸ˣ) :
    Qexpr γ c F L ((D : 𝔸) * X1 * ((D⁻¹ : 𝔸ˣ) : 𝔸)) ((D : 𝔸) * X2 * ((D⁻¹ : 𝔸ˣ) : 𝔸))
      = (D : 𝔸) * Qexpr γ c F L X1 X2 * ((D⁻¹ : 𝔸ˣ) : 𝔸) := by
  have key : ∀ Y : 𝔸, exp ((D : 𝔸) * Y * ((D⁻¹ : 𝔸ˣ) : 𝔸)) = (D : 𝔸) * exp Y * ((D⁻¹ : 𝔸ˣ) : 𝔸) := by
    intro Y
    simpa using NormedSpace.exp_units_conj (D) Y
  unfold Qexpr
  have e1 : ((L : ℝ) / γ) • (c • ((D : 𝔸) * X1 * ((D⁻¹ : 𝔸ˣ) : 𝔸)) + (D : 𝔸) * X2 * ((D⁻¹ : 𝔸ˣ) : 𝔸))
      = (D : 𝔸) * (((L : ℝ) / γ) • (c • X1 + X2)) * ((D⁻¹ : 𝔸ˣ) : 𝔸) := by
    simp only [smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have e2 : ((L : ℝ) * F) • ((D : 𝔸) * X1 * ((D⁻¹ : 𝔸ˣ) : 𝔸))
      = (D : 𝔸) * (((L : ℝ) * F) • X1) * ((D⁻¹ : 𝔸ˣ) : 𝔸) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [e1, e2, key, key]
  have : ((D⁻¹ : 𝔸ˣ) : 𝔸) * (D : 𝔸) = 1 := Units.inv_mul D
  calc (D : 𝔸) * exp (((L : ℝ) / γ) • (c • X1 + X2)) * ((D⁻¹ : 𝔸ˣ) : 𝔸) *
        ((D : 𝔸) * exp (((L : ℝ) * F) • X1) * ((D⁻¹ : 𝔸ˣ) : 𝔸))
      = (D : 𝔸) * exp (((L : ℝ) / γ) • (c • X1 + X2)) * (((D⁻¹ : 𝔸ˣ) : 𝔸) * (D : 𝔸)) *
        exp (((L : ℝ) * F) • X1) * ((D⁻¹ : 𝔸ˣ) : 𝔸) := by simp only [mul_assoc]
    _ = _ := by rw [this]; simp only [mul_one, mul_assoc]

/-- the holonomy as a group element -/
def QU (γ c F : ℝ) (L : ℕ) (X1 X2 : 𝔸) : 𝔸ˣ :=
  expU (((L : ℝ) / γ) • (c • X1 + X2)) * expU (((L : ℝ) * F) • X1)

theorem val_QU (γ c F : ℝ) (L : ℕ) (X1 X2 : 𝔸) : (QU γ c F L X1 X2 : 𝔸) = Qexpr γ c F L X1 X2 := rfl

theorem QU_conj (γ c F : ℝ) (L : ℕ) (X1 X2 : 𝔸) (D : 𝔸ˣ) :
    QU γ c F L ((D : 𝔸) * X1 * ((D⁻¹ : 𝔸ˣ) : 𝔸)) ((D : 𝔸) * X2 * ((D⁻¹ : 𝔸ˣ) : 𝔸))
      = D * QU γ c F L X1 X2 * D⁻¹ := by
  apply Units.ext
  simpa [val_QU] using Qexpr_conj γ c F L X1 X2 D

/-- any function of conjugacy classes is unchanged by conjugating its argument (I3 mechanism) -/
theorem classfun_conj_invariant {G : Type*} [Group G] {β : Type*} (f : ConjClasses G → β) (D Q : G) :
    f (ConjClasses.mk (D * Q * D⁻¹)) = f (ConjClasses.mk Q) := by
  congr 1
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨D⁻¹, by simp [mul_assoc]⟩)

/-- **I3 mechanism (algebraic layer)**: if the unit `D` fixes `A` under conjugation, every function of the
pair of holonomy classes `([Q_AB],[Q_BA])` takes the same value for `B` and for `D B D⁻¹`.
(With `D = diag(1,-1,1)` or `R(π)` this is the `θ↔-θ`, `θ↔π-θ` invariance once `B(±θ)` is
the conjugate — `FV001.I3_neg`, `FV001.I3_pi`.) -/
theorem I3_class_invariance {β : Type*} (f : ConjClasses 𝔸ˣ → ConjClasses 𝔸ˣ → β)
    (γ c F : ℝ) (L : ℕ) (A B : 𝔸) (D : 𝔸ˣ) (hA : (D : 𝔸) * A * ((D⁻¹ : 𝔸ˣ) : 𝔸) = A) :
    f (ConjClasses.mk (QU γ c F L A ((D : 𝔸) * B * ((D⁻¹ : 𝔸ˣ) : 𝔸))))
      (ConjClasses.mk (QU γ c F L ((D : 𝔸) * B * ((D⁻¹ : 𝔸ˣ) : 𝔸)) A))
    = f (ConjClasses.mk (QU γ c F L A B)) (ConjClasses.mk (QU γ c F L B A)) := by
  have h1 : QU γ c F L A ((D : 𝔸) * B * ((D⁻¹ : 𝔸ˣ) : 𝔸)) = D * QU γ c F L A B * D⁻¹ := by
    rw [← QU_conj, hA]
  have h2 : QU γ c F L ((D : 𝔸) * B * ((D⁻¹ : 𝔸ˣ) : 𝔸)) A = D * QU γ c F L B A * D⁻¹ := by
    rw [← QU_conj, hA]
  have e : ∀ Q : 𝔸ˣ, ConjClasses.mk (D * Q * D⁻¹) = ConjClasses.mk Q := fun Q =>
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨D⁻¹, by simp [mul_assoc]⟩)
  rw [h1, h2, e, e]

end Conj

/-! ## C. quotient distance on the eigenphase torus (Weyl `S₃` × coroot lattice) -/
section Quotient

/-- Euclidean norm on `ℝ³` -/
def eucl (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

theorem eucl_nonneg (v : Fin 3 → ℝ) : 0 ≤ eucl v := Real.sqrt_nonneg _

theorem eucl_neg (v : Fin 3 → ℝ) : eucl (-v) = eucl v := by simp [eucl]

/-- coroot lattice shifts `2π n`, `n ∈ ℤ³`, `Σ n = 0` -/
def LatticeVec (n : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => 2 * Real.pi * (n i : ℝ)

/-- orbit values `‖a − σ·b − 2π n‖` -/
def orbitVals (a b : Fin 3 → ℝ) : Set ℝ :=
  {r | ∃ (σ : Equiv.Perm (Fin 3)) (n : Fin 3 → ℤ), ∑ i, n i = 0 ∧
        r = eucl (fun i => a i - b (σ i) - LatticeVec n i)}

/-- **true quotient distance** (infimum over the Weyl group and the coroot lattice) -/
def dQuot (a b : Fin 3 → ℝ) : ℝ := sInf (orbitVals a b)

/-- the non-wrap value `‖a − b‖` -/
def dNonWrap (a b : Fin 3 → ℝ) : ℝ := eucl (fun i => a i - b i)

theorem nonwrap_mem (a b : Fin 3 → ℝ) : dNonWrap a b ∈ orbitVals a b :=
  ⟨1, fun _ => 0, by simp, by simp [dNonWrap, LatticeVec]⟩

theorem orbitVals_bdd (a b : Fin 3 → ℝ) : BddBelow (orbitVals a b) :=
  ⟨0, by rintro r ⟨σ, n, -, rfl⟩; exact eucl_nonneg _⟩

/-- the non-wrap closed form is always an UPPER bound of the true quotient distance -/
theorem dQuot_le_nonwrap (a b : Fin 3 → ℝ) : dQuot a b ≤ dNonWrap a b :=
  csInf_le (orbitVals_bdd a b) (nonwrap_mem a b)

theorem dQuot_nonneg (a b : Fin 3 → ℝ) : 0 ≤ dQuot a b :=
  le_csInf ⟨_, nonwrap_mem a b⟩ (by rintro r ⟨σ, n, -, rfl⟩; exact eucl_nonneg _)

theorem dQuot_self (a : Fin 3 → ℝ) : dQuot a a = 0 :=
  le_antisymm (by simpa [dNonWrap, eucl] using dQuot_le_nonwrap a a) (dQuot_nonneg a a)

/-- explicit non-wrap hypothesis: no Weyl/lattice image is closer than the identity image -/
def NonWrap (a b : Fin 3 → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (n : Fin 3 → ℤ), ∑ i, n i = 0 →
    dNonWrap a b ≤ eucl (fun i => a i - b (σ i) - LatticeVec n i)

/-- the non-wrap closed form IS the true quotient distance exactly under `NonWrap` -/
theorem dQuot_eq_nonwrap (a b : Fin 3 → ℝ) (h : NonWrap a b) : dQuot a b = dNonWrap a b :=
  le_antisymm (dQuot_le_nonwrap a b)
    (le_csInf ⟨_, nonwrap_mem a b⟩ (by rintro r ⟨σ, n, hn, rfl⟩; exact h σ n hn))

/-- ... and conversely `NonWrap` is necessary for equality only up to attainment of the infimum;
here we record the exact converse for the attained case. -/
theorem nonwrap_of_dQuot_eq (a b : Fin 3 → ℝ) (h : dQuot a b = dNonWrap a b) : NonWrap a b := by
  intro σ n hn
  rw [← h]
  exact csInf_le (orbitVals_bdd a b) ⟨σ, n, hn, rfl⟩

/-- Weyl invariance: permuting the eigenphases of `b` does not change the quotient distance -/
theorem dQuot_perm (a b : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) : dQuot a (fun i => b (τ i)) = dQuot a b := by
  have hs : orbitVals a (fun i => b (τ i)) = orbitVals a b := by
    ext r
    constructor
    · rintro ⟨σ, n, hn, rfl⟩
      exact ⟨τ * σ, n, hn, rfl⟩
    · rintro ⟨σ, n, hn, rfl⟩
      exact ⟨τ⁻¹ * σ, n, hn, by simp [Equiv.Perm.mul_apply]⟩
  unfold dQuot; rw [hs]

/-- lattice invariance: shifting `b` by a coroot-lattice vector does not change the quotient distance -/
theorem dQuot_lattice (a b : Fin 3 → ℝ) (m : Fin 3 → ℤ) (hm : ∑ i, m i = 0) :
    dQuot a (fun i => b i + LatticeVec m i) = dQuot a b := by
  have hs : orbitVals a (fun i => b i + LatticeVec m i) = orbitVals a b := by
    ext r
    constructor
    · rintro ⟨σ, n, hn, rfl⟩
      refine ⟨σ, fun i => m (σ i) + n i, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, hn, add_zero]
        rw [Equiv.sum_comp σ m]; exact hm
      · congr 1; ext i; simp [LatticeVec]; ring
    · rintro ⟨σ, n, hn, rfl⟩
      refine ⟨σ, fun i => n i - m (σ i), ?_, ?_⟩
      · rw [Finset.sum_sub_distrib, hn, Equiv.sum_comp σ m, hm]; simp
      · congr 1; ext i; simp [LatticeVec]; ring
  unfold dQuot; rw [hs]

/-- same Weyl/lattice orbit ⇒ distance zero (the converse needs discreteness of the orbit: not proved) -/
theorem dQuot_orbit_zero (a : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) (m : Fin 3 → ℤ) (hm : ∑ i, m i = 0) :
    dQuot a (fun i => a (τ i) + LatticeVec m i) = 0 := by
  rw [dQuot_lattice a _ m hm, dQuot_perm, dQuot_self]

end Quotient

end
end FV003
