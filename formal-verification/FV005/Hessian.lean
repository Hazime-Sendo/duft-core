import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# FV-005, Task 2B: from the per-plaquette second variations to the covariant Hessian `(β/3) d*d`

(i) `sum_second_variation`: derivatives of a finite sum of plaquette potentials;
(ii) the Hessian OPERATOR `Hess = (β/3) Σ_p (Y_p)† Y_p` on a finite-dimensional real inner-product space `𝒳`
(`Y_p : 𝒳 →ₗ 𝔤'` the plaquette curl maps): self-adjoint, positive semidefinite,
`⟨X, Hess X⟩ = (β/3) Σ_p ‖Y_p X‖²`, and `ker Hess = ⋂_p ker Y_p = ker d` for `β > 0`.
This is the abstract operator statement; that the curl maps are the covariant curls is `Wilson.curlY`.
-/
namespace FV005
open scoped InnerProductSpace

noncomputable section

theorem sum_second_variation {P : Type*} [Fintype P] (v v' : P → ℝ → ℝ) (c : P → ℝ)
    (h1 : ∀ p ε, HasDerivAt (v p) (v' p ε) ε) (h2 : ∀ p, HasDerivAt (v' p) (c p) 0) :
    (∀ ε, HasDerivAt (fun ε => ∑ p, v p ε) (∑ p, v' p ε) ε)
      ∧ HasDerivAt (fun ε => ∑ p, v' p ε) (∑ p, c p) 0 := by
  refine ⟨fun ε => ?_, ?_⟩
  · simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => h1 p ε)
  · simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun p _ => h2 p)

section Operator
variable {𝒳 𝔤 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳] [FiniteDimensional ℝ 𝒳]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {P : Type*} [Fintype P]

/-- Hessian operator `(β/3) Σ_p Y_p† Y_p` -/
def Hess (β : ℝ) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) : 𝒳 →ₗ[ℝ] 𝒳 :=
  (β / 3) • ∑ p, (LinearMap.adjoint (Y p)) ∘ₗ (Y p)

theorem inner_Hess (β : ℝ) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (X : 𝒳) :
    ⟪X, Hess β Y X⟫_ℝ = (β / 3) * ∑ p, ‖Y p X‖ ^ 2 := by
  unfold Hess
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_smul_right,
    inner_sum, LinearMap.adjoint_inner_right]
  congr 1
  exact Finset.sum_congr rfl fun p _ => real_inner_self_eq_norm_sq _

theorem Hess_isSymmetric (β : ℝ) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) : (Hess β Y).IsSymmetric := by
  intro X Z
  unfold Hess
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, inner_smul_left,
    inner_smul_right, inner_sum, sum_inner, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  try simp only [conj_trivial]
  try congr 1
  try exact Finset.sum_congr rfl fun p _ => by rw [real_inner_comm]

theorem Hess_psd {β : ℝ} (hβ : 0 ≤ β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (X : 𝒳) : 0 ≤ ⟪X, Hess β Y X⟫_ℝ := by
  rw [inner_Hess]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)

/-- `ker Hess = ker d` (here `ker d = ⋂_p ker Y_p`) for `β > 0` -/
theorem ker_Hess {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (X : 𝒳) :
    Hess β Y X = 0 ↔ ∀ p, Y p X = 0 := by
  constructor
  · intro h
    have h0 : ⟪X, Hess β Y X⟫_ℝ = 0 := by rw [h]; simp
    rw [inner_Hess] at h0
    have h1 : ∑ p, ‖Y p X‖ ^ 2 = 0 := by
      have : (β / 3) ≠ 0 := by positivity
      exact (mul_eq_zero.1 h0).resolve_left this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg ‖Y p X‖).1 h1
    intro p
    have := this p (Finset.mem_univ p)
    exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro h
    unfold Hess
    simp [h]

/-- gauge directions are zero modes when the complex property `Y_p ∘ D = 0` holds (flat background) -/
theorem gauge_in_ker {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) {𝒢 : Type*} [AddCommGroup 𝒢] [Module ℝ 𝒢]
    (D : 𝒢 →ₗ[ℝ] 𝒳) (hD : ∀ p g, Y p (D g) = 0) (g : 𝒢) : Hess β Y (D g) = 0 :=
  (ker_Hess hβ Y (D g)).2 (fun p => hD p g)

/-- on the orthogonal complement of the kernel the Hessian is bounded below by a positive constant
(finite dimension; `β > 0`) -/
theorem Hess_gap {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) :
    ∃ c : ℝ, 0 < c ∧ ∀ X ∈ (LinearMap.ker (Hess β Y))ᗮ, c * ‖X‖ ^ 2 ≤ ⟪X, Hess β Y X⟫_ℝ := by
  set S : Submodule ℝ 𝒳 := (LinearMap.ker (Hess β Y))ᗮ with hS
  by_cases hne : ∃ X ∈ S, X ≠ 0
  · obtain ⟨X0, hX0, hX0ne⟩ := hne
    let K : Set 𝒳 := {X | X ∈ S ∧ ‖X‖ = 1}
    have hKc : IsCompact K := by
      have hcl : IsClosed (S : Set 𝒳) := Submodule.isClosed_of_finiteDimensional S
      have : K = (S : Set 𝒳) ∩ Metric.sphere (0 : 𝒳) 1 := by
        ext X; simp [K, mem_sphere_zero_iff_norm]
      rw [this]
      exact (isCompact_sphere (0 : 𝒳) 1).inter_left hcl
    have hKne : K.Nonempty := ⟨(‖X0‖⁻¹) • X0, S.smul_mem _ hX0, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hX0ne)]⟩
    have hcont : Continuous (fun X : 𝒳 => ⟪X, Hess β Y X⟫_ℝ) := by
      have : Continuous (fun X : 𝒳 => (Hess β Y) X) := (LinearMap.continuous_of_finiteDimensional _)
      exact continuous_id.inner this
    obtain ⟨Xm, hXm, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
    refine ⟨⟪Xm, Hess β Y Xm⟫_ℝ, ?_, ?_⟩
    · rcases (Hess_psd hβ.le Y Xm).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : ⟪Xm, Hess β Y Xm⟫_ℝ = 0 := h.symm
        rw [inner_Hess] at h0
        have : ∑ p, ‖Y p Xm‖ ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_left (by positivity)
        have hker : Hess β Y Xm = 0 := (ker_Hess hβ Y Xm).2 (fun p => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg ‖Y p Xm‖).1 this p (Finset.mem_univ p)
          exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this))
        have hm : Xm ∈ LinearMap.ker (Hess β Y) := hker
        have h2 : Xm = 0 := Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint (LinearMap.ker (Hess β Y)))
          Xm hm hXm.1
        have := hXm.2
        rw [h2, norm_zero] at this
        norm_num at this
    · intro X hX
      by_cases hx0 : X = 0
      · subst hx0; simp
      · have hn : 0 < ‖X‖ := norm_pos_iff.2 hx0
        set u : 𝒳 := (‖X‖⁻¹) • X
        have hu : u ∈ K := ⟨S.smul_mem _ hX, by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
        have hle := hmin hu
        simp only [Set.mem_setOf_eq] at hle
        have e : ⟪u, Hess β Y u⟫_ℝ = (‖X‖⁻¹) ^ 2 * ⟪X, Hess β Y X⟫_ℝ := by
          simp only [u, map_smul, inner_smul_left, inner_smul_right]; simp; ring
        rw [e] at hle
        have : ‖X‖ ^ 2 * ((‖X‖⁻¹) ^ 2 * ⟪X, Hess β Y X⟫_ℝ) = ⟪X, Hess β Y X⟫_ℝ := by
          field_simp
        nlinarith [sq_nonneg ‖X‖, mul_le_mul_of_nonneg_left hle (sq_nonneg ‖X‖)]
  · push_neg at hne
    refine ⟨1, one_pos, fun X hX => ?_⟩
    have := hne X hX
    subst this; simp

end Operator
end
end FV005
