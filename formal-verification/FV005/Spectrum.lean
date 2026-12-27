import FV005.Hessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# FV-005, Task 3: covariant-Fourier symbol, zero modes, regularity, dimension bookkeeping, gap

PURE finite-dimensional/trigonometric statements.  What is NOT proved here: the identification of the actual lattice
Hessian with a direct sum of these mode blocks (Fourier diagonalisation of the concrete SU(3) operator), the
Betti-number input of the kernel count, and the existence/smoothness of the regular flat manifold.
-/
namespace FV005
open scoped InnerProductSpace
open Complex

noncomputable section

/-! ## the symbol `|e^{ip} − 1|² = 4 sin²(p/2)` -/
theorem normSq_symbol (p : ℝ) : Complex.normSq (Complex.exp (↑p * Complex.I) - 1) = 4 * Real.sin (p / 2) ^ 2 := by
  have hc : Real.cos p = 1 - 2 * Real.sin (p / 2) ^ 2 := by
    have h := Real.cos_two_mul (p / 2)
    have h2 := Real.sin_sq_add_cos_sq (p / 2)
    rw [show 2 * (p / 2) = p by ring] at h
    nlinarith
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  have := Real.sin_sq_add_cos_sq p
  have hs : Real.sin p = 2 * Real.sin (p / 2) * Real.cos (p / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  nlinarith [Real.sin_sq_add_cos_sq (p / 2)]

theorem sin_half_sq_eq_zero_iff (p : ℝ) : Real.sin (p / 2) ^ 2 = 0 ↔ ∃ m : ℤ, p = 2 * Real.pi * m := by
  rw [sq_eq_zero_iff, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩

/-- spectral factor over directions -/
def kappa {D : ℕ} (β : ℝ) (p : Fin D → ℝ) : ℝ := (β / 3) * ∑ μ, 4 * Real.sin (p μ / 2) ^ 2

theorem kappa_nonneg {D : ℕ} {β : ℝ} (hβ : 0 ≤ β) (p : Fin D → ℝ) : 0 ≤ kappa β p :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun μ _ => by positivity)

/-- flat-Cartan spectral upper bound `κ ≤ 4Dβ/3` (a bound for the spectrum at a flat uniform Cartan
configuration only; NOT the global Hessian bound `M₂ ≤ 8β(D−1)/3` of the frozen text, which is not derived here) -/
theorem kappa_le {D : ℕ} {β : ℝ} (hβ : 0 ≤ β) (p : Fin D → ℝ) : kappa β p ≤ (β / 3) * (4 * D) := by
  unfold kappa
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ μ, 4 * Real.sin (p μ / 2) ^ 2 ≤ ∑ _μ : Fin D, (4 : ℝ) := by
        apply Finset.sum_le_sum; intro μ _
        nlinarith [Real.sin_sq_add_cos_sq (p μ / 2), sq_nonneg (Real.cos (p μ / 2))]
    _ = 4 * D := by simp [mul_comm]

/-- zero mode: `κ = 0` iff every wavenumber lies in `2πℤ` (for `β > 0`) -/
theorem kappa_eq_zero_iff {D : ℕ} {β : ℝ} (hβ : 0 < β) (p : Fin D → ℝ) :
    kappa β p = 0 ↔ ∀ μ, ∃ m : ℤ, p μ = 2 * Real.pi * m := by
  unfold kappa
  rw [mul_eq_zero, or_iff_right (by positivity)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => by positivity)]
  refine forall_congr' fun μ => ?_
  refine imp_iff_right (Finset.mem_univ μ) |>.trans ?_
  rw [show 4 * Real.sin (p μ / 2) ^ 2 = 0 ↔ Real.sin (p μ / 2) ^ 2 = 0 by
    constructor <;> intro h <;> linarith]
  exact sin_half_sq_eq_zero_iff (p μ)

/-! ## covariant wavenumber, root phase shift, regularity -/
/-- `p = (2π n + a)/L` with `a = α(ξ_μ)` -/
def wavenum (L : ℕ) (n : ℤ) (a : ℝ) : ℝ := (2 * Real.pi * n + a) / L

/-- a zero wavenumber forces the root phase to be in `2πℤ` -/
theorem phase_of_zero {L : ℕ} (hL : 0 < L) {n : ℤ} {a : ℝ} (h : ∃ m : ℤ, wavenum L n a = 2 * Real.pi * m) :
    ∃ k : ℤ, a = 2 * Real.pi * k := by
  obtain ⟨m, hm⟩ := h
  unfold wavenum at hm
  have hL' : (L : ℝ) ≠ 0 := by positivity
  refine ⟨(L : ℤ) * m - n, ?_⟩
  field_simp at hm
  push_cast
  linarith

/-- integer condition: for `a = 2π m₀`, `p ∈ 2πℤ ⇔ L ∣ n + m₀` (so the null mode is `n ≡ −m₀ (mod L)`,
NOT `n = 0` in general) -/
theorem zero_mode_iff {L : ℕ} (hL : 0 < L) (n m0 : ℤ) :
    (∃ m : ℤ, wavenum L n (2 * Real.pi * m0) = 2 * Real.pi * m) ↔ (L : ℤ) ∣ n + m0 := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    unfold wavenum at hm
    field_simp at hm
    refine ⟨m, ?_⟩
    have : (n : ℝ) + m0 = L * m := by
      have : 2 * Real.pi * ((n : ℝ) + m0) = 2 * Real.pi * (L * m) := by rw [hm]
      exact mul_left_cancel₀ (by positivity) this
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    unfold wavenum
    field_simp
    have : ((n : ℝ) + m0) = L * m := by exact_mod_cast hm
    nlinarith [this]

/-- joint regularity: for a root with some direction `μ` with `a_μ ∉ 2πℤ`, NO mode `n` is a zero mode
(`κ > 0` for every `n`); `a : Fin D → ℝ` are the phases `α(ξ_μ)` -/
theorem joint_regular_no_zero_mode {D : ℕ} {β : ℝ} (hβ : 0 < β) (L : Fin D → ℕ) (hL : ∀ μ, 0 < L μ)
    (a : Fin D → ℝ) (hreg : ∃ μ, ¬ ∃ k : ℤ, a μ = 2 * Real.pi * k) (n : Fin D → ℤ) :
    0 < kappa β (fun μ => wavenum (L μ) (n μ) (a μ)) := by
  rcases (kappa_nonneg hβ.le (fun μ => wavenum (L μ) (n μ) (a μ))).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨μ, hμ⟩ := hreg
    exact hμ (phase_of_zero (hL μ) (((kappa_eq_zero_iff hβ _).1 h.symm) μ))

/-- individual regularity in each direction is NOT needed: if one direction is regular, `κ>0` even when others
are singular (the same statement; recorded as the explicit case `a 0 ∈ 2πℤ`, `a 1 ∉ 2πℤ`). -/
theorem one_direction_suffices {β : ℝ} (hβ : 0 < β) (p0 p1 : ℝ) (h1 : ¬ ∃ m : ℤ, p1 = 2 * Real.pi * m) :
    0 < kappa β ![p0, p1] := by
  rcases (kappa_nonneg hβ.le ![p0, p1]).lt_or_eq with h | h
  · exact h
  · exfalso
    have := ((kappa_eq_zero_iff hβ _).1 h.symm) 1
    simpa using h1 this

/-! ## the `4×4` polarisation block (Lagrange identity): eigenvalues `{0, |d|², |d|², |d|²}` -/
section Block
variable {n : ℕ}

theorem lagrange_identity (d a : Fin n → ℝ) :
    ∑ μ, ∑ ν, (d μ * a ν - d ν * a μ) ^ 2
      = 2 * ((∑ μ, d μ ^ 2) * (∑ μ, a μ ^ 2) - (∑ μ, d μ * a μ) ^ 2) := by
  have h1 : ∀ μ ν, (d μ * a ν - d ν * a μ) ^ 2
      = d μ ^ 2 * a ν ^ 2 + d ν ^ 2 * a μ ^ 2 - 2 * (d μ * a μ) * (d ν * a ν) := by intro μ ν; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ]
  rw [sq]; ring

/-- the block `M x = |d|² x − ⟨d,x⟩ d` -/
def blockM (d x : Fin n → ℝ) : Fin n → ℝ := fun μ => (∑ ν, d ν ^ 2) * x μ - (∑ ν, d ν * x ν) * d μ

theorem blockM_d (d : Fin n → ℝ) : blockM d d = 0 := by
  funext μ; simp [blockM, sq]; try ring

theorem blockM_perp (d x : Fin n → ℝ) (h : ∑ ν, d ν * x ν = 0) : blockM d x = fun μ => (∑ ν, d ν ^ 2) * x μ := by
  funext μ; simp [blockM, h]

end Block

/-! ## dimension bookkeeping (arithmetic of the frozen formulas; NOT a proof of the lattice kernel) -/
theorem kernel_count_regular (N : ℕ) : 6 * N + 2 * (N - 1) + 8 = 8 * N + 6 ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  · left; omega

theorem kernel_count_singular (N s : ℕ) (hN : 0 < N) : 6 * N + 2 * (N - 1) + 8 + 3 * s = 8 * N + 6 + 3 * s := by
  omega

/-- numeric consistency with the recorded `L = 3` values (arithmetic only, not a verification of the Hessian) -/
theorem L3_numbers : (3 : ℕ) ^ 4 = 81 ∧ 32 * 81 = 2592 ∧ 8 * 81 + 6 = 654 ∧ 8 * 81 + 6 + 3 * 2 = 660 := by
  norm_num

/-- flat complex: `d ∘ D = 0` gives `range D ≤ ker d` hence `rank D ≤ dim ker d` -/
theorem finrank_range_le_ker {G X Y : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ X] (D : G →ₗ[ℝ] X) (d : X →ₗ[ℝ] Y)
    (h : d ∘ₗ D = 0) : Module.finrank ℝ (LinearMap.range D) ≤ Module.finrank ℝ (LinearMap.ker d) := by
  apply Submodule.finrank_mono
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  have := LinearMap.congr_fun h g
  simpa using this

/-- INCLUSION + DIMENSION ⇒ EQUALITY (the dimension count alone is not enough: the inclusion is required) -/
theorem tangent_eq_ker {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (S K : Submodule ℝ X) (hle : S ≤ K) (hdim : Module.finrank ℝ S = Module.finrank ℝ K) : S = K :=
  Submodule.eq_of_le_of_finrank_eq hle hdim

/-- a curve of flat configurations has its tangent in the Hessian kernel: if the plaquette potential
vanishes identically along `ε ↦ e^{εX}U` and its second variation is `(β/3)Σ‖Y_pX‖²`, then `Y_p X = 0` -/
theorem flat_direction_in_ker {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    {P : Type*} [Fintype P] {β : ℝ} (hβ : 0 < β) (Yx : P → 𝔤) (V V' : ℝ → ℝ)
    (hV : ∀ ε, HasDerivAt V (V' ε) ε) (hV2 : HasDerivAt V' ((β / 3) * ∑ p, ‖Yx p‖ ^ 2) 0)
    (hflat : ∀ ε, V ε = 0) : ∀ p, Yx p = 0 := by
  have h1 : ∀ ε, V' ε = 0 := by
    intro ε
    have hc : V = fun _ => 0 := funext hflat
    have := hV ε
    rw [hc] at this
    exact (hasDerivAt_const ε (0 : ℝ)).unique this |>.symm
  have h2 : V' = fun _ => 0 := funext h1
  rw [h2] at hV2
  have h3 : (β / 3) * ∑ p, ‖Yx p‖ ^ 2 = 0 := ((hasDerivAt_const (0:ℝ) (0 : ℝ)).unique hV2).symm
  have h4 : ∑ p, ‖Yx p‖ ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  intro p
  have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg ‖Yx p‖).1 h4 p (Finset.mem_univ p)
  exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)

/-- transversal positivity (FV-006 slot): if `T = ker Hess` then `Hess ≥ c > 0` on `Tᗮ` -/
theorem transversal_positive {𝒳 𝔤 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℝ 𝒳] [FiniteDimensional ℝ 𝒳]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {P : Type*} [Fintype P]
    {β : ℝ} (hβ : 0 < β) (Y : P → 𝒳 →ₗ[ℝ] 𝔤) (T : Submodule ℝ 𝒳) (hT : T = LinearMap.ker (Hess β Y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ X ∈ Tᗮ, c * ‖X‖ ^ 2 ≤ ⟪X, Hess β Y X⟫_ℝ := by
  subst hT; exact Hess_gap hβ Y

end
end FV005
