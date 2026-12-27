import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Perm

/-!
# FV-005, Task 1: covariant shift, covariant difference, adjoint, Gauss operator, flat complex

ABSTRACT layer (no SU(3)): a finite set of sites `Λ`, directions `ι`, shifts `σ μ : Λ ≃ Λ`,
and per-site per-direction isometries `Ad μ x : 𝔤 ≃ₗᵢ 𝔤` (the adjoint action of the link `U_μ(x)`).
Types kept apart: `Λ → 𝔤` = site field; `ι → Λ → 𝔤` = link (1-form) field; plaquette fields are
`ι → ι → Λ → 𝔤`.  Convention (frozen proof of G3): links are perturbed `U ↦ e^{X}U` and
`T_μ f(x) = Ad_{U_μ(x)} f(x+μ̂)`.
-/
namespace FV005
open Finset

noncomputable section
variable {Λ ι 𝔤 : Type*} [Fintype Λ] [Fintype ι]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

/-- lattice `L²` inner product of site fields -/
def ip (f g : Λ → 𝔤) : ℝ := ∑ x, inner ℝ (f x) (g x)

theorem ip_comm (f g : Λ → 𝔤) : ip f g = ip g f := by
  unfold ip; exact Finset.sum_congr rfl fun x _ => real_inner_comm _ _

theorem ip_self_nonneg (f : Λ → 𝔤) : 0 ≤ ip f f :=
  Finset.sum_nonneg fun x _ => real_inner_self_nonneg

theorem ip_self_eq_zero {f : Λ → 𝔤} (h : ip f f = 0) : f = 0 := by
  unfold ip at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => (real_inner_self_nonneg : 0 ≤ inner ℝ (f x) (f x))).1 h
  funext x
  exact inner_self_eq_zero.1 (this x (Finset.mem_univ x))

theorem ip_add_left (f g h : Λ → 𝔤) : ip (f + g) h = ip f h + ip g h := by
  unfold ip; simp [inner_add_left, Finset.sum_add_distrib]

theorem ip_sub_left (f g h : Λ → 𝔤) : ip (f - g) h = ip f h - ip g h := by
  unfold ip; simp [inner_sub_left, Finset.sum_sub_distrib]

theorem ip_sub_right (f g h : Λ → 𝔤) : ip f (g - h) = ip f g - ip f h := by
  rw [ip_comm, ip_sub_left, ip_comm g, ip_comm h]

theorem ip_neg_right (f g : Λ → 𝔤) : ip f (-g) = - ip f g := by
  unfold ip; simp [Finset.sum_neg_distrib]

variable (σ : ι → Equiv.Perm Λ) (Ad : ι → Λ → 𝔤 ≃ₗᵢ[ℝ] 𝔤)

/-- covariant shift `T_μ f (x) = Ad_{μ,x} f(σ_μ x)` -/
def Tsh (μ : ι) (f : Λ → 𝔤) : Λ → 𝔤 := fun x => Ad μ x (f (σ μ x))

theorem Tsh_sub (μ : ι) (f g : Λ → 𝔤) : Tsh σ Ad μ (f - g) = Tsh σ Ad μ f - Tsh σ Ad μ g := by
  funext x; simp [Tsh]

/-- its inverse `T_μ⁻¹ g (y) = Ad_{μ,σ⁻¹y}⁻¹ g(σ⁻¹ y)` -/
def Tinv (μ : ι) (g : Λ → 𝔤) : Λ → 𝔤 := fun y => (Ad μ ((σ μ).symm y)).symm (g ((σ μ).symm y))

theorem Tsh_Tinv (μ : ι) (g : Λ → 𝔤) : Tsh σ Ad μ (Tinv σ Ad μ g) = g := by
  funext x; simp [Tsh, Tinv]

theorem Tinv_Tsh (μ : ι) (f : Λ → 𝔤) : Tinv σ Ad μ (Tsh σ Ad μ f) = f := by
  funext y; simp [Tsh, Tinv]

/-- the covariant shift is an isometry of the lattice `L²` inner product -/
theorem ip_Tsh (μ : ι) (f g : Λ → 𝔤) : ip (Tsh σ Ad μ f) (Tsh σ Ad μ g) = ip f g := by
  unfold ip Tsh
  simp only [LinearIsometryEquiv.inner_map_map]
  exact Equiv.sum_comp (σ μ) (fun y => inner ℝ (f y) (g y))

/-- adjoint relation: `⟨T f, g⟩ = ⟨f, T⁻¹ g⟩` -/
theorem ip_Tsh_left (μ : ι) (f g : Λ → 𝔤) : ip (Tsh σ Ad μ f) g = ip f (Tinv σ Ad μ g) := by
  have := ip_Tsh σ Ad μ f (Tinv σ Ad μ g)
  rwa [Tsh_Tinv] at this

/-- covariant difference `D_μ = T_μ − I` and its adjoint `D*_μ = T_μ⁻¹ − I` -/
def Dcov (μ : ι) (f : Λ → 𝔤) : Λ → 𝔤 := Tsh σ Ad μ f - f
def Dadj (μ : ι) (g : Λ → 𝔤) : Λ → 𝔤 := Tinv σ Ad μ g - g

theorem ip_Dcov (μ : ι) (f g : Λ → 𝔤) : ip (Dcov σ Ad μ f) g = ip f (Dadj σ Ad μ g) := by
  unfold Dcov Dadj
  rw [ip_sub_left, ip_sub_right, ip_Tsh_left]

/-- Gauss operator `G(P) = −Σ_μ D*_μ P_μ` on link fields -/
def Gauss (P : ι → Λ → 𝔤) : Λ → 𝔤 := -∑ μ, Dadj σ Ad μ (P μ)

/-- Gauss/gauge duality: `Σ_μ ⟨D_μ f, P_μ⟩ = −⟨f, G P⟩` -/
theorem sum_ip_Dcov (f : Λ → 𝔤) (P : ι → Λ → 𝔤) :
    ∑ μ, ip (Dcov σ Ad μ f) (P μ) = - ip f (Gauss σ Ad P) := by
  simp only [ip_Dcov]
  unfold Gauss ip
  simp [Finset.sum_neg_distrib, Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset Λ)),
    inner_sum]

/-- a link field is orthogonal to all gauge directions `{D f}` iff it satisfies the Gauss law `G P = 0` -/
theorem gauss_iff_orth_gauge (P : ι → Λ → 𝔤) :
    Gauss σ Ad P = 0 ↔ ∀ f : Λ → 𝔤, ∑ μ, ip (Dcov σ Ad μ f) (P μ) = 0 := by
  constructor
  · intro h f; rw [sum_ip_Dcov, h]; simp [ip]
  · intro h
    have := h (Gauss σ Ad P)
    rw [sum_ip_Dcov] at this
    exact ip_self_eq_zero (by linarith)

/-! ### covariant curl and the complex property under FLATNESS (hypothesis) -/
/-- covariant curl of a link field -/
def curl (X : ι → Λ → 𝔤) (μ ν : ι) : Λ → 𝔤 := Dcov σ Ad μ (X ν) - Dcov σ Ad ν (X μ)

/-- `d ∘ D = 0` provided the covariant shifts commute (flatness; NOT true for a general connection) -/
theorem curl_grad (hflat : ∀ μ ν f, Tsh σ Ad μ (Tsh σ Ad ν f) = Tsh σ Ad ν (Tsh σ Ad μ f))
    (f : Λ → 𝔤) (μ ν : ι) : curl σ Ad (fun ρ => Dcov σ Ad ρ f) μ ν = 0 := by
  unfold curl Dcov
  simp only [Tsh_sub]
  rw [hflat μ ν f]
  abel

end
end FV005

namespace FV005
/-! ### Flatness from holonomy (group level): the plaquette relation makes the covariant shifts commute -/
section Flat
variable {Λ ι 𝔤 G : Type*} [Fintype Λ] [Fintype ι]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [Group G]

/-- if `Ad_{μ,x} = ρ(U_{μ,x})` for a group homomorphism `ρ`, the shifts commute and the plaquette
relation `U_μ(x)U_ν(x+μ) = U_ν(x)U_μ(x+ν)` holds, then `T_μ T_ν = T_ν T_μ` (FLAT background only) -/
theorem Tsh_comm_of_flat (σ : ι → Equiv.Perm Λ) (Ad : ι → Λ → 𝔤 ≃ₗᵢ[ℝ] 𝔤) (ρ : G →* (𝔤 ≃ₗᵢ[ℝ] 𝔤))
    (U : ι → Λ → G) (hAd : ∀ μ x, Ad μ x = ρ (U μ x))
    (hσ : ∀ μ ν x, σ μ (σ ν x) = σ ν (σ μ x))
    (hflat : ∀ μ ν x, U μ x * U ν (σ μ x) = U ν x * U μ (σ ν x)) (μ ν : ι) (f : Λ → 𝔤) :
    Tsh σ Ad μ (Tsh σ Ad ν f) = Tsh σ Ad ν (Tsh σ Ad μ f) := by
  funext x
  simp only [Tsh, hAd]
  rw [hσ μ ν x]
  have := congrArg (fun g => ρ g (f (σ ν (σ μ x)))) (hflat μ ν x)
  simpa [map_mul] using this

end Flat
end FV005
