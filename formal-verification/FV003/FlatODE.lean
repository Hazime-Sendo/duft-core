import FV001.TwoKickExp
import FV001.TwoKick
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# FV-003, Task 1 (part 1): the flat-sector ODE `U̇ = g(t) P U` and its unique solution

In a complete normed algebra `𝔸` over ℝ (3×3 complex matrices are an instance; SU(3)-specific
facts are in `SU3`):

* `flat_ode_unique`: if `F' = g` with `|g| ≤ 1` and `F(a)=0`, every continuous solution of
  `U̇ = g(t) P U` on `[a,b]` with `U(a)=U₀` equals `exp(F(t) P) U₀`.
  (uniqueness is Picard–Lindelöf/Grönwall from Mathlib; the closed form is verified by differentiation)
* `phaseF γ t = (1 - e^{-γ t})/γ`, the damped displacement; derivative `e^{-γ t}`; limit `1/γ`.
-/
namespace FV003
open NormedSpace Set Filter Topology

noncomputable section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- candidate solution `exp(F(t) P) U₀` has derivative `F'(t) P (exp(F P) U₀)` -/
theorem hasDerivAt_expF (P U0 : 𝔸) {F : ℝ → ℝ} {F' t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s => exp (F s • P) * U0) (F' • P * (exp (F t • P) * U0)) t := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) P (F t)).scomp t hF
  have h2 := h1.mul_const U0
  have e : F' • P * (exp (F t • P) * U0) = F' • (P * exp (F t • P)) * U0 := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc]
  rw [e]
  exact h2

/-- uniqueness of the flat-sector link evolution on `[a,b]` -/
theorem flat_ode_unique (P U0 : 𝔸) {g F : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Ico a b, |g t| ≤ 1)
    (hF : ∀ t ∈ Ico a b, HasDerivAt F (g t) t) (hFc : ContinuousOn F (Icc a b)) (hFa : F a = 0)
    {U : ℝ → 𝔸} (hUc : ContinuousOn U (Icc a b))
    (hU : ∀ t ∈ Ico a b, HasDerivWithinAt U (g t • P * U t) (Ici t) t) (hUa : U a = U0) :
    EqOn U (fun t => exp (F t • P) * U0) (Icc a b) := by
  have hv : ∀ t ∈ Ico a b, LipschitzOnWith ‖P‖₊ (fun V : 𝔸 => g t • P * V) univ := by
    intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro V W
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, smul_mul_assoc]
    calc ‖g t • (P * (V - W))‖ = |g t| * ‖P * (V - W)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (‖P‖ * ‖V - W‖) := by
          apply mul_le_mul (hg t ht) (norm_mul_le _ _) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have hcand_c : ContinuousOn (fun t => exp (F t • P) * U0) (Icc a b) := by
    apply ContinuousOn.mul _ continuousOn_const
    exact (NormedSpace.exp_continuous.comp_continuousOn (hFc.smul continuousOn_const))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t V => g t • P * V) (s := fun _ => univ)
    (K := ‖P‖₊) hv hUc hU (fun _ _ => trivial) hcand_c ?_ (fun _ _ => trivial) ?_
  · intro t ht
    exact (hasDerivAt_expF P U0 (hF t ht)).hasDerivWithinAt
  · simp [hUa, hFa]

/-- damped displacement `F(t) = (1 - e^{-γ t})/γ = ∫₀ᵗ e^{-γ s} ds` -/
def phaseF (γ t : ℝ) : ℝ := (1 - Real.exp (-γ * t)) / γ

theorem hasDerivAt_phaseF {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (phaseF γ) (Real.exp (-γ * t)) t := by
  unfold phaseF
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-γ * t)) (Real.exp (-γ * t) * (-γ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-γ)).exp
  have h2 := (h1.const_sub 1).div_const γ
  convert h2 using 1
  field_simp

theorem phaseF_zero (γ : ℝ) : phaseF γ 0 = 0 := by simp [phaseF]

theorem continuous_phaseF {γ : ℝ} (hγ : γ ≠ 0) : Continuous (phaseF γ) := by
  unfold phaseF; fun_prop

theorem tendsto_phaseF {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (phaseF γ) atTop (𝓝 (1 / γ)) := by
  unfold phaseF
  have h : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const γ
  simpa using this

theorem phaseF_nonneg_le {γ : ℝ} (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ phaseF γ t := by
  unfold phaseF
  apply div_nonneg _ hγ.le
  have : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  linarith

end
end FV003
