import FV003.FlatODE
import FV002.R2Theorem

/-!
# FV-003, Task 3: flat-sector lattice dynamics → scalar displacement factor `F` → FV-002

Continuous damping `γ ≥ 0`.  `Γ = Gam γ`, `P(t) = e^{-Γ}P₀`, `F(t) = ∫₀ᵗ e^{-Γ}`,
`U(t) = exp(F(t)P₀)U₀`.  Scalar `F_∞` = `FV002.fFlat γ` (internal-time clock: `s = e^{-2Γ}` is the
R2 state; this module does NOT identify it with any other internal time variable `τ`).
Scalar reachability (`FV002.Reach`) is NOT geometric reachability: see `exp_not_injective_example`.
-/
namespace FV003
open MeasureTheory Set Filter Topology intervalIntegral NormedSpace FV002

noncomputable section

section Scalar
variable {γ : ℝ → ℝ}

theorem hasDerivAt_Gam (hγ : Continuous γ) (t : ℝ) : HasDerivAt (Gam γ) (γ t) t :=
  (hγ.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem Gam_nonneg (hγ : Continuous γ) (h0 : ∀ t, 0 ≤ γ t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Gam γ t :=
  intervalIntegral.integral_nonneg ht (fun u _ => h0 u)

/-- momentum solution `P(t) = e^{-Γ(t)} P₀` solves `Ṗ = -γ P` -/
theorem momentum_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hγ : Continuous γ)
    (P0 : E) (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-Gam γ s) • P0) ((-γ t) • (Real.exp (-Gam γ t) • P0)) t := by
  have h1 : HasDerivAt (fun s => Real.exp (-Gam γ s)) (Real.exp (-Gam γ t) * (-γ t)) t :=
    (hasDerivAt_Gam hγ t).neg.exp
  have := h1.smul_const P0
  convert this using 1
  rw [smul_smul]; congr 1; ring

/-- the displacement `F(t) = ∫₀ᵗ e^{-Γ}` -/
def Fdisp (γ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, Real.exp (-Gam γ u)

theorem Gam_continuous (hγ : Continuous γ) : Continuous (Gam γ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Gam hγ t).continuousAt

theorem hasDerivAt_Fdisp (hγ : Continuous γ) (t : ℝ) :
    HasDerivAt (Fdisp γ) (Real.exp (-Gam γ t)) t := by
  have hc : Continuous (fun u => Real.exp (-Gam γ u)) :=
    Real.continuous_exp.comp (Gam_continuous hγ).neg
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem Fdisp_zero (γ : ℝ → ℝ) : Fdisp γ 0 = 0 := by simp [Fdisp]

/-- kinetic energy `K(t) = K₀ e^{-2Γ}` (inherited FV-002 `kinetic_eq`) and the power cap equivalence -/
theorem kinetic_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P0 : E) (t : ℝ) :
    (1 / 2 : ℝ) * ‖Real.exp (-Gam γ t) • P0‖ ^ 2 = sOf γ t * ((1 / 2) * ‖P0‖ ^ 2) :=
  kinetic_eq P0 (Gam γ t)

/-- dissipated power `2 γ K ≤ P_cap` is exactly the FV-002 cap `γ s ≤ c/2`, `c = P_cap/K₀` -/
theorem power_cap_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P0 : E)
    (hK : 0 < (1 / 2 : ℝ) * ‖P0‖ ^ 2) (Pcap : ℝ) (t : ℝ) :
    2 * γ t * ((1 / 2 : ℝ) * ‖Real.exp (-Gam γ t) • P0‖ ^ 2) ≤ Pcap
      ↔ γ t * sOf γ t ≤ (Pcap / ((1 / 2 : ℝ) * ‖P0‖ ^ 2)) / 2 := by
  rw [kinetic_flat, ← power_cap_iff hK]
  constructor <;> intro h <;> nlinarith

end Scalar

section Link
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
variable {γ : ℝ → ℝ}

/-- link solution: `U(t) = exp(F(t)P₀)U₀` is the unique solution of `U̇ = P(t)U` on `[0,b]` -/
theorem flat_link_unique (hγ : Continuous γ) (h0 : ∀ t, 0 ≤ γ t) (P0 U0 : 𝔸) {b : ℝ} (hb : 0 ≤ b)
    {U : ℝ → 𝔸} (hUc : ContinuousOn U (Icc 0 b))
    (hU : ∀ t ∈ Ico 0 b, HasDerivWithinAt U (Real.exp (-Gam γ t) • P0 * U t) (Ici t) t)
    (hU0 : U 0 = U0) :
    EqOn U (fun t => exp (Fdisp γ t • P0) * U0) (Icc 0 b) := by
  refine flat_ode_unique (g := fun t => Real.exp (-Gam γ t)) (F := Fdisp γ) P0 U0 ?_
    (fun t _ => hasDerivAt_Fdisp hγ t) (fun t _ => (hasDerivAt_Fdisp hγ t).continuousAt.continuousWithinAt)
    (Fdisp_zero γ) hUc hU hU0
  intro t ht
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [Gam_nonneg hγ h0 ht.1])

/-- the exponential solves the ODE (existence half) -/
theorem flat_link_solves (hγ : Continuous γ) (P0 U0 : 𝔸) (t : ℝ) :
    HasDerivAt (fun s => exp (Fdisp γ s • P0) * U0)
      (Real.exp (-Gam γ t) • P0 * (exp (Fdisp γ t • P0) * U0)) t :=
  hasDerivAt_expF P0 U0 (hasDerivAt_Fdisp hγ t)

/-- terminal link `U_∞ = exp(F_∞ P₀) U₀` when the displacement converges (finite `F_∞`) -/
theorem terminal_link_flat (P0 U0 : 𝔸) {Finf : ℝ} (h : Tendsto (Fdisp γ) atTop (𝓝 Finf)) :
    Tendsto (fun t => exp (Fdisp γ t • P0) * U0) atTop (𝓝 (exp (Finf • P0) * U0)) :=
  ((NormedSpace.exp_continuous.tendsto _).comp (h.smul_const P0)).mul_const U0

/-- the scalar limit is exactly the FV-002 `fFlat` when `√s` is integrable -/
theorem Fdisp_tendsto_fFlat (hint : IntegrableOn (fun t => Real.sqrt (sOf γ t)) (Ioi 0)) :
    Tendsto (Fdisp γ) atTop (𝓝 (fFlat γ)) := by
  have := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine this.congr (fun t => ?_)
  unfold Fdisp
  simp only [sqrt_sOf, id]

/-- **lattice dynamics → scalar R2**: for an admissible continuous control with integrable `√s`,
the lattice terminal link is `exp(fFlat γ · P₀) U₀` with `fFlat γ ∈ Reach` and `fFlat γ ≤ 1/γmin`. -/
theorem lattice_to_R2 {c γmin : ℝ} {ub : Option ℝ} (hc : 0 < c) (hγm : 0 < γmin)
    (hmin : γmin ≤ c / 2) (hA : Adm c γmin ub γ) (hint : IntegrableOn (fun t => Real.sqrt (sOf γ t)) (Ioi 0))
    (P0 U0 : 𝔸) :
    Tendsto (fun t => exp (Fdisp γ t • P0) * U0) atTop (𝓝 (exp (fFlat γ • P0) * U0))
      ∧ fFlat γ ∈ Reach c γmin ub ∧ fFlat γ ≤ 1 / γmin :=
  ⟨terminal_link_flat P0 U0 (Fdisp_tendsto_fFlat hint), ⟨γ, hA, rfl⟩, fFlat_le_max hA hγm⟩

end Link

/-- scalar reachability is not geometric reachability: `F ↦ exp(F P₀) U₀` is not injective
(`𝔸 = ℂ`, `P₀ = i`: `F = 0` and `F = 2π` give the same terminal link). -/
theorem exp_not_injective_example :
    ∃ F₁ F₂ : ℝ, F₁ ≠ F₂ ∧ NormedSpace.exp ((F₁ : ℝ) • Complex.I) = NormedSpace.exp ((F₂ : ℝ) • Complex.I) := by
  refine ⟨0, 2 * Real.pi, by positivity, ?_⟩
  simp only [zero_smul]
  rw [NormedSpace.exp_zero, ← Complex.exp_eq_exp_ℂ]
  have : ((2 * Real.pi : ℝ) • Complex.I) = 2 * Real.pi * Complex.I := by
    simp [Complex.real_smul]
  rw [this]
  have := Complex.exp_two_pi_mul_I
  rw [show (2 * ↑Real.pi * Complex.I : ℂ) = 2 * ↑Real.pi * Complex.I from rfl]
  exact this.symm

end
end FV003
