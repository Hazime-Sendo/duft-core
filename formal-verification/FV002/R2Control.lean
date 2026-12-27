import FV001.R2Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# FV-002, Task 1: dynamical foundation of R2 (manuscript chapter 16, Theorem 16.2)

Symbol audit (manuscript symbol -> Lean name):
* `c = P_cap/K₀` (chapter 16, inverse time)  -> `cCap`     (NOT the kick weight `cKick = e^{-γ t₂}` of chapter 12)
* `F = ∫₀^∞ √s dt`                              -> `fFlat`
* `Γ(t) = ∫₀^t γ`, `s = e^{-2Γ}`               -> `Gam`, `sOf`
* `γ_max = ∞` is NOT a real number: the upper bound is `ub : Option ℝ` (`none` = unconstrained).

Admissible control (manuscript: measurable, locally integrable, γ_min ≤ γ ≤ γ_max, 2γK ≤ P_cap).
Bounds and the cap are required almost everywhere on `(0,∞)` — this is WEAKER than "everywhere",
so the necessity theorems proved here cover the pointwise reading too; the controls constructed
later satisfy the bounds everywhere (see `Task 3`).
-/
namespace FV002
open MeasureTheory Set Real intervalIntegral Filter Topology

noncomputable section

/-- cumulative damping `Γ(t) = ∫₀^t γ` -/
def Gam (γ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, γ u
/-- state variable `s = e^{-2Γ}` (normalised kinetic energy `K/K₀`) -/
def sOf (γ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-2 * Gam γ t)
/-- terminal displacement factor `F = ∫₀^∞ √s dt` (Bochner integral over `(0,∞)`) -/
def fFlat (γ : ℝ → ℝ) : ℝ := ∫ t in Ioi (0:ℝ), Real.sqrt (sOf γ t)

/-- upper damping bound; `none` is the unconstrained case `γ_max = ∞` -/
def UpOK : Option ℝ → ℝ → Prop
  | none, _ => True
  | some g, x => x ≤ g

/-- admissible controls of R2 (a.e. bounds on `(0,∞)`) -/
structure Adm (cCap γmin : ℝ) (ub : Option ℝ) (γ : ℝ → ℝ) : Prop where
  meas : Measurable γ
  locInt : ∀ T : ℝ, IntegrableOn γ (Icc 0 T)
  lower : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), γmin ≤ γ t
  upper : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), UpOK ub (γ t)
  cap : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), γ t * sOf γ t ≤ cCap / 2

section Physics
/-- power constraint `2 K₀ γ s ≤ P_cap` is `γ s ≤ c/2` with `c = P_cap/K₀` (`K₀ > 0`). -/
theorem power_cap_iff {K0 Pcap g s : ℝ} (hK : 0 < K0) :
    2 * K0 * g * s ≤ Pcap ↔ g * s ≤ (Pcap / K0) / 2 := by
  rw [div_div, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- kinetic energy of `P(t) = e^{-Γ}P₀`: `K(t) = K₀ s(t)` -/
theorem kinetic_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P0 : E) (G : ℝ) :
    (1 / 2 : ℝ) * ‖Real.exp (-G) • P0‖ ^ 2 = Real.exp (-2 * G) * ((1 / 2) * ‖P0‖ ^ 2) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  simp; ring_nf

/-- `√s = e^{-Γ}` -/
theorem sqrt_sOf (γ : ℝ → ℝ) (t : ℝ) : Real.sqrt (sOf γ t) = Real.exp (-Gam γ t) := by
  have : sOf γ t = Real.exp (-Gam γ t) ^ 2 := by
    rw [sOf, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, Real.sqrt_sq (Real.exp_pos _).le]
end Physics

variable {cCap γmin : ℝ} {ub : Option ℝ} {γ : ℝ → ℝ}

section Basic
theorem Gam_zero (γ : ℝ → ℝ) : Gam γ 0 = 0 := by simp [Gam]
theorem sOf_zero (γ : ℝ → ℝ) : sOf γ 0 = 1 := by simp [sOf, Gam_zero]

theorem Adm.ii (hA : Adm cCap γmin ub γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable γ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (hA.locInt b).mono_set (Icc_subset_Icc ha le_rfl)

theorem Adm.ii0 (hA : Adm cCap γmin ub γ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable γ volume 0 t := hA.ii le_rfl ht

theorem ae_Ioc_of_Ioi {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), P t) {u v : ℝ}
    (hu : 0 ≤ u) : ∀ᵐ t ∂(volume.restrict (Ioc u v)), P t :=
  ae_restrict_of_ae_restrict_of_subset (fun x hx => lt_of_le_of_lt hu hx.1) h

/-- increments of `Γ` -/
theorem Gam_sub (hA : Adm cCap γmin ub γ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    Gam γ t - Gam γ u = ∫ v in u..t, γ v := by
  unfold Gam
  exact integral_interval_sub_left (hA.ii0 (hu.trans hut)) (hA.ii0 hu)

/-- lower damping bound integrates: `γ_min (t-u) ≤ Γ(t) - Γ(u)` -/
theorem Gam_lower (hA : Adm cCap γmin ub γ) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    γmin * (t - u) ≤ Gam γ t - Gam γ u := by
  rw [Gam_sub hA hu hut, integral_of_le hut]
  have h1 : IntegrableOn γ (Ioc u t) := (hA.ii hu hut).1
  have := setIntegral_mono_ae_restrict (μ := volume) (s := Ioc u t)
    (f := fun _ => γmin) (g := γ) (integrableOn_const (by simp)) h1 (ae_Ioc_of_Ioi hA.lower hu)
  simpa [Measure.real, mul_comm, ENNReal.toReal_ofReal (sub_nonneg.mpr hut)] using this

/-- upper damping bound integrates: `Γ(t) - Γ(u) ≤ g (t-u)` -/
theorem Gam_upper (hA : Adm cCap γmin ub γ) {g : ℝ} (hg : ub = some g) {u t : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ t) : Gam γ t - Gam γ u ≤ g * (t - u) := by
  rw [Gam_sub hA hu hut, integral_of_le hut]
  have h1 : IntegrableOn γ (Ioc u t) := (hA.ii hu hut).1
  have hup := ae_Ioc_of_Ioi (v := t) hA.upper hu
  have := setIntegral_mono_ae_restrict (μ := volume) (s := Ioc u t)
    (f := γ) (g := fun _ => g) h1 (integrableOn_const (by simp))
    (by filter_upwards [hup] with x hx; simpa [UpOK, hg] using hx)
  simpa [Measure.real, mul_comm, ENNReal.toReal_ofReal (sub_nonneg.mpr hut)] using this

theorem Gam_nonneg (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Gam γ t := by
  have := Gam_lower hA le_rfl ht
  simp [Gam_zero] at this; nlinarith

theorem sOf_pos (γ : ℝ → ℝ) (t : ℝ) : 0 < sOf γ t := Real.exp_pos _

theorem sOf_le_one (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {t : ℝ} (ht : 0 ≤ t) :
    sOf γ t ≤ 1 := by
  unfold sOf; rw [Real.exp_le_one_iff]; have := Gam_nonneg hA hγ ht; linarith

theorem sOf_le_exp (hA : Adm cCap γmin ub γ) {t : ℝ} (ht : 0 ≤ t) :
    sOf γ t ≤ Real.exp (-2 * γmin * t) := by
  unfold sOf; apply Real.exp_le_exp.mpr
  have := Gam_lower hA le_rfl ht; simp [Gam_zero] at this; nlinarith

theorem sOf_antitone (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) {u t : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ t) : sOf γ t ≤ sOf γ u := by
  unfold sOf; apply Real.exp_le_exp.mpr
  have := Gam_lower hA hu hut; nlinarith

theorem continuousOn_Gam (hA : Adm cCap γmin ub γ) (T : ℝ) :
    ContinuousOn (Gam γ) (Icc 0 T) := by
  rcases le_or_gt 0 T with hT | hT
  · have := continuousOn_primitive_interval (a := 0) (b := T) (f := γ) (μ := volume)
      (by rw [uIcc_of_le hT]; exact hA.locInt T)
    rwa [uIcc_of_le hT] at this
  · simp [Icc_eq_empty_of_lt hT]

theorem continuousOn_sOf (hA : Adm cCap γmin ub γ) (T : ℝ) :
    ContinuousOn (sOf γ) (Icc 0 T) := by
  unfold sOf; exact (continuousOn_Gam hA T).const_mul (-2) |>.rexp

theorem aestronglyMeasurable_sqrt_sOf (hA : Adm cCap γmin ub γ) :
    AEStronglyMeasurable (fun t => Real.sqrt (sOf γ t)) (volume.restrict (Ioi 0)) := by
  have : ContinuousOn (fun t => Real.sqrt (sOf γ t)) (Ioi (0:ℝ)) := by
    intro t ht
    have h1 : ContinuousAt (sOf γ) t :=
      (continuousOn_sOf hA (t + 1)).continuousAt (Icc_mem_nhds ht (by linarith))
    exact (h1.sqrt).continuousWithinAt
  exact this.aestronglyMeasurable measurableSet_Ioi

/-- `√s` is integrable on `(0,∞)`: the integral `F` converges. -/
theorem integrableOn_sqrt_sOf (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) :
    IntegrableOn (fun t => Real.sqrt (sOf γ t)) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-γmin * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine Integrable.mono' hexp (aestronglyMeasurable_sqrt_sOf hA) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), sqrt_sOf]
  apply Real.exp_le_exp.mpr
  have := Gam_lower hA le_rfl ht0; simp [Gam_zero] at this; nlinarith

theorem fFlat_pos (hA : Adm cCap γmin ub γ) (hγ : 0 < γmin) : 0 < fFlat γ := by
  unfold fFlat
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_sqrt_sOf hA hγ) |>.mpr ?_
  · exact Filter.Eventually.of_forall (fun t => Real.sqrt_nonneg _)
  · have : Function.support (fun t => Real.sqrt (sOf γ t)) = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (Real.sqrt_pos.mpr (sOf_pos γ t)).ne'
    rw [this]; simp

end Basic
end
end FV002
