import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# FV-004, Task 2A: Taylor remainder along a segment (reusable for FV-005/006)

* `taylor2_scalar_line`: `g' (0)=0`, `‖g''‖ ≤ C` on `[0,1]` ⇒ `‖g 1 - g 0‖ ≤ C/2`
  (two applications of the mean-value "fencing" theorem; keeps the sharp constant `1/2`).
* `taylor2_along_segment`: for `f` of class `C²` near the segment `H + sQ`, `s∈[0,1]`, with
  `‖f'(H)Q‖ = 0` at `s = 0` and `‖D²f(p)[Q,Q]‖ ≤ M ‖Q‖²` on the segment:
  `‖f(H+Q) - f(H)‖ ≤ ½ M ‖Q‖²`.
-/
namespace FV004
open Set

section Scalar
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem taylor2_scalar_line {g g' g'' : ℝ → F} {C : ℝ}
    (hg : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt g' (g'' s) s)
    (h0 : g' 0 = 0) (hC : ∀ s ∈ Icc (0:ℝ) 1, ‖g'' s‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C / 2 := by
  -- first step: ‖g' s‖ ≤ C s
  have step1 : ∀ ⦃s⦄, s ∈ Icc (0:ℝ) 1 → ‖g' s‖ ≤ C * s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g') (f' := g'') (a := 0) (b := 1)
      (B := fun s => C * s) (B' := fun _ => C) ?_ ?_ ?_ ?_ ?_
    · exact fun s hs => (hg' s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg' s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
    · simp [h0]
    · intro s; simpa using (hasDerivAt_id s).const_mul C
    · exact fun s hs => hC s ⟨hs.1, hs.2.le⟩
  -- second step on h(s) = g s - g 0
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => g s - g 0) (f' := g') (a := 0) (b := 1)
    (B := fun s => C / 2 * (s * s)) (B' := fun s => C * s)
    (fun s hs => ((hg s hs).sub_const (g 0)).continuousAt.continuousWithinAt)
    (fun s hs => ((hg s ⟨hs.1, hs.2.le⟩).sub_const (g 0)).hasDerivWithinAt)
    (by simp)
    (fun s => by
      have := (((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (C / 2))
      exact this.congr_deriv (by simp [id]; ring))
    (fun s hs => step1 ⟨hs.1, hs.2.le⟩)
    (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using this

end Scalar

section Segment
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- second-order Taylor bound with sharp constant `1/2` along the segment `H + sQ` -/
theorem taylor2_along_segment {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {H Q : E} {M : ℝ}
    (hseg : ∀ s ∈ Icc (0:ℝ) 1, H + s • Q ∈ U)
    (h0 : fderiv ℝ f H Q = 0)
    (hM : ∀ s ∈ Icc (0:ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (H + s • Q) Q Q‖ ≤ M) :
    ‖f (H + Q) - f H‖ ≤ M / 2 := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => H + s • Q) Q s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const Q).const_add H
  have hcd : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 f (H + s • Q) := fun s hs =>
    hf.contDiffAt (hU.mem_nhds (hseg s hs))
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => f (H + s • Q)) (fderiv ℝ f (H + s • Q) Q) s := by
    intro s hs
    have := ((hcd s hs).differentiableAt (by norm_num)).hasFDerivAt
    exact this.comp_hasDerivAt s (hline s)
  have hd2 : ∀ s ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => fderiv ℝ f (H + s • Q) Q) (fderiv ℝ (fderiv ℝ f) (H + s • Q) Q Q) s := by
    intro s hs
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (H + s • Q) := (hcd s hs).fderiv_right (m := 1) (by norm_num)
    have h2 := (h1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact h2.clm_apply (hasDerivAt_const s Q)  |>.congr_deriv (by simp)
  have := taylor2_scalar_line (g := fun s : ℝ => f (H + s • Q))
    (g' := fun s => fderiv ℝ f (H + s • Q) Q)
    (g'' := fun s => fderiv ℝ (fderiv ℝ f) (H + s • Q) Q Q) hd hd2 (by simpa using h0) hM
  simpa using this

end Segment
end FV004
