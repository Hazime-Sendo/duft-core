import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import FV006.Terminal

/-!
# FV-006 Task 3A: exchange of the infinite-time limit with derivatives of every finite order

`TowerP s k F f g` ("derivative tower of depth k") says: the sequence `f n` converges to `g` on the open set `s`
together with its first `k` Fréchet derivatives (locally uniformly for the derivatives).  Theorem
`tower_contDiffOn`: tower of depth `k` ⇒ `g` is `C^k` on `s`; towers of every depth ⇒ `C^∞`.
The tower for the DUFT flow (depth-`k` locally uniform convergence of `D^j Φ_n`) is a HYPOTHESIS here: it is
supplied by the frozen B5 bounds, whose induction is not formalised (see the B-ledger).
Also: a uniform exponential rate in time gives locally uniform convergence (`uniform_limit_of_exp_rate`) and
hence continuity of the limit map.
-/
namespace FV006
open Filter Topology Set
open scoped ContDiff

universe u

section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def TowerP (s : Set E) : ℕ → ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F], (ℕ → E → F) → (E → F) → Prop
  | 0, F, _, _, f, g => (∀ n, ContinuousOn (f n) s) ∧ TendstoLocallyUniformlyOn f g atTop s
  | (k + 1), F, _, _, f, g =>
      (∀ n, DifferentiableOn ℝ (f n) s) ∧ (∀ z ∈ s, Tendsto (fun n => f n z) atTop (𝓝 (g z))) ∧
      ∃ g' : E → (E →L[ℝ] F), TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n)) g' atTop s ∧
        TowerP s k (E →L[ℝ] F) (fun n => fderiv ℝ (f n)) g'

theorem tower_contDiffOn {s : Set E} (hs : IsOpen s) :
    ∀ (k : ℕ) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℕ → E → F) (g : E → F), TowerP s k F f g → ContDiffOn ℝ k g s := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ f g h
    obtain ⟨hc, hl⟩ := h
    have : ContinuousOn g s := hl.continuousOn (Eventually.of_forall hc).frequently
    simpa using ((contDiffOn_zero (𝕜 := ℝ)).2 this)
  | succ k ih =>
    intro F _ _ _ f g h
    obtain ⟨hd, hpt, g', hlu, hT⟩ := h
    have hg' : ContDiffOn ℝ k g' s := ih (E →L[ℝ] F) (fun n => fderiv ℝ (f n)) g' hT
    have hderiv : ∀ z ∈ s, HasFDerivAt g (g' z) z := by
      intro z hz
      exact hasFDerivAt_of_tendstoLocallyUniformlyOn hs hlu
        (fun n w hw => ((hd n).differentiableAt (hs.mem_nhds hw)).hasFDerivAt) hpt hz
    have hfd : ∀ z ∈ s, fderiv ℝ g z = g' z := fun z hz => (hderiv z hz).fderiv
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hg'.congr (fun z hz => hfd z hz)

/-- towers of every finite depth ⇒ `C^∞` (ambient smoothness on `s`) -/
theorem tower_smooth {s : Set E} (hs : IsOpen s) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → E → F) (g : E → F) (h : ∀ k, TowerP s k F f g) : ContDiffOn ℝ ∞ g s := by
  rw [contDiffOn_infty]
  intro k
  exact tower_contDiffOn hs k F f g (h k)

end

section Rate
variable {E : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- uniform (in the initial datum) exponential rate for the time derivative ⇒ locally uniform convergence of the
time-`n` maps to a limit map: this is the passage from the B5 bound to the hypotheses of the tower -/
theorem uniform_limit_of_exp_rate (S : Set E) {g g' : ℝ → E → F} {K η : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hx : ∀ z ∈ S, ∀ t, HasDerivAt (fun t => g t z) (g' t z) t)
    (hb : ∀ z ∈ S, ∀ t, 0 ≤ t → ‖g' t z‖ ≤ K * Real.exp (-η * t)) :
    ∃ ξ : E → F, (∀ z ∈ S, Tendsto (fun t => g t z) atTop (𝓝 (ξ z))) ∧
      (∀ z ∈ S, ∀ t, 0 ≤ t → ‖ξ z - g t z‖ ≤ K / η * Real.exp (-η * t)) ∧
      TendstoUniformlyOn (fun (n : ℕ) z => g n z) ξ atTop S := by
  classical
  have hex : ∀ z, ∃ xi : F, z ∈ S → (Tendsto (fun t => g t z) atTop (𝓝 xi) ∧
      ∀ t, 0 ≤ t → ‖xi - g t z‖ ≤ K / η * Real.exp (-η * t)) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨xi, h1, h2⟩ := terminal_point hη hK (hx z hz) (hb z hz)
      exact ⟨xi, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose ξ hξ using hex
  refine ⟨ξ, fun z hz => (hξ z hz).1, fun z hz => (hξ z hz).2, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun n : ℕ => K / η * Real.exp (-η * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -η * (n : ℝ)) atTop atBot := by
      apply Tendsto.const_mul_atTop_of_neg (by linarith)
      exact tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (K / η)
  filter_upwards [(h0.eventually (gt_mem_nhds hε))] with n hn z hz
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((hξ z hz).2 n (Nat.cast_nonneg n)) hn

end Rate
end FV006
