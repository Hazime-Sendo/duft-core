import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# FV-006 Task 2A: transverse linear stability of the damped block and Grönwall/Lyapunov decay

* characteristic roots of `r² + γ r + λ = 0` (γ > 0): `Re r < 0` if `λ > 0`; the kernel block `λ = 0` has
  roots `{0, −γ}` (simple zero root);
* regimes (over/critical/under damping); critical damping carries a polynomial factor `t e^{−γt/2}`
  which is NOT bounded by a constant multiple of `e^{−γt/2}` (formalised);
* Grönwall/Lyapunov: `W' ≤ −cW ⇒ W(t) ≤ W(0)e^{−ct}`;
* explicit Lyapunov function of the scalar damped oscillator with explicit rate `c = γλ/(γ²+2λ)`
  (valid in all three regimes: no polynomial factor, no reliance on the eigenstructure).
-/
namespace FV006
noncomputable section

theorem char_root_re_neg {γ lam : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (r : ℂ)
    (h : r ^ 2 + γ * r + lam = 0) : r.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  by_cases hb : r.im = 0
  · rw [hb] at hre
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg hneg hneg, mul_nonneg hγ.le hneg]
  · have : 2 * r.re + γ = 0 := by
      have : r.im * (2 * r.re + γ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hb
    linarith

theorem char_root_zero_block {γ : ℝ} (hγ : 0 < γ) (r : ℂ) (h : r ^ 2 + γ * r + 0 = 0) :
    r = 0 ∨ r = -γ := by
  have : r * (r + γ) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linear_combination h1)

/-- overdamped regime: two distinct negative real roots -/
theorem overdamped_roots {γ lam : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (hd : 4 * lam < γ ^ 2) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧ r₁ ^ 2 + γ * r₁ + lam = 0 ∧ r₂ ^ 2 + γ * r₂ + lam = 0 := by
  set d := Real.sqrt (γ ^ 2 - 4 * lam) with hdd
  have hd0 : 0 < γ ^ 2 - 4 * lam := by linarith
  have hsq : d ^ 2 = γ ^ 2 - 4 * lam := Real.sq_sqrt hd0.le
  have hdpos : 0 < d := Real.sqrt_pos.2 hd0
  have hdlt : d < γ := by nlinarith
  refine ⟨(-γ - d) / 2, (-γ + d) / 2, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- critical damping: the double root `−γ/2`, and the polynomial factor is not absorbed at the same rate -/
theorem critical_double_root {γ : ℝ} : (-γ / 2) ^ 2 + γ * (-γ / 2) + γ ^ 2 / 4 = 0 := by ring

theorem critical_not_const_multiple {γ : ℝ} :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t * Real.exp (-γ * t / 2) ≤ C * Real.exp (-γ * t / 2) := by
  rintro ⟨C, hC⟩
  have := hC (|C| + 1) (by positivity)
  have hpos := Real.exp_pos (-γ * (|C| + 1) / 2)
  have := le_of_mul_le_mul_right this hpos
  linarith [le_abs_self C]

/-- Grönwall (differential form): `W' ≤ −cW` on `t ≥ 0` gives `W(t) ≤ W(0) e^{−ct}` -/
theorem exp_decay_of_deriv_le {W W' : ℝ → ℝ} {c : ℝ}
    (hW : ∀ t, HasDerivAt W (W' t) t) (hle : ∀ t, 0 ≤ t → W' t ≤ -c * W t) :
    ∀ t, 0 ≤ t → W t ≤ W 0 * Real.exp (-c * t) := by
  have hg : ∀ t, HasDerivAt (fun t => W t * Real.exp (c * t)) (W' t * Real.exp (c * t) + W t * (c * Real.exp (c * t))) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
      simpa using (((hasDerivAt_id t).const_mul c)).exp
    exact (hW t).mul (h2.congr_deriv (by ring))
  have hmono : AntitoneOn (fun t => W t * Real.exp (c * t)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hg t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg t).deriv]
      have := hle t (le_of_lt ht)
      have hp := Real.exp_pos (c * t)
      nlinarith
  intro t ht
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hp := (Real.exp_pos (-c * t)).le
  have h2 := mul_le_mul_of_nonneg_right h hp
  have e1 : Real.exp (c * t) * Real.exp (-c * t) = 1 := by rw [← Real.exp_add]; simp
  calc W t = W t * (Real.exp (c * t) * Real.exp (-c * t)) := by rw [e1, mul_one]
    _ = W t * Real.exp (c * t) * Real.exp (-c * t) := by ring
    _ ≤ W 0 * Real.exp (-c * t) := h2

theorem quad_form_nonneg {A B C : ℝ} (hA : 0 < A) (h : B ^ 2 ≤ 4 * A * C) (p q : ℝ) :
    0 ≤ A * p ^ 2 - B * q * p + C * q ^ 2 := by
  have h4 : 0 ≤ 4 * A * (A * p ^ 2 - B * q * p + C * q ^ 2) := by
    nlinarith [sq_nonneg (2 * A * p - B * q), sq_nonneg q]
  have : 0 < 4 * A := by linarith
  exact nonneg_of_mul_nonneg_right (by linarith) this

/-- Lyapunov function of the damped oscillator `q'' + γq' + λq = 0` -/
def Wosc (γ lam q p : ℝ) : ℝ := p ^ 2 / 2 + γ / 2 * q * p + (lam / 2 + γ ^ 2 / 4) * q ^ 2

theorem Wosc_lower {γ lam : ℝ} (hl : 0 < lam) (q p : ℝ) : (min (1/4) (lam/2)) * (q ^ 2 + p ^ 2) ≤ Wosc γ lam q p := by
  unfold Wosc
  have h1 : min (1/4 : ℝ) (lam/2) ≤ 1/4 := min_le_left _ _
  have h2 : min (1/4 : ℝ) (lam/2) ≤ lam/2 := min_le_right _ _
  nlinarith [sq_nonneg (p / 2 + γ * q / 2), sq_nonneg q, sq_nonneg p]

theorem Wosc_upper {γ lam : ℝ} (hl : 0 < lam) (q p : ℝ) : Wosc γ lam q p ≤ (3/4 + lam / 2 + γ ^ 2 / 2) * (q ^ 2 + p ^ 2) := by
  unfold Wosc
  nlinarith [sq_nonneg (p / 2 - γ * q / 2), sq_nonneg q, sq_nonneg p, sq_nonneg γ]

theorem Wosc_dissip {γ lam : ℝ} (hγ : 0 < γ) (hl : 0 < lam) (q p : ℝ) :
    (γ * lam / (γ ^ 2 + 2 * lam)) * Wosc γ lam q p ≤ γ / 2 * p ^ 2 + γ * lam / 2 * q ^ 2 := by
  set s := γ ^ 2 + 2 * lam with hs
  have hs0 : 0 < s := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
  have hA : 0 < γ * (γ ^ 2 + lam) / 2 := by positivity
  have key := quad_form_nonneg (A := γ * (γ ^ 2 + lam) / 2) (B := γ ^ 2 * lam / 2)
    (C := γ * lam * (γ ^ 2 + 2 * lam) / 4) hA (by nlinarith [mul_pos hγ hl, sq_nonneg γ, mul_pos (mul_pos hγ hγ) hl, mul_pos (mul_pos hγ hγ) (mul_pos hγ hγ), mul_pos (mul_pos hγ hγ) (mul_pos hl hl), mul_pos (mul_pos hl hl) (mul_pos hγ hγ)]) p q
  unfold Wosc
  rw [hs]
  nlinarith [key]

/-- the energy-like Lyapunov function of the linear damped oscillator decays exponentially, in every regime,
with the explicit rate `c = γλ/(γ²+2λ)` -/
theorem damped_oscillator_decay {γ lam : ℝ} (hγ : 0 < γ) (hl : 0 < lam) {q p : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-lam * q t - γ * p t) t) :
    ∀ t, 0 ≤ t → Wosc γ lam (q t) (p t) ≤ Wosc γ lam (q 0) (p 0) * Real.exp (-(γ * lam / (γ ^ 2 + 2 * lam)) * t) := by
  set W : ℝ → ℝ := fun t => 1 / 2 * (p t * p t) + γ / 2 * (q t * p t) + (lam / 2 + γ ^ 2 / 4) * (q t * q t) with hWdef
  have hWeq : ∀ t, W t = Wosc γ lam (q t) (p t) := by intro t; simp only [hWdef, Wosc]; ring
  have hW : ∀ t, HasDerivAt W (1 / 2 * (-lam * q t - γ * p t) * p t + 1 / 2 * (p t * (-lam * q t - γ * p t))
      + γ / 2 * (p t * p t + q t * (-lam * q t - γ * p t)) + (lam / 2 + γ ^ 2 / 4) * (p t * q t + q t * p t)) t := by
    intro t
    have h1 := ((hp t).mul (hp t)).const_mul (1 / 2)
    have h2 := (((hq t).mul (hp t)).const_mul (γ / 2))
    have h3 := (((hq t).mul (hq t)).const_mul (lam / 2 + γ ^ 2 / 4))
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  have hmain := exp_decay_of_deriv_le (c := γ * lam / (γ ^ 2 + 2 * lam)) hW (by
    intro t _
    have hd := Wosc_dissip hγ hl (q t) (p t)
    rw [← hWeq t] at hd
    nlinarith [hd])
  intro t ht
  have := hmain t ht
  rw [hWeq t, hWeq 0] at this
  exact this

end
end FV006
