/- Reuse example 1 (general algebra / real analysis).
   Reuses existing FV001/FV003 lemmas in a setting that is NOT the SU(3) two-kick model:
   the commutative Banach algebra ℂ (and the group ℂˣ).  No new mathematics: import, discharge hypotheses, apply. -/
import FV001
import FV003
open NormedSpace

/-- FV001.commuting_Q_eq (Banach-algebra identity for commuting A, B) applied in ℂ. -/
theorem ex1_1 (A B : ℂ) (γ c : ℝ) (L : ℕ) :
    exp ((↑L / γ) • (c • A + B)) * exp ((↑L * ((1 - c) / γ)) • A)
      = exp ((↑L / γ) • (A + c • B)) * exp ((↑L * ((1 - c) / γ)) • B) :=
  FV001.commuting_Q_eq A B (Commute.all A B) γ c L

/-- FV001.Q_formula: product of powers of exponentials collapses (valid in any such Banach algebra). -/
theorem ex1_2 (X₁ X₂ : ℂ) (γ c F : ℝ) (L : ℕ) :
    exp ((1 / γ) • (c • X₁ + X₂)) ^ L * exp (F • X₁) ^ L
      = exp ((↑L / γ) • (c • X₁ + X₂)) * exp ((↑L * F) • X₁) :=
  FV001.Q_formula X₁ X₂ γ c F L

/-- FV003.classfun_conj_invariant applied to the group ℂˣ: a class function does not see conjugation. -/
theorem ex1_3 (f : ConjClasses ℂˣ → ℕ) (D Q : ℂˣ) :
    f (ConjClasses.mk (D * Q * D⁻¹)) = f (ConjClasses.mk Q) :=
  FV003.classfun_conj_invariant f D Q

/-- FV002.integral_tail_exp (real analysis): ∫_{t1}^∞ √s1 e^{-a(t-t1)} dt = √s1 / a, instance a=2, s1=4, t1=0. -/
theorem ex1_4 : ∫ t in Set.Ioi (0:ℝ), √(4:ℝ) * Real.exp (-2 * (t - 0)) = √(4:ℝ) / 2 :=
  FV002.integral_tail_exp (by norm_num)
#print axioms ex1_1
#print axioms ex1_2
#print axioms ex1_3
#print axioms ex1_4
