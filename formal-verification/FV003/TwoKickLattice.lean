import FV003.FlatODE

/-!
# FV-003, Task 1 (part 2): M1 derived from the damped lattice dynamics (not assumed)

Model (chapter 12): `L` sites, `V ≡ 0`, constant `γ`, `U_x(0) = 1`; first kick `P_x = X₁` at `t = 0`;
free damped motion `Ṗ = -γ P`, `U̇ = P U`; at `t₂` the kick `P_x ← P_x + W_x^{-1} X₂ W_x` with
`W_x = U₀(t₂) ⋯ U_{x-1}(t₂)` (the product of the SOLVED links); then free motion again.

Hypotheses (`TwoKick`): the link functions `U x` solve the ODE on `[0,t₂)` with the first-kick momentum
`e^{-γ t} X₁`, and on `[t₂,∞)` with the post-kick momentum `e^{-γ(t-t₂)} (c X₁ + W_x^{-1} X₂ W_x)`,
where `W_x` is computed from the links themselves.  NO closed form of `U x` and NO terminal-link formula
is assumed.  Conclusion (`terminal_link_formula`, `holonomy_formula`): the terminal links are
`u^{-x} E u^{x+1}` and the ordered holonomy is `exp[(L/γ)(cX₁+X₂)] exp(L F₂ X₁)`.

The periodic Gauss closure `[X₂, u^L] = 0` is NOT used in the derivation of the link formula
(it is the consistency condition studied in `gauss_*`); it stays a hypothesis wherever it enters.
-/
namespace FV003
open NormedSpace Set Filter Topology

noncomputable section
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- the exponential as a unit (group element) -/
def expU (x : 𝔸) : 𝔸ˣ := @unitOfInvertible 𝔸 _ (exp x) (invertibleExp x)

@[simp] theorem val_expU (x : 𝔸) : (expU x : 𝔸) = exp x := rfl

/-- kick weight `c = e^{-γ t₂}` (`cKick`), and `F₂ = (1-c)/γ` -/
def cKick (γ t2 : ℝ) : ℝ := Real.exp (-γ * t2)

theorem phaseF_eq_F2 (γ t2 : ℝ) : phaseF γ t2 = (1 - cKick γ t2) / γ := rfl

/-- the transporter `W_x = U₀(t₂) ⋯ U_{x-1}(t₂)` computed from the links themselves -/
def Wprod (U : ℕ → ℝ → 𝔸) (t2 : ℝ) (x : ℕ) : 𝔸 := ((List.range x).map fun k => U k t2).prod

/-- post-kick momentum at a site: `c X₁ + W^{-1} X₂ W` -/
def kickP (c : ℝ) (X1 X2 W : 𝔸) : 𝔸 := c • X1 + Ring.inverse W * X2 * W

/-- the two-kick lattice dynamics -/
structure TwoKick (γ t2 : ℝ) (L : ℕ) (X1 X2 : 𝔸) (U : ℕ → ℝ → 𝔸) : Prop where
  init : ∀ x < L, U x 0 = 1
  ph1_cont : ∀ x < L, ContinuousOn (U x) (Icc 0 t2)
  ph1_ode : ∀ x < L, ∀ t ∈ Ico 0 t2,
    HasDerivWithinAt (U x) (Real.exp (-γ * t) • X1 * U x t) (Ici t) t
  ph2_cont : ∀ x < L, ContinuousOn (U x) (Ici t2)
  ph2_ode : ∀ x < L, ∀ t ∈ Ici t2,
    HasDerivWithinAt (U x)
      (Real.exp (-γ * (t - t2)) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x) * U x t) (Ici t) t

variable {γ t2 : ℝ} {L : ℕ} {X1 X2 : 𝔸} {U : ℕ → ℝ → 𝔸}

/-- `u = exp(F₂ X₁)` as a group element -/
def uU (γ t2 : ℝ) (X1 : 𝔸) : 𝔸ˣ := expU (phaseF γ t2 • X1)
/-- `E = exp((c X₁ + X₂)/γ)` as a group element -/
def EU (γ t2 : ℝ) (X1 X2 : 𝔸) : 𝔸ˣ := expU ((1 / γ) • (cKick γ t2 • X1 + X2))

/-- phase 1: every link is `exp(F(t) X₁)`; in particular `U_x(t₂) = u` -/
theorem phase1_solution (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ}
    (hx : x < L) : ∀ t ∈ Icc 0 t2, U x t = exp (phaseF γ t • X1) * 1 := by
  have := flat_ode_unique (a := 0) (b := t2) X1 (1 : 𝔸) (g := fun t => Real.exp (-γ * t))
    (F := phaseF γ) (U := U x)
    (fun t ht => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    (fun t _ => hasDerivAt_phaseF hγ.ne' t) (continuous_phaseF hγ.ne').continuousOn
    (phaseF_zero γ) (h.ph1_cont x hx) (fun t ht => h.ph1_ode x hx t ht) (h.init x hx)
  exact fun t ht => this ht

theorem link_at_t2 (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ} (hx : x < L) :
    U x t2 = (uU γ t2 X1 : 𝔸) := by
  have := phase1_solution hγ ht2 h hx t2 ⟨ht2, le_rfl⟩
  simpa [uU] using this

theorem Wprod_eq (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ} (hx : x ≤ L) :
    Wprod U t2 x = ((uU γ t2 X1 ^ x : 𝔸ˣ) : 𝔸) := by
  induction x with
  | zero => simp [Wprod]
  | succ n ih =>
    have hn : n ≤ L := by omega
    have h1 := ih hn
    unfold Wprod at *
    rw [List.range_succ, List.map_append, List.prod_append, h1, List.map_singleton,
      List.prod_singleton, link_at_t2 hγ ht2 h (by omega : n < L), pow_succ, Units.val_mul]

/-- the post-kick momentum is `W^{-1}(c X₁ + X₂) W` with `W = u^x` (uses `[u,X₁]=0`) -/
theorem kickP_eq (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ} (hx : x ≤ L) :
    kickP (cKick γ t2) X1 X2 (Wprod U t2 x)
      = ((uU γ t2 X1 ^ x)⁻¹ : 𝔸ˣ) * (cKick γ t2 • X1 + X2) * ((uU γ t2 X1 ^ x : 𝔸ˣ) : 𝔸) := by
  rw [Wprod_eq hγ ht2 h hx]
  unfold kickP
  rw [Ring.inverse_unit]
  have hc : Commute X1 ((uU γ t2 X1 : 𝔸ˣ) : 𝔸) := by
    simp only [uU, val_expU]
    exact ((Commute.refl X1).smul_right _).exp_right
  have hcx : Commute X1 (((uU γ t2 X1 ^ x : 𝔸ˣ)) : 𝔸) := by
    simpa using hc.pow_right x
  have : ((uU γ t2 X1 ^ x)⁻¹ : 𝔸ˣ) * X1 * ((uU γ t2 X1 ^ x : 𝔸ˣ) : 𝔸) = X1 := by
    rw [mul_assoc, hcx.eq, ← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this]

/-- phase 2: every link is `exp(F(t-t₂) P_x) u` -/
theorem phase2_solution (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ}
    (hx : x < L) : ∀ t ≥ t2, U x t = exp (phaseF γ (t - t2) • (kickP (cKick γ t2) X1 X2 (Wprod U t2 x)))
      * (uU γ t2 X1 : 𝔸) := by
  intro t ht
  have := flat_ode_unique (a := t2) (b := t + 1) (kickP (cKick γ t2) X1 X2 (Wprod U t2 x))
    (uU γ t2 X1 : 𝔸) (g := fun s => Real.exp (-γ * (s - t2))) (F := fun s => phaseF γ (s - t2))
    (U := U x)
    (fun s hs => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    (fun s _ => (hasDerivAt_phaseF hγ.ne' (s - t2)).comp_sub_const s t2)
    ((continuous_phaseF hγ.ne').comp (continuous_id.sub continuous_const)).continuousOn
    (by show phaseF γ (t2 - t2) = 0; rw [sub_self]; exact phaseF_zero γ)
    ((h.ph2_cont x hx).mono Icc_subset_Ici_self)
    (fun s hs => h.ph2_ode x hx s hs.1)
    (link_at_t2 hγ ht2 h hx)
  exact this ⟨ht, by linarith⟩

/-- periodic Gauss-closure audit: the closure condition `[cX₁+X₂, u^L] = 0` is equivalent to
`[X₂, u^L] = 0` (the first kick always commutes with `u`).  This stays a HYPOTHESIS of the model:
nothing above uses it. -/
theorem gauss_closure_iff (L : ℕ) (c : ℝ) :
    Commute (c • X1 + X2) ((uU γ t2 X1 ^ L : 𝔸ˣ) : 𝔸) ↔ Commute X2 ((uU γ t2 X1 ^ L : 𝔸ˣ) : 𝔸) := by
  have hc : Commute X1 ((uU γ t2 X1 : 𝔸ˣ) : 𝔸) := by
    simp only [uU, val_expU]
    exact ((Commute.refl X1).smul_right _).exp_right
  have h1 : Commute (c • X1) ((uU γ t2 X1 ^ L : 𝔸ˣ) : 𝔸) := by
    simpa using (hc.pow_right L).smul_left c
  constructor
  · intro h
    have := h.sub_left h1
    simpa using this
  · intro h; exact h1.add_left h

/-- terminal links: `lim_{t→∞} U_x(t) = exp(P_x⁺/γ) u` -/
theorem terminal_limit (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ}
    (hx : x < L) :
    Tendsto (U x) atTop
      (𝓝 (exp ((1 / γ) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x)) * (uU γ t2 X1 : 𝔸))) := by
  have hlim : Tendsto (fun t : ℝ => exp (phaseF γ (t - t2) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x))
      * (uU γ t2 X1 : 𝔸)) atTop
      (𝓝 (exp ((1 / γ) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x)) * (uU γ t2 X1 : 𝔸))) := by
    have h1 : Tendsto (fun t : ℝ => phaseF γ (t - t2)) atTop (𝓝 (1 / γ)) :=
      (tendsto_phaseF hγ).comp (tendsto_atTop_add_const_right _ (-t2) tendsto_id |>.congr
        (fun t => by simp [sub_eq_add_neg]))
    have h2 : Tendsto (fun t : ℝ => phaseF γ (t - t2) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x))
        atTop (𝓝 ((1 / γ) • kickP (cKick γ t2) X1 X2 (Wprod U t2 x))) :=
      h1.smul_const _
    exact ((NormedSpace.exp_continuous.tendsto _).comp h2).mul_const _
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t2] with t ht
  exact (phase2_solution hγ ht2 h hx t ht).symm

/-- **terminal-link formula** (derived): `U_x(∞) = u^{-x} E u^{x+1}` as the FV-001 `link`. -/
theorem terminal_link_formula (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) {x : ℕ}
    (hx : x < L) :
    Tendsto (U x) atTop (𝓝 ((FV001.link (EU γ t2 X1 X2) (uU γ t2 X1) x : 𝔸ˣ) : 𝔸)) := by
  have := terminal_limit hγ ht2 h hx
  convert this using 2
  rw [kickP_eq hγ ht2 h hx.le]
  have e : (1 / γ) • (((uU γ t2 X1 ^ x)⁻¹ : 𝔸ˣ) * (cKick γ t2 • X1 + X2) *
      ((uU γ t2 X1 ^ x : 𝔸ˣ) : 𝔸))
      = ((uU γ t2 X1 ^ x)⁻¹ : 𝔸ˣ) * ((1 / γ) • (cKick γ t2 • X1 + X2)) *
        ((uU γ t2 X1 ^ x : 𝔸ˣ) : 𝔸) := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [e, NormedSpace.exp_units_conj']
  unfold FV001.link EU
  rw [zpow_neg, zpow_natCast, zpow_add_one, zpow_natCast]
  simp [expU, mul_assoc]

/-- **ordered holonomy**, derived from the dynamics:
`∏_{x<L} U_x(∞) = exp[(L/γ)(cX₁+X₂)] · exp(L F₂ X₁)`. -/
theorem holonomy_formula (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) :
    ((List.range L).map fun x => (FV001.link (EU γ t2 X1 X2) (uU γ t2 X1) x : 𝔸ˣ)).prod
      = ((EU γ t2 X1 X2 ^ L * uU γ t2 X1 ^ L : 𝔸ˣ) : 𝔸ˣ) := by
  exact FV001.list_prod_links _ _ L

theorem holonomy_val (hγ : 0 < γ) (ht2 : 0 ≤ t2) (h : TwoKick γ t2 L X1 X2 U) :
    (((List.range L).map fun x => (FV001.link (EU γ t2 X1 X2) (uU γ t2 X1) x : 𝔸ˣ)).prod : 𝔸ˣ)
      = ((expU (((L : ℝ) / γ) • (cKick γ t2 • X1 + X2)) * expU (((L : ℝ) * phaseF γ t2) • X1) : 𝔸ˣ)) := by
  rw [holonomy_formula hγ ht2 h]
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, EU, uU, val_expU]
  exact FV001.Q_formula X1 X2 γ (cKick γ t2) (phaseF γ t2) L

end
end FV003
