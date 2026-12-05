module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification
public import Papers.arxiv_2210_14217.QuadraticCases

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Quadratic Chemotaxis: Positive Discriminant Case (`Δ > 0`, Section 2.3.2)

Formalization in Lean with standard Lean axioms of the positive-discriminant (`Δ = b² - 4 a c > 0`)
quadratic separable chemotaxis regime `α(t, x) = (a x² + b x + c) g(t)` of Ayensa-Jiménez,
Doweidar, Doblaré, and Gaffney (`arXiv:2210.14217`, Section 2.3.2, lines 529–552):
- `gammaPlus`, `gammaMinus`, `quadPosCharF`, `quadPosCharG`, `quadPosFront`, and
  `quadPosSmallTimeProfile` (`eq:FG_q3`, `eq:xstar_q3`, L549).
- Logarithmic characteristic integral, `cosh`/`sinh` representations, mutual inversion, ODE
  verification, `separableCharCond`, `θ - tanh θ` cubic bounds, `O(t³)` wavefront and `O(t²)`
  profile small-time asymptotics, and `O(u₀²)` small-initial-data approximation.

## Formalization Notes

1. Lines 546, 548, and 551 print `t √(-Δ) / 2` instead of `t √Δ / 2` despite `Δ > 0`; all
   formal statements use `t √Δ / 2`.
2. Line 549 displays `u(x, t) = u₀ eᵗ (1 - (b + 2 a x) t)` without `+ O(t²)` (and `+ O(u₀²)`);
   both remainders are proved explicitly here.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

private lemma hasDerivAt_integral_of_continuousOn {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (fun τ ↦ ∫ η in (0 : ℝ)..τ, g η) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.mono (hIc.uIcc_subset h0 ht)).intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter hI
      (fun τ hτ ↦ (hg τ hτ).continuousAt (hI.mem_nhds hτ)) t ht)
    ((hg t ht).continuousAt (hI.mem_nhds ht))

private lemma integral_neg_of_even {g : ℝ → ℝ} (hg : Function.Even g) (t : ℝ) :
    ∫ η in (0 : ℝ)..(-t), g η = -∫ η in (0 : ℝ)..t, g η := by
  rw [intervalIntegral.integral_symm (-t) 0]
  have hc := intervalIntegral.integral_comp_neg g (a := 0) (b := t)
  simp only [neg_zero] at hc
  linarith [intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := t)
    fun η _ ↦ hg η]

private lemma integral_sq_zero (θ : ℝ) : ∫ w in (0 : ℝ)..θ, w ^ 2 = θ ^ 3 / 3 := by
  have hder : ∀ w ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (w ^ 2) w := fun w _ ↦ by
    simpa using ((hasDerivAt_pow 3 w).div_const 3).congr_deriv (by ring)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_pow 2).intervalIntegrable 0 θ)

private lemma mem_uIcc_of_between {u₀ u₁ w : ℝ} (h : (u₀ ≤ w ∧ w ≤ u₁) ∨ (u₁ ≤ w ∧ w ≤ u₀)) :
    w ∈ uIcc u₀ u₁ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [rw [uIcc_of_le (h1.trans h2)]; rw [uIcc_of_ge (h1.trans h2)]] <;> exact ⟨h1, h2⟩

private lemma affine_pos_on_uIcc {A B Y₀ Y₁ Y : ℝ} (h0 : 0 < A * Y₀ + B) (h1 : 0 < A * Y₁ + B)
    (hY : Y ∈ uIcc Y₀ Y₁) : 0 < A * Y + B := by
  rcases mem_uIcc.mp hY with ⟨_, _⟩ | ⟨_, _⟩ <;> by_cases hA : 0 ≤ A <;> nlinarith

private lemma sub_mul_mem_uIcc {c η t : ℝ} (hc : 0 ≤ c) (hη : η ∈ uIcc (0 : ℝ) t) :
    (t - η) * c ∈ uIcc 0 (t * c) := by
  rcases mem_uIcc.mp hη with ⟨_, _⟩ | ⟨_, _⟩
  · exact mem_uIcc_of_between (.inl ⟨by nlinarith, by nlinarith⟩)
  · exact mem_uIcc_of_between (.inr ⟨by nlinarith, by nlinarith⟩)

private lemma linear_uIcc_nz_of_same_sign {a b s x : ℝ}
    (hmul : 0 < (2 * a * s + b) * (2 * a * x + b)) : ∀ z ∈ uIcc s x, 2 * a * z + b ≠ 0 := by
  intro z hz h0
  have hprod : (2 * a * s + b) * (2 * a * x + b) = (2 * a) ^ 2 * ((s - z) * (x - z)) := by
    linear_combination (2 * a * s + 2 * a * x - 2 * a * z + b) * h0
  have hle : (s - z) * (x - z) ≤ 0 := by
    rcases mem_uIcc.mp hz with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2 * a)) hle]

private lemma isBigO_const_of_tendsto {f : ℝ → ℝ} {l : ℝ} (hf : Tendsto f (𝓝 (0 : ℝ)) (𝓝 l)) :
    f =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Asymptotics.isBigO_iff.mpr ⟨|l| + 1, by
    filter_upwards [hf (Metric.ball_mem_nhds l one_pos)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    linarith [abs_sub_abs_le_abs_sub (f t) l, Metric.mem_ball.mp ht, Real.dist_eq (f t) l]⟩

private lemma comp_scale_isBigO {f : ℝ → ℝ} {k : ℕ} (c : ℝ)
    (hf : f =O[𝓝 (0 : ℝ)] (fun θ ↦ θ ^ k)) :
    (fun t : ℝ ↦ f (c * t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ k) :=
  (hf.comp_tendsto ((continuous_const_mul c).tendsto' 0 0 (mul_zero c))).trans
    (Asymptotics.IsBigO.of_bound (|c| ^ k) (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_def, Real.norm_eq_abs, abs_pow, abs_mul, mul_pow]; exact le_rfl))

private lemma isBigO_pow_three_le_two : (fun t : ℝ ↦ t ^ 3) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
  Asymptotics.isBigO_iff.mpr ⟨1, by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_pow, one_mul] at ht ⊢
    nlinarith [sq_nonneg |t|]⟩

private lemma mul_exp_sub_isBigO {R A : ℝ → ℝ} {k : ℕ} (u₀ : ℝ)
    (h : (fun t : ℝ ↦ R t - A t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ k)) :
    (fun t : ℝ ↦ u₀ * Real.exp t * R t - u₀ * Real.exp t * A t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ k) :=
  ((isBigO_const_of_tendsto (by simpa using (Real.continuous_exp.tendsto 0).const_mul u₀)).mul
    h).congr (fun _ ↦ by ring) (fun _ ↦ by simp)

private lemma smallTimeFront_sub_isBigO (c b : ℝ) {φ : ℝ → ℝ}
    (hφ : (fun t ↦ φ t - t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3)) :
    (fun t ↦ quadSmallTimeFront c b (φ t) - quadSmallTimeFront c b t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ 3) := by
  have hdiff0 : Tendsto (fun t : ℝ ↦ φ t - t) (𝓝 0) (𝓝 0) :=
    hφ.trans_tendsto (by simpa using (continuous_pow 3 : Continuous fun t : ℝ ↦ t ^ 3).tendsto 0)
  have hφ0 : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [zero_add] using ((tendsto_id (α := ℝ)).add hdiff0).congr (fun t ↦ by dsimp; ring)
  have hden1 : Tendsto (fun t : ℝ ↦ 1 - b * φ t / 2) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds.mul hφ0).div_const 2)
  have hden2 : Tendsto (fun t : ℝ ↦ 1 - b * t / 2) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).div_const 2)
  have hinv : Tendsto (fun t : ℝ ↦ c / ((1 - b * φ t / 2) * (1 - b * t / 2))) (𝓝 0) (𝓝 c) := by
    simpa only [Pi.div_def, mul_one, div_one] using
      (tendsto_const_nhds (x := c)).div (hden1.mul hden2) (by norm_num)
  refine Asymptotics.IsBigO.congr' ((isBigO_const_of_tendsto hinv).mul hφ) ?_
    (Eventually.of_forall fun _ ↦ by simp)
  filter_upwards [hden1.eventually_ne one_ne_zero, hden2.eventually_ne one_ne_zero] with t h1 h2
  simp only [quadSmallTimeFront_apply]
  rw [div_mul_eq_mul_div, div_sub_div _ _ h1 h2,
    div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]; ring

private lemma smallTimeFront_rel_isBigO {c b : ℝ} (hc : c ≠ 0) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ : (fun t ↦ φ t - t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3)) :
    ∃ r : ℝ → ℝ, r =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), quadSmallTimeFront c b (φ t) = quadSmallTimeFront c b t * (1 + r t) := by
  let r : ℝ → ℝ := fun t ↦
    (quadSmallTimeFront c b (φ t) - quadSmallTimeFront c b t) / quadSmallTimeFront c b t
  have hden2 : Tendsto (fun t : ℝ ↦ 1 - b * t / 2) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).div_const 2)
  have hinv_O : (fun t : ℝ ↦ (quadSmallTimeFront c b t)⁻¹) =O[𝓝 (0 : ℝ)] (fun t ↦ t⁻¹) := by
    have hq : (fun t : ℝ ↦ (1 - b * t / 2) / c) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      isBigO_const_of_tendsto (by simpa using hden2.div_const c)
    refine (hq.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t⁻¹) (𝓝 0))).congr (fun t ↦ ?_)
      (fun _ ↦ by simp)
    simp only [quadSmallTimeFront_apply, div_eq_mul_inv, mul_inv, inv_inv]; ring
  refine ⟨r, ((smallTimeFront_sub_isBigO c b hφ).mul hinv_O).congr (fun _ ↦ rfl) (fun t ↦ ?_), ?_⟩
  · by_cases ht : t = 0
    · subst ht; simp
    · field_simp
  · filter_upwards [hden2.eventually_ne one_ne_zero] with t h12
    by_cases ht : t = 0
    · subst ht; simp [r, hφ0, quadSmallTimeFront_apply]
    · have hqt : quadSmallTimeFront c b t ≠ 0 := by
        simp only [quadSmallTimeFront_apply]; exact div_ne_zero (mul_ne_zero hc ht) h12
      simp only [r]; rw [mul_one_add, mul_div_cancel₀ _ hqt, add_sub_cancel]

private lemma quadChemo_small_u0_of_curve {a b c s x t : ℝ} {F_curve : ℝ → ℝ}
    (hF0 : F_curve 0 = s) (hFt : F_curve t = x)
    (hF_deriv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt F_curve (quadChemo a b c (F_curve η)) η)
    (hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, quadChemo a b c (F_curve η) ≠ 0) :
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c) (F_curve η)) (fun _ ↦ 1) t -
          u₀ * Real.exp t * (quadChemo a b c s / quadChemo a b c x))
      =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c) (F_curve η)) (fun _ ↦ 1) t -
          u₀ * Real.exp t * (quadChemo a b c s / quadChemo a b c x))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  have hf'_int : IntervalIntegrable (fun η ↦ deriv (quadChemo a b c) (F_curve η)) volume 0 t :=
    (ContinuousOn.congr (f := fun η ↦ 2 * a * F_curve η + b)
      ((continuousOn_const.mul fun η hη ↦
        (hF_deriv η hη).continuousAt.continuousWithinAt).add continuousOn_const)
      fun η _ ↦ deriv_quadChemo a b c (F_curve η)).intervalIntegrable
  exact charDensitySol_separable_small_u0_isBigO (F_curve := F_curve) hF0 hFt hF_deriv
    (fun η _ ↦ (hasDerivAt_quadChemo a b c (F_curve η)).differentiableAt) hf_nz hf'_int


/-! ### 3. Case `Δ > 0` (`b² - 4 a c > 0`, L529–552) -/

section QuadDiscPos

/-- Upper root parameter `γ⁺ = b + √Δ` (`L541`). -/
noncomputable def gammaPlus (a b c : ℝ) : ℝ := b + √(quadDisc a b c)
theorem gammaPlus_def (a b : ℝ) : gammaPlus a b = fun c ↦ b + √(quadDisc a b c) := by rfl
@[simp, grind =] theorem gammaPlus_apply (a b c : ℝ) :
    gammaPlus a b c = b + √(quadDisc a b c) := by rfl

/-- Lower root parameter `γ⁻ = b - √Δ` (`L541`). -/
noncomputable def gammaMinus (a b c : ℝ) : ℝ := b - √(quadDisc a b c)
theorem gammaMinus_def (a b : ℝ) : gammaMinus a b = fun c ↦ b - √(quadDisc a b c) := by rfl
@[simp, grind =] theorem gammaMinus_apply (a b c : ℝ) :
    gammaMinus a b c = b - √(quadDisc a b c) := by rfl

/-- Forward characteristic `F(t; s)` for `Δ > 0` (`eq:FG_q3`). -/
noncomputable def quadPosCharF (a b c : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (gammaPlus a b c * (2 * a * s + gammaMinus a b c) * Real.exp (√(quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c * (2 * a * s + gammaPlus a b c) *
      Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
    (2 * a * ((2 * a * s + gammaPlus a b c) * Real.exp (-√(quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2) - (2 * a * s + gammaMinus a b c) *
      Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)))
theorem quadPosCharF_def (a b c : ℝ) (g : ℝ → ℝ) : quadPosCharF a b c g = fun t s ↦
    (gammaPlus a b c * (2 * a * s + gammaMinus a b c) * Real.exp (√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c * (2 * a * s + gammaPlus a b c) *
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
      (2 * a * ((2 * a * s + gammaPlus a b c) * Real.exp (-√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2) - (2 * a * s + gammaMinus a b c) *
        Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2))) := by rfl
@[simp, grind =] theorem quadPosCharF_apply (a b c : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    quadPosCharF a b c g t s = (gammaPlus a b c * (2 * a * s + gammaMinus a b c) *
        Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c *
        (2 * a * s + gammaPlus a b c) * Real.exp (-√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2)) / (2 * a * ((2 * a * s + gammaPlus a b c) *
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        (2 * a * s + gammaMinus a b c) * Real.exp (√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2))) := by rfl

/-- Backward characteristic `G(t; x)` for `Δ > 0` (`eq:FG_q3`). -/
noncomputable def quadPosCharG (a b c : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (gammaPlus a b c * (2 * a * x + gammaMinus a b c) * Real.exp (-√(quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c * (2 * a * x + gammaPlus a b c) *
      Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
    (2 * a * ((2 * a * x + gammaPlus a b c) * Real.exp (√(quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2) - (2 * a * x + gammaMinus a b c) *
      Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)))
theorem quadPosCharG_def (a b c : ℝ) (g : ℝ → ℝ) : quadPosCharG a b c g = fun t x ↦
    (gammaPlus a b c * (2 * a * x + gammaMinus a b c) * Real.exp (-√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c * (2 * a * x + gammaPlus a b c) *
        Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
      (2 * a * ((2 * a * x + gammaPlus a b c) * Real.exp (√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2) - (2 * a * x + gammaMinus a b c) *
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2))) := by rfl
@[simp, grind =] theorem quadPosCharG_apply (a b c : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    quadPosCharG a b c g t x = (gammaPlus a b c * (2 * a * x + gammaMinus a b c) *
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) - gammaMinus a b c *
        (2 * a * x + gammaPlus a b c) * Real.exp (√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2)) / (2 * a * ((2 * a * x + gammaPlus a b c) *
        Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        (2 * a * x + gammaMinus a b c) * Real.exp (-√(quadDisc a b c) *
        (∫ η in (0 : ℝ)..t, g η) / 2))) := by rfl

/-- Transition wavefront `x*(t)` for `Δ > 0` (`eq:xstar_q3`). -/
noncomputable def quadPosFront (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * c * (Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
    (gammaPlus a b c * Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      gammaMinus a b c * Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2))
theorem quadPosFront_def (a b c : ℝ) (g : ℝ → ℝ) : quadPosFront a b c g = fun t ↦
    2 * c * (Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
      (gammaPlus a b c * Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        gammaMinus a b c * Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by rfl
@[simp, grind =] theorem quadPosFront_apply (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadPosFront a b c g t = 2 * c * (Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
      (gammaPlus a b c * Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
        gammaMinus a b c * Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by rfl

/-- Small-time density approximation `u₀ eᵗ (1 - (b + 2 a x) t)` for `Δ > 0` (`L549`). -/
noncomputable def quadPosSmallTimeProfile (a b t x u₀ : ℝ) : ℝ :=
  u₀ * Real.exp t * (1 - (b + 2 * a * x) * t)
theorem quadPosSmallTimeProfile_def (a b : ℝ) :
    quadPosSmallTimeProfile a b = fun t x u₀ ↦ u₀ * Real.exp t * (1 - (b + 2 * a * x) * t) :=
  by rfl
@[simp, grind =] theorem quadPosSmallTimeProfile_apply (a b t x u₀ : ℝ) :
    quadPosSmallTimeProfile a b t x u₀ = u₀ * Real.exp t * (1 - (b + 2 * a * x) * t) := by rfl

theorem gammaPlus_mul_gammaMinus {a b c : ℝ} (hΔ : 0 ≤ quadDisc a b c) :
    gammaPlus a b c * gammaMinus a b c = 4 * a * c := by
  simp only [gammaPlus_apply, gammaMinus_apply]
  have hsq : √(quadDisc a b c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [Real.sq_sqrt hΔ, quadDisc_apply]
  linear_combination -hsq

theorem four_mul_quadChemo_eq_factor {a b c : ℝ} (hΔ : 0 ≤ quadDisc a b c) (z : ℝ) :
    4 * a * quadChemo a b c z = (2 * a * z + gammaPlus a b c) * (2 * a * z + gammaMinus a b c) := by
  rw [four_mul_quadChemo_eq, ← Real.sq_sqrt hΔ]; simp only [gammaPlus_apply, gammaMinus_apply]; ring

theorem quadChemo_ne_zero_iff_sq_ne_disc {a b c : ℝ} (ha : a ≠ 0) (z : ℝ) :
    quadChemo a b c z ≠ 0 ↔ (2 * a * z + b) ^ 2 ≠ quadDisc a b c := by
  have h := four_mul_quadChemo_eq a b c z
  constructor <;> intro hne heq
  · rw [heq, sub_self] at h
    exact hne ((mul_eq_zero.mp h).resolve_left (mul_ne_zero four_ne_zero ha))
  · rw [heq, mul_zero] at h; exact hne (sub_eq_zero.mp h.symm)

theorem quadPosFront_eq_quadPosCharF_zero {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ quadDisc a b c)
    (g : ℝ → ℝ) (t : ℝ) : quadPosFront a b c g t = quadPosCharF a b c g t 0 := by
  simp only [quadPosFront_apply, quadPosCharF_apply, mul_zero, zero_add]
  have hgp := gammaPlus_mul_gammaMinus hΔ
  let E := Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
    Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)
  have hnum : gammaPlus a b c * gammaMinus a b c *
      Real.exp (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      gammaMinus a b c * gammaPlus a b c *
      Real.exp (-√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) = 4 * a * c * E := by
    linear_combination E * hgp
  rw [hnum]
  dsimp [E]
  field_simp [ha]
  ring

theorem quadPosCharF_zero {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c) (g : ℝ → ℝ)
    (s : ℝ) : quadPosCharF a b c g 0 s = s := by
  have hd : √(quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  simp only [quadPosCharF_apply, intervalIntegral.integral_same, mul_zero, zero_div,
    Real.exp_zero, mul_one, gammaPlus_apply, gammaMinus_apply]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha) fun h ↦ hd (by linarith))]
  ring

theorem quadPosCharG_zero {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c) (g : ℝ → ℝ)
    (x : ℝ) : quadPosCharG a b c g 0 x = x := by
  have hd : √(quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  simp only [quadPosCharG_apply, intervalIntegral.integral_same, mul_zero, zero_div,
    Real.exp_zero, mul_one, gammaPlus_apply, gammaMinus_apply]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero ha) fun h ↦ hd (by linarith))]
  ring

/-- Explicit logarithmic characteristic integral for `Δ > 0` (`L531`) away from roots. -/
theorem integral_inv_quadPos_eq {a b c s x : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    (hz : ∀ z ∈ uIcc s x, (2 * a * z + b) ^ 2 ≠ quadDisc a b c) :
    ∫ z in s..x, (quadChemo a b c z)⁻¹ = (1 / √(quadDisc a b c)) *
      (Real.log |(2 * a * x + b - √(quadDisc a b c)) / (2 * a * x + b + √(quadDisc a b c))| -
        Real.log
          |(2 * a * s + b - √(quadDisc a b c)) / (2 * a * s + b + √(quadDisc a b c))|) := by
  let d := √(quadDisc a b c); have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ
  have hd_sq : d ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ.le
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ (1 / d) * Real.log ((2 * a * w + b - d) / (2 * a * w + b + d)))
        (quadChemo a b c z)⁻¹ z := fun z hzm ↦ by
    have hsq := hz z hzm
    have hm : 2 * a * z + b - d ≠ 0 := fun h ↦ hsq (by
      rw [← hd_sq]; linear_combination (2 * a * z + b + d) * h)
    have hp : 2 * a * z + b + d ≠ 0 := fun h ↦ hsq (by
      rw [← hd_sq]; linear_combination (2 * a * z + b - d) * h)
    have h1 : HasDerivAt (fun w ↦ 2 * a * w + b - d) (2 * a) z := by
      simpa using (((hasDerivAt_id' z).const_mul (2 * a)).add_const b).sub_const d
    have h2 : HasDerivAt (fun w ↦ 2 * a * w + b + d) (2 * a) z := by
      simpa using (((hasDerivAt_id' z).const_mul (2 * a)).add_const b).add_const d
    refine ((h1.div h2 hp).log (div_ne_zero hm hp) |>.const_mul (1 / d)).congr_deriv ?_
    have h4 : 4 * a * quadChemo a b c z = (2 * a * z + b - d) * (2 * a * z + b + d) := by
      rw [four_mul_quadChemo_eq, ← hd_sq]; ring
    have hcz := (quadChemo_ne_zero_iff_sq_ne_disc ha z).mpr hsq
    simp only [Pi.div_apply]; field_simp [hd_pos.ne', hm, hp, ha, hcz]; linear_combination d * h4
  have hcont : ContinuousOn (fun z ↦ (quadChemo a b c z)⁻¹) (uIcc s x) :=
    (continuous_quadChemo a b c).continuousOn.inv₀ fun z hzm ↦
      (quadChemo_ne_zero_iff_sq_ne_disc ha z).mpr (hz z hzm)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
    Real.log_abs, Real.log_abs]; ring

/-- Equivalence of `separableCharCond` with Eq. (531) when `Δ > 0`. -/
theorem separableCharCond_quadPos_iff {a b c : ℝ} {g : ℝ → ℝ} {s x t : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hz : ∀ z ∈ uIcc s x, (2 * a * z + b) ^ 2 ≠ quadDisc a b c) :
    separableCharCond (quadChemo a b c) g s x t ↔
      Real.log |(2 * a * x + b - √(quadDisc a b c)) / (2 * a * x + b + √(quadDisc a b c))| -
        Real.log |(2 * a * s + b - √(quadDisc a b c)) / (2 * a * s + b + √(quadDisc a b c))| =
      √(quadDisc a b c) * ∫ η in (0 : ℝ)..t, g η := by
  have hd : √(quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  rw [separableCharCond_iff, integral_inv_quadPos_eq ha hΔ hz]
  constructor <;> intro h <;> [field_simp [hd] at h ⊢; field_simp [hd]] <;> linarith

private lemma quadPos_exp_ratio_scalar {a b c d x ch sh : ℝ} (ha : a ≠ 0)
    (hd_sq : d ^ 2 = b ^ 2 - 4 * a * c) :
    ((b + d) * (2 * a * x + (b - d)) * (ch + sh) -
        (b - d) * (2 * a * x + (b + d)) * (ch - sh)) /
      (2 * a * ((2 * a * x + (b + d)) * (ch - sh) - (2 * a * x + (b - d)) * (ch + sh))) =
    (d * x * ch + (b * x + 2 * c) * sh) / (d * ch - (2 * a * x + b) * sh) := by
  have hnum : (b + d) * (2 * a * x + (b - d)) * (ch + sh) -
      (b - d) * (2 * a * x + (b + d)) * (ch - sh) =
      4 * a * (d * x * ch + (b * x + 2 * c) * sh) := by linear_combination -2 * sh * hd_sq
  have hden : 2 * a * ((2 * a * x + (b + d)) * (ch - sh) -
      (2 * a * x + (b - d)) * (ch + sh)) = 4 * a * (d * ch - (2 * a * x + b) * sh) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero four_ne_zero ha)]

private lemma quadPos_lin_scalar {a b c d s ch sh : ℝ} (hd_sq : d ^ 2 = b ^ 2 - 4 * a * c)
    (hden : d * ch - (2 * a * s + b) * sh ≠ 0) :
    2 * a * ((d * s * ch + (b * s + 2 * c) * sh) / (d * ch - (2 * a * s + b) * sh)) + b =
      d * ((2 * a * s + b) * ch - d * sh) / (d * ch - (2 * a * s + b) * sh) := by
  rw [mul_div_assoc', eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
  linear_combination sh * hd_sq

private lemma quadPos_inv_scalar {d w ch sh : ℝ} (hd : d ≠ 0) (hcs : ch ^ 2 - sh ^ 2 = 1)
    (hden : d * ch - w * sh ≠ 0) :
    d * ch + d * (w * ch - d * sh) / (d * ch - w * sh) * sh = d ^ 2 / (d * ch - w * sh) ∧
      d * (d * (w * ch - d * sh) / (d * ch - w * sh) * ch + d * sh) /
        (d * ch + d * (w * ch - d * sh) / (d * ch - w * sh) * sh) = w := by
  have hsum : d * ch + d * (w * ch - d * sh) / (d * ch - w * sh) * sh =
      d ^ 2 / (d * ch - w * sh) := by
    rw [eq_div_iff hden, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hden]
    linear_combination d ^ 2 * hcs
  have hnum : d * (d * (w * ch - d * sh) / (d * ch - w * sh) * ch + d * sh) =
      d ^ 2 * w / (d * ch - w * sh) := by field_simp [hden]; linear_combination w * hcs
  refine ⟨hsum, ?_⟩
  rw [hsum, hnum, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]

private lemma quadPos_branch_sq_diff {d w ch sh : ℝ} (hcs : ch ^ 2 - sh ^ 2 = 1)
    (hD : d * ch - w * sh ≠ 0) :
    (d * (w * ch - d * sh) / (d * ch - w * sh)) ^ 2 - d ^ 2 =
      d ^ 2 * (w ^ 2 - d ^ 2) / (d * ch - w * sh) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hD), sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
  linear_combination d ^ 2 * (w ^ 2 - d ^ 2) * hcs

/-- Hyperbolic `cosh`/`sinh` form of `quadPosCharF`. -/
theorem quadPosCharF_eq_cosh_sinh {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ quadDisc a b c)
    (g : ℝ → ℝ) (t s : ℝ) :
    quadPosCharF a b c g t s =
      (√(quadDisc a b c) * s * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
          (b * s + 2 * c) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
        (√(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
          (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by
  let θ := √(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2
  have hsq : √(quadDisc a b c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [Real.sq_sqrt hΔ, quadDisc_apply]
  simp only [quadPosCharF_apply, gammaPlus_apply, gammaMinus_apply,
    show -√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 = -θ by dsimp [θ]; ring]
  rw [← Real.cosh_add_sinh θ, ← Real.cosh_sub_sinh θ]
  exact quadPos_exp_ratio_scalar ha hsq

/-- Hyperbolic `cosh`/`sinh` form of `quadPosCharG`. -/
theorem quadPosCharG_eq_cosh_sinh {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 ≤ quadDisc a b c)
    (g : ℝ → ℝ) (t x : ℝ) :
    quadPosCharG a b c g t x =
      (√(quadDisc a b c) * x * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
          (b * x + 2 * c) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
        (√(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
          (2 * a * x + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by
  let d := √(quadDisc a b c); let θ := d * (∫ η in (0 : ℝ)..t, g η) / 2
  have hsq : d ^ 2 = b ^ 2 - 4 * a * c := by rw [Real.sq_sqrt hΔ, quadDisc_apply]
  simp only [quadPosCharG_apply, gammaPlus_apply, gammaMinus_apply,
    show -√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 = -θ by dsimp [d, θ]; ring]
  rw [← Real.cosh_add_sinh θ, ← Real.cosh_sub_sinh θ,
    show Real.cosh θ - Real.sinh θ = Real.cosh θ + -Real.sinh θ from sub_eq_add_neg _ _,
    show Real.cosh θ + Real.sinh θ = Real.cosh θ - -Real.sinh θ by ring,
    quadPos_exp_ratio_scalar (a := a) (b := b) (c := c) (d := d) ha hsq]
  dsimp [d, θ]; ring

/-- Hyperbolic `cosh`/`sinh` form of `quadPosFront`. -/
theorem quadPosFront_eq_cosh_sinh (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadPosFront a b c g t =
      2 * c * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) /
        (√(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
          b * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by
  let d := √(quadDisc a b c); let θ := d * (∫ η in (0 : ℝ)..t, g η) / 2
  simp only [quadPosFront_apply, gammaPlus_apply, gammaMinus_apply,
    show -√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 = -θ by dsimp [d, θ]; ring]
  rw [← Real.cosh_add_sinh θ, ← Real.cosh_sub_sinh θ,
    show 2 * c * (Real.cosh θ + Real.sinh θ - (Real.cosh θ - Real.sinh θ)) =
      2 * (2 * c * Real.sinh θ) by ring,
    show (b + d) * (Real.cosh θ - Real.sinh θ) - (b - d) * (Real.cosh θ + Real.sinh θ) =
      2 * (d * Real.cosh θ - b * Real.sinh θ) by ring]
  by_cases hD : d * Real.cosh θ - b * Real.sinh θ = 0
  · dsimp [d, θ] at hD ⊢; rw [hD, mul_zero, div_zero, div_zero]
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero hD) hD]; dsimp [d, θ]; ring

theorem quadPosFront_eq_smallTimeFront {a b c : ℝ} (hΔ : 0 < quadDisc a b c) (g : ℝ → ℝ)
    (t : ℝ) :
    quadPosFront a b c g t =
      quadSmallTimeFront c b
        (2 * Real.tanh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) /
          √(quadDisc a b c)) := by
  let d := √(quadDisc a b c); let θ := d * (∫ η in (0 : ℝ)..t, g η) / 2
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'; have hc := (Real.cosh_pos θ).ne'
  rw [quadPosFront_eq_cosh_sinh, quadSmallTimeFront_apply, Real.tanh_eq_sinh_div_cosh]
  by_cases hD : d * Real.cosh θ - b * Real.sinh θ = 0
  · have hD' : 1 - b * (2 * (Real.sinh θ / Real.cosh θ) / d) / 2 = 0 := by
      field_simp [hd, hc]; linarith
    dsimp [d, θ] at hD ⊢; rw [hD, hD', div_zero, div_zero]
  · have hD' : 1 - b * (2 * (Real.sinh θ / Real.cosh θ) / d) / 2 ≠ 0 := fun h ↦ hD (by
      field_simp [hd, hc] at h; linarith)
    dsimp [d, θ] at hD ⊢; field_simp [hd, hc, hD, hD']

theorem two_mul_quadPosCharF_add_b {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    (g : ℝ → ℝ) (t s : ℝ)
    (hden : √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) ≠ 0) :
    2 * a * quadPosCharF a b c g t s + b =
      √(quadDisc a b c) *
        ((2 * a * s + b) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
          √(quadDisc a b c) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
        (√(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
          (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) :=
  (quadPosCharF_eq_cosh_sinh ha hΔ.le g t s) ▸
    quadPos_lin_scalar (by rw [Real.sq_sqrt hΔ.le, quadDisc_apply]) hden

theorem two_mul_quadPosCharG_add_b {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    (g : ℝ → ℝ) (t x : ℝ)
    (hden : √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
      (2 * a * x + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) ≠ 0) :
    2 * a * quadPosCharG a b c g t x + b =
      √(quadDisc a b c) *
        ((2 * a * x + b) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
          √(quadDisc a b c) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) /
        (√(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
          (2 * a * x + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) := by
  rw [quadPosCharG_eq_cosh_sinh ha hΔ.le g t x]
  simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
    quadPos_lin_scalar (a := a) (b := b) (c := c) (d := √(quadDisc a b c))
      (by rw [Real.sq_sqrt hΔ.le, quadDisc_apply]) (s := x)
      (ch := Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2))
      (sh := -Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2))
      (by simpa only [mul_neg, sub_neg_eq_add] using hden)

/-- Exact left inverse `G(t; F(t; s)) = s` for `Δ > 0` when the denominator of `F` is nonzero. -/
theorem quadPosCharG_quadPosCharF {a b c : ℝ} {g : ℝ → ℝ} {t s : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c)
    (hden : √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) ≠ 0) :
    quadPosCharG a b c g t (quadPosCharF a b c g t s) = s := by
  let d := √(quadDisc a b c); let θ := d * (∫ η in (0 : ℝ)..t, g η) / 2
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  obtain ⟨hden_eq, hinv_eq⟩ := quadPos_inv_scalar hd (Real.cosh_sq_sub_sinh_sq θ) hden
  have hF := two_mul_quadPosCharF_add_b ha hΔ g t s hden
  have hdenG : d * Real.cosh θ + (2 * a * quadPosCharF a b c g t s + b) * Real.sinh θ ≠ 0 := by
    rw [hF, show d * Real.cosh θ + _ = d ^ 2 / _ from hden_eq]
    exact div_ne_zero (pow_ne_zero 2 hd) hden
  have hG := two_mul_quadPosCharG_add_b ha hΔ g t (quadPosCharF a b c g t s) hdenG
  rw [hF] at hG
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (by linarith [hG, hinv_eq])

/-- Exact right inverse `F(t; G(t; x)) = x` for `Δ > 0` when the denominator of `G` is nonzero. -/
theorem quadPosCharF_quadPosCharG {a b c : ℝ} {g : ℝ → ℝ} {t x : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c)
    (hden : √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
      (2 * a * x + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) ≠ 0) :
    quadPosCharF a b c g t (quadPosCharG a b c g t x) = x := by
  let d := √(quadDisc a b c); let θ := d * (∫ η in (0 : ℝ)..t, g η) / 2
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hcs : Real.cosh θ ^ 2 - (-Real.sinh θ) ^ 2 = 1 := by
    simpa only [neg_sq] using Real.cosh_sq_sub_sinh_sq θ
  obtain ⟨hden_eq, hinv_eq⟩ := quadPos_inv_scalar hd hcs
    (w := 2 * a * x + b) (ch := Real.cosh θ) (sh := -Real.sinh θ)
    (by simpa only [mul_neg, sub_neg_eq_add] using hden)
  have hG := two_mul_quadPosCharG_add_b ha hΔ g t x hden
  have hdenF : d * Real.cosh θ - (2 * a * quadPosCharG a b c g t x + b) * Real.sinh θ ≠ 0 := by
    rw [hG, show d * Real.cosh θ - _ = d ^ 2 / (d * Real.cosh θ + (2 * a * x + b) * Real.sinh θ)
      by simpa only [mul_neg, neg_mul, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hden_eq]
    exact div_ne_zero (pow_ne_zero 2 hd) hden
  have hF := two_mul_quadPosCharF_add_b ha hΔ g t (quadPosCharG a b c g t x) hdenF
  rw [hG] at hF
  rw [show d * _ / _ = 2 * a * x + b by
    simpa only [mul_neg, neg_mul, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hinv_eq] at hF
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (by linarith)

/-- Time-reversal symmetry `G(t; x) = F(-t; x)` for `Δ > 0` when `g` is even. -/
theorem quadPosCharG_eq_time_neg {a b c : ℝ} {g : ℝ → ℝ} (hg : Function.Even g) (t x : ℝ) :
    quadPosCharG a b c g t x = quadPosCharF a b c g (-t) x := by
  simp only [quadPosCharG_apply, quadPosCharF_apply, integral_neg_of_even hg, mul_neg, neg_mul,
    neg_neg]

private lemma quadPos_interval_avoid_roots {a b c s x d : ℝ} (hΔ : 0 < quadDisc a b c)
    (hd : d = √(quadDisc a b c)) (hx_m : 0 < (2 * a * s + b - d) * (2 * a * x + b - d))
    (hx_p : 0 < (2 * a * s + b + d) * (2 * a * x + b + d)) :
    ∀ z ∈ uIcc s x, (2 * a * z + b) ^ 2 ≠ quadDisc a b c := by
  have hm := linear_uIcc_nz_of_same_sign (a := a) (b := b - d) (s := s) (x := x)
    (by simpa [sub_eq_add_neg, add_assoc] using hx_m)
  have hp := linear_uIcc_nz_of_same_sign (a := a) (b := b + d) (s := s) (x := x)
    (by simpa [add_assoc] using hx_p)
  intro z hz heq
  have hsq : d ^ 2 = quadDisc a b c := hd ▸ Real.sq_sqrt hΔ.le
  rw [← hsq] at heq
  rcases mul_eq_zero.mp (by linear_combination heq :
    (2 * a * z + (b - d)) * (2 * a * z + (b + d)) = 0) with h | h
  · exact hm z hz h
  · exact hp z hz h

private lemma integral_inv_quadPos_branch {a b c x y σ ch sh : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c)
    (hpos : 0 < √(quadDisc a b c) * ch - (2 * a * x + b) * sh)
    (hcs_p : ch + sh = Real.exp σ) (hcs_m : ch - sh = Real.exp (-σ))
    (hy : 2 * a * y + b = √(quadDisc a b c) * ((2 * a * x + b) * ch - √(quadDisc a b c) * sh) /
      (√(quadDisc a b c) * ch - (2 * a * x + b) * sh)) :
    ∫ z in x..y, (quadChemo a b c z)⁻¹ = 2 * σ / √(quadDisc a b c) := by
  let d := √(quadDisc a b c); let D := d * ch - (2 * a * x + b) * sh
  have hd_pos := Real.sqrt_pos.mpr hΔ; have hd_sq : d ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ.le
  have hx_p : 2 * a * x + b + d ≠ 0 := fun h ↦ hx (by
    rw [← hd_sq]; linear_combination (2 * a * x + b - d) * h)
  have hx_m : 2 * a * x + b - d ≠ 0 := fun h ↦ hx (by
    rw [← hd_sq]; linear_combination (2 * a * x + b + d) * h)
  have hm : 2 * a * y + b - d = d * (2 * a * x + b - d) * Real.exp σ / D := by
    rw [hy, eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne', ← hcs_p]; ring
  have hp : 2 * a * y + b + d = d * (2 * a * x + b + d) * Real.exp (-σ) / D := by
    rw [hy, eq_div_iff hpos.ne', add_mul, div_mul_cancel₀ _ hpos.ne', ← hcs_m]; ring
  have hxm_pos : 0 < (2 * a * x + b - d) * (2 * a * y + b - d) := by
    rw [hm, mul_div_assoc', show (2 * a * x + b - d) * (d * (2 * a * x + b - d) * Real.exp σ) =
      d * (2 * a * x + b - d) ^ 2 * Real.exp σ by ring]
    exact div_pos (mul_pos (mul_pos hd_pos (sq_pos_of_ne_zero hx_m)) (Real.exp_pos σ)) hpos
  have hxp_pos : 0 < (2 * a * x + b + d) * (2 * a * y + b + d) := by
    rw [hp, mul_div_assoc', show (2 * a * x + b + d) * (d * (2 * a * x + b + d) * Real.exp (-σ)) =
      d * (2 * a * x + b + d) ^ 2 * Real.exp (-σ) by ring]
    exact div_pos (mul_pos (mul_pos hd_pos (sq_pos_of_ne_zero hx_p)) (Real.exp_pos (-σ))) hpos
  have hfrac : (2 * a * y + b - d) / (2 * a * y + b + d) =
      ((2 * a * x + b - d) / (2 * a * x + b + d)) * Real.exp (2 * σ) := by
    rw [hm, hp, div_div_div_cancel_right₀ hpos.ne',
      show 2 * σ = σ - (-σ) by ring, Real.exp_sub]
    field_simp [hd_pos.ne', hx_p, (Real.exp_pos (-σ)).ne']
    exact div_self hd_pos.ne'
  rw [integral_inv_quadPos_eq ha hΔ (quadPos_interval_avoid_roots hΔ rfl hxm_pos hxp_pos), hfrac,
    abs_mul, abs_of_pos (Real.exp_pos _), Real.log_mul
      (abs_ne_zero.mpr (div_ne_zero hx_m hx_p)) (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hd_pos.ne']; ring

/-- `quadPosCharF` solves `separableCharCond` on a non-singular branch. -/
theorem separableCharCond_quadPosCharF {a b c : ℝ} {g : ℝ → ℝ} {t s : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hs : (2 * a * s + b) ^ 2 ≠ quadDisc a b c)
    (hpos : 0 < √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) :
    separableCharCond (quadChemo a b c) g s (quadPosCharF a b c g t s) t := by
  let θ := √(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2
  rw [separableCharCond_iff, integral_inv_quadPos_branch ha hΔ hs hpos (Real.cosh_add_sinh θ)
    (Real.cosh_sub_sinh θ) (two_mul_quadPosCharF_add_b ha hΔ g t s hpos.ne')]
  have hd : √(quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'; dsimp [θ]; field_simp [hd]

/-- `quadPosCharG` solves `separableCharCond` on a non-singular branch. -/
theorem separableCharCond_quadPosCharG {a b c : ℝ} {g : ℝ → ℝ} {t x : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c)
    (hpos : 0 < √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) +
      (2 * a * x + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2)) :
    separableCharCond (quadChemo a b c) g (quadPosCharG a b c g t x) x t := by
  let θ := √(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2
  have hpos' : 0 < √(quadDisc a b c) * Real.cosh θ - (2 * a * x + b) * (-Real.sinh θ) := by
    simpa only [mul_neg, sub_neg_eq_add] using hpos
  have h := integral_inv_quadPos_branch ha hΔ hx (σ := -θ) (ch := Real.cosh θ) (sh := -Real.sinh θ)
    hpos' (Real.cosh_sub_sinh θ) (by rw [sub_neg_eq_add, neg_neg]; exact Real.cosh_add_sinh θ)
    (by rw [two_mul_quadPosCharG_add_b ha hΔ g t x hpos.ne']; ring)
  rw [separableCharCond_iff, intervalIntegral.integral_symm x _, h]
  have hd : √(quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'; dsimp [θ]; field_simp [hd]

/-- ODE verification `d/dt quadPosCharF = quadChemo(quadPosCharF) * g(t)` for `Δ > 0`. -/
theorem hasDerivAt_quadPosCharF {a b c : ℝ} {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) {t s : ℝ} (ht : t ∈ I) (hg : ContinuousOn g I)
    (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    (hden : √(quadDisc a b c) * Real.cosh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) -
      (2 * a * s + b) * Real.sinh (√(quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2) ≠ 0) :
    HasDerivAt (fun τ ↦ quadPosCharF a b c g τ s)
      (quadChemo a b c (quadPosCharF a b c g t s) * g t) t := by
  let d := √(quadDisc a b c); let w := 2 * a * s + b
  have hd_sq : d ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ.le
  let θ : ℝ → ℝ := fun τ ↦ d * (∫ η in (0 : ℝ)..τ, g η) / 2
  have hθ : HasDerivAt θ (d * g t / 2) t :=
    (((hasDerivAt_integral_of_continuousOn hI hIc h0 hg ht).const_mul d).div_const 2).congr_deriv
      (by ring)
  let N : ℝ → ℝ := fun τ ↦ w * Real.cosh (θ τ) - d * Real.sinh (θ τ)
  let D : ℝ → ℝ := fun τ ↦ d * Real.cosh (θ τ) - w * Real.sinh (θ τ)
  have hN : HasDerivAt N (-D t * (d * g t / 2)) t :=
    ((((Real.hasDerivAt_cosh (θ t)).comp t hθ).const_mul w).fun_sub
      (((Real.hasDerivAt_sinh (θ t)).comp t hθ).const_mul d)).congr_deriv (by dsimp [D]; ring)
  have hD : HasDerivAt D (-N t * (d * g t / 2)) t :=
    ((((Real.hasDerivAt_cosh (θ t)).comp t hθ).const_mul d).fun_sub
      (((Real.hasDerivAt_sinh (θ t)).comp t hθ).const_mul w)).congr_deriv (by dsimp [N]; ring)
  have hcongr : (fun τ ↦ quadPosCharF a b c g τ s) =ᶠ[𝓝 t]
      fun τ ↦ (d * (N τ / D τ) - b) / (2 * a) := by
    filter_upwards [hD.continuousAt.eventually_ne hden] with τ hτ
    have hF := two_mul_quadPosCharF_add_b ha hΔ g τ s hτ
    dsimp [N, D, θ, w, d]; field_simp [ha]; linarith
  have hN' : HasDerivAt (fun τ ↦ (d * (N τ / D τ) - b) / (2 * a))
      ((d * ((-D t * (d * g t / 2) * D t - N t * (-N t * (d * g t / 2))) / D t ^ 2)) / (2 * a)) t :=
    (((hN.div hD hden).const_mul d).sub_const b).div_const (2 * a)
  refine (hN'.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have h4 := four_mul_quadChemo_eq a b c (quadPosCharF a b c g t s)
  rw [two_mul_quadPosCharF_add_b ha hΔ g t s hden] at h4
  have h4' : 4 * a * quadChemo a b c (quadPosCharF a b c g t s) =
      d ^ 2 * (N t ^ 2 - D t ^ 2) / D t ^ 2 := by
    have h4_eq : (d * N t / D t) ^ 2 - quadDisc a b c =
        4 * a * quadChemo a b c (quadPosCharF a b c g t s) := by
      simpa [d, N, D, θ, w] using h4.symm
    rw [← h4_eq, eq_div_iff (pow_ne_zero 2 hden), sub_mul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hden)]
    linear_combination D t ^ 2 * hd_sq
  have hqc : quadChemo a b c (quadPosCharF a b c g t s) =
      d ^ 2 * (N t ^ 2 - D t ^ 2) / (4 * a * D t ^ 2) := by
    have h4'' : 4 * a * quadChemo a b c (quadPosCharF a b c g t s) * D t ^ 2 =
        d ^ 2 * (N t ^ 2 - D t ^ 2) := by
      rw [h4', div_mul_cancel₀ _ (pow_ne_zero 2 hden)]
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero four_ne_zero ha) (pow_ne_zero 2 hden))]
    linear_combination h4''
  rw [hqc]
  have hD_ne : D t ≠ 0 := hden
  field_simp [ha, hD_ne]
  ring

/-- Exact hyperbolic profile ratio formula for `Δ > 0` (`g ≡ 1`). -/
theorem quadChemo_quadPosCharG_div {a b c t x : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c)
    (hden : Real.cosh (t * √(quadDisc a b c) / 2) +
      ((2 * a * x + b) / √(quadDisc a b c)) * Real.sinh (t * √(quadDisc a b c) / 2) ≠ 0) :
    quadChemo a b c (quadPosCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x =
      (Real.cosh (t * √(quadDisc a b c) / 2) +
        ((2 * a * x + b) / √(quadDisc a b c)) *
          Real.sinh (t * √(quadDisc a b c) / 2))⁻¹ ^ 2 := by
  let d := √(quadDisc a b c); let θ := t * d / 2; let w := 2 * a * x + b
  have hd := Real.sqrt_pos.mpr hΔ; have hd_sq : d ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ.le
  have hD' : d * Real.cosh θ + w * Real.sinh θ ≠ 0 := fun h ↦ hden (by
    have hmul : d * (Real.cosh θ + w / d * Real.sinh θ) = d * Real.cosh θ + w * Real.sinh θ := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
    rw [h] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hd.ne')
  have hG := two_mul_quadPosCharG_add_b ha hΔ (fun _ ↦ 1) t x (by
    have hθ_eq : √(quadDisc a b c) * (∫ η in (0 : ℝ)..t, (1 : ℝ)) / 2 = θ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      dsimp [θ, d]; ring
    rw [hθ_eq]; exact hD')
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    show √(quadDisc a b c) * t / 2 = θ by dsimp [d, θ]; ring] at hG
  have hcs : Real.cosh θ ^ 2 - (-Real.sinh θ) ^ 2 = 1 := by
    simp only [neg_sq]; exact Real.cosh_sq_sub_sinh_sq θ
  have hsq := quadPos_branch_sq_diff (d := d) (w := w) (ch := Real.cosh θ) (sh := -Real.sinh θ)
    hcs (by simpa only [mul_neg, sub_neg_eq_add] using hD')
  simp only [mul_neg, sub_neg_eq_add] at hsq
  have hnum_diff :
      (d * (w * Real.cosh θ + d * Real.sinh θ) / (d * Real.cosh θ + w * Real.sinh θ)) ^ 2 -
        quadDisc a b c =
      d ^ 2 * (w ^ 2 - quadDisc a b c) / (d * Real.cosh θ + w * Real.sinh θ) ^ 2 := by
    rw [← hd_sq]; exact hsq
  have hquad_ne : w ^ 2 - quadDisc a b c ≠ 0 := sub_ne_zero.mpr hx
  rw [← mul_div_mul_left _ _ (mul_ne_zero four_ne_zero ha), four_mul_quadChemo_eq,
    four_mul_quadChemo_eq, hG]
  change ((d * (w * Real.cosh θ + d * Real.sinh θ) / (d * Real.cosh θ + w * Real.sinh θ)) ^ 2 -
      quadDisc a b c) / (w ^ 2 - quadDisc a b c) = _
  rw [hnum_diff, div_div, mul_comm ((d * Real.cosh θ + w * Real.sinh θ) ^ 2), ← div_div,
    mul_div_cancel_right₀ _ hquad_ne, inv_pow, inv_eq_one_div,
    div_eq_div_iff (pow_ne_zero 2 hD') (pow_ne_zero 2 hden), one_mul, ← mul_pow, mul_add,
    ← mul_assoc, mul_div_cancel₀ _ hd.ne']

/-- Quantitative cubic bound `|θ - tanh θ| ≤ |θ|³ / 3` for all `θ : ℝ`. -/
theorem abs_self_sub_tanh_le (θ : ℝ) : |θ - Real.tanh θ| ≤ |θ| ^ 3 / 3 := by
  have h_nn : ∀ {φ : ℝ}, 0 ≤ φ → 0 ≤ φ - Real.tanh φ ∧ φ - Real.tanh φ ≤ φ ^ 3 / 3 :=
    fun {φ} hφ0 ↦ by
      have hftc : ∀ ψ : ℝ, ψ - Real.tanh ψ = ∫ w in (0 : ℝ)..ψ, Real.tanh w ^ 2 := fun ψ ↦ by
        have hder : ∀ w ∈ uIcc (0 : ℝ) ψ,
            HasDerivAt (fun y ↦ y - Real.tanh y) (Real.tanh w ^ 2) w := fun w _ ↦
          ((hasDerivAt_id' w).sub (Real.hasDerivAt_tanh w)).congr_deriv
            (by rw [← Real.one_sub_tanh_sq w]; ring)
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((Real.continuous_tanh.pow 2).intervalIntegrable 0 ψ)).symm
      rw [hftc φ]
      refine ⟨intervalIntegral.integral_nonneg hφ0 fun _ _ ↦ sq_nonneg _, ?_⟩
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hφ0
        ((Real.continuous_tanh.pow 2).intervalIntegrable 0 φ)
        ((continuous_pow 2).intervalIntegrable 0 φ) fun w hw ↦ by
          have htw0 := Real.tanh_nonneg hw.1
          have htw1 : Real.tanh w ≤ w := by
            linarith [show 0 ≤ w - Real.tanh w from hftc w ▸
              intervalIntegral.integral_nonneg hw.1 fun _ _ ↦ sq_nonneg _]
          simpa only [sq, Pi.pow_apply] using mul_le_mul htw1 htw1 htw0 hw.1
      rwa [integral_sq_zero] at hmono
  rcases le_or_gt 0 θ with h0 | h0
  · obtain ⟨h1, h2⟩ := h_nn h0; rwa [abs_of_nonneg h0, abs_of_nonneg h1]
  · obtain ⟨h1, h2⟩ := h_nn (neg_pos.mpr h0).le; rw [Real.tanh_neg] at h1 h2
    rwa [abs_of_neg h0, show θ - Real.tanh θ = -(-θ - -Real.tanh θ) by ring, abs_neg,
      abs_of_nonneg h1]

/-- Small-angle asymptotics `tanh θ - θ = O(θ³)` as `θ → 0`. -/
theorem tanh_sub_self_isBigO :
    (fun θ : ℝ ↦ Real.tanh θ - θ) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 3, Eventually.of_forall fun θ ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_pow, ← abs_neg (Real.tanh θ - θ), neg_sub, one_div_mul_eq_div]
    using abs_self_sub_tanh_le θ

private lemma quadPos_tanh_param_isBigO {a b c : ℝ} (hΔ : 0 < quadDisc a b c) :
    (fun t : ℝ ↦ 2 * Real.tanh (√(quadDisc a b c) * (∫ _η in (0 : ℝ)..t, (1 : ℝ)) / 2) /
      √(quadDisc a b c) - t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3) := by
  let d := √(quadDisc a b c); have hd : d ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  rw [show (fun t : ℝ ↦ 2 * Real.tanh (d * (∫ _η in (0 : ℝ)..t, (1 : ℝ)) / 2) / d - t) =
      fun t ↦ (2 / d) * (Real.tanh (t * d / 2) - t * d / 2) by
    ext t; simp [show d * t / 2 = t * d / 2 by ring]; field_simp [hd]]
  exact ((comp_scale_isBigO (d / 2) tanh_sub_self_isBigO).congr (fun t ↦ by ring_nf)
    (fun _ ↦ rfl)).const_mul_left (2 / d)

/-- Wavefront asymptotic `quadPosFront = c t / (1 - b t / 2) + O(t³)` as `t → 0` (L547). -/
theorem quadPosFront_sub_smallTimeFront_isBigO {a b c : ℝ} (hΔ : 0 < quadDisc a b c) :
    (fun t : ℝ ↦ quadPosFront a b c (fun _ ↦ 1) t - quadSmallTimeFront c b t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ 3) :=
  (smallTimeFront_sub_isBigO c b (quadPos_tanh_param_isBigO hΔ)).congr
    (fun t ↦ by rw [quadPosFront_eq_smallTimeFront hΔ]) (fun _ ↦ rfl)

/-- Relative error form `quadPosFront = c t / (1 - b t / 2) * (1 + O(t²))` for `c ≠ 0`. -/
theorem quadPosFront_rel_smallTimeFront {a b c : ℝ} (hΔ : 0 < quadDisc a b c) (hc : c ≠ 0) :
    ∃ r : ℝ → ℝ, r =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        quadPosFront a b c (fun _ ↦ 1) t = quadSmallTimeFront c b t * (1 + r t) := by
  obtain ⟨r, hrO, hreq⟩ := smallTimeFront_rel_isBigO (b := b) hc
    (by simp) (quadPos_tanh_param_isBigO hΔ)
  exact ⟨r, hrO, hreq.mono fun t ht ↦ by rwa [← quadPosFront_eq_smallTimeFront hΔ] at ht⟩

/-- Small-angle asymptotics `cosh θ - 1 = O(θ²)` as `θ → 0`. -/
theorem cosh_sub_one_isBigO :
    (fun θ : ℝ ↦ Real.cosh θ - 1) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 2) := by
  have hp : (fun θ : ℝ ↦ Real.exp θ - (1 + θ)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.exp_sub_sum_range_isBigO_pow 2
  have hn : (fun θ : ℝ ↦ Real.exp (-θ) - (1 - θ)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 2) :=
    (hp.comp_tendsto (continuous_neg.tendsto' 0 0 neg_zero)).congr
      (fun θ ↦ by dsimp; ring_nf) (fun θ ↦ by dsimp; rw [neg_sq])
  exact ((hp.add hn).const_mul_left (1 / 2)).congr (fun θ ↦ by rw [Real.cosh_eq]; ring)
    (fun _ ↦ rfl)

/-- Small-angle asymptotics `sinh θ - θ = O(θ³)` as `θ → 0`. -/
theorem sinh_sub_self_isBigO :
    (fun θ : ℝ ↦ Real.sinh θ - θ) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) := by
  have hp : (fun θ : ℝ ↦ Real.exp θ - (1 + θ + θ ^ 2 / 2)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_assoc] using
      Real.exp_sub_sum_range_isBigO_pow 3
  have hneg3 : (fun θ : ℝ ↦ (-θ) ^ 3) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun θ ↦ by
      simp only [Real.norm_eq_abs, abs_pow, abs_neg, one_mul, le_rfl])
  have hn : (fun θ : ℝ ↦ Real.exp (-θ) - (1 - θ + θ ^ 2 / 2)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) :=
    ((hp.comp_tendsto (continuous_neg.tendsto' 0 0 neg_zero)).congr
      (fun θ ↦ by dsimp; ring) (fun _ ↦ rfl)).trans hneg3
  exact ((hp.sub hn).const_mul_left (1 / 2)).congr (fun θ ↦ by rw [Real.sinh_eq]; ring)
    (fun _ ↦ rfl)

private lemma hyp_ratio_sub_linear_scalar (θ u C S : ℝ) (hD : 1 + u * θ + (C + u * S) ≠ 0) :
    (1 + u * θ + (C + u * S))⁻¹ ^ 2 - (1 - 2 * u * θ) =
      ((3 * u ^ 2 + 2 * u ^ 3 * θ) * θ ^ 2 -
        (C + u * S) * (2 + 2 * u * θ + (C + u * S)) * (1 - 2 * u * θ)) /
      (1 + u * θ + (C + u * S)) ^ 2 := by
  rw [inv_pow, inv_eq_one_div, eq_div_iff (pow_ne_zero 2 hD), sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hD)]; ring

/-- Small-time linear profile ratio `f(G(t; x)) / f(x) = 1 - (b + 2 a x) t + O(t²)` (`Δ > 0`). -/
theorem quadChemo_quadPosCharG_div_sub_linear_isBigO {a b c x : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c) :
    (fun t : ℝ ↦ quadChemo a b c (quadPosCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x -
        (1 - (b + 2 * a * x) * t)) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) := by
  let d := √(quadDisc a b c); let u := (2 * a * x + b) / d; let θ : ℝ → ℝ := fun t ↦ t * d / 2
  let C : ℝ → ℝ := fun t ↦ Real.cosh (θ t) - 1; let S : ℝ → ℝ := fun t ↦ Real.sinh (θ t) - θ t
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ
  have hθ0 : Tendsto θ (𝓝 0) (𝓝 0) := by
    simpa [θ] using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const d).div_const 2
  have hC0 : Tendsto C (𝓝 0) (𝓝 0) := by
    simpa [C] using (Real.continuous_cosh.tendsto 0 |>.comp hθ0).sub_const 1
  have hS0 : Tendsto S (𝓝 0) (𝓝 0) := by
    simpa [S] using (Real.continuous_sinh.tendsto 0 |>.comp hθ0).sub hθ0
  have hD0 : Tendsto (fun t ↦ 1 + u * θ t + (C t + u * S t)) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hθ0.const_mul u)).add (hC0.add (hS0.const_mul u))
  have hC_O : C =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    (comp_scale_isBigO (d / 2) cosh_sub_one_isBigO).congr
      (fun t ↦ congrArg (Real.cosh · - 1) (by dsimp [θ]; ring)) (fun _ ↦ rfl)
  have hS_O : S =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    ((comp_scale_isBigO (d / 2) sinh_sub_self_isBigO).congr
      (fun t ↦ congrArg (fun z ↦ Real.sinh z - z) (by dsimp [θ]; ring)) (fun _ ↦ rfl)).trans
      isBigO_pow_three_le_two
  have hθ2_O : (fun t ↦ θ t ^ 2) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    (comp_scale_isBigO (k := 2) (f := fun z ↦ z ^ 2) (d / 2) (Asymptotics.isBigO_refl _ _)).congr
      (fun t ↦ congrArg (· ^ 2) (by dsimp [θ]; ring)) (fun _ ↦ rfl)
  have ha1 := ((isBigO_const_of_tendsto (by simpa using
    (tendsto_const_nhds (x := 3 * u ^ 2)).add (hθ0.const_mul (2 * u ^ 3)))).mul hθ2_O).congr
    (fun _ ↦ rfl) (fun t ↦ one_mul (t ^ 2))
  have ha2 : (fun t ↦ (2 + 2 * u * θ t + (C t + u * S t)) * (1 - 2 * u * θ t))
      =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := isBigO_const_of_tendsto (by
    simpa using ((tendsto_const_nhds.add (hθ0.const_mul (2 * u))).add
      (hC0.add (hS0.const_mul u))).mul (tendsto_const_nhds.sub (hθ0.const_mul (2 * u))))
  have hnum_O : (fun t ↦ (3 * u ^ 2 + 2 * u ^ 3 * θ t) * θ t ^ 2 -
      (C t + u * S t) * (2 + 2 * u * θ t + (C t + u * S t)) * (1 - 2 * u * θ t))
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
    ha1.sub (((hC_O.add (hS_O.const_mul_left u)).mul ha2).congr
      (fun _ ↦ (mul_assoc _ _ _).symm) (fun t ↦ mul_one (t ^ 2)))
  have hinv_O := isBigO_const_of_tendsto (by simpa using (hD0.pow 2).inv₀ (by norm_num))
  refine ((hnum_O.mul hinv_O).congr (fun _ ↦ rfl) (fun t ↦ mul_one (t ^ 2))).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hD0.eventually_ne one_ne_zero] with t hD
  have hD' : Real.cosh (θ t) + u * Real.sinh (θ t) ≠ 0 := by
    simpa only [C, S, show 1 + u * θ t + (Real.cosh (θ t) - 1 + u * (Real.sinh (θ t) - θ t)) =
      Real.cosh (θ t) + u * Real.sinh (θ t) by ring] using hD
  rw [quadChemo_quadPosCharG_div ha hΔ hx hD',
    show (b + 2 * a * x) * t = 2 * u * θ t by dsimp [u, θ]; field_simp [hd_pos.ne']; ring,
    show Real.cosh (θ t) + u * Real.sinh (θ t) = 1 + u * θ t + (C t + u * S t) by
      dsimp [C, S]; ring, hyp_ratio_sub_linear_scalar (θ t) u (C t) (S t) hD, div_eq_mul_inv]

/-- Small-`u₀` (`O(u₀²)`) link via `charDensitySol_separable_small_u0_isBigO` for `Δ > 0`. -/
theorem quadPos_small_u0_isBigO {a b c : ℝ} (ha : a ≠ 0) (hΔ : 0 < quadDisc a b c)
    {t x : ℝ} (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c)
    (hpos : 0 < Real.cosh (t * √(quadDisc a b c) / 2) +
      ((2 * a * x + b) / √(quadDisc a b c)) * Real.sinh (t * √(quadDisc a b c) / 2)) :
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadPosCharF a b c (fun _ ↦ 1) η (quadPosCharG a b c (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t -
          u₀ * Real.exp t *
            (quadChemo a b c (quadPosCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x))
      =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadPosCharF a b c (fun _ ↦ 1) η (quadPosCharG a b c (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t -
          u₀ * Real.exp t *
            (quadChemo a b c (quadPosCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  let d := √(quadDisc a b c); let w := 2 * a * x + b; let θ := t * d / 2
  let s := quadPosCharG a b c (fun _ ↦ 1) t x
  let F_curve : ℝ → ℝ := fun η ↦ quadPosCharF a b c (fun _ ↦ 1) η s
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hΔ
  have hd_sq : d ^ 2 = quadDisc a b c := Real.sq_sqrt hΔ.le
  have hDt_pos : 0 < d * Real.cosh θ + w * Real.sinh θ := by
    have hmul := mul_pos hd_pos hpos
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd_pos.ne'] at hmul
  have hDt_int : 0 < d * Real.cosh (d * (∫ η in (0 : ℝ)..t, (1 : ℝ)) / 2) +
      w * Real.sinh (d * (∫ η in (0 : ℝ)..t, (1 : ℝ)) / 2) := by
    simpa [mul_comm d t, θ] using hDt_pos
  have hG_eq : 2 * a * s + b = d * (w * Real.cosh θ + d * Real.sinh θ) /
      (d * Real.cosh θ + w * Real.sinh θ) := by
    have h := two_mul_quadPosCharG_add_b ha hΔ (fun _ ↦ 1) t x hDt_int.ne'
    have hθ_eq : √(quadDisc a b c) * (∫ η in (0 : ℝ)..t, (1 : ℝ)) / 2 = θ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      dsimp [θ, d]; ring
    rw [hθ_eq] at h; exact h
  have hD_η : ∀ η ∈ uIcc (0 : ℝ) t, 0 < d * Real.cosh (d * (∫ ξ in (0 : ℝ)..η, (1 : ℝ)) / 2) -
      (2 * a * s + b) * Real.sinh (d * (∫ ξ in (0 : ℝ)..η, (1 : ℝ)) / 2) := fun η hη ↦ by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    let φ := η * d / 2
    have hid : ∀ σ : ℝ, (d + w) * Real.exp (2 * σ) + (d - w) =
        2 * (d * Real.cosh σ + w * Real.sinh σ) * Real.exp σ := fun σ ↦ by
      rw [show 2 * σ = σ + σ by ring, Real.exp_add, ← Real.cosh_add_sinh σ]
      linear_combination -(d - w) * Real.cosh_sq_sub_sinh_sq σ
    have hexp : Real.exp (2 * (θ - φ)) ∈ uIcc 1 (Real.exp (2 * θ)) := by
      have hdiff : θ - φ ∈ uIcc 0 θ := by
        simpa [θ, φ, sub_mul, mul_div_assoc] using sub_mul_mem_uIcc (by positivity) hη
      rw [← Real.exp_zero]; rcases mem_uIcc.mp hdiff with ⟨_, _⟩ | ⟨_, _⟩
      · exact mem_uIcc_of_between (.inl ⟨Real.exp_le_exp.mpr (by linarith),
          Real.exp_le_exp.mpr (by linarith)⟩)
      · exact mem_uIcc_of_between (.inr ⟨Real.exp_le_exp.mpr (by linarith),
          Real.exp_le_exp.mpr (by linarith)⟩)
    have haff := affine_pos_on_uIcc (A := d + w) (B := d - w) (by linarith)
      (hid θ ▸ mul_pos (mul_pos two_pos hDt_pos) (Real.exp_pos θ)) hexp
    have hpos_num : 0 < d * Real.cosh (θ - φ) + w * Real.sinh (θ - φ) := by
      rw [hid (θ - φ)] at haff; nlinarith [Real.exp_pos (θ - φ)]
    rw [show d * Real.cosh (d * η / 2) - (2 * a * s + b) * Real.sinh (d * η / 2) =
        d * (d * Real.cosh (θ - φ) + w * Real.sinh (θ - φ)) /
          (d * Real.cosh θ + w * Real.sinh θ) by
      rw [hG_eq, Real.cosh_sub, Real.sinh_sub, show d * η / 2 = φ by ring,
        eq_div_iff hDt_pos.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hDt_pos.ne']; ring]
    exact div_pos (mul_pos hd_pos hpos_num) hDt_pos
  have hs_ne : (2 * a * s + b) ^ 2 - d ^ 2 ≠ 0 := by
    have hcs : Real.cosh θ ^ 2 - (-Real.sinh θ) ^ 2 = 1 := by
      simp only [neg_sq]; exact Real.cosh_sq_sub_sinh_sq θ
    have hsq := quadPos_branch_sq_diff (d := d) (w := w) (ch := Real.cosh θ) (sh := -Real.sinh θ)
      hcs (by simpa only [mul_neg, sub_neg_eq_add] using hDt_pos.ne')
    simp only [mul_neg, sub_neg_eq_add] at hsq; rw [hG_eq, hsq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_pos.ne') (sub_ne_zero.mpr (hd_sq ▸ hx)))
      (pow_ne_zero 2 hDt_pos.ne')
  have hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, quadChemo a b c (F_curve η) ≠ 0 := fun η hη ↦ by
    have hDη := (hD_η η hη).ne'
    let θη := d * (∫ ξ in (0 : ℝ)..η, (1 : ℝ)) / 2
    have hsq := quadPos_branch_sq_diff (d := d) (w := 2 * a * s + b) (ch := Real.cosh θη)
      (sh := Real.sinh θη) (Real.cosh_sq_sub_sinh_sq θη) hDη
    rw [quadChemo_ne_zero_iff_sq_ne_disc ha, ← hd_sq, ← sub_ne_zero,
      two_mul_quadPosCharF_add_b ha hΔ (fun _ ↦ 1) η s hDη, hsq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_pos.ne') hs_ne) (pow_ne_zero 2 hDη)
  exact quadChemo_small_u0_of_curve (F_curve := F_curve) (quadPosCharF_zero ha hΔ _ s)
    (quadPosCharF_quadPosCharG ha hΔ hDt_int.ne') (fun η hη ↦ by
      simpa [F_curve] using hasDerivAt_quadPosCharF isOpen_univ convex_univ.ordConnected
        (mem_univ 0) (mem_univ η) continuousOn_const ha hΔ (hD_η η hη).ne') hf_nz

/-- Small-time error of `quadPosSmallTimeProfile` against the leading `O(u₀)` profile (`L549`). -/
theorem quadPosSmallTimeProfile_sub_isBigO {a b c x : ℝ} (ha : a ≠ 0)
    (hΔ : 0 < quadDisc a b c) (hx : (2 * a * x + b) ^ 2 ≠ quadDisc a b c) (u₀ : ℝ) :
    (fun t : ℝ ↦ u₀ * Real.exp t *
        (quadChemo a b c (quadPosCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x) -
        quadPosSmallTimeProfile a b t x u₀)
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) := by
  simpa only [quadPosSmallTimeProfile_apply] using
    mul_exp_sub_isBigO u₀ (quadChemo_quadPosCharG_div_sub_linear_isBigO ha hΔ hx)

end QuadDiscPos

end Papers.arxiv_2210_14217
