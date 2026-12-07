module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Quadratic Chemotaxis Cases and Small-Time Asymptotics

Formalization in Lean with standard Lean axioms of Section 2.3.2 of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217`), covering quadratic separable chemotaxis
`α(t, x) = (a x² + b x + c) g(t)` across all three discriminant regimes `Δ = b² - 4 a c`:
1. `Δ = 0` (`b² = 4 a c`, `a ≠ 0`): `quadZeroCharF`, `quadZeroCharG`, `quadZeroFront`,
   `quadZeroFrontAlt`, `quadZeroSmallU0Approx`, inverses, ODE, `separableCharCond`, and `O(u₀²)`.
2. `Δ < 0`: `quadNegCharF`, `quadNegCharG`, `quadNegFront`, `quadNegSmallTimeApprox`, arctan
   integral, inverses, ODE, tangent ratio, `tan θ - θ` bounds, `O(t³)` asymptotics, and `O(u₀²)`.
3. `Δ > 0`: `gammaPlus`, `gammaMinus`, `quadPosCharF`, `quadPosCharG`, `quadPosFront`,
   `quadPosSmallTimeProfile`, log integral, `cosh`/`sinh` forms, inverses, ODE, `θ - tanh θ`
   bounds, `O(t³)` wavefront / `O(t²)` profile asymptotics, and `O(u₀²)`.

## Source correspondence & errata

* `template_v1.2.tex`: Section 2.3.2 (lines 468–552;
  `eq:FG_q1`, `eq:xstar_q1`, `eq:FG_q2`, `eq:xstar_q2`, `app1`, `eq:FG_q3`, `eq:xstar_q3`).
* Verified errata in Section 2.3.2 (`Δ > 0`, lines 546–551):
  1. Lines 546, 548, and 551 print `t √(-Δ) / 2` instead of `t √Δ / 2` despite `Δ > 0`; all
     formal statements use `t √Δ / 2`.
  2. Line 549 displays `u(x, t) = u₀ eᵗ (1 - (b + 2 a x) t)` without `+ O(t²)` (and `+ O(u₀²)`);
     both remainders are proved explicitly here.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

/-! ### 0. Shared quadratic profile definitions and helpers -/

section SharedQuadratic

/-- Spatial quadratic chemotaxis profile `f(x) = a x² + b x + c`. -/
def quadChemo (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c
theorem quadChemo_def (a b c : ℝ) : quadChemo a b c = fun x ↦ a * x ^ 2 + b * x + c := by rfl
@[simp, grind =] theorem quadChemo_apply (a b c x : ℝ) :
    quadChemo a b c x = a * x ^ 2 + b * x + c := by rfl

/-- Quadratic discriminant `Δ = b² - 4 a c`. -/
def quadDisc (a b c : ℝ) : ℝ := b ^ 2 - 4 * a * c
theorem quadDisc_def (a b : ℝ) : quadDisc a b = fun c ↦ b ^ 2 - 4 * a * c := by rfl
@[simp, grind =] theorem quadDisc_apply (a b c : ℝ) :
    quadDisc a b c = b ^ 2 - 4 * a * c := by rfl

/-- Small-time universal quadratic wavefront approximation `c t / (1 - b t / 2)`. -/
noncomputable def quadSmallTimeFront (c b t : ℝ) : ℝ := c * t / (1 - b * t / 2)
theorem quadSmallTimeFront_def (c b : ℝ) :
    quadSmallTimeFront c b = fun t ↦ c * t / (1 - b * t / 2) := by rfl
@[simp, grind =] theorem quadSmallTimeFront_apply (c b t : ℝ) :
    quadSmallTimeFront c b t = c * t / (1 - b * t / 2) := by rfl

theorem hasDerivAt_quadChemo (a b c x : ℝ) : HasDerivAt (quadChemo a b c) (2 * a * x + b) x :=
  ((((hasDerivAt_pow 2 x).const_mul a).fun_add
    ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by simp; ring)

theorem deriv_quadChemo (a b c x : ℝ) : deriv (quadChemo a b c) x = 2 * a * x + b :=
  (hasDerivAt_quadChemo a b c x).deriv

theorem continuous_quadChemo (a b c : ℝ) : Continuous (quadChemo a b c) := by
  simp only [quadChemo_def]; fun_prop

theorem four_mul_quadChemo_eq (a b c x : ℝ) :
    4 * a * quadChemo a b c x = (2 * a * x + b) ^ 2 - quadDisc a b c := by
  simp only [quadChemo_apply, quadDisc_apply]; ring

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

end SharedQuadratic

/-! ### 1. Case `Δ = 0` (`b² = 4 a c`, `a ≠ 0`, L476–497) -/

section QuadDiscZero

/-- Forward characteristic `F(t; s)` for `Δ = 0` (`eq:FG_q1`). -/
noncomputable def quadZeroCharF (a b : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (4 * a * s + 2 * a * b * s * (∫ η in (0 : ℝ)..t, g η) + b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) /
    (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η) - 4 * a ^ 2 * s * (∫ η in (0 : ℝ)..t, g η))
theorem quadZeroCharF_def (a b : ℝ) (g : ℝ → ℝ) : quadZeroCharF a b g = fun t s ↦
    (4 * a * s + 2 * a * b * s * (∫ η in (0 : ℝ)..t, g η) + b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) /
      (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η) -
        4 * a ^ 2 * s * (∫ η in (0 : ℝ)..t, g η)) := by rfl
@[simp, grind =] theorem quadZeroCharF_apply (a b : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    quadZeroCharF a b g t s = (4 * a * s + 2 * a * b * s * (∫ η in (0 : ℝ)..t, g η) +
      b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) / (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η) -
        4 * a ^ 2 * s * (∫ η in (0 : ℝ)..t, g η)) := by rfl

/-- Backward characteristic `G(t; x)` for `Δ = 0` (`eq:FG_q1`). -/
noncomputable def quadZeroCharG (a b : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (4 * a * x - 2 * a * b * (∫ η in (0 : ℝ)..t, g η) * x - b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) /
    (4 * a ^ 2 * x * (∫ η in (0 : ℝ)..t, g η) + 2 * a * b * (∫ η in (0 : ℝ)..t, g η) + 4 * a)
theorem quadZeroCharG_def (a b : ℝ) (g : ℝ → ℝ) : quadZeroCharG a b g = fun t x ↦
    (4 * a * x - 2 * a * b * (∫ η in (0 : ℝ)..t, g η) * x - b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) /
      (4 * a ^ 2 * x * (∫ η in (0 : ℝ)..t, g η) +
        2 * a * b * (∫ η in (0 : ℝ)..t, g η) + 4 * a) := by rfl
@[simp, grind =] theorem quadZeroCharG_apply (a b : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    quadZeroCharG a b g t x = (4 * a * x - 2 * a * b * (∫ η in (0 : ℝ)..t, g η) * x -
      b ^ 2 * (∫ η in (0 : ℝ)..t, g η)) / (4 * a ^ 2 * x * (∫ η in (0 : ℝ)..t, g η) +
        2 * a * b * (∫ η in (0 : ℝ)..t, g η) + 4 * a) := by rfl

/-- Transition wavefront `x*(t)` for `Δ = 0` (`eq:xstar_q1`). -/
noncomputable def quadZeroFront (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  b ^ 2 * (∫ η in (0 : ℝ)..t, g η) / (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η))
theorem quadZeroFront_def (a b : ℝ) (g : ℝ → ℝ) : quadZeroFront a b g = fun t ↦
    b ^ 2 * (∫ η in (0 : ℝ)..t, g η) / (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η)) := by rfl
@[simp, grind =] theorem quadZeroFront_apply (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadZeroFront a b g t = b ^ 2 * (∫ η in (0 : ℝ)..t, g η) /
      (4 * a - 2 * b * a * (∫ η in (0 : ℝ)..t, g η)) := by rfl

/-- Alternative transition wavefront `c T(t) / (1 - b T(t) / 2)` (`eq:xstar_q1`). -/
noncomputable def quadZeroFrontAlt (c b : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  c * (∫ η in (0 : ℝ)..t, g η) / (1 - b * (∫ η in (0 : ℝ)..t, g η) / 2)
theorem quadZeroFrontAlt_def (c b : ℝ) (g : ℝ → ℝ) : quadZeroFrontAlt c b g = fun t ↦
    c * (∫ η in (0 : ℝ)..t, g η) / (1 - b * (∫ η in (0 : ℝ)..t, g η) / 2) := by rfl
@[simp, grind =] theorem quadZeroFrontAlt_apply (c b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadZeroFrontAlt c b g t =
      c * (∫ η in (0 : ℝ)..t, g η) / (1 - b * (∫ η in (0 : ℝ)..t, g η) / 2) := by rfl

/-- Leading-order small-`u₀` density formula `4 u₀ eᵗ / (2 + b t + 2 a t x)²` for `Δ = 0`. -/
noncomputable def quadZeroSmallU0Approx (a b t x u₀ : ℝ) : ℝ :=
  4 * u₀ * Real.exp t / (2 + b * t + 2 * a * t * x) ^ 2
theorem quadZeroSmallU0Approx_def (a b : ℝ) : quadZeroSmallU0Approx a b = fun t x u₀ ↦
    4 * u₀ * Real.exp t / (2 + b * t + 2 * a * t * x) ^ 2 := by rfl
@[simp, grind =] theorem quadZeroSmallU0Approx_apply (a b t x u₀ : ℝ) :
    quadZeroSmallU0Approx a b t x u₀ =
      4 * u₀ * Real.exp t / (2 + b * t + 2 * a * t * x) ^ 2 := by rfl

private lemma quadZero_F_lin_scalar {a b s T : ℝ} (ha : a ≠ 0)
    (hden : 2 - (2 * a * s + b) * T ≠ 0) :
    2 * a * ((4 * a * s + 2 * a * b * s * T + b ^ 2 * T) /
        (4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T)) + b =
      2 * (2 * a * s + b) / (2 - (2 * a * s + b) * T) := by
  have h2 : 4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T = 2 * a * (2 - (2 * a * s + b) * T) := by
    ring
  rw [h2, mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero two_ne_zero ha), eq_div_iff hden,
    add_mul, div_mul_cancel₀ _ hden]; ring

theorem quadZeroCharF_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    quadZeroCharF a b g 0 s = s := by
  simp only [quadZeroCharF_apply, intervalIntegral.integral_same, mul_zero, add_zero, sub_zero]
  field_simp [ha]

theorem quadZeroCharG_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    quadZeroCharG a b g 0 x = x := by
  simp only [quadZeroCharG_apply, intervalIntegral.integral_same, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add]
  field_simp [ha]

theorem quadZeroFront_eq_quadZeroCharF_zero (a b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadZeroFront a b g t = quadZeroCharF a b g t 0 := by simp

theorem quadZeroFrontAlt_const_one (c b t : ℝ) :
    quadZeroFrontAlt c b (fun _ ↦ 1) t = quadSmallTimeFront c b t := by simp

/-- Equivalence of the two `eq:xstar_q1` wavefront expressions under `b² = 4 a c`, `a ≠ 0`. -/
theorem quadZeroFront_eq_alt {a b c : ℝ} {g : ℝ → ℝ} {t : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 = 4 * a * c) : quadZeroFront a b g t = quadZeroFrontAlt c b g t := by
  simp only [quadZeroFront_apply, quadZeroFrontAlt_apply, hΔ]
  let T := ∫ η in (0 : ℝ)..t, g η
  have hfac : 4 * a - 2 * b * a * T = 4 * a * (1 - b * T / 2) := by ring
  by_cases hT : 1 - b * T / 2 = 0
  · simp [T, hfac, hT]
  · rw [hfac]; field_simp [ha, hT]; ring

theorem quadChemo_eq_sq_of_disc_zero {a b c : ℝ} (ha : a ≠ 0) (hΔ : b ^ 2 = 4 * a * c)
    (z : ℝ) : quadChemo a b c z = (2 * a * z + b) ^ 2 / (4 * a) := by
  have h := four_mul_quadChemo_eq a b c z
  rw [quadDisc_apply, hΔ, sub_self, sub_zero] at h
  rw [eq_div_iff (mul_ne_zero four_ne_zero ha), mul_comm _ (4 * a)]; exact h

/-- Explicit characteristic integral in the `Δ = 0` case. -/
theorem integral_inv_quadZero_eq {a b c s x : ℝ} (ha : a ≠ 0) (hΔ : b ^ 2 = 4 * a * c)
    (hz : ∀ z ∈ uIcc s x, 2 * a * z + b ≠ 0) :
    ∫ z in s..x, (quadChemo a b c z)⁻¹ = 2 * ((2 * a * s + b)⁻¹ - (2 * a * x + b)⁻¹) := by
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ -2 * (2 * a * w + b)⁻¹) (quadChemo a b c z)⁻¹ z := fun z hzm ↦ by
    have hlin : HasDerivAt (fun w ↦ 2 * a * w + b) (2 * a) z := by
      simpa using ((hasDerivAt_id' z).const_mul (2 * a)).add_const b
    refine (hlin.inv (hz z hzm)).const_mul (-2) |>.congr_deriv ?_
    rw [quadChemo_eq_sq_of_disc_zero ha hΔ]; have hnz := hz z hzm; field_simp [ha, hnz]; ring
  have hcont : ContinuousOn (fun z ↦ (quadChemo a b c z)⁻¹) (uIcc s x) :=
    (continuous_quadChemo a b c).continuousOn.inv₀ fun z hzm ↦ by
      rw [quadChemo_eq_sq_of_disc_zero ha hΔ]
      exact div_ne_zero (pow_ne_zero 2 (hz z hzm)) (mul_ne_zero four_ne_zero ha)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]

/-- Equivalence of `separableCharCond` with Eq. (479) in the `Δ = 0` case. -/
theorem separableCharCond_quadZero_iff {a b c : ℝ} {g : ℝ → ℝ} {s x t : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 = 4 * a * c) (hz : ∀ z ∈ uIcc s x, 2 * a * z + b ≠ 0) :
    separableCharCond (quadChemo a b c) g s x t ↔
      (2 * a * s + b)⁻¹ - (2 * a * x + b)⁻¹ = (1 / 2) * ∫ η in (0 : ℝ)..t, g η := by
  rw [separableCharCond_iff, integral_inv_quadZero_eq ha hΔ hz]
  constructor <;> intro h <;> linarith

theorem two_mul_quadZeroCharF_add_b {a b : ℝ} (g : ℝ → ℝ) (t s : ℝ) (ha : a ≠ 0)
    (hden : 2 - (2 * a * s + b) * (∫ η in (0 : ℝ)..t, g η) ≠ 0) :
    2 * a * quadZeroCharF a b g t s + b =
      2 * (2 * a * s + b) / (2 - (2 * a * s + b) * (∫ η in (0 : ℝ)..t, g η)) :=
  quadZero_F_lin_scalar ha hden

theorem two_mul_quadZeroCharG_add_b {a b : ℝ} (g : ℝ → ℝ) (t x : ℝ) (ha : a ≠ 0)
    (hden : 2 + (2 * a * x + b) * (∫ η in (0 : ℝ)..t, g η) ≠ 0) :
    2 * a * quadZeroCharG a b g t x + b =
      2 * (2 * a * x + b) / (2 + (2 * a * x + b) * (∫ η in (0 : ℝ)..t, g η)) := by
  let T := ∫ η in (0 : ℝ)..t, g η
  have h := quadZero_F_lin_scalar (a := a) (b := b) (s := x) (T := -T) ha
    (fun h ↦ hden (by linear_combination h))
  rw [show (4 * a * x + 2 * a * b * x * -T + b ^ 2 * -T) /
      (4 * a - 2 * b * a * -T - 4 * a ^ 2 * x * -T) = quadZeroCharG a b g t x by
    rw [quadZeroCharG_apply]; ring,
    show 2 - (2 * a * x + b) * -T = 2 + (2 * a * x + b) * T by ring] at h
  exact h

/-- Exact left inverse `G(t; F(t; s)) = s` in the `Δ = 0` case. -/
theorem quadZeroCharG_quadZeroCharF {a b : ℝ} {g : ℝ → ℝ} {t s : ℝ} (ha : a ≠ 0)
    (hden : 2 - (2 * a * s + b) * (∫ η in (0 : ℝ)..t, g η) ≠ 0) :
    quadZeroCharG a b g t (quadZeroCharF a b g t s) = s := by
  let T := ∫ η in (0 : ℝ)..t, g η; let w := 2 * a * s + b
  have hden' : 2 - w * T ≠ 0 := hden
  have hF := two_mul_quadZeroCharF_add_b g t s ha hden
  have hsum : 2 + 2 * w / (2 - w * T) * T = 4 / (2 - w * T) := by field_simp [hden']; ring
  have hdenG : 2 + (2 * a * quadZeroCharF a b g t s + b) * T ≠ 0 := by
    rw [hF, hsum]; exact div_ne_zero four_ne_zero hden'
  have hG := two_mul_quadZeroCharG_add_b g t (quadZeroCharF a b g t s) ha hdenG
  rw [hF, hsum] at hG
  have hid : 2 * (2 * w / (2 - w * T)) / (4 / (2 - w * T)) = w := by field_simp [hden']; ring
  rw [hid] at hG; exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (by linarith)

/-- Exact right inverse `F(t; G(t; x)) = x` in the `Δ = 0` case. -/
theorem quadZeroCharF_quadZeroCharG {a b : ℝ} {g : ℝ → ℝ} {t x : ℝ} (ha : a ≠ 0)
    (hden : 2 + (2 * a * x + b) * (∫ η in (0 : ℝ)..t, g η) ≠ 0) :
    quadZeroCharF a b g t (quadZeroCharG a b g t x) = x := by
  let T := ∫ η in (0 : ℝ)..t, g η; let w := 2 * a * x + b
  have hden' : 2 + w * T ≠ 0 := hden
  have hG := two_mul_quadZeroCharG_add_b g t x ha hden
  have hsum : 2 - 2 * w / (2 + w * T) * T = 4 / (2 + w * T) := by field_simp [hden']; ring
  have hdenF : 2 - (2 * a * quadZeroCharG a b g t x + b) * T ≠ 0 := by
    rw [hG, hsum]; exact div_ne_zero four_ne_zero hden'
  have hF := two_mul_quadZeroCharF_add_b g t (quadZeroCharG a b g t x) ha hdenF
  rw [hG, hsum] at hF
  have hid : 2 * (2 * w / (2 + w * T)) / (4 / (2 + w * T)) = w := by field_simp [hden']; ring
  rw [hid] at hF; exact mul_left_cancel₀ (mul_ne_zero two_ne_zero ha) (by linarith)

/-- Time-reversal symmetry `G(t; x) = F(-t; x)` for `Δ = 0` when `g` is even. -/
theorem quadZeroCharG_eq_time_neg {a b : ℝ} {g : ℝ → ℝ} (hg : Function.Even g) (t x : ℝ) :
    quadZeroCharG a b g t x = quadZeroCharF a b g (-t) x := by
  simp only [quadZeroCharG_apply, quadZeroCharF_apply, integral_neg_of_even hg]; ring

private lemma integral_inv_quadZero_branch {a b c x y T : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 = 4 * a * c) (hx : 2 * a * x + b ≠ 0) (hpos : 0 < 2 - (2 * a * x + b) * T)
    (hy : 2 * a * y + b = 2 * (2 * a * x + b) / (2 - (2 * a * x + b) * T)) :
    ∫ z in x..y, (quadChemo a b c z)⁻¹ = T := by
  have hsame : 0 < (2 * a * x + b) * (2 * a * y + b) := by
    rw [hy, mul_div_assoc', show (2 * a * x + b) * (2 * (2 * a * x + b)) =
      2 * (2 * a * x + b) ^ 2 by ring]
    exact div_pos (mul_pos two_pos (sq_pos_of_ne_zero hx)) hpos
  rw [integral_inv_quadZero_eq ha hΔ (linear_uIcc_nz_of_same_sign hsame), hy]
  have hy_nz : 2 * (2 * a * x + b) / (2 - (2 * a * x + b) * T) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hx) hpos.ne'
  field_simp [hx, hy_nz, hpos.ne']; ring

/-- `quadZeroCharF` solves `separableCharCond` when `2 - (2 a s + b) T(t) > 0`. -/
theorem separableCharCond_quadZeroCharF {a b c : ℝ} {g : ℝ → ℝ} {t s : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 = 4 * a * c) (hs : 2 * a * s + b ≠ 0)
    (hpos : 0 < 2 - (2 * a * s + b) * (∫ η in (0 : ℝ)..t, g η)) :
    separableCharCond (quadChemo a b c) g s (quadZeroCharF a b g t s) t := by
  rw [separableCharCond_iff]
  exact integral_inv_quadZero_branch ha hΔ hs hpos (two_mul_quadZeroCharF_add_b g t s ha hpos.ne')

/-- `quadZeroCharG` solves `separableCharCond` when `2 + (2 a x + b) T(t) > 0`. -/
theorem separableCharCond_quadZeroCharG {a b c : ℝ} {g : ℝ → ℝ} {t x : ℝ} (ha : a ≠ 0)
    (hΔ : b ^ 2 = 4 * a * c) (hx : 2 * a * x + b ≠ 0)
    (hpos : 0 < 2 + (2 * a * x + b) * (∫ η in (0 : ℝ)..t, g η)) :
    separableCharCond (quadChemo a b c) g (quadZeroCharG a b g t x) x t := by
  have h := integral_inv_quadZero_branch ha hΔ hx (T := -∫ η in (0 : ℝ)..t, g η)
    (by simpa [mul_neg] using hpos) (by rw [two_mul_quadZeroCharG_add_b g t x ha hpos.ne']; ring)
  rw [separableCharCond_iff, intervalIntegral.integral_symm x _, h, neg_neg]

/-- ODE verification `d/dt quadZeroCharF = quadChemo(quadZeroCharF) * g(t)`. -/
theorem hasDerivAt_quadZeroCharF {a b c : ℝ} {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) {t s : ℝ} (ht : t ∈ I) (hg : ContinuousOn g I)
    (ha : a ≠ 0) (hΔ : b ^ 2 = 4 * a * c)
    (hden : 2 - (2 * a * s + b) * (∫ η in (0 : ℝ)..t, g η) ≠ 0) :
    HasDerivAt (fun τ ↦ quadZeroCharF a b g τ s)
      (quadChemo a b c (quadZeroCharF a b g t s) * g t) t := by
  have hT := hasDerivAt_integral_of_continuousOn hI hIc h0 hg ht
  let T : ℝ := ∫ η in (0 : ℝ)..t, g η
  have hfac : 4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T = 2 * a * (2 - (2 * a * s + b) * T) := by
    ring
  have hden' : 4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T ≠ 0 :=
    hfac ▸ mul_ne_zero (mul_ne_zero two_ne_zero ha) hden
  have hnum : HasDerivAt (fun τ ↦ 4 * a * s + 2 * a * b * s * (∫ η in (0 : ℝ)..τ, g η) +
      b ^ 2 * (∫ η in (0 : ℝ)..τ, g η)) ((2 * a * b * s + b ^ 2) * g t) t :=
    (((hasDerivAt_const t _).fun_add (hT.const_mul _)).fun_add (hT.const_mul _)).congr_deriv
      (by ring)
  have hden_d : HasDerivAt (fun τ ↦ 4 * a - 2 * b * a * (∫ η in (0 : ℝ)..τ, g η) -
      4 * a ^ 2 * s * (∫ η in (0 : ℝ)..τ, g η)) (-(2 * b * a + 4 * a ^ 2 * s) * g t) t :=
    (((hasDerivAt_const t _).fun_sub (hT.const_mul _)).fun_sub (hT.const_mul _)).congr_deriv
      (by ring)
  refine ((hnum.div hden_d hden').congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [quadChemo_eq_sq_of_disc_zero ha hΔ, two_mul_quadZeroCharF_add_b g t s ha hden]
  change ((2 * a * b * s + b ^ 2) * g t * (4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T) -
      (4 * a * s + 2 * a * b * s * T + b ^ 2 * T) * (-(2 * b * a + 4 * a ^ 2 * s) * g t)) /
      (4 * a - 2 * b * a * T - 4 * a ^ 2 * s * T) ^ 2 =
    (2 * (2 * a * s + b) / (2 - (2 * a * s + b) * T)) ^ 2 / (4 * a) * g t
  rw [hfac]; field_simp [ha, hden]; ring

/-- Exact density ratio `f(G(t; x)) / f(x) = 4 / (2 + b t + 2 a t x)²` for `Δ = 0` (`g ≡ 1`). -/
theorem quadChemo_quadZeroCharG_div {a b c : ℝ} (ha : a ≠ 0) (hΔ : b ^ 2 = 4 * a * c)
    {t x : ℝ} (hx : 2 * a * x + b ≠ 0) (hden : 2 + b * t + 2 * a * t * x ≠ 0) :
    quadChemo a b c (quadZeroCharG a b (fun _ ↦ 1) t x) / quadChemo a b c x =
      4 / (2 + b * t + 2 * a * t * x) ^ 2 := by
  have hden' : 2 + (2 * a * x + b) * (∫ _η in (0 : ℝ)..t, (1 : ℝ)) ≠ 0 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    intro h; apply hden; linear_combination h
  rw [quadChemo_eq_sq_of_disc_zero ha hΔ, quadChemo_eq_sq_of_disc_zero ha hΔ,
    two_mul_quadZeroCharG_add_b (fun _ ↦ 1) t x ha hden']
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [show 2 + (2 * a * x + b) * t = 2 + b * t + 2 * a * t * x by ring]
  field_simp [ha, hx, hden]; ring

/-- Small-`u₀` expansion (`u0approx`) for `Δ = 0`, reaching `quadZeroSmallU0Approx` (`O(u₀²)`). -/
theorem quadZero_small_u0_isBigO {a b c : ℝ} (ha : a ≠ 0) (hΔ : b ^ 2 = 4 * a * c)
    {t x : ℝ} (hx : 2 * a * x + b ≠ 0) (hpos : 0 < 2 + b * t + 2 * a * t * x) :
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadZeroCharF a b (fun _ ↦ 1) η (quadZeroCharG a b (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t - quadZeroSmallU0Approx a b t x u₀)
      =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadZeroCharF a b (fun _ ↦ 1) η (quadZeroCharG a b (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t - quadZeroSmallU0Approx a b t x u₀)
      =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  let s := quadZeroCharG a b (fun _ ↦ 1) t x
  let F_curve : ℝ → ℝ := fun η ↦ quadZeroCharF a b (fun _ ↦ 1) η s
  have ht_pos : 0 < 2 + (2 * a * x + b) * (∫ _η in (0 : ℝ)..t, (1 : ℝ)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]; linarith [hpos]
  have hG_eq : 2 * a * s + b = 2 * (2 * a * x + b) / (2 + b * t + 2 * a * t * x) := by
    have h := two_mul_quadZeroCharG_add_b (fun _ ↦ 1) t x ha ht_pos.ne'
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    rwa [show 2 + (2 * a * x + b) * t = 2 + b * t + 2 * a * t * x by ring] at h
  have hden_η : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 2 - (2 * a * s + b) * (∫ _ξ in (0 : ℝ)..η, (1 : ℝ)) := fun η hη ↦ by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have h_pos_btw : 0 < (2 * a * x + b) * (t - η) + 2 :=
      affine_pos_on_uIcc (A := 2 * a * x + b) (B := 2) (Y₀ := 0) (Y₁ := t)
        (by norm_num) (by linarith) (by simpa only [mul_one] using sub_mul_mem_uIcc one_pos.le hη)
    rw [hG_eq, show 2 - 2 * (2 * a * x + b) / (2 + b * t + 2 * a * t * x) * η =
      2 * ((2 * a * x + b) * (t - η) + 2) / (2 + b * t + 2 * a * t * x) by
        rw [eq_div_iff hpos.ne', sub_mul, mul_right_comm _ η, div_mul_cancel₀ _ hpos.ne']; ring]
    exact div_pos (mul_pos two_pos h_pos_btw) hpos
  have hf_nz : ∀ η ∈ uIcc (0 : ℝ) t, quadChemo a b c (F_curve η) ≠ 0 := fun η hη ↦ by
    rw [quadChemo_eq_sq_of_disc_zero ha hΔ,
      two_mul_quadZeroCharF_add_b (fun _ ↦ 1) η s ha (hden_η η hη).ne']
    have hs_nz : 2 * a * s + b ≠ 0 := hG_eq ▸ div_ne_zero (mul_ne_zero two_ne_zero hx) hpos.ne'
    exact div_ne_zero (pow_ne_zero 2 (div_ne_zero (mul_ne_zero two_ne_zero hs_nz)
      (hden_η η hη).ne')) (mul_ne_zero four_ne_zero ha)
  have hmain := quadChemo_small_u0_of_curve (F_curve := F_curve) (quadZeroCharF_zero ha b _ s)
    (quadZeroCharF_quadZeroCharG ha ht_pos.ne') (fun η hη ↦ by
      simpa only [F_curve, mul_one] using hasDerivAt_quadZeroCharF isOpen_univ
        convex_univ.ordConnected (mem_univ 0) (mem_univ η) continuousOn_const ha hΔ
        (hden_η η hη).ne') hf_nz
  have happrox : ∀ u₀ : ℝ, u₀ * Real.exp t * (quadChemo a b c s / quadChemo a b c x) =
      quadZeroSmallU0Approx a b t x u₀ := fun u₀ ↦ by
    rw [quadChemo_quadZeroCharG_div ha hΔ hx hpos.ne', quadZeroSmallU0Approx_apply]; ring
  simpa only [happrox] using hmain

end QuadDiscZero


/-! ### 2. Case `Δ < 0` (`b² - 4 a c < 0`, L502–527) -/

section QuadDiscNeg

/-- Forward characteristic `F(t; s)` for `Δ < 0` (`eq:FG_q2`). -/
noncomputable def quadNegCharF (a b c : ℝ) (g : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
      Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) - b) / (2 * a)
theorem quadNegCharF_def (a b c : ℝ) (g : ℝ → ℝ) : quadNegCharF a b c g = fun t s ↦
    (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) - b) / (2 * a) := by rfl
@[simp, grind =] theorem quadNegCharF_apply (a b c : ℝ) (g : ℝ → ℝ) (t s : ℝ) :
    quadNegCharF a b c g t s = (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2 + Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) - b) /
      (2 * a) := by rfl

/-- Backward characteristic `G(t; x)` for `Δ < 0` (`eq:FG_q2`). -/
noncomputable def quadNegCharG (a b c : ℝ) (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (√(-quadDisc a b c) * Real.tan (-√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
      Real.arctan ((2 * a * x + b) / √(-quadDisc a b c))) - b) / (2 * a)
theorem quadNegCharG_def (a b c : ℝ) (g : ℝ → ℝ) : quadNegCharG a b c g = fun t x ↦
    (√(-quadDisc a b c) * Real.tan (-√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * x + b) / √(-quadDisc a b c))) - b) / (2 * a) := by rfl
@[simp, grind =] theorem quadNegCharG_apply (a b c : ℝ) (g : ℝ → ℝ) (t x : ℝ) :
    quadNegCharG a b c g t x = (√(-quadDisc a b c) * Real.tan (-√(-quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2 + Real.arctan ((2 * a * x + b) / √(-quadDisc a b c))) - b) /
      (2 * a) := by rfl

/-- Transition wavefront `x*(t)` for `Δ < 0` (`eq:xstar_q2`). -/
noncomputable def quadNegFront (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
      Real.arctan (b / √(-quadDisc a b c))) - b) / (2 * a)
theorem quadNegFront_def (a b c : ℝ) (g : ℝ → ℝ) : quadNegFront a b c g = fun t ↦
    (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan (b / √(-quadDisc a b c))) - b) / (2 * a) := by rfl
@[simp, grind =] theorem quadNegFront_apply (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadNegFront a b c g t = (√(-quadDisc a b c) * Real.tan (√(-quadDisc a b c) *
      (∫ η in (0 : ℝ)..t, g η) / 2 + Real.arctan (b / √(-quadDisc a b c))) - b) / (2 * a) :=
  by rfl

/-- Small-time density approximation `u₀ eᵗ (4 - t² Δ) / (2 + b t + 2 a t x)²` for `Δ < 0`. -/
noncomputable def quadNegSmallTimeApprox (a b c t x u₀ : ℝ) : ℝ :=
  u₀ * Real.exp t * (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2
theorem quadNegSmallTimeApprox_def (a b c : ℝ) : quadNegSmallTimeApprox a b c = fun t x u₀ ↦
    u₀ * Real.exp t * (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2 := by rfl
@[simp, grind =] theorem quadNegSmallTimeApprox_apply (a b c t x u₀ : ℝ) :
    quadNegSmallTimeApprox a b c t x u₀ =
      u₀ * Real.exp t * (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2 := by rfl

theorem a_ne_zero_of_quadDisc_neg {a b c : ℝ} (hΔ : quadDisc a b c < 0) : a ≠ 0 := fun ha ↦ by
  simp only [quadDisc_apply, ha, mul_zero, zero_mul, sub_zero] at hΔ; linarith [sq_nonneg b]

theorem quadChemo_ne_zero_of_disc_neg {a b c : ℝ} (hΔ : quadDisc a b c < 0) (z : ℝ) :
    quadChemo a b c z ≠ 0 := fun hz ↦ by
  have h := four_mul_quadChemo_eq a b c z; rw [hz, mul_zero] at h
  linarith [sq_nonneg (2 * a * z + b)]

theorem quadNegFront_eq_quadNegCharF_zero (a b c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    quadNegFront a b c g t = quadNegCharF a b c g t 0 := by simp

theorem quadNegCharF_zero {a b c : ℝ} (hΔ : quadDisc a b c < 0) (g : ℝ → ℝ) (s : ℝ) :
    quadNegCharF a b c g 0 s = s := by
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  simp only [quadNegCharF_apply, intervalIntegral.integral_same, mul_zero, zero_div, zero_add,
    Real.tan_arctan]; field_simp [ha, hd]; ring

theorem quadNegCharG_zero {a b c : ℝ} (hΔ : quadDisc a b c < 0) (g : ℝ → ℝ) (x : ℝ) :
    quadNegCharG a b c g 0 x = x := by
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  simp only [quadNegCharG_apply, intervalIntegral.integral_same, mul_zero, zero_div, zero_add,
    Real.tan_arctan]; field_simp [ha, hd]; ring

/-- Explicit arctangent integral for `(a z² + b z + c)⁻¹` when `Δ < 0` (L504). -/
theorem integral_inv_quadNeg_eq {a b c s x : ℝ} (hΔ : quadDisc a b c < 0) :
    ∫ z in s..x, (quadChemo a b c z)⁻¹ = (2 / √(-quadDisc a b c)) *
      (Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) -
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) := by
  let d := √(-quadDisc a b c)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have hd_sq : d ^ 2 = -quadDisc a b c := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ (2 / d) * Real.arctan ((2 * a * w + b) / d))
        (quadChemo a b c z)⁻¹ z := fun z _ ↦ by
    have hlin : HasDerivAt (fun w ↦ (2 * a * w + b) / d) (2 * a / d) z := by
      simpa using (((hasDerivAt_id' z).const_mul (2 * a)).add_const b).div_const d
    refine (hlin.arctan.const_mul (2 / d)).congr_deriv ?_
    have hden_pos : 0 < 1 + ((2 * a * z + b) / d) ^ 2 := by positivity
    have h4 : 4 * a * quadChemo a b c z = (2 * a * z + b) ^ 2 + d ^ 2 := by
      rw [four_mul_quadChemo_eq, hd_sq]; ring
    have hcz := quadChemo_ne_zero_of_disc_neg hΔ z
    field_simp [hd_pos.ne', hden_pos.ne', ha, hcz]; linarith [h4]
  have hcont : ContinuousOn (fun z ↦ (quadChemo a b c z)⁻¹) (uIcc s x) :=
    (continuous_quadChemo a b c).continuousOn.inv₀ fun z _ ↦ quadChemo_ne_zero_of_disc_neg hΔ z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]; ring

/-- Equivalence of `separableCharCond` with Eq. (504) when `Δ < 0`. -/
theorem separableCharCond_quadNeg_iff {a b c : ℝ} {g : ℝ → ℝ} {s x t : ℝ}
    (hΔ : quadDisc a b c < 0) :
    separableCharCond (quadChemo a b c) g s x t ↔
      Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) -
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c)) =
      (1 / 2) * √(-quadDisc a b c) * ∫ η in (0 : ℝ)..t, g η := by
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  rw [separableCharCond_iff, integral_inv_quadNeg_eq hΔ]
  constructor <;> intro h <;> [field_simp [hd] at h ⊢; field_simp [hd]] <;> linarith

theorem two_mul_quadNegCharF_add_b {a b c : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) (t s : ℝ) :
    2 * a * quadNegCharF a b c g t s + b = √(-quadDisc a b c) *
      Real.tan (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) := by
  simp only [quadNegCharF_apply]; field_simp [ha]; ring

theorem two_mul_quadNegCharG_add_b {a b c : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) (t x : ℝ) :
    2 * a * quadNegCharG a b c g t x + b = √(-quadDisc a b c) *
      Real.tan (-√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * x + b) / √(-quadDisc a b c))) := by
  simp only [quadNegCharG_apply]; field_simp [ha]; ring

/-- `quadNegCharF` solves `separableCharCond` under the `(-π/2, π/2)` angle condition. -/
theorem separableCharCond_quadNegCharF {a b c : ℝ} {g : ℝ → ℝ} {t s : ℝ}
    (hΔ : quadDisc a b c < 0)
    (hθ : √(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    separableCharCond (quadChemo a b c) g s (quadNegCharF a b c g t s) t := by
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  rw [separableCharCond_quadNeg_iff hΔ,
    two_mul_quadNegCharF_add_b (a_ne_zero_of_quadDisc_neg hΔ) g t s,
    mul_div_cancel_left₀ _ hd, Real.arctan_tan hθ.1 hθ.2]; ring

/-- `quadNegCharG` solves `separableCharCond` under the `(-π/2, π/2)` angle condition. -/
theorem separableCharCond_quadNegCharG {a b c : ℝ} {g : ℝ → ℝ} {t x : ℝ}
    (hΔ : quadDisc a b c < 0)
    (hθ : -√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    separableCharCond (quadChemo a b c) g (quadNegCharG a b c g t x) x t := by
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  rw [separableCharCond_quadNeg_iff hΔ,
    two_mul_quadNegCharG_add_b (a_ne_zero_of_quadDisc_neg hΔ) g t x,
    mul_div_cancel_left₀ _ hd, Real.arctan_tan hθ.1 hθ.2]; ring

/-- Exact left inverse `G(t; F(t; s)) = s` for `Δ < 0` under the `(-π/2, π/2)` condition. -/
theorem quadNegCharG_quadNegCharF {a b c : ℝ} {g : ℝ → ℝ} {t s : ℝ}
    (hΔ : quadDisc a b c < 0)
    (hθ : √(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    quadNegCharG a b c g t (quadNegCharF a b c g t s) = s := by
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  simp only [quadNegCharG_apply, two_mul_quadNegCharF_add_b ha g t s,
    mul_div_cancel_left₀ _ hd, Real.arctan_tan hθ.1 hθ.2,
    show -√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
          Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) =
      Real.arctan ((2 * a * s + b) / √(-quadDisc a b c)) by ring, Real.tan_arctan]
  field_simp [ha, hd]; ring

/-- Exact right inverse `F(t; G(t; x)) = x` for `Δ < 0` under the `(-π/2, π/2)` condition. -/
theorem quadNegCharF_quadNegCharG {a b c : ℝ} {g : ℝ → ℝ} {t x : ℝ}
    (hΔ : quadDisc a b c < 0)
    (hθ : -√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    quadNegCharF a b c g t (quadNegCharG a b c g t x) = x := by
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hd : √(-quadDisc a b c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  simp only [quadNegCharF_apply, two_mul_quadNegCharG_add_b ha g t x,
    mul_div_cancel_left₀ _ hd, Real.arctan_tan hθ.1 hθ.2,
    show √(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        (-√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
          Real.arctan ((2 * a * x + b) / √(-quadDisc a b c))) =
      Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) by ring, Real.tan_arctan]
  field_simp [ha, hd]; ring

/-- Time-reversal symmetry `G(t; x) = F(-t; x)` for `Δ < 0` when `g` is even. -/
theorem quadNegCharG_eq_time_neg {a b c : ℝ} {g : ℝ → ℝ} (hg : Function.Even g) (t x : ℝ) :
    quadNegCharG a b c g t x = quadNegCharF a b c g (-t) x := by
  simp only [quadNegCharG_apply, quadNegCharF_apply, integral_neg_of_even hg]; ring_nf

/-- ODE verification `d/dt quadNegCharF = quadChemo(quadNegCharF) * g(t)` for `Δ < 0`. -/
theorem hasDerivAt_quadNegCharF {a b c : ℝ} {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) {t s : ℝ} (ht : t ∈ I) (hg : ContinuousOn g I)
    (hΔ : quadDisc a b c < 0)
    (hcos : Real.cos (√(-quadDisc a b c) * (∫ η in (0 : ℝ)..t, g η) / 2 +
        Real.arctan ((2 * a * s + b) / √(-quadDisc a b c))) ≠ 0) :
    HasDerivAt (fun τ ↦ quadNegCharF a b c g τ s)
      (quadChemo a b c (quadNegCharF a b c g t s) * g t) t := by
  let d := √(-quadDisc a b c)
  have hd_sq : d ^ 2 = -quadDisc a b c := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  let φ₀ := d * (∫ η in (0 : ℝ)..t, g η) / 2 + Real.arctan ((2 * a * s + b) / d)
  have hφ : HasDerivAt (fun τ ↦ d * (∫ η in (0 : ℝ)..τ, g η) / 2 +
      Real.arctan ((2 * a * s + b) / d)) (d * g t / 2) t :=
    ((((hasDerivAt_integral_of_continuousOn hI hIc h0 hg ht).const_mul d).div_const 2).add_const
      _).congr_deriv (by ring)
  refine ((((Real.hasDerivAt_tan hcos).comp t hφ).const_mul d).sub_const b |>.div_const
    (2 * a)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hsec : 1 / Real.cos φ₀ ^ 2 = 1 + Real.tan φ₀ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq]
  have h4 : 4 * a * quadChemo a b c (quadNegCharF a b c g t s) = d ^ 2 * (1 + Real.tan φ₀ ^ 2) := by
    rw [four_mul_quadChemo_eq, two_mul_quadNegCharF_add_b ha g t s]
    change (d * Real.tan φ₀) ^ 2 - quadDisc a b c = _; linear_combination -hd_sq
  change d * (1 / Real.cos φ₀ ^ 2 * (d * g t / 2)) / (2 * a) = _
  rw [hsec, show d * ((1 + Real.tan φ₀ ^ 2) * (d * g t / 2)) / (2 * a) =
    d ^ 2 * (1 + Real.tan φ₀ ^ 2) * g t / (4 * a) by ring, ← h4]; field_simp [ha]

/-- Exact trigonometric profile ratio formula for `Δ < 0` (`g ≡ 1`). -/
theorem quadChemo_quadNegCharG_div {a b c t x : ℝ} (hΔ : quadDisc a b c < 0)
    (hcos : Real.cos (t * √(-quadDisc a b c) / 2) ≠ 0)
    (hden : 1 + ((2 * a * x + b) / √(-quadDisc a b c)) *
      Real.tan (t * √(-quadDisc a b c) / 2) ≠ 0) :
    quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x =
      (1 + Real.tan (t * √(-quadDisc a b c) / 2) ^ 2) /
        (1 + ((2 * a * x + b) / √(-quadDisc a b c)) *
          Real.tan (t * √(-quadDisc a b c) / 2)) ^ 2 := by
  let d := √(-quadDisc a b c); let θ := t * d / 2; let u := (2 * a * x + b) / d
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have hd_sq : d ^ 2 = -quadDisc a b c := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have htan_sub : Real.tan (Real.arctan u - θ) = (u - Real.tan θ) / (1 + u * Real.tan θ) := by
    rw [Real.tan_sub' ⟨fun k hk ↦ by
      linarith [Real.cos_eq_zero_iff.mpr ⟨k, hk⟩, Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo u)],
      fun l hl ↦ hcos (Real.cos_eq_zero_iff.mpr ⟨l, hl⟩)⟩, Real.tan_arctan]
  have hG : 2 * a * quadNegCharG a b c (fun _ ↦ 1) t x + b =
      d * ((u - Real.tan θ) / (1 + u * Real.tan θ)) := by
    rw [two_mul_quadNegCharG_add_b ha (fun _ ↦ 1) t x]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    rw [show -d * t / 2 + Real.arctan u = Real.arctan u - θ by simp only [θ]; ring, htan_sub]
  have hfx : 4 * a * quadChemo a b c x = d ^ 2 * (1 + u ^ 2) := by
    rw [four_mul_quadChemo_eq, show 2 * a * x + b = d * u by simp [u, mul_div_cancel₀ _ hd_pos.ne']]
    linear_combination -hd_sq
  have hfG : 4 * a * quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) =
      d ^ 2 * (1 + ((u - Real.tan θ) / (1 + u * Real.tan θ)) ^ 2) := by
    rw [four_mul_quadChemo_eq, hG]; linear_combination -hd_sq
  rw [← mul_div_mul_left _ _ (mul_ne_zero four_ne_zero ha), hfG, hfx,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd_pos.ne'),
    div_eq_div_iff (by positivity) (pow_ne_zero 2 hden), div_pow, one_add_div (pow_ne_zero 2 hden),
    div_mul_cancel₀ _ (pow_ne_zero 2 hden)]; ring

/-- Quantitative bound `|tan θ - θ| ≤ |θ|³ / (3 cos² θ)` on `(-π/2, π/2)`. -/
theorem abs_tan_sub_self_le_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.tan θ - θ| ≤ |θ| ^ 3 / (3 * Real.cos θ ^ 2) := by
  have h_nn : ∀ {φ : ℝ}, 0 ≤ φ → φ < Real.pi / 2 →
      0 ≤ Real.tan φ - φ ∧ Real.tan φ - φ ≤ φ ^ 3 / (3 * Real.cos φ ^ 2) := fun {φ} hφ0 hφp ↦ by
    have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφp⟩
    have hcw : ∀ w ∈ Icc 0 φ, Real.cos w ≠ 0 := fun w hw ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hw.1], lt_of_le_of_lt hw.2 hφp⟩).ne'
    have hder : ∀ w ∈ uIcc (0 : ℝ) φ,
        HasDerivAt (fun y ↦ Real.tan y - y) (Real.sin w ^ 2 / Real.cos w ^ 2) w := fun w hw ↦ by
      rw [uIcc_of_le hφ0] at hw
      refine ((Real.hasDerivAt_tan (hcw w hw)).sub (hasDerivAt_id' w)).congr_deriv ?_
      have hcs := Real.sin_sq_add_cos_sq w; field_simp [hcw w hw]; linarith
    have hcont : ContinuousOn (fun w ↦ Real.sin w ^ 2 / Real.cos w ^ 2) (uIcc 0 φ) := by
      rw [uIcc_of_le hφ0]
      exact (Continuous.continuousOn (Real.continuous_sin.pow 2)).div
        (Continuous.continuousOn (Real.continuous_cos.pow 2)) fun w hw ↦ pow_ne_zero 2 (hcw w hw)
    have hftc : Real.tan φ - φ = ∫ w in (0 : ℝ)..φ, Real.sin w ^ 2 / Real.cos w ^ 2 := by
      simpa using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable).symm
    rw [hftc]
    refine ⟨intervalIntegral.integral_nonneg hφ0 fun _ _ ↦ by positivity, ?_⟩
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hφ0 hcont.intervalIntegrable
      ((continuous_pow 2 |>.div_const (Real.cos φ ^ 2)).intervalIntegrable 0 φ) fun w hw ↦ by
        have hcos_le : Real.cos φ ≤ Real.cos w := Real.cos_le_cos_of_nonneg_of_le_pi
          hw.1 (le_trans hφp.le (half_le_self Real.pi_pos.le)) hw.2
        exact div_le_div₀ (sq_nonneg w) Real.sin_sq_le_sq (sq_pos_of_pos hcφ) (by nlinarith)
    rwa [intervalIntegral.integral_div, integral_sq_zero, div_div] at hmono
  rcases le_or_gt 0 θ with h0 | h0
  · obtain ⟨h1, h2⟩ := h_nn h0 hθ.2; rwa [abs_of_nonneg h0, abs_of_nonneg h1]
  · obtain ⟨h1, h2⟩ := h_nn (neg_pos.mpr h0).le (by linarith [hθ.1])
    rw [Real.tan_neg] at h1 h2; rw [Real.cos_neg] at h2
    rwa [abs_of_neg h0, show Real.tan θ - θ = -(-Real.tan θ - -θ) by ring, abs_neg,
      abs_of_nonneg h1]

/-- Uniform cubic bound `|tan θ - θ| ≤ (4 / 3) * |θ|³` for `|θ| ≤ 1`. -/
theorem abs_tan_sub_self_le_of_abs_le_one {θ : ℝ} (hθ : |θ| ≤ 1) :
    |Real.tan θ - θ| ≤ (4 / 3) * |θ| ^ 3 := by
  have h1pi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hm : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_le.mp hθ with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hsq : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
  have hc : 1 / 2 ≤ Real.cos θ := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hc_sq : 1 / 4 ≤ Real.cos θ ^ 2 := by nlinarith
  calc |Real.tan θ - θ| ≤ |θ| ^ 3 / (3 * Real.cos θ ^ 2) := abs_tan_sub_self_le_of_mem_Ioo hm
    _ ≤ |θ| ^ 3 / (3 * (1 / 4)) := by gcongr
    _ = (4 / 3) * |θ| ^ 3 := by ring

/-- Small-angle asymptotics `tan θ - θ = O(θ³)` as `θ → 0`. -/
theorem tan_sub_self_isBigO :
    (fun θ : ℝ ↦ Real.tan θ - θ) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨4 / 3, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with θ hθ
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_pow] at hθ ⊢
  exact abs_tan_sub_self_le_of_abs_le_one hθ

private lemma quadNeg_front_scalar {a b c d T : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (h4 : d ^ 2 + b ^ 2 = 4 * a * c) (hden : 1 - b / d * T ≠ 0) :
    (d * ((T + b / d) / (1 - b / d * T)) - b) / (2 * a) =
      c * (2 * T / d) / (1 - b * (2 * T / d) / 2) := by
  have hden2 : 1 - b * (2 * T / d) / 2 ≠ 0 := by rwa [show b * (2 * T / d) / 2 = b / d * T by ring]
  have hdt : d - T * b ≠ 0 := fun h ↦ hden (by field_simp [hd]; linear_combination h)
  have hc_eq : c = (d ^ 2 + b ^ 2) / (4 * a) := by rw [h4]; field_simp [ha]
  rw [hc_eq]; field_simp [ha, hd, hden, hden2, hdt]; ring

/-- Exact rewriting of `quadNegFront` (`g ≡ 1`) via `quadSmallTimeFront`. -/
theorem quadNegFront_eq_smallTimeFront {a b c t : ℝ} (hΔ : quadDisc a b c < 0)
    (hcos : Real.cos (t * √(-quadDisc a b c) / 2) ≠ 0)
    (hden : 1 - b * Real.tan (t * √(-quadDisc a b c) / 2) / √(-quadDisc a b c) ≠ 0) :
    quadNegFront a b c (fun _ ↦ 1) t =
      quadSmallTimeFront c b
        (2 * Real.tan (t * √(-quadDisc a b c) / 2) / √(-quadDisc a b c)) := by
  let d := √(-quadDisc a b c); let θ := t * d / 2
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have hd_sq : d ^ 2 = -quadDisc a b c := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have htan_add : Real.tan (θ + Real.arctan (b / d)) =
      (Real.tan θ + b / d) / (1 - b / d * Real.tan θ) := by
    rw [Real.tan_add' ⟨fun l hl ↦ hcos (Real.cos_eq_zero_iff.mpr ⟨l, hl⟩), fun k hk ↦ by
      linarith [Real.cos_eq_zero_iff.mpr ⟨k, hk⟩,
        Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo (b / d))]⟩, Real.tan_arctan]; ring
  simp only [quadNegFront_apply, quadSmallTimeFront_apply, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero]
  rw [show √(-quadDisc a b c) * t / 2 = θ by simp only [θ]; ring, htan_add]
  exact quadNeg_front_scalar (a_ne_zero_of_quadDisc_neg hΔ) hd_pos.ne'
    (by rw [hd_sq, quadDisc_apply]; ring) (by dsimp only [d, θ]; rwa [div_mul_eq_mul_div])

private lemma quadNegFront_diff_smallTime_eventuallyEq {a b c : ℝ} (hΔ : quadDisc a b c < 0) :
    (fun t : ℝ ↦ quadNegFront a b c (fun _ ↦ 1) t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ quadSmallTimeFront c b
        (2 * Real.tan (t * √(-quadDisc a b c) / 2) / √(-quadDisc a b c)) := by
  let d := √(-quadDisc a b c)
  have hθ0 : Tendsto (fun t : ℝ ↦ t * d / 2) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const d).div_const 2
  have hcos : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (t * d / 2) ≠ 0 :=
    (Real.continuous_cos.tendsto 0 |>.comp hθ0).eventually_ne (by simp)
  have htan0 : Tendsto (fun t : ℝ ↦ Real.tan (t * d / 2)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.tan_zero] using
      (Real.continuousAt_tan.mpr (by simp)).tendsto.comp hθ0
  have hden : ∀ᶠ t in 𝓝 (0 : ℝ), 1 - b * Real.tan (t * d / 2) / d ≠ 0 :=
    (tendsto_const_nhds.sub ((htan0.const_mul b).div_const d)).eventually_ne (by simp)
  filter_upwards [hcos, hden] with t hc hd; exact quadNegFront_eq_smallTimeFront hΔ hc hd

private lemma quadNeg_tan_param_isBigO {a b c : ℝ} (hΔ : quadDisc a b c < 0) :
    (fun t : ℝ ↦ 2 * Real.tan (t * √(-quadDisc a b c) / 2) / √(-quadDisc a b c) - t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ 3) := by
  let d := √(-quadDisc a b c); have hd_pos : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have htanO : (fun t : ℝ ↦ Real.tan (t * d / 2) - t * d / 2) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3) :=
    (comp_scale_isBigO (d / 2) tan_sub_self_isBigO).congr (fun t ↦ by ring_nf) (fun _ ↦ rfl)
  rw [show (fun t : ℝ ↦ 2 * Real.tan (t * d / 2) / d - t) =
    fun t ↦ (2 / d) * (Real.tan (t * d / 2) - t * d / 2) by ext t; field_simp [hd_pos.ne']]
  exact htanO.const_mul_left (2 / d)

/-- Wavefront asymptotic `quadNegFront = c t / (1 - b t / 2) + O(t³)` as `t → 0` (L523). -/
theorem quadNegFront_sub_smallTimeFront_isBigO {a b c : ℝ} (hΔ : quadDisc a b c < 0) :
    (fun t : ℝ ↦ quadNegFront a b c (fun _ ↦ 1) t - quadSmallTimeFront c b t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ t ^ 3) :=
  (smallTimeFront_sub_isBigO c b (quadNeg_tan_param_isBigO hΔ)).congr'
    ((quadNegFront_diff_smallTime_eventuallyEq hΔ).mono fun _ ht ↦ congrArg (· - _) ht.symm)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Relative error form `quadNegFront = c t / (1 - b t / 2) * (1 + O(t²))` for `c ≠ 0`. -/
theorem quadNegFront_rel_smallTimeFront {a b c : ℝ} (hΔ : quadDisc a b c < 0) (hc : c ≠ 0) :
    ∃ r : ℝ → ℝ, r =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        quadNegFront a b c (fun _ ↦ 1) t = quadSmallTimeFront c b t * (1 + r t) := by
  obtain ⟨r, hrO, hreq⟩ := smallTimeFront_rel_isBigO (b := b) hc
    (by simp) (quadNeg_tan_param_isBigO hΔ)
  exact ⟨r, hrO, by
    filter_upwards [quadNegFront_diff_smallTime_eventuallyEq hΔ, hreq] with t h1 h2; rw [h1, h2]⟩

private lemma trig_ratio_sub_identity (θ t_tan u : ℝ) (h1 : 1 + u * t_tan ≠ 0)
    (h2 : 1 + u * θ ≠ 0) :
    (1 + t_tan ^ 2) / (1 + u * t_tan) ^ 2 - (1 + θ ^ 2) / (1 + u * θ) ^ 2 =
      ((2 * θ + (t_tan - θ)) * (1 + u * θ) ^ 2 -
        (1 + θ ^ 2) * u * (2 + 2 * u * θ + u * (t_tan - θ))) /
      ((1 + u * t_tan) ^ 2 * (1 + u * θ) ^ 2) * (t_tan - θ) := by
  rw [div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
      (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))]; ring

/-- Profile ratio asymptotic for `Δ < 0` with sharp `O(t³)` remainder (`L525–526`). -/
theorem quadChemo_quadNegCharG_div_sub_smallTime_isBigO {a b c x : ℝ}
    (hΔ : quadDisc a b c < 0) :
    (fun t : ℝ ↦ quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x -
        (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3) := by
  let d := √(-quadDisc a b c); let u := (2 * a * x + b) / d; let θ : ℝ → ℝ := fun t ↦ t * d / 2
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have hd_sq : d ^ 2 = -quadDisc a b c := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have hθ0 : Tendsto θ (𝓝 0) (𝓝 0) := by
    simpa [θ] using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const d).div_const 2
  have hcos : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (θ t) ≠ 0 :=
    (Real.continuous_cos.tendsto 0 |>.comp hθ0).eventually_ne (by simp)
  have htan0 : Tendsto (fun t : ℝ ↦ Real.tan (θ t)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.tan_zero] using
      (Real.continuousAt_tan.mpr (by simp)).tendsto.comp hθ0
  have hden1 : Tendsto (fun t : ℝ ↦ 1 + u * Real.tan (θ t)) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (htan0.const_mul u)
  have hden2 : Tendsto (fun t : ℝ ↦ 1 + u * θ t) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hθ0.const_mul u)
  have hδ : (fun t : ℝ ↦ Real.tan (θ t) - θ t) =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3) :=
    (comp_scale_isBigO (d / 2) tan_sub_self_isBigO).congr
      (fun t ↦ congrArg (fun z ↦ Real.tan z - z) (show (d / 2) * t = θ t by dsimp only [θ]; ring))
      (fun _ ↦ rfl)
  have hF_lim : Tendsto (fun t : ℝ ↦
      ((2 * θ t + (Real.tan (θ t) - θ t)) * (1 + u * θ t) ^ 2 -
          (1 + θ t ^ 2) * u * (2 + 2 * u * θ t + u * (Real.tan (θ t) - θ t))) /
        ((1 + u * Real.tan (θ t)) ^ 2 * (1 + u * θ t) ^ 2)) (𝓝 0) (𝓝 (-2 * u)) := by
    have hnum : Tendsto (fun t : ℝ ↦
        (2 * θ t + (Real.tan (θ t) - θ t)) * (1 + u * θ t) ^ 2 -
          (1 + θ t ^ 2) * u * (2 + 2 * u * θ t + u * (Real.tan (θ t) - θ t)))
        (𝓝 0) (𝓝 (-2 * u)) := by
      convert ((((hθ0.const_mul 2).add (htan0.sub hθ0)).mul (hden2.pow 2)).sub
        (((tendsto_const_nhds.add (hθ0.pow 2)).mul_const u).mul
          ((tendsto_const_nhds.add (hθ0.const_mul (2 * u))).add
            ((htan0.sub hθ0).const_mul u)))) using 2
      ring
    simpa only [Pi.div_def, one_pow, mul_one, div_one] using
      hnum.div ((hden1.pow 2).mul (hden2.pow 2)) (by norm_num)
  refine Asymptotics.IsBigO.congr' ((isBigO_const_of_tendsto hF_lim).mul hδ) ?_
    (Eventually.of_forall fun _ ↦ by simp)
  filter_upwards [hcos, hden1.eventually_ne one_ne_zero, hden2.eventually_ne one_ne_zero]
    with t hc hd1 hd2
  rw [quadChemo_quadNegCharG_div hΔ hc hd1]
  have h1 : 4 - t ^ 2 * quadDisc a b c = 4 * (1 + θ t ^ 2) := by
    simp only [θ, div_pow, mul_pow]; linear_combination -t ^ 2 * hd_sq
  have h2 : 2 + b * t + 2 * a * t * x = 2 * (1 + u * θ t) := by
    simp only [θ, u]; field_simp [hd_pos.ne']; ring
  rw [show (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2 =
      (1 + θ t ^ 2) / (1 + u * θ t) ^ 2 by
    rw [h1, h2, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_mul_left _ _ four_ne_zero]]
  exact (trig_ratio_sub_identity (θ t) (Real.tan (θ t)) u hd1 hd2).symm

/-- `O(t²)` profile ratio asymptotic for `Δ < 0` (`L525–526`). -/
theorem quadChemo_quadNegCharG_div_sub_smallTime_isBigO_sq {a b c x : ℝ}
    (hΔ : quadDisc a b c < 0) :
    (fun t : ℝ ↦ quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x -
        (4 - t ^ 2 * quadDisc a b c) / (2 + b * t + 2 * a * t * x) ^ 2)
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 2) :=
  (quadChemo_quadNegCharG_div_sub_smallTime_isBigO hΔ).trans isBigO_pow_three_le_two

/-- Small-`u₀` (`O(u₀²)`) link via `charDensitySol_separable_small_u0_isBigO` for `Δ < 0`. -/
theorem quadNeg_small_u0_isBigO {a b c : ℝ} (hΔ : quadDisc a b c < 0) {t x : ℝ}
    (hθ : -√(-quadDisc a b c) * t / 2 +
        Real.arctan ((2 * a * x + b) / √(-quadDisc a b c)) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadNegCharF a b c (fun _ ↦ 1) η (quadNegCharG a b c (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t -
          u₀ * Real.exp t *
            (quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x))
      =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        charDensitySol u₀ (fun η ↦ 1 - deriv (quadChemo a b c)
            (quadNegCharF a b c (fun _ ↦ 1) η (quadNegCharG a b c (fun _ ↦ 1) t x)))
          (fun _ ↦ 1) t -
          u₀ * Real.exp t *
            (quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x))
      =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  let d := √(-quadDisc a b c); let s := quadNegCharG a b c (fun _ ↦ 1) t x
  let F_curve : ℝ → ℝ := fun η ↦ quadNegCharF a b c (fun _ ↦ 1) η s
  have ha := a_ne_zero_of_quadDisc_neg hΔ
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hΔ)).ne'
  have ht_mem : -d * (∫ _η in (0 : ℝ)..t, (1 : ℝ)) / 2 +
      Real.arctan ((2 * a * x + b) / d) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]; exact hθ
  have hG_ang : Real.arctan ((2 * a * s + b) / d) =
      -d * t / 2 + Real.arctan ((2 * a * x + b) / d) := by
    rw [two_mul_quadNegCharG_add_b ha (fun _ ↦ 1) t x, mul_div_cancel_left₀ _ hd]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact Real.arctan_tan hθ.1 hθ.2
  have hη_mem : ∀ η ∈ uIcc (0 : ℝ) t,
      d * (∫ _ξ in (0 : ℝ)..η, (1 : ℝ)) / 2 + Real.arctan ((2 * a * s + b) / d) ∈
        Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun η hη ↦ by
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hG_ang]
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    refine (convex_Ioo (-(Real.pi / 2)) (Real.pi / 2)).ordConnected.uIcc_subset
      hθ (Real.arctan_mem_Ioo ((2 * a * x + b) / d)) ?_
    rcases mem_uIcc.mp hη with ⟨_, _⟩ | ⟨_, _⟩
    · exact mem_uIcc_of_between (.inl ⟨by nlinarith, by nlinarith⟩)
    · exact mem_uIcc_of_between (.inr ⟨by nlinarith, by nlinarith⟩)
  exact quadChemo_small_u0_of_curve (F_curve := F_curve) (quadNegCharF_zero hΔ _ s)
    (quadNegCharF_quadNegCharG hΔ ht_mem) (fun η hη ↦ by
      simpa only [F_curve, mul_one] using hasDerivAt_quadNegCharF isOpen_univ
        convex_univ.ordConnected (mem_univ 0) (mem_univ η) continuousOn_const hΔ
        (Real.cos_pos_of_mem_Ioo (hη_mem η hη)).ne')
    (fun η _ ↦ quadChemo_ne_zero_of_disc_neg hΔ _)

/-- Small-time error of `quadNegSmallTimeApprox` against the leading `O(u₀)` profile (`L525`). -/
theorem quadNegSmallTimeApprox_sub_isBigO {a b c x : ℝ} (hΔ : quadDisc a b c < 0) (u₀ : ℝ) :
    (fun t : ℝ ↦ u₀ * Real.exp t *
        (quadChemo a b c (quadNegCharG a b c (fun _ ↦ 1) t x) / quadChemo a b c x) -
        quadNegSmallTimeApprox a b c t x u₀)
      =O[𝓝 (0 : ℝ)] (fun t ↦ t ^ 3) := by
  simpa only [quadNegSmallTimeApprox_apply, mul_div_assoc'] using
    mul_exp_sub_isBigO u₀ (quadChemo_quadNegCharG_div_sub_smallTime_isBigO (x := x) hΔ)

end QuadDiscNeg


end Papers.arxiv_2210_14217
