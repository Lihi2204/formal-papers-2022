module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_09398.RobustMle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Basic

/-!
# Catoni Robust MLE Counterexample and Parametric Examples

Formalizes the counterexample to the literal uncurvatured Theorem 2 along with Remark 2 and
Corollary 3 from Yang, Liu, and Wei (`arXiv:2210.09398`, Section 2.2 and Section 3):

1. **Counterexample to literal Theorem 2**: an i.i.d. standard Gaussian model on $n = 5$ samples
   demonstrating that an upper score-Lipschitz bound alone without lower score curvature cannot
   yield a concentration radius independent of the lower curvature scale.
2. **Remark 2 parametric models**: exact score formulas, compact-$\Theta \subset (0, \infty)$
   uniform Lipschitz supremum bounds (including real $k \ge 2$ Weibull via MVT), sign checks,
   and moment-exponent counterexamples for Gaussian variance, Pareto shape, and Weibull scale.
3. **Corollary 3 (`\label{cX}`)**: uniform score-Lipschitz (and optional lower curvature) bounds
   for one-dimensional exponential families $p(x, \theta) = h(x) \exp(\theta T(x) - A(\theta))$.

## Main declarations

* `Papers.«arxiv-2210.09398».exists_counterexample_literal_catoni_upper_lipschitz`: i.i.d. Gaussian
  counterexample refuting the literal upper-Lipschitz-only confidence statement in Theorem 2.
* `Papers.«arxiv-2210.09398».gaussian_var_score_diff_eq`,
  `Papers.«arxiv-2210.09398».gaussian_var_literal_sign_ne`,
  `Papers.«arxiv-2210.09398».gaussian_var_score_lipschitz_compact`,
  `Papers.«arxiv-2210.09398».pareto_shape_score_diff_eq`,
  `Papers.«arxiv-2210.09398».pareto_shape_score_lipschitz_compact`,
  `Papers.«arxiv-2210.09398».weibull_scale_score_diff_eq`,
  `Papers.«arxiv-2210.09398».weibull_scale_true_vs_literal_sign_ne`,
  `Papers.«arxiv-2210.09398».weibull_scale_score_lipschitz_compact_nat`,
  `Papers.«arxiv-2210.09398».weibull_scale_score_lipschitz_compact_real`: parametric score
  identities and compact-$\Theta$ Lipschitz supremum bounds for Remark 2(a)–(c).
* `Papers.«arxiv-2210.09398».exists_counterexample_remark2_moment_order_gaussian`,
  `Papers.«arxiv-2210.09398».exists_counterexample_remark2_moment_order_weibull`,
  `Papers.«arxiv-2210.09398».exists_counterexample_remark2_moment_order_weibull_nat`:
  counterexamples witnessing the moment-exponent errors in Remark 2(a) and 2(c).
* `Papers.«arxiv-2210.09398».expFamily_score_lipschitz_const`: exponential-family score Lipschitz
  and lower curvature bounds.

## Source correspondence

* `main.tex` Section 2.2 (`\label{eq:cantoniG}`, `\label{equ9}`,
  Remark 2 L243–267, Corollary 3 `\label{cX}`, `\label{equ10}`) and Section 3 (L488–493).

## Formalization notes

* `exists_counterexample_literal_catoni_upper_lipschitz` witnesses the failure of literal
  Theorem 2 (`\label{eq:cantoniG}`) when `\label{equ9}` is assumed without lower curvature.
* In Remark 2(a) (`main.tex:246, 252`), literal $-\frac{1}{2}\log(2\pi\sigma^2) + x^2/(2\sigma^2)$
  has the opposite score sign to L247 (`gaussian_var_literal_sign_ne`), and `E[c^2(X_1)] < \infty`
  requires `E[X_1^4] < \infty` rather than `E[X_1^2] < \infty`
  (`exists_counterexample_remark2_moment_order_gaussian`).
* In Remark 2(c) (`main.tex:260–266`), the stated $l(x, \lambda)$ and $\dot{l}(x, \lambda)$ have
  flipped signs relative to $-\log p(x, \lambda, k)$ (`weibull_scale_true_vs_literal_sign_ne`), the
  finite sum $\sum_{i=0}^k$ requires integer $k$ while an MVT supremum bound holds for all real
  $k \ge 2$ (`weibull_scale_score_lipschitz_compact_real`), and `E[c^2(X_1)] < \infty` requires
  `E[X_1^{2k}] < \infty` rather than `E[X_1^k] < \infty`
  (`exists_counterexample_remark2_moment_order_weibull`).
* In the proof of Corollary 3 (`main.tex:489`), `l(x, \theta)` writes `-A(\theta)` instead of
  `+A(\theta)` (immediately corrected in the derivative formula on the same line);
  `expFamily_score_lipschitz_const` uses `+A(\theta)` matching `\label{equ10}`.
* See `README.md#formalization-notes` for details.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2210_09398

/-! ### 1. Counterexample to Literal Theorem 2 without Lower Curvature -/

section Counterexample

private lemma one_add_quad_pos (x : ℝ) : 0 < 1 + x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x + 1)]

private lemma one_sub_quad_pos (x : ℝ) : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]

private lemma catoniInfluence_nonneg_eq {x : ℝ} (hx : 0 ≤ x) :
    catoniInfluence x = Real.log (1 + x + x ^ 2 / 2) := by rw [catoniInfluence_def]; simp [hx]

private lemma log_inv_pos_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.log (δ⁻¹) := by
  refine Real.log_pos (lt_trans (by norm_num : (1 : ℝ) < 2) ?_)
  rw [lt_inv_comm₀ (by norm_num) hδ.1]; linarith [hδ.2]

private lemma continuous_catoniInfluence : Continuous catoniInfluence := by
  rw [show catoniInfluence = fun x ↦ if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2)
      else -Real.log (1 - x + x ^ 2 / 2) from funext catoniInfluence_def]
  exact Continuous.if_le
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 + x + x ^ 2 / 2).log fun x ↦ (one_add_quad_pos x).ne')
    ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x + x ^ 2 / 2).log
      fun x ↦ (one_sub_quad_pos x).ne').neg continuous_const continuous_id
    fun x hx ↦ by rw [hx.symm]; norm_num

private lemma catoniInfluence_tendsto_atTop : Tendsto catoniInfluence atTop atTop := by
  rw [tendsto_congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ catoniInfluence_nonneg_eq hx)]
  exact Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun x _ ↦ by
      change x ≤ 1 + x + x ^ 2 / 2; nlinarith [sq_nonneg x]) tendsto_id)

private lemma catoniInfluence_tendsto_atBot : Tendsto catoniInfluence atBot atBot := by
  rw [show catoniInfluence = fun x ↦ -catoniInfluence (-x) from
      funext fun x ↦ by rw [catoniInfluence_neg, neg_neg], Filter.tendsto_neg_atBot_iff]
  exact catoniInfluence_tendsto_atTop.comp tendsto_neg_atBot_atTop

private lemma exists_unique_catoni_gaussian_root (c0 : ℝ) (hc0 : 0 < c0) (x : Fin 5 → ℝ) :
    ∃! y : ℝ, ∑ i : Fin 5, catoniInfluence (c0 * (y - x i)) = 0 := by
  let g : ℝ → ℝ := fun y ↦ ∑ i : Fin 5, catoniInfluence (c0 * (y - x i))
  have hc : ∀ a : ℝ, Continuous (fun y : ℝ ↦ catoniInfluence (c0 * (y - a))) := fun _ ↦
    continuous_catoniInfluence.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_cont : Continuous g := by
    change Continuous (fun y ↦ ∑ i : Fin 5, catoniInfluence (c0 * (y - x i)))
    simp only [Fin.sum_univ_five]
    exact ((((hc (x 0)).add (hc (x 1))).add (hc (x 2))).add (hc (x 3))).add (hc (x 4))
  have hg_mono : StrictMono g := fun _ _ hab ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun _ _ ↦ strictMono_catoniInfluence (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) hc0)
  have ht : ∀ i : Fin 5, Tendsto (fun y ↦ catoniInfluence (c0 * (y - x i))) atTop atTop := fun i ↦
    catoniInfluence_tendsto_atTop.comp
      (Filter.Tendsto.const_mul_atTop hc0 (tendsto_id.atTop_add tendsto_const_nhds))
  have hb : ∀ i : Fin 5, Tendsto (fun y ↦ catoniInfluence (c0 * (y - x i))) atBot atBot := fun i ↦
    catoniInfluence_tendsto_atBot.comp
      (Filter.Tendsto.const_mul_atBot hc0 (tendsto_id.atBot_add tendsto_const_nhds))
  have hg_top : Tendsto g atTop atTop := by
    change Tendsto (fun y ↦ ∑ i : Fin 5, catoniInfluence (c0 * (y - x i))) atTop atTop
    simp only [Fin.sum_univ_five]
    exact ((((ht 0).atTop_add_atTop (ht 1)).atTop_add_atTop (ht 2)).atTop_add_atTop
      (ht 3)).atTop_add_atTop (ht 4)
  have hg_bot : Tendsto g atBot atBot := by
    change Tendsto (fun y ↦ ∑ i : Fin 5, catoniInfluence (c0 * (y - x i))) atBot atBot
    simp only [Fin.sum_univ_five]
    exact ((((hb 0).atBot_add_atBot (hb 1)).atBot_add_atBot (hb 2)).atBot_add_atBot
      (hb 3)).atBot_add_atBot (hb 4)
  obtain ⟨b, hgb⟩ := (hg_top.eventually_ge_atTop (0 : ℝ)).exists
  obtain ⟨a, hga⟩ := (hg_bot.eventually_le_atBot (0 : ℝ)).exists
  have hab : a ≤ b := by by_contra hlt; push Not at hlt; linarith [hg_mono hlt]
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc hab hg_cont.continuousOn ⟨hga, hgb⟩
  exact ⟨y, hy, fun z hz ↦ hg_mono.injective (hz.trans hy.symm)⟩

/-- Explicit counterexample refuting the literal statement of Theorem 2
(`main.tex` `\label{eq:cantoniG}`, `\label{equ9}`) when only the
upper score-Lipschitz bound `|deriv (l x) θ - deriv (l x) θStar| ≤ c x * |θ - θStar|` is
assumed without lower score curvature: on `n = 5` i.i.d. standard Gaussian samples with
`l x θ = (ε / 2) * (x - θ) ^ 2` (`0 < ε ≤ 1`), `c(x) ≡ 1`, `δ = 1 / 8`, and `β = c0 / ε`,
the unique `IsCatoniZEstimator` is independent of `ε`, whereas the claimed confidence radius
shrinks as `O(ε)` and eventually fails to cover with probability `1 - 2δ = 3 / 4`. -/
theorem exists_counterexample_literal_catoni_upper_lipschitz :
    ∃ (n : ℕ) (_ : NeZero n) (P : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin n → (Fin n → ℝ) → ℝ) (θStar c0 δ : ℝ),
      0 < c0 ∧ δ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      (∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        let l : ℝ → ℝ → ℝ := fun x θ ↦ (ε / 2) * (x - θ) ^ 2
        let β : ℝ := c0 / ε
        let I : ℝ := ∫ ω, deriv (l (X 0 ω)) θStar ^ 2 ∂P
        0 < β ∧
        (∀ x θ, |deriv (l x) θ - deriv (l x) θStar| ≤ 1 * |θ - θStar|) ∧
        (∫ ω, deriv (l (X 0 ω)) θStar ∂P = 0) ∧
        (∀ θ, Measurable (fun x ↦ deriv (l x) θ)) ∧
        (∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ) P) ∧
        (∀ θ, Integrable (fun ω ↦ deriv (l (X 0 ω)) θ ^ 2) P) ∧
        2 * Real.log (δ⁻¹) / (1 - β ^ 2 * I) ≤ (n : ℝ) ∧
        0 < 2 * Real.log (δ⁻¹) / (1 - β ^ 2 * I)) ∧
      ∃ θ_hat : (Fin n → ℝ) → ℝ,
        Measurable θ_hat ∧
        (∀ (ε : ℝ), 0 < ε → IsCatoniZEstimator (fun x θ ↦ (ε / 2) * (x - θ) ^ 2) n (c0 / ε)
          θ_hat) ∧
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
          let I : ℝ := ∫ ω, deriv (fun θ ↦ (ε / 2) * (X 0 ω - θ) ^ 2) θStar ^ 2 ∂P
          let r_lit := Real.sqrt (2 * I * Real.log (δ⁻¹) /
            ((n : ℝ) * 1 ^ 2 - 2 * 1 ^ 2 * Real.log (δ⁻¹)))
          P.real {ω | |θ_hat (fun i ↦ X i ω) - θStar| ≤ r_lit} < 1 - 2 * δ := by
  let P0 : Measure ℝ := gaussianReal 0 1
  have hP0 : IsProbabilityMeasure P0 := inferInstance
  have hns : NullSingletonClass P0 := nullSingletonClass_gaussianReal one_ne_zero
  let P : Measure (Fin 5 → ℝ) := Measure.pi (fun _ : Fin 5 ↦ P0)
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 5 → (Fin 5 → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i : Fin 5, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 5 ↦ P0) (fun _ ↦ aemeasurable_id)
  have hX_ident : ∀ i : Fin 5, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 5 ↦ P0) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 5 ↦ P0) 0).map_eq]⟩
  have hlog2 : Real.log 2 < (7 : ℝ) / 9 := by
    have h1 : (10 : ℝ) / 9 < Real.exp ((1 : ℝ) / 9) := by
      have := Real.add_one_lt_exp (by norm_num : ((1 : ℝ) / 9) ≠ 0); linarith
    have hpow : (2 : ℝ) < Real.exp ((7 : ℝ) / 9) := by
      calc (2 : ℝ) < ((10 : ℝ) / 9) ^ 7 := by norm_num
        _ < (Real.exp ((1 : ℝ) / 9)) ^ 7 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        _ = Real.exp ((7 : ℕ) * ((1 : ℝ) / 9)) := (Real.exp_nat_mul _ 7).symm
        _ = Real.exp ((7 : ℝ) / 9) := by norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hpow
  have hlog_inv : Real.log ((1 / 8 : ℝ)⁻¹) = 3 * Real.log 2 := by
    rw [show (1 / 8 : ℝ)⁻¹ = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog8 : 2 * Real.log ((1 / 8 : ℝ)⁻¹) < (5 : ℝ) := by rw [hlog_inv]; linarith
  have h2log8_pos : 0 < 2 * Real.log ((1 / 8 : ℝ)⁻¹) := by
    have : 0 < Real.log ((1 / 8 : ℝ)⁻¹) := log_inv_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩
    linarith
  have hc0_pos : (0 : ℝ) < (1 : ℝ) / 4 := by norm_num
  have hc0_le : 2 * Real.log ((1 / 8 : ℝ)⁻¹) ≤ 5 * (1 - ((1 : ℝ) / 4) ^ 2) := by
    rw [hlog_inv]; linarith
  have hderiv_quad : ∀ (ε x θ : ℝ),
      deriv (fun t ↦ (ε / 2) * (x - t) ^ 2) θ = ε * (θ - x) := fun ε x θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) θ :=
      ((hasDerivAt_const θ x).fun_sub (hasDerivAt_id θ)).congr_deriv (by ring)
    exact ((h1.pow 2).const_mul (ε / 2)).congr_deriv (by ring) |>.deriv
  have hid0 : IdentDistrib (X 0) id P P0 :=
    ⟨(hX_meas 0).aemeasurable, aemeasurable_id, by
      change Measure.map (Function.eval 0) (Measure.pi fun _ : Fin 5 ↦ P0) = Measure.map id P0
      rw [(measurePreserving_eval (fun _ : Fin 5 ↦ P0) 0).map_eq, Measure.map_id]⟩
  have hmem0 : MemLp (fun ω : Fin 5 → ℝ ↦ X 0 ω) 2 P :=
    hid0.symm.memLp_snd (memLp_id_gaussianReal 2)
  have hint_id : ∫ ω : Fin 5 → ℝ, X 0 ω ∂P = 0 := by
    rw [hid0.integral_eq]; exact integral_id_gaussianReal
  have hint_sq : ∫ ω : Fin 5 → ℝ, X 0 ω ^ 2 ∂P = 1 := by
    have hv : Var[id; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) := variance_id_gaussianReal
    rw [variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2),
      show ∫ x : ℝ, id x ∂gaussianReal 0 1 = 0 from integral_id_gaussianReal] at hv
    have hm2 : ∫ x : ℝ, (id ^ 2) x ∂P0 = 1 := by simpa using hv
    have hid2 : IdentDistrib (fun ω : Fin 5 → ℝ ↦ X 0 ω ^ 2) (id ^ 2) P P0 :=
      hid0.comp (measurable_id.pow_const 2)
    rw [hid2.integral_eq, hm2]
  let θ_hat : (Fin 5 → ℝ) → ℝ := fun x ↦
    Classical.choose (exists_unique_catoni_gaussian_root (1 / 4) hc0_pos x)
  have hθ_root : ∀ x, ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (θ_hat x - x i)) = 0 :=
    fun x ↦ (Classical.choose_spec (exists_unique_catoni_gaussian_root (1 / 4) hc0_pos x)).1
  have hθ_uniq : ∀ x y,
      ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (y - x i)) = 0 → y = θ_hat x := fun x y hy ↦
    (Classical.choose_spec (exists_unique_catoni_gaussian_root (1 / 4) hc0_pos x)).2 y hy
  have hθ_le_iff : ∀ x y,
      θ_hat x ≤ y ↔ 0 ≤ ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (y - x i)) := by
    intro x y
    let g : ℝ → ℝ := fun z ↦ ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (z - x i))
    have hg_mono : StrictMono g := fun _ _ hab ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun _ _ ↦ strictMono_catoniInfluence (mul_lt_mul_of_pos_left (sub_lt_sub_right hab _) hc0_pos)
    change θ_hat x ≤ y ↔ 0 ≤ g y; rw [← hθ_root x, hg_mono.le_iff_le]
  have hθ_meas : Measurable θ_hat := by
    refine measurable_of_Iic fun y ↦ ?_
    rw [show θ_hat ⁻¹' Set.Iic y =
        {x : Fin 5 → ℝ | 0 ≤ ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (y - x i))} from
      Set.ext fun x ↦ by simp only [Set.mem_preimage, Set.mem_Iic, mem_ofPred_eq, hθ_le_iff]]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      continuous_catoniInfluence.measurable.comp
        (measurable_const.mul (measurable_const.sub (measurable_pi_apply i)))) measurableSet_Ici
  have hzero_null : P {x : Fin 5 → ℝ | θ_hat x = 0} = 0 := by
    let S : Set (Fin 5 → ℝ) := {x | ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (-x i)) = 0}
    have hS_eq : {x : Fin 5 → ℝ | θ_hat x = 0} = S := by
      ext x; simp only [mem_ofPred_eq, S]
      exact ⟨fun hx ↦ by simpa [hx] using hθ_root x,
        fun hx ↦ (hθ_uniq x 0 (by simpa using hx)).symm⟩
    have hS_meas : MeasurableSet S :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        continuous_catoniInfluence.measurable.comp
          (measurable_const.mul (measurable_pi_apply i).neg))
        (measurableSet_singleton (0 : ℝ))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 0
    have hmp : MeasurePreserving e P (P0.prod (Measure.pi fun _ : Fin 4 ↦ P0)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin 5 ↦ P0) 0
    have hS_pre : S = e ⁻¹' (e.symm ⁻¹' S) := by ext x; simp
    rw [hS_eq, hS_pre, hmp.measure_preimage (hS_meas.preimage e.symm.measurable).nullMeasurableSet,
      Measure.prod_apply_symm (hS_meas.preimage e.symm.measurable)]
    have hfiber : ∀ z : Fin 4 → ℝ, P0 ((fun t : ℝ ↦ (t, z)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      intro z
      let s0 : Set ℝ := (fun t : ℝ ↦ (t, z)) ⁻¹' (e.symm ⁻¹' S)
      have hsub : s0.Subsingleton := by
        intro t1 ht1 t2 ht2
        simp only [s0, Set.mem_preimage, S, mem_ofPred_eq] at ht1 ht2
        have hsplit : ∀ t : ℝ, ∑ i : Fin 5, catoniInfluence ((1 / 4 : ℝ) * (-(e.symm (t, z) i))) =
            catoniInfluence ((1 / 4 : ℝ) * (-t)) +
              ∑ j : Fin 4, catoniInfluence ((1 / 4 : ℝ) * (-z j)) := fun t ↦ by
          rw [Fin.sum_univ_succ]
          have h0 : e.symm (t, z) 0 = t := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hsucc : ∀ j : Fin 4, e.symm (t, z) j.succ = z j := fun j ↦ by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp [h0, hsucc]
        rw [hsplit t1] at ht1; rw [hsplit t2] at ht2
        have hcat : catoniInfluence ((1 / 4 : ℝ) * (-t1)) =
            catoniInfluence ((1 / 4 : ℝ) * (-t2)) := by linarith
        linarith [strictMono_catoniInfluence.injective hcat]
      change P0 s0 = 0
      rcases hsub.eq_empty_or_singleton with hempty | ⟨t0, hsing⟩
      · rw [hempty, measure_empty]
      · rw [hsing]; exact hns.measure_singleton t0
    simp_rw [hfiber]; exact lintegral_zero
  let B : ℕ → Set (Fin 5 → ℝ) := fun m ↦ {x | |θ_hat x| ≤ 1 / ((m : ℝ) + 1)}
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
    (continuous_abs.measurable.comp hθ_meas) measurableSet_Iic
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun m x hx ↦ by
    simp only [B, mem_ofPred_eq] at hx ⊢
    exact hx.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have hB_inter : (⋂ m : ℕ, B m) = {x : Fin 5 → ℝ | θ_hat x = 0} := by
    ext x; simp only [Set.mem_iInter, B, mem_ofPred_eq]
    refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx m ↦ by rw [hx, abs_zero]; positivity⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
    linarith [hx m]
  have htend_real : Tendsto (fun m : ℕ ↦ P.real (B m)) atTop (nhds 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp <| by
      have ht := tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top P _⟩
      rwa [hB_inter, hzero_null] at ht
  obtain ⟨m, hm⟩ := (htend_real.eventually_lt_const (by norm_num : (0 : ℝ) < 3 / 4)).exists
  let r0 : ℝ := Real.sqrt (2 * Real.log ((1 / 8 : ℝ)⁻¹) / (5 - 2 * Real.log ((1 / 8 : ℝ)⁻¹)))
  have hrad_pos : 0 < r0 := Real.sqrt_pos.mpr (div_pos h2log8_pos (sub_pos.mpr hlog8))
  let ε : ℝ := min 1 ((1 / 2) / (((m : ℝ) + 1) * r0))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_rad : ε ≤ (1 / 2) / (((m : ℝ) + 1) * r0) := min_le_right _ _
  refine ⟨5, inferInstance, P, hP, X, 0, 1 / 4, 1 / 8, hc0_pos, ⟨by norm_num, by norm_num⟩,
    hX_meas, hX_indep, hX_ident, ?_, θ_hat, hθ_meas, ?_, ε, hε_pos, hε_le1, ?_⟩
  · intro ε' hε'_pos hε'_le1; dsimp only
    have hI_val : ∫ ω, deriv (fun θ ↦ (ε' / 2) * (X 0 ω - θ) ^ 2) 0 ^ 2 ∂P = ε' ^ 2 := by
      simp_rw [hderiv_quad ε' _ 0, zero_sub, mul_neg, neg_sq, mul_pow, integral_const_mul,
        hint_sq, mul_one]
    have hlip : ∀ x θ, |deriv (fun t ↦ (ε' / 2) * (x - t) ^ 2) θ -
        deriv (fun t ↦ (ε' / 2) * (x - t) ^ 2) 0| ≤ 1 * |θ - 0| := fun x θ ↦ by
      rw [hderiv_quad, hderiv_quad, one_mul, sub_zero,
        show ε' * (θ - x) - ε' * (0 - x) = ε' * θ by ring, abs_mul, abs_of_pos hε'_pos]
      exact mul_le_of_le_one_left (abs_nonneg θ) hε'_le1
    have hzero : ∫ ω, deriv (fun t ↦ (ε' / 2) * (X 0 ω - t) ^ 2) 0 ∂P = 0 := by
      simp_rw [hderiv_quad ε' _ 0, zero_sub, mul_neg, integral_neg, integral_const_mul,
        hint_id, mul_zero, neg_zero]
    have hmeas : ∀ θ, Measurable (fun x ↦ deriv (fun t ↦ (ε' / 2) * (x - t) ^ 2) θ) := fun θ ↦ by
      simp_rw [hderiv_quad]; fun_prop
    have hint1 : ∀ θ, Integrable (fun ω ↦ deriv (fun t ↦ (ε' / 2) * (X 0 ω - t) ^ 2) θ) P :=
      fun θ ↦ by
        simp_rw [hderiv_quad]
        exact ((integrable_const θ).sub (hmem0.integrable one_le_two)).const_mul ε'
    have hint2 : ∀ θ, Integrable (fun ω ↦ deriv (fun t ↦ (ε' / 2) * (X 0 ω - t) ^ 2) θ ^ 2) P :=
      fun θ ↦ by
        simp_rw [hderiv_quad]
        exact ((((memLp_const θ).sub hmem0).integrable_sq).const_mul (ε' ^ 2)).congr
          (ae_of_all P fun ω ↦ by
            change ε' ^ 2 * (θ - X 0 ω) ^ 2 = (ε' * (θ - X 0 ω)) ^ 2; ring)
    have hprod_eq : ((1 / 4 : ℝ) / ε') ^ 2 *
        (∫ ω, deriv (fun t ↦ (ε' / 2) * (X 0 ω - t) ^ 2) 0 ^ 2 ∂P) = (1 / 4 : ℝ) ^ 2 := by
      rw [hI_val]; field_simp [hε'_pos.ne']
    have hden_pos : 0 < 1 - ((1 / 4 : ℝ) / ε') ^ 2 *
        (∫ ω, deriv (fun t ↦ (ε' / 2) * (X 0 ω - t) ^ 2) 0 ^ 2 ∂P) := by
      rw [hprod_eq]; norm_num
    refine ⟨div_pos hc0_pos hε'_pos, hlip, hzero, hmeas, hint1, hint2,
      by rw [hprod_eq, div_le_iff₀ (by norm_num)]; linarith [hc0_le],
      div_pos h2log8_pos hden_pos⟩
  · intro ε' hε'_pos x; rw [catoniScoreAvg_def]
    simp_rw [show ∀ i : Fin 5, (1 / 4 : ℝ) / ε' *
        deriv (fun t ↦ (ε' / 2) * (x i - t) ^ 2) (θ_hat x) = (1 / 4 : ℝ) * (θ_hat x - x i) from
      fun i ↦ by rw [hderiv_quad]; field_simp [hε'_pos.ne']]
    rw [hθ_root x, mul_zero]
  · dsimp only
    have hI_val : ∫ ω, deriv (fun θ ↦ (ε / 2) * (X 0 ω - θ) ^ 2) 0 ^ 2 ∂P = ε ^ 2 := by
      simp_rw [hderiv_quad ε _ 0, zero_sub, mul_neg, neg_sq, mul_pow, integral_const_mul,
        hint_sq, mul_one]
    have hr_le : Real.sqrt (2 * (∫ ω, deriv (fun θ ↦ (ε / 2) * (X 0 ω - θ) ^ 2) 0 ^ 2 ∂P) *
        Real.log ((1 / 8 : ℝ)⁻¹) / ((5 : ℝ) * 1 ^ 2 - 2 * 1 ^ 2 * Real.log ((1 / 8 : ℝ)⁻¹))) ≤
        1 / ((m : ℝ) + 1) := by
      rw [hI_val, show 2 * ε ^ 2 * Real.log ((1 / 8 : ℝ)⁻¹) /
          ((5 : ℝ) * 1 ^ 2 - 2 * 1 ^ 2 * Real.log ((1 / 8 : ℝ)⁻¹)) =
          ε ^ 2 * (2 * Real.log ((1 / 8 : ℝ)⁻¹) / (5 - 2 * Real.log ((1 / 8 : ℝ)⁻¹))) by ring,
        Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
      change ε * r0 ≤ 1 / ((m : ℝ) + 1)
      have hmul := mul_le_mul_of_nonneg_right hε_le_rad hrad_pos.le
      rw [show (1 / 2) / (((m : ℝ) + 1) * r0) * r0 = (1 / 2) / ((m : ℝ) + 1) by
        field_simp [hrad_pos.ne']] at hmul
      exact hmul.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have hsub : {ω : Fin 5 → ℝ | |θ_hat (fun i ↦ X i ω) - 0| ≤
        Real.sqrt (2 * (∫ ω, deriv (fun θ ↦ (ε / 2) * (X 0 ω - θ) ^ 2) 0 ^ 2 ∂P) *
          Real.log ((1 / 8 : ℝ)⁻¹) / ((5 : ℝ) * 1 ^ 2 - 2 * 1 ^ 2 * Real.log ((1 / 8 : ℝ)⁻¹)))} ⊆
        B m := fun ω hω ↦ by simp only [B, mem_ofPred_eq, sub_zero] at hω ⊢; exact hω.trans hr_le
    rw [show (1 - 2 * (1 / 8 : ℝ)) = 3 / 4 by norm_num]
    exact (measureReal_mono hsub).trans_lt hm

end Counterexample

/-! ### 2. Remark 2 Examples and Exponential Family Score Lipschitz Bound -/

section ExamplesAndExpFamily

/-- Score formula and difference factorization for the Gaussian variance model
$l(x, v) = \frac{1}{2} \log(2\pi v) + \frac{x^2}{2v}$ (`arXiv:2210.09398` Section 2.2,
Remark 2(a)). -/
theorem gaussian_var_score_diff_eq (x v vStar : ℝ) (hv : 0 < v) (hvStar : 0 < vStar) :
    let l : ℝ → ℝ := fun u ↦ (1 / 2) * Real.log (2 * Real.pi * u) + x ^ 2 / (2 * u)
    deriv l v = 1 / (2 * v) - x ^ 2 / (2 * v ^ 2) ∧
      |deriv l v - deriv l vStar| =
        |((v + vStar) * x ^ 2 - v * vStar) / (2 * v ^ 2 * vStar ^ 2)| * |v - vStar| := by
  intro l
  have hderiv : ∀ u : ℝ, 0 < u → deriv l u = 1 / (2 * u) - x ^ 2 / (2 * u ^ 2) := fun u hu ↦ by
    have h1 : HasDerivAt (fun t ↦ (1 / 2) * Real.log (2 * Real.pi * t)) (1 / (2 * u)) u := by
      have ha : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
      convert (ha.log (by positivity)).const_mul (1 / 2 : ℝ) using 1
      field_simp [Real.pi_ne_zero, hu.ne']
    have h2 : HasDerivAt (fun t ↦ x ^ 2 / (2 * t)) (-(x ^ 2 / (2 * u ^ 2))) u :=
      (((hasDerivAt_id u).inv hu.ne').const_mul (x ^ 2 / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by dsimp; ring)
    exact ((h1.fun_add h2).congr_deriv (by ring : 1 / (2 * u) + -(x ^ 2 / (2 * u ^ 2)) =
      1 / (2 * u) - x ^ 2 / (2 * u ^ 2))).deriv
  refine ⟨hderiv v hv, ?_⟩
  rw [hderiv v hv, hderiv vStar hvStar,
    show (1 / (2 * v) - x ^ 2 / (2 * v ^ 2)) - (1 / (2 * vStar) - x ^ 2 / (2 * vStar ^ 2)) =
      (((v + vStar) * x ^ 2 - v * vStar) / (2 * v ^ 2 * vStar ^ 2)) * (v - vStar) by
      field_simp [hv.ne', hvStar.ne']; ring,
    abs_mul]

/-- Score formula and difference factorization for the Pareto shape model
$l(x, k) = -\log k - k \log x_{\min} + (k + 1) \log x$ (`arXiv:2210.09398` Section 2.2,
Remark 2(b)). -/
theorem pareto_shape_score_diff_eq (x xmin k kStar : ℝ) (hx : 0 < x) (hxmin : 0 < xmin)
    (hk : 0 < k) (hkStar : 0 < kStar) :
    let l : ℝ → ℝ := fun u ↦ -Real.log u - u * Real.log xmin + (u + 1) * Real.log x
    deriv l k = -1 / k + Real.log (x / xmin) ∧
      |deriv l k - deriv l kStar| = (k * kStar)⁻¹ * |k - kStar| := by
  intro l
  have hderiv : ∀ u : ℝ, 0 < u → deriv l u = -1 / u + Real.log (x / xmin) := fun u hu ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-1 / u) u :=
      (Real.hasDerivAt_log hu.ne').neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.log xmin) (Real.log xmin) u :=
      ((hasDerivAt_id u).mul_const (Real.log xmin)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.log x) (Real.log x) u :=
      (((hasDerivAt_id u).add_const (1 : ℝ)).mul_const (Real.log x)).congr_deriv (by ring)
    have hsum : HasDerivAt l (-1 / u + Real.log (x / xmin)) u :=
      ((h1.fun_sub h2).fun_add h3).congr_deriv (by rw [Real.log_div hx.ne' hxmin.ne']; ring)
    exact hsum.deriv
  refine ⟨hderiv k hk, ?_⟩
  rw [hderiv k hk, hderiv kStar hkStar,
    show (-1 / k + Real.log (x / xmin)) - (-1 / kStar + Real.log (x / xmin)) =
      (k * kStar)⁻¹ * (k - kStar) by field_simp [hk.ne', hkStar.ne']; ring,
    abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hk hkStar))]

/-- Score formula and difference factorization for the Weibull scale model
$l(x, \lambda) = -\log k + \log \lambda + (k - 1)\log x - (k - 1)\log \lambda - x^k \lambda^{-k}$
for integer shape $k \ge 2$ (`arXiv:2210.09398` Section 2.2, Remark 2(c)). -/
theorem weibull_scale_score_diff_eq (x lam lamStar : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hx : 0 < x) (hlam : 0 < lam) (hlamStar : 0 < lamStar) :
    let l : ℝ → ℝ := fun u ↦ -Real.log (k : ℝ) + Real.log u + ((k : ℝ) - 1) * Real.log x -
      ((k : ℝ) - 1) * Real.log u - x ^ (k : ℝ) * u ^ (-(k : ℝ))
    deriv l lam = (2 - (k : ℝ)) / lam + (k : ℝ) * x ^ k / lam ^ (k + 1) ∧
      |deriv l lam - deriv l lamStar| =
        |(((k : ℝ) - 2) * lam ^ k * lamStar ^ k - (k : ℝ) * x ^ k *
            ∑ i ∈ Finset.range (k + 1), lamStar ^ (k - i) * lam ^ i) /
          (lam ^ (k + 1) * lamStar ^ (k + 1))| * |lam - lamStar| := by
  intro l
  have hderiv : ∀ u : ℝ, 0 < u →
      deriv l u = (2 - (k : ℝ)) / u + (k : ℝ) * x ^ k / u ^ (k + 1) := fun u hu ↦ by
    have hlog := Real.hasDerivAt_log hu.ne'
    have hrpow := Real.hasDerivAt_rpow_const (p := -(k : ℝ)) (Or.inl hu.ne')
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log (k : ℝ) + Real.log t + ((k : ℝ) - 1) * Real.log x -
        ((k : ℝ) - 1) * Real.log t) ((2 - (k : ℝ)) / u) u := by
      convert (((hasDerivAt_const u (-Real.log (k : ℝ))).fun_add hlog).add_const
        (((k : ℝ) - 1) * Real.log x)).fun_sub (hlog.const_mul ((k : ℝ) - 1)) using 1
      field_simp [hu.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ x ^ (k : ℝ) * t ^ (-(k : ℝ)))
        (-((k : ℝ) * x ^ k / u ^ (k + 1))) u := by
      convert hrpow.const_mul (x ^ (k : ℝ)) using 1
      rw [Real.rpow_natCast, show -(k : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hu.le, Real.rpow_natCast]; ring
    exact ((h1.fun_sub h2).congr_deriv (sub_neg_eq_add _ _)).deriv
  refine ⟨hderiv lam hlam, ?_⟩
  rw [hderiv lam hlam, hderiv lamStar hlamStar]
  have hgeom : (∑ i ∈ Finset.range (k + 1), lamStar ^ (k - i) * lam ^ i) * (lam - lamStar) =
      lam ^ (k + 1) - lamStar ^ (k + 1) := by
    have hg := geom_sum₂_mul lam lamStar (k + 1)
    rwa [Finset.sum_congr rfl fun i _ ↦ by
      rw [show k + 1 - 1 - i = k - i by omega, mul_comm]] at hg
  have hid : ((2 - (k : ℝ)) / lam + (k : ℝ) * x ^ k / lam ^ (k + 1)) -
      ((2 - (k : ℝ)) / lamStar + (k : ℝ) * x ^ k / lamStar ^ (k + 1)) =
      ((((k : ℝ) - 2) * lam ^ k * lamStar ^ k - (k : ℝ) * x ^ k *
          ∑ i ∈ Finset.range (k + 1), lamStar ^ (k - i) * lam ^ i) /
        (lam ^ (k + 1) * lamStar ^ (k + 1))) * (lam - lamStar) := by
    have hsum_num : ((k : ℝ) * x ^ k / lam ^ (k + 1)) - ((k : ℝ) * x ^ k / lamStar ^ (k + 1)) =
        -((k : ℝ) * x ^ k * (lam ^ (k + 1) - lamStar ^ (k + 1))) /
          (lam ^ (k + 1) * lamStar ^ (k + 1)) := by field_simp [hlam.ne', hlamStar.ne']; ring
    have hfirst : (2 - (k : ℝ)) / lam - (2 - (k : ℝ)) / lamStar =
        (((k : ℝ) - 2) * lam ^ k * lamStar ^ k * (lam - lamStar)) /
          (lam ^ (k + 1) * lamStar ^ (k + 1)) := by
      rw [show lam ^ (k + 1) = lam * lam ^ k by ring,
        show lamStar ^ (k + 1) = lamStar * lamStar ^ k by ring]
      field_simp [hlam.ne', hlamStar.ne']; ring
    rw [show ((2 - (k : ℝ)) / lam + (k : ℝ) * x ^ k / lam ^ (k + 1)) -
        ((2 - (k : ℝ)) / lamStar + (k : ℝ) * x ^ k / lamStar ^ (k + 1)) =
        ((2 - (k : ℝ)) / lam - (2 - (k : ℝ)) / lamStar) +
          ((k : ℝ) * x ^ k / lam ^ (k + 1) - (k : ℝ) * x ^ k / lamStar ^ (k + 1)) by ring,
      hfirst, hsum_num, ← hgeom]; ring
  rw [hid, abs_mul]

/-- Uniform score-Lipschitz bound (and optional lower curvature bound) for one-dimensional
exponential families $p(x, \theta) = h(x) \exp(\theta T(x) - A(\theta))$ with $C^2$
log-partition function $A$ on a convex natural parameter space $\Theta$
(`arXiv:2210.09398` Section 2.2, Corollary 3 `\label{cX}`, L268–274 & L488–493). -/
theorem expFamily_score_lipschitz_const {𝒳 : Type*} (h T : 𝒳 → ℝ) (A : ℝ → ℝ) (Θ : Set ℝ)
    (c : ℝ) (hΘ : Convex ℝ Θ) (hA1 : ∀ θ ∈ Θ, DifferentiableAt ℝ A θ)
    (hA2 : ∀ θ ∈ Θ, DifferentiableAt ℝ (deriv A) θ)
    (hc_bound : ∀ θ ∈ Θ, |deriv (deriv A) θ| ≤ c) :
    let l : 𝒳 → ℝ → ℝ := fun x θ ↦ -Real.log (h x) - θ * T x + A θ
    (∀ x, ∀ θ ∈ Θ, ∀ θStar ∈ Θ, |deriv (l x) θ - deriv (l x) θStar| ≤ c * |θ - θStar|) ∧
      (∀ cmin : ℝ, (∀ θ ∈ Θ, cmin ≤ deriv (deriv A) θ) →
        ∀ x, ∀ θ ∈ Θ, ∀ θStar ∈ Θ, cmin * |θ - θStar| ≤ |deriv (l x) θ - deriv (l x) θStar|) := by
  intro l
  have hscore_eq : ∀ x, ∀ θ ∈ Θ, deriv (l x) θ = -T x + deriv A θ := fun x θ hθ ↦ by
    have hlin := ((hasDerivAt_const θ (-Real.log (h x))).fun_sub
      ((hasDerivAt_id θ).mul_const (T x))).congr_deriv (by ring : 0 - 1 * T x = -T x)
    exact (hlin.fun_add (hA1 θ hθ).hasDerivAt).deriv
  have hcont : ContinuousOn (deriv A) Θ := fun θ hθ ↦ (hA2 θ hθ).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (deriv A) (interior Θ) :=
    fun θ hθ ↦ (hA2 θ (interior_subset hθ)).differentiableWithinAt
  have hup : ∀ a ∈ Θ, ∀ b ∈ Θ, a ≤ b → |deriv A b - deriv A a| ≤ c * (b - a) := by
    intro a ha b hb hle
    have h1 := Convex.image_sub_le_mul_sub_of_deriv_le hΘ hcont hdiff
      (fun t ht ↦ (abs_le.mp (hc_bound t (interior_subset ht))).2) a ha b hb hle
    have h2 := Convex.mul_sub_le_image_sub_of_le_deriv hΘ hcont hdiff
      (fun t ht ↦ (abs_le.mp (hc_bound t (interior_subset ht))).1) a ha b hb hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : ∀ cmin, (∀ t ∈ Θ, cmin ≤ deriv (deriv A) t) →
      ∀ a ∈ Θ, ∀ b ∈ Θ, a ≤ b → cmin * (b - a) ≤ |deriv A b - deriv A a| :=
    fun cmin hcmin a ha b hb hle ↦ (Convex.mul_sub_le_image_sub_of_le_deriv hΘ hcont hdiff
      (fun t ht ↦ hcmin t (interior_subset ht)) a ha b hb hle).trans (le_abs_self _)
  refine ⟨fun x θ hθ θStar hθStar ↦ ?_, fun cmin hcmin x θ hθ θStar hθStar ↦ ?_⟩
  · rw [hscore_eq x θ hθ, hscore_eq x θStar hθStar,
      show (-T x + deriv A θ) - (-T x + deriv A θStar) = deriv A θ - deriv A θStar by ring]
    rcases le_total θStar θ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hup θStar hθStar θ hθ hle
    · rw [abs_sub_comm θ θStar, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact hup θ hθ θStar hθStar hle
  · rw [hscore_eq x θ hθ, hscore_eq x θStar hθStar,
      show (-T x + deriv A θ) - (-T x + deriv A θStar) = deriv A θ - deriv A θStar by ring]
    rcases le_total θStar θ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlow cmin hcmin θStar hθStar θ hθ hle
    · rw [abs_sub_comm θ θStar, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact hlow cmin hcmin θ hθ θStar hθStar hle

end ExamplesAndExpFamily

/-! ### 3. Remark 2 Compact-Θ Bounds, Sign Checks, and Moment-Order Counterexamples -/

section Remark2CompactAndErrata

private lemma sSup_image_abs_sub_le {α : Type*} {K : Set α} (hK : K.Nonempty) {f g : α → ℝ}
    (hf : BddAbove (f '' K)) (hg : BddAbove (g '' K)) {r : ℝ}
    (hr : ∀ p ∈ K, |f p - g p| ≤ r) : |sSup (f '' K) - sSup (g '' K)| ≤ r := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (csSup_le (hK.image f) ?_),
    sub_le_iff_le_add.mpr (csSup_le (hK.image g) ?_)⟩
  · rintro _ ⟨p, hp, rfl⟩
    linarith [(abs_sub_le_iff.mp (hr p hp)).1, le_csSup hg ⟨p, hp, rfl⟩]
  · rintro _ ⟨p, hp, rfl⟩
    linarith [(abs_sub_le_iff.mp (hr p hp)).2, le_csSup hf ⟨p, hp, rfl⟩]

private lemma continuous_of_abs_sub_le_mul {f φ : ℝ → ℝ} {C : ℝ} (hφ : Continuous φ)
    (hC : ∀ x y, |f x - f y| ≤ C * |φ x - φ y|) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  have hC_pos : 0 < max C 1 := by positivity
  obtain ⟨δ, hδ, hφ_δ⟩ := Metric.continuous_iff.mp hφ x (ε / max C 1) (div_pos hε hC_pos)
  refine ⟨δ, hδ, fun y hy ↦ (hC y x).trans_lt ?_⟩
  have hy' := hφ_δ y hy; rw [Real.dist_eq] at hy'
  calc C * |φ y - φ x|
      ≤ max C 1 * |φ y - φ x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left hy' hC_pos
    _ = ε := mul_div_cancel₀ _ hC_pos.ne'

/-- Witness that literal `main.tex:246` writes $-\frac{1}{2}\log(2\pi v) + x^2/(2v)$, whose
derivative $-1/(2v) - x^2/(2v^2)$ disagrees in sign with `main.tex:247` (`1/(2v) - x^2/(2v^2)`)
at every `v > 0`. -/
theorem gaussian_var_literal_sign_ne (x v : ℝ) (hv : 0 < v) :
    let l_lit : ℝ → ℝ := fun u ↦ -(1 / 2) * Real.log (2 * Real.pi * u) + x ^ 2 / (2 * u)
    deriv l_lit v = -1 / (2 * v) - x ^ 2 / (2 * v ^ 2) ∧
      deriv l_lit v ≠ 1 / (2 * v) - x ^ 2 / (2 * v ^ 2) := by
  intro l_lit
  have h1 : HasDerivAt (fun t ↦ -(1 / 2) * Real.log (2 * Real.pi * t)) (-1 / (2 * v)) v := by
    have ha : HasDerivAt (fun t ↦ 2 * Real.pi * t) (2 * Real.pi) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi)
    convert (ha.log (by positivity)).const_mul (-(1 / 2 : ℝ)) using 1
    field_simp [Real.pi_ne_zero, hv.ne']
  have h2 : HasDerivAt (fun t ↦ x ^ 2 / (2 * t)) (-(x ^ 2 / (2 * v ^ 2))) v :=
    (((hasDerivAt_id v).inv hv.ne').const_mul (x ^ 2 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by dsimp; ring)
  have hd : deriv l_lit v = -1 / (2 * v) - x ^ 2 / (2 * v ^ 2) :=
    ((h1.fun_add h2).congr_deriv (by ring)).deriv
  refine ⟨hd, fun heq ↦ ?_⟩
  rw [hd] at heq
  have hpos : 0 < 1 / (2 * v) := by positivity
  rw [neg_div] at heq; linarith

/-- Uniform compact-$\Theta \subset (0, \infty)$ score-Lipschitz supremum bound `c(x)` for the
Gaussian variance model (`arXiv:2210.09398` Section 2.2, Remark 2(a), L245–252). -/
theorem gaussian_var_score_lipschitz_compact (Θ : Set ℝ) (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) (hΘ_pos : Θ ⊆ Set.Ioi 0) :
    let l : ℝ → ℝ → ℝ := fun x u ↦ (1 / 2) * Real.log (2 * Real.pi * u) + x ^ 2 / (2 * u)
    let c : ℝ → ℝ := fun x ↦ sSup ((fun p : ℝ × ℝ ↦
      |((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)|) '' (Θ ×ˢ Θ))
    (∀ x, BddAbove ((fun p : ℝ × ℝ ↦
      |((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)|) '' (Θ ×ˢ Θ))) ∧
    Continuous c ∧
    (∀ x, 0 ≤ c x) ∧
    (Θ.Nontrivial → ∀ x, 0 < c x) ∧
    (∀ x, ∀ v ∈ Θ, ∀ vStar ∈ Θ, |deriv (l x) v - deriv (l x) vStar| ≤ c x * |v - vStar|) := by
  intro l c
  let K : Set (ℝ × ℝ) := Θ ×ˢ Θ
  have hK_compact : IsCompact K := hΘ_compact.prod hΘ_compact
  have hK_ne : K.Nonempty := hΘ_ne.prod hΘ_ne
  let F : ℝ → ℝ × ℝ → ℝ := fun x p ↦
    |((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)|
  have hcont_F : ∀ x, ContinuousOn (F x) K := fun x ↦ by
    refine ContinuousOn.abs (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_)
    · fun_prop
    · fun_prop
    · exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hΘ_pos hp.1).ne'))
        (pow_ne_zero 2 (hΘ_pos hp.2).ne')
  have hbdd : ∀ x, BddAbove (F x '' K) := fun x ↦ (hK_compact.image_of_continuousOn
    (hcont_F x)).bddAbove
  let G : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)
  have hbdd_G : BddAbove (G '' K) := (hK_compact.image_of_continuousOn (ContinuousOn.div
    (by fun_prop) (by fun_prop) fun p hp ↦ mul_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 (hΘ_pos hp.1).ne')) (pow_ne_zero 2 (hΘ_pos hp.2).ne'))).bddAbove
  have hc_cont : Continuous c := by
    refine continuous_of_abs_sub_le_mul (φ := fun x ↦ x ^ 2) (continuous_pow 2) (C := sSup (G '' K))
      fun x y ↦ sSup_image_abs_sub_le hK_ne (hbdd x) (hbdd y) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hΘ_pos hp.1; have hp2 : 0 < p.2 := hΘ_pos hp.2
    have hden_pos : 0 < 2 * p.1 ^ 2 * p.2 ^ 2 := by positivity
    have hnum_eq : ((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2) -
        ((p.1 + p.2) * y ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2) =
        ((p.1 + p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)) * (x ^ 2 - y ^ 2) := by
      field_simp [hden_pos.ne']; ring
    have hG_nn : 0 ≤ G p := div_nonneg (add_pos hp1 hp2).le hden_pos.le
    calc |F x p - F y p|
        ≤ |((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2) -
            ((p.1 + p.2) * y ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)| := abs_abs_sub_abs_le _ _
      _ = G p * |x ^ 2 - y ^ 2| := by rw [hnum_eq, abs_mul, abs_of_nonneg hG_nn]
      _ ≤ sSup (G '' K) * |x ^ 2 - y ^ 2| :=
          mul_le_mul_of_nonneg_right (le_csSup hbdd_G ⟨p, hp, rfl⟩) (abs_nonneg _)
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x ↦ by
    obtain ⟨v₀, hv₀⟩ := hΘ_ne
    exact le_trans (abs_nonneg _) (le_csSup (hbdd x) ⟨(v₀, v₀), ⟨hv₀, hv₀⟩, rfl⟩)
  have hc_pos : Θ.Nontrivial → ∀ x, 0 < c x := by
    rintro ⟨v₁, hv₁, v₂, hv₂, hne⟩ x
    have hv1_pos : 0 < v₁ := hΘ_pos hv₁
    have hv2_pos : 0 < v₂ := hΘ_pos hv₂
    by_cases hz : ((v₁ + v₁) * x ^ 2 - v₁ * v₁) / (2 * v₁ ^ 2 * v₁ ^ 2) = 0
    · have h2x : 2 * x ^ 2 = v₁ := by
        rw [div_eq_zero_iff] at hz
        rcases hz with hnum | hden
        · nlinarith [hv1_pos]
        · exact absurd hden (by positivity)
      have hne2 : ((v₂ + v₂) * x ^ 2 - v₂ * v₂) / (2 * v₂ ^ 2 * v₂ ^ 2) ≠ 0 := by
        intro hz2; rw [div_eq_zero_iff] at hz2
        rcases hz2 with hnum2 | hden2
        · apply hne; nlinarith [hv2_pos]
        · exact absurd hden2 (by positivity)
      exact lt_of_lt_of_le (abs_pos.mpr hne2) (le_csSup (hbdd x) ⟨(v₂, v₂), ⟨hv₂, hv₂⟩, rfl⟩)
    · exact lt_of_lt_of_le (abs_pos.mpr hz) (le_csSup (hbdd x) ⟨(v₁, v₁), ⟨hv₁, hv₁⟩, rfl⟩)
  refine ⟨hbdd, hc_cont, hc_nonneg, hc_pos, fun x v hv vStar hvStar ↦ ?_⟩
  rw [(gaussian_var_score_diff_eq x v vStar (hΘ_pos hv) (hΘ_pos hvStar)).2]
  exact mul_le_mul_of_nonneg_right (le_csSup (hbdd x) ⟨(v, vStar), ⟨hv, hvStar⟩, rfl⟩)
    (abs_nonneg _)

/-- Uniform compact-$\Theta \subset (0, \infty)$ score-Lipschitz and lower-curvature bounds for the
Pareto shape model (`arXiv:2210.09398` Section 2.2, Remark 2(b), L254–258). -/
theorem pareto_shape_score_lipschitz_compact (xmin : ℝ) (hxmin : 0 < xmin) (Θ : Set ℝ)
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hΘ_pos : Θ ⊆ Set.Ioi 0) :
    let l : ℝ → ℝ → ℝ := fun x u ↦ -Real.log u - u * Real.log xmin + (u + 1) * Real.log x
    let c : ℝ := sSup ((fun p : ℝ × ℝ ↦ (p.1 * p.2)⁻¹) '' (Θ ×ˢ Θ))
    BddAbove ((fun p : ℝ × ℝ ↦ (p.1 * p.2)⁻¹) '' (Θ ×ˢ Θ)) ∧
    0 < c ∧
    (∀ x, 0 < x → ∀ k ∈ Θ, ∀ kStar ∈ Θ, |deriv (l x) k - deriv (l x) kStar| ≤ c * |k - kStar|) ∧
    (∀ x, 0 < x → ∀ k ∈ Θ, ∀ kStar ∈ Θ,
      (sSup Θ)⁻¹ ^ 2 * |k - kStar| ≤ |deriv (l x) k - deriv (l x) kStar|) := by
  intro l c
  let K : Set (ℝ × ℝ) := Θ ×ˢ Θ
  have hK_compact : IsCompact K := hΘ_compact.prod hΘ_compact
  let F : ℝ × ℝ → ℝ := fun p ↦ (p.1 * p.2)⁻¹
  have hcont_F : ContinuousOn F K := ContinuousOn.inv₀ (by fun_prop) fun p hp ↦
    mul_ne_zero (hΘ_pos hp.1).ne' (hΘ_pos hp.2).ne'
  have hbdd : BddAbove (F '' K) := (hK_compact.image_of_continuousOn hcont_F).bddAbove
  have hS_pos : 0 < sSup Θ := hΘ_pos (hΘ_compact.sSup_mem hΘ_ne)
  obtain ⟨k₀, hk₀⟩ := hΘ_ne
  have hc_pos : 0 < c := lt_of_lt_of_le (inv_pos.mpr (mul_pos (hΘ_pos hk₀) (hΘ_pos hk₀)))
    (le_csSup hbdd ⟨(k₀, k₀), ⟨hk₀, hk₀⟩, rfl⟩)
  refine ⟨hbdd, hc_pos, fun x hx k hk kStar hkStar ↦ ?_, fun x hx k hk kStar hkStar ↦ ?_⟩
  · rw [(pareto_shape_score_diff_eq x xmin k kStar hx hxmin (hΘ_pos hk) (hΘ_pos hkStar)).2]
    exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨(k, kStar), ⟨hk, hkStar⟩, rfl⟩) (abs_nonneg _)
  · rw [(pareto_shape_score_diff_eq x xmin k kStar hx hxmin (hΘ_pos hk) (hΘ_pos hkStar)).2]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hk_le : k ≤ sSup Θ := le_csSup hΘ_compact.bddAbove hk
    have hkStar_le : kStar ≤ sSup Θ := le_csSup hΘ_compact.bddAbove hkStar
    rw [sq, ← mul_inv]
    exact inv_anti₀ (mul_pos (hΘ_pos hk) (hΘ_pos hkStar))
      (mul_le_mul hk_le hkStar_le (hΘ_pos hkStar).le hS_pos.le)

private lemma weibull_lit_hasDerivAt (k x u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun lam ↦ -Real.log k + Real.log lam + (k - 1) * Real.log x -
      (k - 1) * Real.log lam - x ^ k * lam ^ (-k))
      ((2 - k) / u + k * x ^ k * u ^ (-(k + 1))) u := by
  have hlog := Real.hasDerivAt_log hu.ne'
  have hrpow := Real.hasDerivAt_rpow_const (p := -k) (Or.inl hu.ne')
  have h1 : HasDerivAt (fun lam ↦ -Real.log k + Real.log lam + (k - 1) * Real.log x -
      (k - 1) * Real.log lam) ((2 - k) / u) u := by
    convert (((hasDerivAt_const u (-Real.log k)).fun_add hlog).add_const
      ((k - 1) * Real.log x)).fun_sub (hlog.const_mul (k - 1)) using 1
    field_simp [hu.ne']; ring
  have h2 : HasDerivAt (fun lam ↦ x ^ k * lam ^ (-k))
      (-(k * x ^ k * u ^ (-(k + 1)))) u := by
    convert hrpow.const_mul (x ^ k) using 1
    rw [show -k - 1 = -(k + 1) by ring]; ring
  exact (h1.fun_sub h2).congr_deriv (sub_neg_eq_add _ _)

private lemma weibull_true_hasDerivAt (k x u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun lam ↦ -Real.log k - (k - 1) * Real.log x + k * Real.log lam +
      x ^ k * lam ^ (-k)) (k / u - k * x ^ k * u ^ (-(k + 1))) u := by
  have hlog := Real.hasDerivAt_log hu.ne'
  have hrpow := Real.hasDerivAt_rpow_const (p := -k) (Or.inl hu.ne')
  have h1 : HasDerivAt (fun lam ↦ -Real.log k - (k - 1) * Real.log x + k * Real.log lam)
      (k / u) u := by
    convert ((hasDerivAt_const u (-Real.log k - (k - 1) * Real.log x)).fun_add
      (hlog.const_mul k)) using 1
    field_simp [hu.ne']; ring
  have h2 : HasDerivAt (fun lam ↦ x ^ k * lam ^ (-k))
      (-(k * x ^ k * u ^ (-(k + 1)))) u := by
    convert hrpow.const_mul (x ^ k) using 1
    rw [show -k - 1 = -(k + 1) by ring]; ring
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- Sign discrepancy in Weibull scale negative log-likelihood (`main.tex:260–262`, Remark 2(c)):
compares the true `-log p(x, u, k)` against the literal formula written at `main.tex:261`,
showing their derivatives disagree whenever `(k - 1) * u ^ k ≠ k * x ^ k` (in particular at
`x = 1, u = 1`, where `deriv l_true = 0 ≠ 2 = deriv l_lit`). -/
theorem weibull_scale_true_vs_literal_sign_ne (k x u : ℝ) (hu : 0 < u) :
    let l_lit : ℝ → ℝ := fun lam ↦ -Real.log k + Real.log lam + (k - 1) * Real.log x -
      (k - 1) * Real.log lam - x ^ k * lam ^ (-k)
    let l_true : ℝ → ℝ := fun lam ↦ -Real.log k - (k - 1) * Real.log x + k * Real.log lam +
      x ^ k * lam ^ (-k)
    deriv l_lit u = (2 - k) / u + k * x ^ k * u ^ (-(k + 1)) ∧
    deriv l_true u = k / u - k * x ^ k * u ^ (-(k + 1)) ∧
    ((0 < x → (k - 1) * u ^ k ≠ k * x ^ k → deriv l_true u ≠ deriv l_lit u)) ∧
    deriv (fun lam ↦ -Real.log k - (k - 1) * Real.log 1 + k * Real.log lam +
      (1 : ℝ) ^ k * lam ^ (-k)) 1 ≠
      deriv (fun lam ↦ -Real.log k + Real.log lam + (k - 1) * Real.log 1 -
        (k - 1) * Real.log lam - (1 : ℝ) ^ k * lam ^ (-k)) 1 := by
  intro l_lit l_true
  have hdl := (weibull_lit_hasDerivAt k x u hu).deriv
  have hdt := (weibull_true_hasDerivAt k x u hu).deriv
  refine ⟨hdl, hdt, fun _ hne heq ↦ ?_, ?_⟩
  · rw [hdl, hdt] at heq
    have hpow_ne : u ^ k ≠ 0 := (Real.rpow_pos_of_pos hu k).ne'
    have hpow_add : u ^ (-(k + 1)) = u⁻¹ * u ^ (-k) := by
      rw [show -(k + 1) = (-1 : ℝ) + (-k) by ring, Real.rpow_add hu, Real.rpow_neg_one]
    rw [hpow_add, Real.rpow_neg hu.le] at heq
    apply hne
    have hm : k / u - k * x ^ k * (u⁻¹ * (u ^ k)⁻¹) -
        ((2 - k) / u + k * x ^ k * (u⁻¹ * (u ^ k)⁻¹)) = 0 := by linarith
    have hm2 : 2 * u⁻¹ * (u ^ k)⁻¹ * ((k - 1) * u ^ k - k * x ^ k) = 0 := by
      calc 2 * u⁻¹ * (u ^ k)⁻¹ * ((k - 1) * u ^ k - k * x ^ k)
          = (k / u - k * x ^ k * (u⁻¹ * (u ^ k)⁻¹)) -
              ((2 - k) / u + k * x ^ k * (u⁻¹ * (u ^ k)⁻¹)) := by
            field_simp [hu.ne', hpow_ne]; ring
        _ = 0 := hm
    rcases mul_eq_zero.mp hm2 with hpre | hdiff
    · exact absurd hpre (mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hu.ne'))
        (inv_ne_zero hpow_ne))
    · linarith
  · rw [(weibull_true_hasDerivAt k 1 1 one_pos).deriv,
      (weibull_lit_hasDerivAt k 1 1 one_pos).deriv]
    simp

/-- Uniform compact-$\Theta \subset (0, \infty)$ score-Lipschitz bound `c(x)` for the literal
integer-$k$ Weibull scale formula (`arXiv:2210.09398` Remark 2(c), L260–266). -/
theorem weibull_scale_score_lipschitz_compact_nat (k : ℕ) (hk : 2 ≤ k) (Θ : Set ℝ)
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hΘ_pos : Θ ⊆ Set.Ioi 0) :
    let l : ℝ → ℝ → ℝ := fun x u ↦ -Real.log (k : ℝ) + Real.log u +
      ((k : ℝ) - 1) * Real.log x - ((k : ℝ) - 1) * Real.log u - x ^ (k : ℝ) * u ^ (-(k : ℝ))
    let c : ℝ → ℝ := fun x ↦ sSup ((fun p : ℝ × ℝ ↦
      |(((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k *
          ∑ i ∈ Finset.range (k + 1), p.2 ^ (k - i) * p.1 ^ i) /
        (p.1 ^ (k + 1) * p.2 ^ (k + 1))|) '' (Θ ×ˢ Θ))
    (∀ x, BddAbove ((fun p : ℝ × ℝ ↦
      |(((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k *
          ∑ i ∈ Finset.range (k + 1), p.2 ^ (k - i) * p.1 ^ i) /
        (p.1 ^ (k + 1) * p.2 ^ (k + 1))|) '' (Θ ×ˢ Θ))) ∧
    Continuous c ∧
    (∀ x, 0 ≤ c x) ∧
    (∀ x, 0 < x → (k = 2 ∨ Θ.Nontrivial) → 0 < c x) ∧
    (∀ x, 0 < x → ∀ lam ∈ Θ, ∀ lamStar ∈ Θ,
      |deriv (l x) lam - deriv (l x) lamStar| ≤ c x * |lam - lamStar|) := by
  intro l c
  let K : Set (ℝ × ℝ) := Θ ×ˢ Θ
  have hK_compact : IsCompact K := hΘ_compact.prod hΘ_compact
  have hK_ne : K.Nonempty := hΘ_ne.prod hΘ_ne
  let S_sum : ℝ × ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range (k + 1), p.2 ^ (k - i) * p.1 ^ i
  let F : ℝ → ℝ × ℝ → ℝ := fun x p ↦
    |(((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k * S_sum p) /
      (p.1 ^ (k + 1) * p.2 ^ (k + 1))|
  have hden_ne : ∀ p ∈ K, p.1 ^ (k + 1) * p.2 ^ (k + 1) ≠ 0 := fun p hp ↦
    mul_ne_zero (pow_ne_zero _ (hΘ_pos hp.1).ne') (pow_ne_zero _ (hΘ_pos hp.2).ne')
  have hcont_S : Continuous S_sum := by dsimp only [S_sum]; fun_prop
  have hbdd : ∀ x, BddAbove (F x '' K) := fun x ↦ (hK_compact.image_of_continuousOn
    (ContinuousOn.abs (ContinuousOn.div (by fun_prop) (by fun_prop) hden_ne))).bddAbove
  let G : ℝ × ℝ → ℝ := fun p ↦ (k : ℝ) * S_sum p / (p.1 ^ (k + 1) * p.2 ^ (k + 1))
  have hbdd_G : BddAbove (G '' K) := (hK_compact.image_of_continuousOn (ContinuousOn.div
    (continuous_const.mul hcont_S).continuousOn (by fun_prop) hden_ne)).bddAbove
  have hc_cont : Continuous c := by
    refine continuous_of_abs_sub_le_mul (φ := fun x ↦ x ^ k) (continuous_pow k) (C := sSup (G '' K))
      fun x y ↦ sSup_image_abs_sub_le hK_ne (hbdd x) (hbdd y) fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hΘ_pos hp.1; have hp2 : 0 < p.2 := hΘ_pos hp.2
    have hden_pos : 0 < p.1 ^ (k + 1) * p.2 ^ (k + 1) := by positivity
    have hS_nn : 0 ≤ S_sum p := Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hp2.le _)
      (pow_nonneg hp1.le _)
    have hG_nn : 0 ≤ G p := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hS_nn) hden_pos.le
    have hdiff : (((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k * S_sum p) /
          (p.1 ^ (k + 1) * p.2 ^ (k + 1)) -
        (((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * y ^ k * S_sum p) /
          (p.1 ^ (k + 1) * p.2 ^ (k + 1)) = -(G p * (x ^ k - y ^ k)) := by
      dsimp only [G]; field_simp [hden_pos.ne']; ring
    calc |F x p - F y p|
        ≤ |(((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k * S_sum p) /
              (p.1 ^ (k + 1) * p.2 ^ (k + 1)) -
            (((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * y ^ k * S_sum p) /
              (p.1 ^ (k + 1) * p.2 ^ (k + 1))| := abs_abs_sub_abs_le _ _
      _ = G p * |x ^ k - y ^ k| := by rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hG_nn]
      _ ≤ sSup (G '' K) * |x ^ k - y ^ k| :=
          mul_le_mul_of_nonneg_right (le_csSup hbdd_G ⟨p, hp, rfl⟩) (abs_nonneg _)
  have hc_nonneg : ∀ x, 0 ≤ c x := fun x ↦ by
    obtain ⟨u₀, hu₀⟩ := hΘ_ne
    exact le_trans (abs_nonneg _) (le_csSup (hbdd x) ⟨(u₀, u₀), ⟨hu₀, hu₀⟩, rfl⟩)
  have hdiag : ∀ u : ℝ, S_sum (u, u) = ((k : ℝ) + 1) * u ^ k := fun u ↦ by
    dsimp only [S_sum]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [← pow_add, show k - i + i = k by have := Finset.mem_range.mp hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hc_pos : ∀ x, 0 < x → (k = 2 ∨ Θ.Nontrivial) → 0 < c x := by
    intro x hx hcase
    rcases hcase with rfl | ⟨u₁, hu₁, u₂, hu₂, hne⟩
    · obtain ⟨u₀, hu₀⟩ := hΘ_ne; have hu₀_pos : 0 < u₀ := hΘ_pos hu₀
      have hpos : 0 < F x (u₀, u₀) := by
        dsimp only [F]; rw [hdiag u₀]
        have hnum : (((2 : ℕ) : ℝ) - 2) * u₀ ^ 2 * u₀ ^ 2 -
            (2 : ℕ) * x ^ 2 * (((2 : ℕ) + 1) * u₀ ^ 2) = -(6 * x ^ 2 * u₀ ^ 2) := by
          norm_num; ring
        rw [hnum, neg_div]
        exact abs_pos.mpr (neg_ne_zero.mpr (by positivity))
      exact lt_of_lt_of_le hpos (le_csSup (hbdd x) ⟨(u₀, u₀), ⟨hu₀, hu₀⟩, rfl⟩)
    · have hu1 : 0 < u₁ := hΘ_pos hu₁; have hu2 : 0 < u₂ := hΘ_pos hu₂
      by_cases hz : (((k : ℝ) - 2) * u₁ ^ k * u₁ ^ k - (k : ℝ) * x ^ k * S_sum (u₁, u₁)) /
          (u₁ ^ (k + 1) * u₁ ^ (k + 1)) = 0
      · have heq1 : ((k : ℝ) - 2) * u₁ ^ k = (k : ℝ) * x ^ k * ((k : ℝ) + 1) := by
          rw [hdiag, div_eq_zero_iff] at hz
          rcases hz with hnum | hden
          · have : u₁ ^ k * (((k : ℝ) - 2) * u₁ ^ k - (k : ℝ) * x ^ k * ((k : ℝ) + 1)) = 0 := by
              linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · exact absurd h0 (pow_ne_zero _ hu1.ne')
            · linarith
          · exact absurd hden (by positivity)
        have hne2 : (((k : ℝ) - 2) * u₂ ^ k * u₂ ^ k - (k : ℝ) * x ^ k * S_sum (u₂, u₂)) /
            (u₂ ^ (k + 1) * u₂ ^ (k + 1)) ≠ 0 := by
          intro hz2; rw [hdiag, div_eq_zero_iff] at hz2
          rcases hz2 with hnum2 | hden2
          · have : u₂ ^ k * (((k : ℝ) - 2) * u₂ ^ k - (k : ℝ) * x ^ k * ((k : ℝ) + 1)) = 0 := by
              linarith
            rcases mul_eq_zero.mp this with h0 | h0
            · exact absurd h0 (pow_ne_zero _ hu2.ne')
            · have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
                have hk_lt : k ≠ 2 := fun h2 ↦ by
                  subst h2; norm_num at heq1; nlinarith [pow_pos hx 2]
                have : (2 : ℕ) < k := lt_of_le_of_ne hk hk_lt.symm
                have : (2 : ℝ) < (k : ℝ) := by exact_mod_cast this
                linarith
              have hpow_eq : u₁ ^ k = u₂ ^ k := mul_left_cancel₀ hk2.ne' (by linarith)
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · exact (pow_lt_pow_left₀ hlt hu1.le (by omega)).ne hpow_eq
              · exact (pow_lt_pow_left₀ hlt hu2.le (by omega)).ne' hpow_eq
          · exact absurd hden2 (by positivity)
        exact lt_of_lt_of_le (abs_pos.mpr hne2) (le_csSup (hbdd x) ⟨(u₂, u₂), ⟨hu₂, hu₂⟩, rfl⟩)
      · exact lt_of_lt_of_le (abs_pos.mpr hz) (le_csSup (hbdd x) ⟨(u₁, u₁), ⟨hu₁, hu₁⟩, rfl⟩)
  refine ⟨hbdd, hc_cont, hc_nonneg, hc_pos, fun x hx lam hlam lamStar hlamStar ↦ ?_⟩
  rw [(weibull_scale_score_diff_eq x lam lamStar k hk hx (hΘ_pos hlam) (hΘ_pos hlamStar)).2]
  exact mul_le_mul_of_nonneg_right (le_csSup (hbdd x) ⟨(lam, lamStar), ⟨hlam, hlamStar⟩, rfl⟩)
    (abs_nonneg _)

/-- Uniform compact-$\Theta \subset (0, \infty)$ score-Lipschitz supremum bounds `c_lit(x)` and
`c_true(x)` for the Weibull scale model for **all real** shape parameters $k \ge 2$ via the mean
value theorem on `[sInf Θ, sSup Θ]` (`arXiv:2210.09398` Remark 2(c), L260–266). -/
theorem weibull_scale_score_lipschitz_compact_real (k : ℝ) (hk : 2 ≤ k) (Θ : Set ℝ)
    (hΘ_compact : IsCompact Θ) (hΘ_ne : Θ.Nonempty) (hΘ_pos : Θ ⊆ Set.Ioi 0) :
    let I : Set ℝ := Set.Icc (sInf Θ) (sSup Θ)
    let l_lit : ℝ → ℝ → ℝ := fun x u ↦ -Real.log k + Real.log u +
      (k - 1) * Real.log x - (k - 1) * Real.log u - x ^ k * u ^ (-k)
    let l_true : ℝ → ℝ → ℝ := fun x u ↦ -Real.log k - (k - 1) * Real.log x +
      k * Real.log u + x ^ k * u ^ (-k)
    let c_lit : ℝ → ℝ := fun x ↦ sSup ((fun u : ℝ ↦
      |(k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)
    let c_true : ℝ → ℝ := fun x ↦ sSup ((fun u : ℝ ↦
      |-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)
    (∀ x, BddAbove ((fun u : ℝ ↦
      |(k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)) ∧
    (∀ x, BddAbove ((fun u : ℝ ↦
      |-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)) ∧
    Continuous c_lit ∧ Continuous c_true ∧
    (∀ x, 0 ≤ c_lit x ∧ 0 ≤ c_true x) ∧
    (∀ x, 0 < x → (k = 2 ∨ Θ.Nontrivial) → 0 < c_lit x) ∧
    (∀ x, 0 < x → Θ.Nontrivial → 0 < c_true x) ∧
    (∀ x, 0 < x → ∀ lam ∈ Θ, ∀ lamStar ∈ Θ,
      |deriv (l_lit x) lam - deriv (l_lit x) lamStar| ≤ c_lit x * |lam - lamStar| ∧
      |deriv (l_true x) lam - deriv (l_true x) lamStar| ≤ c_true x * |lam - lamStar|) := by
  intro I l_lit l_true c_lit c_true
  have ha_mem : sInf Θ ∈ Θ := hΘ_compact.sInf_mem hΘ_ne
  have hb_mem : sSup Θ ∈ Θ := hΘ_compact.sSup_mem hΘ_ne
  have ha_pos : 0 < sInf Θ := hΘ_pos ha_mem
  have hab : sInf Θ ≤ sSup Θ := csInf_le hΘ_compact.bddBelow hb_mem
  have hΘ_sub_I : Θ ⊆ I := fun u hu ↦
    ⟨csInf_le hΘ_compact.bddBelow hu, le_csSup hΘ_compact.bddAbove hu⟩
  have hI_pos : I ⊆ Set.Ioi 0 := fun u hu ↦ lt_of_lt_of_le ha_pos hu.1
  have hI_compact : IsCompact I := isCompact_Icc
  have hI_ne : I.Nonempty := ⟨sInf Θ, left_mem_Icc.mpr hab⟩
  have hI_conv : Convex ℝ I := convex_Icc _ _
  let F_lit : ℝ → ℝ → ℝ := fun x u ↦ |(k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))|
  let F_true : ℝ → ℝ → ℝ := fun x u ↦ |-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))|
  have hcont_pow_neg : ContinuousOn (fun u : ℝ ↦ u ^ (-(k + 2))) I :=
    continuousOn_id.rpow_const fun u hu ↦ Or.inl (hI_pos hu).ne'
  have hbdd_lit : ∀ x, BddAbove (F_lit x '' I) := fun x ↦ (hI_compact.image_of_continuousOn
    (ContinuousOn.abs ((continuousOn_const.div (continuousOn_pow 2) fun u hu ↦
      pow_ne_zero 2 (hI_pos hu).ne').sub (continuousOn_const.mul hcont_pow_neg)))).bddAbove
  have hbdd_true : ∀ x, BddAbove (F_true x '' I) := fun x ↦ (hI_compact.image_of_continuousOn
    (ContinuousOn.abs ((continuousOn_const.div (continuousOn_pow 2) fun u hu ↦
      pow_ne_zero 2 (hI_pos hu).ne').add (continuousOn_const.mul hcont_pow_neg)))).bddAbove
  let G : ℝ → ℝ := fun u ↦ k * (k + 1) * u ^ (-(k + 2))
  have hbdd_G : BddAbove (G '' I) := (hI_compact.image_of_continuousOn
    (continuousOn_const.mul hcont_pow_neg)).bddAbove
  have hk_nn : 0 ≤ k := by linarith
  have hc_lit_cont : Continuous c_lit := by
    refine continuous_of_abs_sub_le_mul (φ := fun x ↦ x ^ k)
      (continuous_id.rpow_const fun _ ↦ Or.inr hk_nn) (C := sSup (G '' I)) fun x y ↦
      sSup_image_abs_sub_le hI_ne (hbdd_lit x) (hbdd_lit y) fun u hu ↦ ?_
    have hu_pos : 0 < u := hI_pos hu
    have hG_nn : 0 ≤ G u := mul_nonneg (by positivity) (Real.rpow_nonneg hu_pos.le _)
    have hdiff : ((k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))) -
        ((k - 2) / u ^ 2 - k * (k + 1) * y ^ k * u ^ (-(k + 2))) =
        -(G u * (x ^ k - y ^ k)) := by dsimp only [G]; ring
    calc |F_lit x u - F_lit y u|
        ≤ |((k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))) -
            ((k - 2) / u ^ 2 - k * (k + 1) * y ^ k * u ^ (-(k + 2)))| := abs_abs_sub_abs_le _ _
      _ = G u * |x ^ k - y ^ k| := by rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hG_nn]
      _ ≤ sSup (G '' I) * |x ^ k - y ^ k| :=
          mul_le_mul_of_nonneg_right (le_csSup hbdd_G ⟨u, hu, rfl⟩) (abs_nonneg _)
  have hc_true_cont : Continuous c_true := by
    refine continuous_of_abs_sub_le_mul (φ := fun x ↦ x ^ k)
      (continuous_id.rpow_const fun _ ↦ Or.inr hk_nn) (C := sSup (G '' I)) fun x y ↦
      sSup_image_abs_sub_le hI_ne (hbdd_true x) (hbdd_true y) fun u hu ↦ ?_
    have hu_pos : 0 < u := hI_pos hu
    have hG_nn : 0 ≤ G u := mul_nonneg (by positivity) (Real.rpow_nonneg hu_pos.le _)
    have hdiff : (-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))) -
        (-k / u ^ 2 + k * (k + 1) * y ^ k * u ^ (-(k + 2))) =
        G u * (x ^ k - y ^ k) := by dsimp only [G]; ring
    calc |F_true x u - F_true y u|
        ≤ |(-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))) -
            (-k / u ^ 2 + k * (k + 1) * y ^ k * u ^ (-(k + 2)))| := abs_abs_sub_abs_le _ _
      _ = G u * |x ^ k - y ^ k| := by rw [hdiff, abs_mul, abs_of_nonneg hG_nn]
      _ ≤ sSup (G '' I) * |x ^ k - y ^ k| :=
          mul_le_mul_of_nonneg_right (le_csSup hbdd_G ⟨u, hu, rfl⟩) (abs_nonneg _)
  have hc_nn : ∀ x, 0 ≤ c_lit x ∧ 0 ≤ c_true x := fun x ↦
    ⟨le_trans (abs_nonneg _) (le_csSup (hbdd_lit x) ⟨sInf Θ, left_mem_Icc.mpr hab, rfl⟩),
     le_trans (abs_nonneg _) (le_csSup (hbdd_true x) ⟨sInf Θ, left_mem_Icc.mpr hab, rfl⟩)⟩
  have hc_lit_pos : ∀ x, 0 < x → (k = 2 ∨ Θ.Nontrivial) → 0 < c_lit x := by
    intro x hx hcase
    rcases hcase with rfl | hnt
    · have hval : 0 < F_lit x (sInf Θ) := by
        dsimp only [F_lit]
        rw [show ((2 : ℝ) - 2) / sInf Θ ^ 2 -
            (2 : ℝ) * (2 + 1) * x ^ (2 : ℝ) * sInf Θ ^ (-((2 : ℝ) + 2)) =
            -(6 * x ^ (2 : ℝ) * sInf Θ ^ (-4 : ℝ)) by ring_nf]
        rw [abs_neg, abs_of_pos (by positivity)]
        positivity
      exact lt_of_lt_of_le hval (le_csSup (hbdd_lit x) ⟨sInf Θ, left_mem_Icc.mpr hab, rfl⟩)
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hnt
      have hu1 : 0 < u₁ := hΘ_pos hu₁; have hu2 : 0 < u₂ := hΘ_pos hu₂
      by_cases hz : (k - 2) / u₁ ^ 2 - k * (k + 1) * x ^ k * u₁ ^ (-(k + 2)) = 0
      · have hne2 : (k - 2) / u₂ ^ 2 - k * (k + 1) * x ^ k * u₂ ^ (-(k + 2)) ≠ 0 := by
          intro hz2
          have hpow (u : ℝ) (hu : 0 < u)
              (hzu : (k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2)) = 0) :
              (k - 2) * u ^ k = k * (k + 1) * x ^ k := by
            have h0 : (k - 2) * (u ^ 2)⁻¹ = k * (k + 1) * x ^ k * u ^ (-(k + 2)) := by
              rw [div_eq_mul_inv] at hzu; linarith
            have h1 : (k - 2) * u ^ (-2 : ℝ) = k * (k + 1) * x ^ k * u ^ (-(k + 2)) := by
              rwa [Real.rpow_neg hu.le, Real.rpow_two]
            calc (k - 2) * u ^ k
                = ((k - 2) * u ^ (-2 : ℝ)) * u ^ (k + 2) := by
                  rw [mul_assoc, ← Real.rpow_add hu]; ring_nf
              _ = k * (k + 1) * x ^ k * (u ^ (-(k + 2)) * u ^ (k + 2)) := by rw [h1]; ring
              _ = k * (k + 1) * x ^ k := by
                  rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
          have hpow1 := hpow u₁ hu1 hz
          have hpow2 := hpow u₂ hu2 hz2
          have hk_gt : 0 < k - 2 := by
            rcases lt_or_eq_of_le hk with hk_lt | rfl
            · linarith
            · have : 0 < (2 : ℝ) * (2 + 1) * x ^ (2 : ℝ) := by positivity
              linarith
          have hpow_eq : u₁ ^ k = u₂ ^ k := mul_left_cancel₀ hk_gt.ne' (hpow1.trans hpow2.symm)
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact (Real.rpow_lt_rpow hu1.le hlt (by linarith)).ne hpow_eq
          · exact (Real.rpow_lt_rpow hu2.le hlt (by linarith)).ne' hpow_eq
        exact lt_of_lt_of_le (abs_pos.mpr hne2)
          (le_csSup (hbdd_lit x) ⟨u₂, hΘ_sub_I hu₂, rfl⟩)
      · exact lt_of_lt_of_le (abs_pos.mpr hz) (le_csSup (hbdd_lit x) ⟨u₁, hΘ_sub_I hu₁, rfl⟩)
  have hc_true_pos : ∀ x, 0 < x → Θ.Nontrivial → 0 < c_true x := by
    rintro x hx ⟨u₁, hu₁, u₂, hu₂, hne⟩
    have hu1 : 0 < u₁ := hΘ_pos hu₁; have hu2 : 0 < u₂ := hΘ_pos hu₂
    by_cases hz : -k / u₁ ^ 2 + k * (k + 1) * x ^ k * u₁ ^ (-(k + 2)) = 0
    · have hne2 : -k / u₂ ^ 2 + k * (k + 1) * x ^ k * u₂ ^ (-(k + 2)) ≠ 0 := by
        intro hz2
        have hp (u : ℝ) (hu : 0 < u)
            (hz_u : -k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2)) = 0) :
            k * u ^ k = k * (k + 1) * x ^ k := by
          have h0 : k * (u ^ 2)⁻¹ = k * (k + 1) * x ^ k * u ^ (-(k + 2)) := by
            rw [neg_div, div_eq_mul_inv] at hz_u; linarith
          have h1 : k * u ^ (-2 : ℝ) = k * (k + 1) * x ^ k * u ^ (-(k + 2)) := by
            rwa [Real.rpow_neg hu.le, Real.rpow_two]
          calc k * u ^ k = (k * u ^ (-2 : ℝ)) * u ^ (k + 2) := by
                rw [mul_assoc, ← Real.rpow_add hu]; ring_nf
            _ = k * (k + 1) * x ^ k * (u ^ (-(k + 2)) * u ^ (k + 2)) := by rw [h1]; ring
            _ = k * (k + 1) * x ^ k := by
                rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
        have hpow_eq : u₁ ^ k = u₂ ^ k :=
          mul_left_cancel₀ (by positivity : k ≠ 0) ((hp u₁ hu1 hz).trans (hp u₂ hu2 hz2).symm)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (Real.rpow_lt_rpow hu1.le hlt (by linarith)).ne hpow_eq
        · exact (Real.rpow_lt_rpow hu2.le hlt (by linarith)).ne' hpow_eq
      exact lt_of_lt_of_le (abs_pos.mpr hne2) (le_csSup (hbdd_true x) ⟨u₂, hΘ_sub_I hu₂, rfl⟩)
    · exact lt_of_lt_of_le (abs_pos.mpr hz) (le_csSup (hbdd_true x) ⟨u₁, hΘ_sub_I hu₁, rfl⟩)
  refine ⟨hbdd_lit, hbdd_true, hc_lit_cont, hc_true_cont, hc_nn, hc_lit_pos, hc_true_pos,
    fun x hx lam hlam lamStar hlamStar ↦ ⟨?_, ?_⟩⟩
  · let g_lit : ℝ → ℝ := fun u ↦ (2 - k) / u + k * x ^ k * u ^ (-(k + 1))
    have hg_eq : ∀ u ∈ Set.Ioi (0 : ℝ), deriv (l_lit x) u = g_lit u := fun u hu ↦
      (weibull_lit_hasDerivAt k x u hu).deriv
    have hcont_d : ContinuousOn (deriv (l_lit x)) I := by
      refine ContinuousOn.congr ?_ fun u hu ↦ hg_eq u (hI_pos hu)
      exact (continuousOn_const.div continuousOn_id fun u hu ↦ (hI_pos hu).ne').add
        (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hI_pos hu).ne'))
    have hderiv2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv (l_lit x))
        ((k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))) u := fun u hu ↦ by
      have hd1 : HasDerivAt (fun t ↦ (2 - k) / t) ((k - 2) / u ^ 2) u :=
        (((hasDerivAt_id u).inv hu.ne').const_mul (2 - k)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv
            (by dsimp; field_simp [hu.ne']; ring)
      have hd2 : HasDerivAt (fun t ↦ k * x ^ k * t ^ (-(k + 1)))
          (-(k * (k + 1) * x ^ k * u ^ (-(k + 2)))) u := by
        convert (Real.hasDerivAt_rpow_const (p := -(k + 1)) (Or.inl hu.ne')).const_mul
          (k * x ^ k) using 1
        rw [show -(k + 1) - 1 = -(k + 2) by ring]; ring
      exact ((hd1.fun_add hd2).congr_deriv (by ring)).congr_of_eventuallyEq
        ((isOpen_Ioi.eventually_mem hu).mono fun t ht ↦ hg_eq t ht)
    have hdiff_d : DifferentiableOn ℝ (deriv (l_lit x)) (interior I) := fun u hu ↦
      (hderiv2 u (hI_pos (interior_subset hu))).differentiableAt.differentiableWithinAt
    have hbound : ∀ u ∈ interior I, |deriv (deriv (l_lit x)) u| ≤ c_lit x := fun u hu ↦ by
      have huI := interior_subset hu
      rw [(hderiv2 u (hI_pos huI)).deriv]
      exact le_csSup (hbdd_lit x) ⟨u, huI, rfl⟩
    have hup : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → |deriv (l_lit x) b - deriv (l_lit x) a| ≤
        c_lit x * (b - a) := fun a ha b hb hle ↦ by
      have h1 := Convex.image_sub_le_mul_sub_of_deriv_le hI_conv hcont_d hdiff_d
        (fun t ht ↦ (abs_le.mp (hbound t ht)).2) a ha b hb hle
      have h2 := Convex.mul_sub_le_image_sub_of_le_deriv hI_conv hcont_d hdiff_d
        (fun t ht ↦ (abs_le.mp (hbound t ht)).1) a ha b hb hle
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total lamStar lam with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hup lamStar (hΘ_sub_I hlamStar) lam (hΘ_sub_I hlam) hle
    · rw [abs_sub_comm lam lamStar, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact hup lam (hΘ_sub_I hlam) lamStar (hΘ_sub_I hlamStar) hle
  · let g_true : ℝ → ℝ := fun u ↦ k / u - k * x ^ k * u ^ (-(k + 1))
    have hg_eq : ∀ u ∈ Set.Ioi (0 : ℝ), deriv (l_true x) u = g_true u := fun u hu ↦
      (weibull_true_hasDerivAt k x u hu).deriv
    have hcont_d : ContinuousOn (deriv (l_true x)) I := by
      refine ContinuousOn.congr ?_ fun u hu ↦ hg_eq u (hI_pos hu)
      exact (continuousOn_const.div continuousOn_id fun u hu ↦ (hI_pos hu).ne').sub
        (continuousOn_const.mul (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hI_pos hu).ne'))
    have hderiv2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv (l_true x))
        (-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))) u := fun u hu ↦ by
      have hd1 : HasDerivAt (fun t ↦ k / t) (-k / u ^ 2) u :=
        (((hasDerivAt_id u).inv hu.ne').const_mul k).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun t ↦ k * x ^ k * t ^ (-(k + 1)))
          (-(k * (k + 1) * x ^ k * u ^ (-(k + 2)))) u := by
        convert (Real.hasDerivAt_rpow_const (p := -(k + 1)) (Or.inl hu.ne')).const_mul
          (k * x ^ k) using 1
        rw [show -(k + 1) - 1 = -(k + 2) by ring]; ring
      exact ((hd1.fun_sub hd2).congr_deriv (by ring)).congr_of_eventuallyEq
        ((isOpen_Ioi.eventually_mem hu).mono fun t ht ↦ hg_eq t ht)
    have hdiff_d : DifferentiableOn ℝ (deriv (l_true x)) (interior I) := fun u hu ↦
      (hderiv2 u (hI_pos (interior_subset hu))).differentiableAt.differentiableWithinAt
    have hbound : ∀ u ∈ interior I, |deriv (deriv (l_true x)) u| ≤ c_true x := fun u hu ↦ by
      have huI := interior_subset hu
      rw [(hderiv2 u (hI_pos huI)).deriv]
      exact le_csSup (hbdd_true x) ⟨u, huI, rfl⟩
    have hup : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → |deriv (l_true x) b - deriv (l_true x) a| ≤
        c_true x * (b - a) := fun a ha b hb hle ↦ by
      have h1 := Convex.image_sub_le_mul_sub_of_deriv_le hI_conv hcont_d hdiff_d
        (fun t ht ↦ (abs_le.mp (hbound t ht)).2) a ha b hb hle
      have h2 := Convex.mul_sub_le_image_sub_of_le_deriv hI_conv hcont_d hdiff_d
        (fun t ht ↦ (abs_le.mp (hbound t ht)).1) a ha b hb hle
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases le_total lamStar lam with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hup lamStar (hΘ_sub_I hlamStar) lam (hΘ_sub_I hlam) hle
    · rw [abs_sub_comm lam lamStar, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
      exact hup lam (hΘ_sub_I hlam) lamStar (hΘ_sub_I hlamStar) hle

private lemma remark2_counterexample_measure (k : ℝ) (hk : 2 ≤ k) :
    let x : ℕ → ℝ := fun m ↦ ((2 : ℝ) ^ (m + 1)) ^ (2 / k)
    let w : ℕ → ℝ := fun m ↦ 7 / (8 : ℝ) ^ (m + 1)
    let P : Measure ℝ := Measure.sum fun m ↦ ENNReal.ofReal (w m) • Measure.dirac (x m)
    IsProbabilityMeasure P ∧
    (∀ᵐ z ∂P, 1 < z) ∧
    (∀ m : ℕ, 1 < x m ∧ x m ^ k = (4 : ℝ) ^ (m + 1) ∧ x m ^ (2 * k) = (16 : ℝ) ^ (m + 1)) ∧
    Integrable (fun z ↦ z ^ k) P ∧
    (∀ (g : ℝ → ℝ) (a : ℝ), 0 < a → (∀ m : ℕ, a * x m ^ (2 * k) ≤ g (x m)) →
      ¬ Integrable g P) := by
  intro x w P
  have hk_pos : 0 < k := by linarith
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun _ ↦ by positivity
  have hw_hasSum : HasSum w 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (7 / 8 : ℝ)
    have hnorm : (7 / 8 : ℝ) * (1 - 1 / 8)⁻¹ = 1 := by norm_num
    rw [hnorm] at hg
    refine hg.congr_fun fun m ↦ ?_
    dsimp only [w]
    rw [pow_succ', one_div, inv_pow]; ring
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_hasSum.summable, hw_hasSum.tsum_eq,
      ENNReal.ofReal_one]
  have hx_props : ∀ m : ℕ, 1 < x m ∧ x m ^ k = (4 : ℝ) ^ (m + 1) ∧
      x m ^ (2 * k) = (16 : ℝ) ^ (m + 1) := fun m ↦ by
    have hx_gt : 1 < x m := Real.one_lt_rpow (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m))
      (by positivity)
    have hx_k : x m ^ k = (4 : ℝ) ^ (m + 1) := by
      dsimp only [x]
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hk_pos.ne', Real.rpow_two,
        ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
    have hx_2k : x m ^ (2 * k) = (16 : ℝ) ^ (m + 1) := by
      rw [show 2 * k = k * 2 by ring, Real.rpow_mul (by linarith), hx_k, Real.rpow_two,
        ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
    exact ⟨hx_gt, hx_k, hx_2k⟩
  have hae : ∀ᵐ z ∂P, 1 < z := by
    rw [ae_iff]
    change (Measure.sum fun m ↦ ENNReal.ofReal (w m) • Measure.dirac (x m))
      (Set.Ioi (1 : ℝ))ᶜ = 0
    rw [Measure.sum_apply _ measurableSet_Ioi.compl]
    have hzero : ∀ m : ℕ,
        (ENNReal.ofReal (w m) • Measure.dirac (x m)) (Set.Ioi (1 : ℝ))ᶜ = 0 := fun m ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi.compl,
        Set.indicator_of_notMem (by simp [(hx_props m).1]), mul_zero]
    simp_rw [hzero, tsum_zero]
  have hint : Integrable (fun z ↦ z ^ k) P := by
    refine ⟨(measurable_id.pow_const k).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖z ^ k‖ₑ ∂P < ⊤
    rw [lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, Real.eNorm_eq_ofReal_abs]
    have hterm : ∀ m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal |x m ^ k| =
        ENNReal.ofReal ((7 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := fun m ↦ by
      rw [(hx_props m).2.1, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (hw_nn m)]
      congr 1; dsimp only [w]
      rw [show (4 : ℝ) ^ (m + 1) = 4 * 4 ^ m by rw [pow_succ'],
        show (8 : ℝ) ^ (m + 1) = 8 * 8 ^ m by rw [pow_succ']]
      field_simp; rw [mul_assoc (8 : ℝ), ← mul_pow]; norm_num; ring
    simp_rw [hterm]
    have hhalf := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (7 / 2 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hhalf.summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨hP, hae, hx_props, hint, fun g a ha hlb hg ↦ ?_⟩
  have hfin : ∫⁻ z, ‖g z‖ₑ ∂P < ⊤ := hg.hasFiniteIntegral
  rw [lintegral_sum_measure] at hfin
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, Real.eNorm_eq_ofReal_abs] at hfin
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)|).toReal / (7 * a))
  have hterm_ge : ∀ m : ℕ, ENNReal.ofReal (7 * a) ≤
      ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)| := fun m ↦ by
    rw [← ENNReal.ofReal_mul (hw_nn m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgm : a * (16 : ℝ) ^ (m + 1) ≤ |g (x m)| := by
      calc a * (16 : ℝ) ^ (m + 1) = a * x m ^ (2 * k) := by rw [(hx_props m).2.2]
        _ ≤ g (x m) := hlb m
        _ ≤ |g (x m)| := le_abs_self _
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    calc 7 * a ≤ 7 * a * (2 : ℝ) ^ (m + 1) := le_mul_of_one_le_right (by positivity) h2ge
      _ = w m * (a * (16 : ℝ) ^ (m + 1)) := by
          dsimp only [w]
          rw [show (16 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (8 : ℝ) ^ (m + 1) by
            rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ w m * |g (x m)| := mul_le_mul_of_nonneg_left hgm (hw_nn m)
  have hsum_le : ENNReal.ofReal ((N : ℝ) * (7 * a)) ≤
      ∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)| := by
    calc ENNReal.ofReal ((N : ℝ) * (7 * a))
        = (N : ℝ≥0∞) * ENNReal.ofReal (7 * a) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal (7 * a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)| :=
          Finset.sum_le_sum fun m _ ↦ hterm_ge m
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)| :=
          sum_le_tsum (Finset.range N)
  rw [← ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    at hsum_le
  have hlt : (∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal |g (x m)|).toReal <
      (N : ℝ) * (7 * a) := by
    rw [div_lt_iff₀ (by positivity)] at hN; exact hN
  linarith

/-- Moment-exponent counterexample for Remark 2(a) (`main.tex:252`): on `Θ = [1, 2]`,
there exists a probability measure with `E[X^2] < ∞` (`Integrable (fun x ↦ x ^ 2) P`) for which
`E[X^4] = ∞` and `E[c(X)^2] = ∞`, refuting `E[c^2(X_1)] ∝ E[X_1^2] < ∞`. -/
theorem exists_counterexample_remark2_moment_order_gaussian :
    let Θ : Set ℝ := Set.Icc (1 : ℝ) 2
    let c_gauss : ℝ → ℝ := fun x ↦ sSup ((fun p : ℝ × ℝ ↦
      |((p.1 + p.2) * x ^ 2 - p.1 * p.2) / (2 * p.1 ^ 2 * p.2 ^ 2)|) '' (Θ ×ˢ Θ))
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      Integrable (fun x ↦ x ^ 2) P ∧
      ¬ Integrable (fun x ↦ x ^ 4) P ∧
      ¬ Integrable (fun x ↦ c_gauss x ^ 2) P := by
  intro Θ c_gauss
  have hΘ_compact : IsCompact Θ := isCompact_Icc
  have hΘ_ne : Θ.Nonempty := ⟨1, by simp [Θ]⟩
  have hΘ_pos : Θ ⊆ Set.Ioi 0 := fun u hu ↦ by
    simp only [Θ, Set.mem_Icc, Set.mem_Ioi] at hu ⊢; linarith
  have hbdd := (gaussian_var_score_lipschitz_compact Θ hΘ_compact hΘ_ne hΘ_pos).1
  obtain ⟨hP, _, hx_props, hint, hdiv⟩ := remark2_counterexample_measure 2 le_rfl
  refine ⟨_, hP, hint.congr (.of_forall fun z ↦ Real.rpow_two z), ?_, ?_⟩
  · refine hdiv (fun z ↦ z ^ (4 : ℕ)) 1 one_pos fun m ↦ ?_
    have hm := (hx_props m).2.2
    rw [one_mul, hm]
    have h4 : (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ (4 : ℕ) = (16 : ℝ) ^ (m + 1) := by
      rw [← hm, show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h4.ge
  · refine hdiv (fun z ↦ c_gauss z ^ 2) (1 / 4) (by norm_num) fun m ↦ ?_
    have hm2 : (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ (2 : ℝ) = (4 : ℝ) ^ (m + 1) :=
      (hx_props m).2.1
    have hm4 : (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ (2 * (2 : ℝ)) = (16 : ℝ) ^ (m + 1) :=
      (hx_props m).2.2
    have h4_ge : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have hx_sq : (4 : ℝ) ^ (m + 1) = (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 := by
      simpa [Real.rpow_two] using hm2.symm
    have hsq_ge : (4 : ℝ) ≤ (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 := h4_ge.trans_eq hx_sq
    have h1_mem : ((1 : ℝ), (1 : ℝ)) ∈ Θ ×ˢ Θ := ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
    have hc_lb : (1 / 2 : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 ≤
        c_gauss (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) := by
      have hval : (1 / 2 : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 ≤
          |((1 + 1) * (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 - 1 * 1) /
            (2 * 1 ^ 2 * 1 ^ 2)| := by
        rw [← hx_sq, show ((1 : ℝ) + 1) * (4 : ℝ) ^ (m + 1) - 1 * 1 =
            2 * (4 : ℝ) ^ (m + 1) - 1 by ring,
          show (2 : ℝ) * 1 ^ 2 * 1 ^ 2 = 2 by norm_num]
        have hpos_num : 0 ≤ (2 : ℝ) * (4 : ℝ) ^ (m + 1) - 1 := by linarith [h4_ge]
        rw [abs_of_nonneg (div_nonneg hpos_num zero_le_two)]
        linarith [h4_ge]
      exact hval.trans (le_csSup (hbdd _) ⟨(1, 1), h1_mem, rfl⟩)
    calc (1 / 4 : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ (2 * (2 : ℝ))
        = (1 / 4 : ℝ) * (16 : ℝ) ^ (m + 1) := by rw [hm4]
      _ = ((1 / 2 : ℝ) * (4 : ℝ) ^ (m + 1)) ^ 2 := by
          rw [show (16 : ℝ) ^ (m + 1) = ((4 : ℝ) ^ (m + 1)) ^ 2 by
            rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num]; ring
      _ = ((1 / 2 : ℝ) * (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2) ^ 2 := by rw [hx_sq]
      _ ≤ c_gauss (((2 : ℝ) ^ (m + 1)) ^ (2 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hc_lb 2

/-- Moment-exponent counterexample for Remark 2(c) (`main.tex:266`): for every real `k ≥ 2`, on
`Θ = [1, 2]`, there exists a probability measure supported on `(1, ∞)` with `E[X^k] < ∞` for which
`E[X^{2k}] = ∞`, `E[c_lit(X)^2] = ∞`, and `E[c_true(X)^2] = ∞`, refuting
`E[c^2(X_1)] ∝ E[X_1^k] < ∞`. -/
theorem exists_counterexample_remark2_moment_order_weibull (k : ℝ) (hk : 2 ≤ k) :
    let Θ : Set ℝ := Set.Icc (1 : ℝ) 2
    let I : Set ℝ := Set.Icc (sInf Θ) (sSup Θ)
    let c_lit : ℝ → ℝ := fun x ↦ sSup ((fun u : ℝ ↦
      |(k - 2) / u ^ 2 - k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)
    let c_true : ℝ → ℝ := fun x ↦ sSup ((fun u : ℝ ↦
      |-k / u ^ 2 + k * (k + 1) * x ^ k * u ^ (-(k + 2))|) '' I)
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (∀ᵐ x ∂P, 0 < x) ∧
      Integrable (fun x ↦ x ^ k) P ∧
      ¬ Integrable (fun x ↦ x ^ (2 * k)) P ∧
      ¬ Integrable (fun x ↦ c_lit x ^ 2) P ∧
      ¬ Integrable (fun x ↦ c_true x ^ 2) P := by
  intro Θ I c_lit c_true
  have hΘ_compact : IsCompact Θ := isCompact_Icc
  have hΘ_ne : Θ.Nonempty := ⟨1, by simp [Θ]⟩
  have hΘ_pos : Θ ⊆ Set.Ioi 0 := fun u hu ↦ by
    simp only [Θ, Set.mem_Icc, Set.mem_Ioi] at hu ⊢; linarith
  have hspec := weibull_scale_score_lipschitz_compact_real k hk Θ hΘ_compact hΘ_ne hΘ_pos
  have hbdd_lit := hspec.1
  have hbdd_true := hspec.2.1
  have h1_mem_I : (1 : ℝ) ∈ I := ⟨csInf_le hΘ_compact.bddBelow ⟨le_rfl, by norm_num⟩,
    le_csSup hΘ_compact.bddAbove ⟨le_rfl, by norm_num⟩⟩
  obtain ⟨hP, hae, hx_props, hint, hdiv⟩ := remark2_counterexample_measure k hk
  refine ⟨_, hP, hae.mono fun _ hz ↦ by linarith, hint,
    hdiv (fun x ↦ x ^ (2 * k)) 1 one_pos fun m ↦ by rw [one_mul],
    hdiv (fun x ↦ c_lit x ^ 2) 1 one_pos fun m ↦ ?_,
    hdiv (fun x ↦ c_true x ^ 2) 1 one_pos fun m ↦ ?_⟩
  · let xm := ((2 : ℝ) ^ (m + 1)) ^ (2 / k)
    have hm_k : xm ^ k = (4 : ℝ) ^ (m + 1) := (hx_props m).2.1
    have h4_ge : (4 : ℝ) ≤ xm ^ k := hm_k ▸ le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have hinner : xm ^ k ≤ k * (k + 1) * xm ^ k - (k - 2) := by
      have hk1 : (6 : ℝ) ≤ k * (k + 1) := by nlinarith
      nlinarith
    have h1_val : |(k - 2) / (1 : ℝ) ^ 2 - k * (k + 1) * xm ^ k * (1 : ℝ) ^ (-(k + 2))| =
        k * (k + 1) * xm ^ k - (k - 2) := by
      simp only [one_pow, div_one, Real.one_rpow, mul_one]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [h4_ge, hm_k])]
    have hc_lb : xm ^ k ≤ c_lit xm := (hinner.trans_eq h1_val.symm).trans
      (le_csSup (hbdd_lit xm) ⟨1, h1_mem_I, rfl⟩)
    rw [one_mul, show xm ^ (2 * k) = (xm ^ k) ^ 2 by
      rw [mul_comm, Real.rpow_mul (by linarith [(hx_props m).1]), Real.rpow_two]]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith [(hx_props m).1]) _) hc_lb 2
  · let xm := ((2 : ℝ) ^ (m + 1)) ^ (2 / k)
    have hm_k : xm ^ k = (4 : ℝ) ^ (m + 1) := (hx_props m).2.1
    have h4_ge : (4 : ℝ) ≤ xm ^ k := hm_k ▸ le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have hinner : xm ^ k ≤ k * (k + 1) * xm ^ k - k := by
      have hk1 : (6 : ℝ) ≤ k * (k + 1) := by nlinarith
      nlinarith
    have h1_val : |-k / (1 : ℝ) ^ 2 + k * (k + 1) * xm ^ k * (1 : ℝ) ^ (-(k + 2))| =
        k * (k + 1) * xm ^ k - k := by
      simp only [one_pow, div_one, Real.one_rpow, mul_one]
      rw [add_comm, ← sub_eq_add_neg, abs_of_nonneg (by linarith [h4_ge])]
    have hc_lb : xm ^ k ≤ c_true xm := (hinner.trans_eq h1_val.symm).trans
      (le_csSup (hbdd_true xm) ⟨1, h1_mem_I, rfl⟩)
    rw [one_mul, show xm ^ (2 * k) = (xm ^ k) ^ 2 by
      rw [mul_comm, Real.rpow_mul (by linarith [(hx_props m).1]), Real.rpow_two]]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith [(hx_props m).1]) _) hc_lb 2

/-- Integer-$k$ `Finset.range` version of `exists_counterexample_remark2_moment_order_weibull`
matching the literal formula in `main.tex:263–266`. -/
theorem exists_counterexample_remark2_moment_order_weibull_nat (k : ℕ) (hk : 2 ≤ k) :
    let Θ : Set ℝ := Set.Icc (1 : ℝ) 2
    let c_nat : ℝ → ℝ := fun x ↦ sSup ((fun p : ℝ × ℝ ↦
      |(((k : ℝ) - 2) * p.1 ^ k * p.2 ^ k - (k : ℝ) * x ^ k *
          ∑ i ∈ Finset.range (k + 1), p.2 ^ (k - i) * p.1 ^ i) /
        (p.1 ^ (k + 1) * p.2 ^ (k + 1))|) '' (Θ ×ˢ Θ))
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (∀ᵐ x ∂P, 0 < x) ∧
      Integrable (fun x ↦ x ^ k) P ∧
      ¬ Integrable (fun x ↦ x ^ (2 * k)) P ∧
      ¬ Integrable (fun x ↦ c_nat x ^ 2) P := by
  intro Θ c_nat
  have hΘ_compact : IsCompact Θ := isCompact_Icc
  have hΘ_ne : Θ.Nonempty := ⟨1, by simp [Θ]⟩
  have hΘ_pos : Θ ⊆ Set.Ioi 0 := fun u hu ↦ by
    simp only [Θ, Set.mem_Icc, Set.mem_Ioi] at hu ⊢; linarith
  have hbdd := (weibull_scale_score_lipschitz_compact_nat k hk Θ hΘ_compact hΘ_ne hΘ_pos).1
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hP, hae, hx_props, hint, hdiv⟩ := remark2_counterexample_measure k hk_real
  have h1_mem : ((1 : ℝ), (1 : ℝ)) ∈ Θ ×ˢ Θ := ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  refine ⟨_, hP, hae.mono fun _ hz ↦ by linarith,
    hint.congr (.of_forall fun z ↦ Real.rpow_natCast z k),
    hdiv (fun z ↦ z ^ (2 * k)) 1 one_pos fun m ↦ by
      rw [one_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat],
    hdiv (fun x ↦ c_nat x ^ 2) 1 one_pos fun m ↦ ?_⟩
  let xm := ((2 : ℝ) ^ (m + 1)) ^ (2 / (k : ℝ))
  have hm_k : xm ^ k = (4 : ℝ) ^ (m + 1) := by
    simpa [Real.rpow_natCast] using (hx_props m).2.1
  have h4_ge : (4 : ℝ) ≤ xm ^ k := hm_k ▸ le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
  have hinner : xm ^ k ≤ (k : ℝ) * ((k : ℝ) + 1) * xm ^ k - ((k : ℝ) - 2) := by
    have hk1 : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    nlinarith
  have h1_val : |(((k : ℝ) - 2) * (1 : ℝ) ^ k * (1 : ℝ) ^ k - (k : ℝ) * xm ^ k *
      ∑ i ∈ Finset.range (k + 1), (1 : ℝ) ^ (k - i) * (1 : ℝ) ^ i) /
      ((1 : ℝ) ^ (k + 1) * (1 : ℝ) ^ (k + 1))| =
      (k : ℝ) * ((k : ℝ) + 1) * xm ^ k - ((k : ℝ) - 2) := by
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_one]
    push_cast
    have hk1 : (6 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    rw [show ((k : ℝ) - 2) - (k : ℝ) * xm ^ k * ((k : ℝ) + 1) =
        -((k : ℝ) * ((k : ℝ) + 1) * xm ^ k - ((k : ℝ) - 2)) by ring,
      abs_neg, abs_of_nonneg (by nlinarith [h4_ge])]
  have hc_lb : xm ^ k ≤ c_nat xm := (hinner.trans_eq h1_val.symm).trans
    (le_csSup (hbdd xm) ⟨(1, 1), h1_mem, rfl⟩)
  rw [one_mul, show xm ^ (2 * (k : ℝ)) = (xm ^ k) ^ 2 by
    rw [mul_comm, Real.rpow_mul (by linarith [(hx_props m).1]), Real.rpow_natCast, Real.rpow_two]]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith [(hx_props m).1]) _) hc_lb 2

end Remark2CompactAndErrata

end Papers.arxiv_2210_09398
