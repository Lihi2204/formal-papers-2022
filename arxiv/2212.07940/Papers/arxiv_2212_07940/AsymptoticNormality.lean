module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2212_07940.FisherInfo
public import Papers.arxiv_2212_07940.StressStrength

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.StrongLaw

/-!
# Maximum Likelihood Estimator of $R$ and Joint Asymptotic Normality

This file defines the plug-in maximum likelihood estimator $\hat{R}_{ML} = R(\hat{\lambda}_1,
\hat{\lambda}_2)$ from Section 3 of Thomas and Chacko (2022), establishes strong consistency and
convergence in probability of `egdMLE`, proves one-dimensional asymptotic normality of
$\sqrt{n}(\hat{\lambda}_n - r)$ via the Bartlett identities, mean value theorem, and Slutsky's
theorem, and derives joint two-dimensional asymptotic normality of
$\sqrt{n + m}(\hat{\boldsymbol{\lambda}} - \boldsymbol{\lambda})$ in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2212.07940».stressStrengthMLE`,
  `Papers.«arxiv-2212.07940».stressStrengthMLE_eq_paper`,
  `Papers.«arxiv-2212.07940».stressStrengthMLE_pos`,
  `Papers.«arxiv-2212.07940».stressStrengthMLE_lt_one`,
  `Papers.«arxiv-2212.07940».measurable_stressStrengthMLE`: plug-in MLE $\hat{R}_{ML}$, range
  $(0, 1)$, and Borel measurability.
- `Papers.«arxiv-2212.07940».egdMLE_tendsto_ae`,
  `Papers.«arxiv-2212.07940».egdMLE_tendsto_measure_abs_sub_ge`: strong consistency and
  convergence in probability of `egdMLE`.
- `Papers.«arxiv-2212.07940».tendstoInDistribution_egdMLE_1d`: univariate asymptotic normality of
  $\sqrt{n}(\hat{\lambda}_n - r)$ with asymptotic variance $I_1(r)^{-1}$.
- `Papers.«arxiv-2212.07940».tendstoInDistribution_egdMLE_2d`: bivariate asymptotic normality of
  $\sqrt{n_k + m_k}((\hat{\lambda}_{1,k}, \hat{\lambda}_{2,k}) - (\lambda_1, \lambda_2))$ with
  asymptotic covariance matrix `egdAsympCovMatrix p l1 l2`.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 3 (`\eqref{mleegdssr}`, lines 130–137): `stressStrengthMLE`,
    `stressStrengthMLE_eq_paper`.
  - Section 3 (lines 141–167): `egdMLE_tendsto_ae`, `tendstoInDistribution_egdMLE_1d`,
    `tendstoInDistribution_egdMLE_2d`.
-/

namespace Papers.arxiv_2212_07940

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

public section

/-- Plug-in maximum likelihood estimator $\hat{R}_{ML} = R(\hat{\lambda}_1, \hat{\lambda}_2)$ of
the stress-strength reliability for samples `x : Fin n → ℝ` and `y : Fin m → ℝ`. -/
noncomputable def stressStrengthMLE {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  stressStrengthFormula (egdMLE x) (egdMLE y)

lemma stressStrengthMLE_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    stressStrengthMLE x y = stressStrengthFormula (egdMLE x) (egdMLE y) := by
  rfl

/-- Expanded rational expression for `stressStrengthMLE` in terms of
$\hat{\lambda}_1 = \mathrm{egdMLE}\ x$ and $\hat{\lambda}_2 = \mathrm{egdMLE}\ y$. -/
theorem stressStrengthMLE_eq_paper {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    stressStrengthMLE x y =
      let l1 := egdMLE x
      let l2 := egdMLE y
      (l2 * (10 * l1 ^ 2 * l2 ^ 2 + 5 * l1 * l2 ^ 3 + l2 ^ 4 + 12 * l1 ^ 2 * l2 ^ 3 +
          6 * l1 * l2 ^ 4 + 3 * l1 ^ 4 * l2 + 10 * l1 ^ 3 * l2 ^ 2 + l2 ^ 5 + l1 ^ 5 * l2 +
          4 * l1 ^ 4 * l2 ^ 2 + 6 * l1 ^ 3 * l2 ^ 3 + 4 * l1 ^ 2 * l2 ^ 4 + l1 * l2 ^ 5)) /
        ((1 + l1) * (1 + l2) * (l1 + l2) ^ 5) := by
  rw [stressStrengthMLE_def, stressStrengthFormula_def]

/-- Strict positivity $0 < \hat{R}_{ML}$ for all input samples. -/
theorem stressStrengthMLE_pos {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    0 < stressStrengthMLE x y :=
  stressStrengthFormula_pos (egdMLE_pos x) (egdMLE_pos y)

/-- Strict upper bound $\hat{R}_{ML} < 1$ for all input samples. -/
theorem stressStrengthMLE_lt_one {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    stressStrengthMLE x y < 1 :=
  stressStrengthFormula_lt_one (egdMLE_pos x) (egdMLE_pos y)

/-- Joint Borel measurability of `(x, y) ↦ stressStrengthMLE x y`. -/
@[fun_prop]
theorem measurable_stressStrengthMLE (n m : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ stressStrengthMLE p.1 p.2) := by
  have h1 : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ egdMLE p.1) :=
    (measurable_egdMLE n).comp measurable_fst
  have h2 : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ egdMLE p.2) :=
    (measurable_egdMLE m).comp measurable_snd
  have heq : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ stressStrengthMLE p.1 p.2) =
      fun p ↦
        (egdMLE p.2 * (10 * egdMLE p.1 ^ 2 * egdMLE p.2 ^ 2 + 5 * egdMLE p.1 * egdMLE p.2 ^ 3 +
            egdMLE p.2 ^ 4 + 12 * egdMLE p.1 ^ 2 * egdMLE p.2 ^ 3 +
            6 * egdMLE p.1 * egdMLE p.2 ^ 4 + 3 * egdMLE p.1 ^ 4 * egdMLE p.2 +
            10 * egdMLE p.1 ^ 3 * egdMLE p.2 ^ 2 + egdMLE p.2 ^ 5 +
            egdMLE p.1 ^ 5 * egdMLE p.2 + 4 * egdMLE p.1 ^ 4 * egdMLE p.2 ^ 2 +
            6 * egdMLE p.1 ^ 3 * egdMLE p.2 ^ 3 + 4 * egdMLE p.1 ^ 2 * egdMLE p.2 ^ 4 +
            egdMLE p.1 * egdMLE p.2 ^ 5)) /
          ((1 + egdMLE p.1) * (1 + egdMLE p.2) * (egdMLE p.1 + egdMLE p.2) ^ 5) := by
    ext p
    rw [stressStrengthMLE_def, stressStrengthFormula_def]
  rw [heq]
  fun_prop

private lemma measurable_egdScoreTerm_eval (t : ℝ) : Measurable (egdScoreTerm t) := by
  have hfun : egdScoreTerm t =
      fun x ↦ 2 / t - 1 / (1 + t) - x + x ^ 2 / (2 * (1 + t / 2 * x ^ 2)) :=
    funext (egdScoreTerm_def t)
  rw [hfun]
  fun_prop

private lemma integrable_egdScoreTerm_under {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Integrable (egdScoreTerm t) (egdMeasure r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hbound : Integrable (fun x : ℝ ↦ 4 / t + |x|) (egdMeasure r) :=
    (integrable_const (4 / t)).add
      ((integrable_pow_egdMeasure hr 1).norm.congr (ae_of_all _ fun x ↦ by simp))
  refine hbound.mono' (measurable_egdScoreTerm_eval t).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, egdScoreTerm_def]
  have h1 : |2 / t| = 2 / t := abs_of_pos (by positivity)
  have h2 : |1 / (1 + t)| ≤ 1 / t := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le ht (by linarith)
  have h3 : |x ^ 2 / (2 * (1 + t / 2 * x ^ 2))| ≤ 1 / t := by
    rw [abs_of_nonneg (by positivity)]
    have hden : 0 < 2 * (1 + t / 2 * x ^ 2) := by positivity
    rw [div_le_div_iff₀ hden ht]
    nlinarith [sq_nonneg x]
  have htri1 : |2 / t - 1 / (1 + t) - x + x ^ 2 / (2 * (1 + t / 2 * x ^ 2))| ≤
      |2 / t - 1 / (1 + t) - x| + |x ^ 2 / (2 * (1 + t / 2 * x ^ 2))| := abs_add_le _ _
  have htri2 : |2 / t - 1 / (1 + t) - x| ≤ |2 / t - 1 / (1 + t)| + |x| := abs_sub _ _
  have htri3 : |2 / t - 1 / (1 + t)| ≤ |2 / t| + |1 / (1 + t)| := abs_sub _ _
  have h4 : 4 / t = 2 / t + 1 / t + 1 / t := by ring
  linarith

private lemma measurable_egdNegHessTerm_eval (t : ℝ) : Measurable (egdNegHessTerm t) := by
  have hfun : egdNegHessTerm t =
      fun x ↦ 2 / t ^ 2 - 1 / (1 + t) ^ 2 + x ^ 4 / (4 * (1 + t / 2 * x ^ 2) ^ 2) :=
    funext (egdNegHessTerm_def t)
  rw [hfun]
  fun_prop

private lemma hasLaw_comp_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) {g : ℝ → ℝ} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (X ω)) (μ.map g) P :=
  ({ aemeasurable := hg.aemeasurable, map_eq := rfl } : HasLaw g (μ.map g) μ).comp hX

private lemma egdScoreTerm_sub_ge_of_lt {t1 t2 : ℝ} (ht1 : 0 < t1) (ht12 : t1 < t2) (x : ℝ) :
    (t2 - t1) / t2 ^ 2 ≤ egdScoreTerm t1 x - egdScoreTerm t2 x := by
  have hderiv : ∀ t ∈ Set.Icc t1 t2,
      HasDerivAt (fun u ↦ egdScoreTerm u x) (-egdNegHessTerm t x) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht1 ht.1
    have h1 := hasDerivAt_egdScore1 ![x] ht_pos
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · simp [egdScore1_def]
    · simp [egdNegHess1_def]
  have hcont : ContinuousOn (fun u ↦ egdScoreTerm u x) (Set.Icc t1 t2) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ egdScoreTerm u x)
    (fun u ↦ -egdNegHessTerm u x) ht12 hcont fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩
  have hξ_pos : 0 < ξ := lt_trans ht1 hξ_mem.1
  have hlow : 1 / t2 ^ 2 ≤ egdNegHessTerm ξ x := by
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ hξ_pos.le hξ_mem.2.le 2)).trans ?_
    exact (one_div_sq_lt_egdNegHessTerm hξ_pos x).le
  have ht_diff : 0 < t2 - t1 := sub_pos.mpr ht12
  have hmul := mul_le_mul_of_nonneg_left hlow ht_diff.le
  rw [eq_div_iff ht_diff.ne'] at hξ_eq
  have hmul' : (t2 - t1) / t2 ^ 2 ≤ egdNegHessTerm ξ x * (t2 - t1) := by
    calc (t2 - t1) / t2 ^ 2 = (t2 - t1) * (1 / t2 ^ 2) := by ring
      _ ≤ (t2 - t1) * egdNegHessTerm ξ x := hmul
      _ = egdNegHessTerm ξ x * (t2 - t1) := by ring
  linarith

/-- Strict monotonicity of the expected score $\mu(t) = \mathbb{E}_r[\psi_t(X)]$ on $(0, \infty)$:
for $0 < t_1 < t_2$, $\mu(t_2) < \mu(t_1)$. -/
theorem integral_egdScoreTerm_lt_of_lt {r t1 t2 : ℝ} (hr : 0 < r) (ht1 : 0 < t1) (ht12 : t1 < t2) :
    ∫ x, egdScoreTerm t2 x ∂egdMeasure r < ∫ x, egdScoreTerm t1 x ∂egdMeasure r := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have ht2 : 0 < t2 := lt_trans ht1 ht12
  have hint1 : Integrable (egdScoreTerm t1) (egdMeasure r) := integrable_egdScoreTerm_under hr ht1
  have hint2 : Integrable (egdScoreTerm t2) (egdMeasure r) := integrable_egdScoreTerm_under hr ht2
  have hconst : ∫ _ : ℝ, ((t2 - t1) / t2 ^ 2 : ℝ) ∂egdMeasure r = (t2 - t1) / t2 ^ 2 := by simp
  have hmono : (t2 - t1) / t2 ^ 2 ≤
      ∫ x, (egdScoreTerm t1 x - egdScoreTerm t2 x) ∂egdMeasure r := by
    rw [← hconst]
    exact integral_mono (integrable_const _) (hint1.sub hint2) (egdScoreTerm_sub_ge_of_lt ht1 ht12)
  rw [integral_sub hint1 hint2] at hmono
  have hpos : 0 < (t2 - t1) / t2 ^ 2 := div_pos (sub_pos.mpr ht12) (sq_pos_of_pos ht2)
  linarith

/-- **Strong consistency of `egdMLE`**: for an i.i.d. sequence $X_0, X_1, \dots \sim EGD(3, r)$
($r > 0$), $\hat{\lambda}_n = \mathrm{egdMLE}(X_0, \dots, X_{n-1}) \to r$ almost surely as
$n \to \infty$. -/
theorem egdMLE_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (egdMeasure r) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ egdMLE (fun i : Fin n ↦ X i.1 ω)) atTop (𝓝 r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hpos_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < X k ω := by
    rw [ae_all_iff]
    intro k
    exact ((hX k).ae_iff (measurableSet_Ioi.mem)).mpr (ae_pos_egdMeasure r)
  let eps : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by dsimp [eps]; positivity
  have heps_lt : ∀ k : ℕ, eps k < r := fun k ↦ by
    dsimp [eps]
    rw [div_lt_iff₀ (by positivity)]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hslln_minus : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm (r - eps k) (X i ω))
        atTop (𝓝 (∫ x, egdScoreTerm (r - eps k) x ∂egdMeasure r)) := by
    rw [ae_all_iff]
    intro k
    let t := r - eps k
    have ht : 0 < t := sub_pos.mpr (heps_lt k)
    have hmeas_t : Measurable (egdScoreTerm t) := measurable_egdScoreTerm_eval t
    have hlaw_t : ∀ i, HasLaw (fun ω ↦ egdScoreTerm t (X i ω))
        ((egdMeasure r).map (egdScoreTerm t)) P := fun i ↦ hasLaw_comp_measurable (hX i) hmeas_t
    have hint_t : Integrable (fun ω ↦ egdScoreTerm t (X 0 ω)) P :=
      (hX 0).integrable_comp (integrable_egdScoreTerm_under hr ht)
    have hindep_t : Pairwise fun i j ↦
        (fun ω ↦ egdScoreTerm t (X i ω)) ⟂ᵢ[P] (fun ω ↦ egdScoreTerm t (X j ω)) :=
      fun _ _ hij ↦ (hindep.comp (fun _ ↦ egdScoreTerm t) (fun _ ↦ hmeas_t)).indepFun hij
    have hident_t : ∀ i, IdentDistrib (fun ω ↦ egdScoreTerm t (X i ω))
        (fun ω ↦ egdScoreTerm t (X 0 ω)) P P := fun i ↦
      { aemeasurable_fst := (hlaw_t i).aemeasurable
        aemeasurable_snd := (hlaw_t 0).aemeasurable
        map_eq := (hlaw_t i).map_eq.trans (hlaw_t 0).map_eq.symm }
    have hmean_t : ∫ ω, egdScoreTerm t (X 0 ω) ∂P = ∫ x, egdScoreTerm t x ∂egdMeasure r :=
      (hX 0).integral_comp hmeas_t.aestronglyMeasurable
    simpa only [smul_eq_mul, hmean_t, div_eq_inv_mul] using
      strong_law_ae_real (fun i ω ↦ egdScoreTerm t (X i ω)) hint_t hindep_t hident_t
  have hslln_plus : ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm (r + eps k) (X i ω))
        atTop (𝓝 (∫ x, egdScoreTerm (r + eps k) x ∂egdMeasure r)) := by
    rw [ae_all_iff]
    intro k
    let t := r + eps k
    have ht : 0 < t := add_pos hr (heps_pos k)
    have hmeas_t : Measurable (egdScoreTerm t) := measurable_egdScoreTerm_eval t
    have hlaw_t : ∀ i, HasLaw (fun ω ↦ egdScoreTerm t (X i ω))
        ((egdMeasure r).map (egdScoreTerm t)) P := fun i ↦ hasLaw_comp_measurable (hX i) hmeas_t
    have hint_t : Integrable (fun ω ↦ egdScoreTerm t (X 0 ω)) P :=
      (hX 0).integrable_comp (integrable_egdScoreTerm_under hr ht)
    have hindep_t : Pairwise fun i j ↦
        (fun ω ↦ egdScoreTerm t (X i ω)) ⟂ᵢ[P] (fun ω ↦ egdScoreTerm t (X j ω)) :=
      fun _ _ hij ↦ (hindep.comp (fun _ ↦ egdScoreTerm t) (fun _ ↦ hmeas_t)).indepFun hij
    have hident_t : ∀ i, IdentDistrib (fun ω ↦ egdScoreTerm t (X i ω))
        (fun ω ↦ egdScoreTerm t (X 0 ω)) P P := fun i ↦
      { aemeasurable_fst := (hlaw_t i).aemeasurable
        aemeasurable_snd := (hlaw_t 0).aemeasurable
        map_eq := (hlaw_t i).map_eq.trans (hlaw_t 0).map_eq.symm }
    have hmean_t : ∫ ω, egdScoreTerm t (X 0 ω) ∂P = ∫ x, egdScoreTerm t x ∂egdMeasure r :=
      (hX 0).integral_comp hmeas_t.aestronglyMeasurable
    simpa only [smul_eq_mul, hmean_t, div_eq_inv_mul] using
      strong_law_ae_real (fun i ω ↦ egdScoreTerm t (X i ω)) hint_t hindep_t hident_t
  filter_upwards [hpos_ae, hslln_minus, hslln_plus] with ω hpos hm hp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (r / δ)
  have heps_k_lt : eps k < δ := by
    dsimp [eps]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : r < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    nlinarith
  let t1 := r - eps k
  let t2 := r + eps k
  have ht1_pos : 0 < t1 := sub_pos.mpr (heps_lt k)
  have ht2_pos : 0 < t2 := add_pos hr (heps_pos k)
  have hμ1_pos : 0 < ∫ x, egdScoreTerm t1 x ∂egdMeasure r := by
    rw [← integral_egdScoreTerm_eq_zero hr]
    exact integral_egdScoreTerm_lt_of_lt hr ht1_pos (sub_lt_self r (heps_pos k))
  have hμ2_neg : ∫ x, egdScoreTerm t2 x ∂egdMeasure r < 0 := by
    rw [← integral_egdScoreTerm_eq_zero hr]
    exact integral_egdScoreTerm_lt_of_lt hr hr (lt_add_of_pos_right r (heps_pos k))
  have hev1 := (tendsto_order.mp (hm k)).1 0 hμ1_pos
  have hev2 := (tendsto_order.mp (hp k)).2 0 hμ2_neg
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨N1, hN1⟩ := hev1
  obtain ⟨N2, hN2⟩ := hev2
  refine ⟨max 1 (max N1 N2), fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn)
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have havg1 : 0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm t1 (X i ω) := hN1 n hn1
  have havg2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm t2 (X i ω) < 0 := hN2 n hn2
  have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hscore1 : 0 < egdScore1 (fun i : Fin n ↦ X i.1 ω) t1 := by
    have heq : egdScore1 (fun i : Fin n ↦ X i.1 ω) t1 =
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm t1 (X i ω)) := by
      rw [egdScore1_def, ← Fin.sum_univ_eq_sum_range, mul_inv_cancel_left₀ hn_cast_pos.ne']
    rw [heq]
    exact mul_pos hn_cast_pos havg1
  have hscore2 : egdScore1 (fun i : Fin n ↦ X i.1 ω) t2 < 0 := by
    have heq : egdScore1 (fun i : Fin n ↦ X i.1 ω) t2 =
        (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, egdScoreTerm t2 (X i ω)) := by
      rw [egdScore1_def, ← Fin.sum_univ_eq_sum_range, mul_inv_cancel_left₀ hn_cast_pos.ne']
    rw [heq]
    exact mul_neg_of_pos_of_neg hn_cast_pos havg2
  have hx_pos : ∀ i : Fin n, 0 < X i.1 ω := fun i ↦ hpos i.1
  have hlow := (lt_egdMLE_iff_pos_egdScore1 hn_pos hx_pos ht1_pos).mpr hscore1
  have hhigh := (egdMLE_lt_iff_egdScore1_lt hn_pos hx_pos ht2_pos).mpr hscore2
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [t1, t2] at hlow hhigh <;> linarith

/-- **Weak consistency (convergence in probability) of `egdMLE`**. -/
theorem egdMLE_tendsto_measure_abs_sub_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (egdMeasure r) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |egdMLE (fun i : Fin n ↦ X i.1 ω) - r|})
      atTop (𝓝 0) := by
  have haemeas_mle : ∀ n : ℕ, AEMeasurable (fun ω ↦ egdMLE (fun i : Fin n ↦ X i.1 ω)) P := by
    intro n
    have hvec : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable
    exact (measurable_egdMLE n).comp_aemeasurable hvec
  have htm : TendstoInMeasure P
      (fun n : ℕ ↦ fun ω ↦ egdMLE (fun i : Fin n ↦ X i.1 ω)) atTop (fun _ ↦ r) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (haemeas_mle n).aestronglyMeasurable)
      (egdMLE_tendsto_ae hr hindep hX)
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have ht0 := htm (ENNReal.ofReal ε) hε2
  have hcast := (ENNReal.tendsto_toReal (by simp)).comp ht0
  simp only [ENNReal.toReal_zero] at hcast
  refine hcast.congr fun n ↦ ?_
  rw [Function.comp_apply, measureReal_def]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

private lemma tendstoInDistribution_congr_eventually_ae {ι Ω' E : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXY : ∀ᶠ i in l, X i =ᵐ[P i] Y i) (hY : ∀ i, AEMeasurable (Y i) (P i))
    (h : TendstoInDistribution X l Z P P') :
    TendstoInDistribution Y l Z P P' := by
  refine ⟨hY, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [hXY] with i hi
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr hi)

private lemma tendstoInDistribution_congr_target_law {ι Ω' Ω'' E : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E} {W : Ω'' → E}
    (hZ : AEMeasurable Z P') (hW : AEMeasurable W P'') (hmap : P'.map Z = P''.map W)
    (h : TendstoInDistribution X l Z P P') :
    TendstoInDistribution X l W P P'' := by
  have : IsProbabilityMeasure (P'.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P''.map W) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hW MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hlim : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) =
      ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨h.forall_aemeasurable, hW, hlim ▸ h.tendsto⟩

/-- **One-dimensional MLE asymptotic normality**: for an i.i.d. sequence $X_0, X_1, \dots \sim
EGD(3, r)$ ($r > 0$), $\sqrt{n}(\hat{\lambda}_n - r)$ converges in distribution to
$\mathcal{N}(0, I_1(r)^{-1})$. -/
theorem tendstoInDistribution_egdMLE_1d {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {W : Ω' → ℝ} {r : ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (egdMeasure r) P)
    (hW : HasLaw W (gaussianReal 0 ⟨(egdFisherInfo r)⁻¹,
      (inv_pos.mpr (egdFisherInfo_pos hr)).le⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (egdMLE (fun i : Fin n ↦ X i.1 ω) - r))
      atTop W (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hfish_pos : 0 < egdFisherInfo r := egdFisherInfo_pos hr
  let S : ℕ → Ω → ℝ := fun k ω ↦ egdScoreTerm r (X k ω)
  have hS_meas : Measurable (egdScoreTerm r) := measurable_egdScoreTerm_eval r
  have hS_law : ∀ k, HasLaw (S k) ((egdMeasure r).map (egdScoreTerm r)) P := fun k ↦
    hasLaw_comp_measurable (hX k) hS_meas
  have hS_indep : iIndepFun S P := hindep.comp (fun _ ↦ egdScoreTerm r) (fun _ ↦ hS_meas)
  have hS_ident : ∀ k, IdentDistrib (S k) (S 0) P P := fun k ↦
    { aemeasurable_fst := (hS_law k).aemeasurable
      aemeasurable_snd := (hS_law 0).aemeasurable
      map_eq := (hS_law k).map_eq.trans (hS_law 0).map_eq.symm }
  have hS0_int : Integrable (S 0) P :=
    (hX 0).integrable_comp (integrable_egdScoreTerm hr)
  have hS0_sq_int : Integrable (fun ω ↦ S 0 ω ^ 2) P :=
    (hX 0).integrable_comp (integrable_egdScoreTerm_sq hr)
  have hS0_Lp : MemLp (S 0) 2 P :=
    (memLp_two_iff_integrable_sq hS0_int.aestronglyMeasurable).mpr hS0_sq_int
  have hS0_mean : P[S 0] = 0 := by
    change ∫ x, (egdScoreTerm r ∘ X 0) x ∂P = 0
    rw [(hX 0).integral_comp hS_meas.aestronglyMeasurable, integral_egdScoreTerm_eq_zero hr]
  have hS0_var : Var[S 0; P] = egdFisherInfo r := by
    rw [variance_eq_integral hS0_Lp.aemeasurable, hS0_mean]
    simp only [sub_zero]
    change ∫ x, ((fun y ↦ egdScoreTerm r y ^ 2) ∘ X 0) x ∂P = egdFisherInfo r
    rw [(hX 0).integral_comp (hS_meas.pow_const 2).aestronglyMeasurable,
      integral_egdScoreTerm_sq_eq_fisherInfo hr]
  let U : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, S k ω
  let Z0 : ℝ → ℝ := id
  have hZ0_law : HasLaw Z0 (gaussianReal 0 Var[S 0; P].toNNReal)
      (gaussianReal 0 Var[S 0; P].toNNReal) := HasLaw.id
  have hU_clt : TendstoInDistribution U atTop Z0
      (fun _ ↦ P) (gaussianReal 0 Var[S 0; P].toNNReal) := by
    have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ0_law hS0_Lp hS_indep hS_ident
    simpa only [U, hS0_mean, mul_zero, sub_zero] using h
  let θhat : ℕ → Ω → ℝ := fun n ω ↦ egdMLE (fun i : Fin n ↦ X i.1 ω)
  have hU_aemeas : ∀ n, AEMeasurable (U n) P := fun n ↦
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hS_law k).aemeasurable).const_mul _
  have hθ_aemeas : ∀ n, AEMeasurable (θhat n) P := by
    intro n
    have hvec : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable
    exact (measurable_egdMLE n).comp_aemeasurable hvec
  let H : ℕ → Ω → ℝ := fun n ω ↦
    if (hθ_aemeas n).mk (θhat n) ω ≠ r then
      U n ω / (√(n : ℝ) * (θhat n ω - r))
    else egdFisherInfo r
  have hH_aemeas : ∀ n, AEMeasurable (H n) P := by
    intro n
    let s : Set Ω := (hθ_aemeas n).mk (θhat n) ⁻¹' {y : ℝ | y ≠ r}
    have hs : MeasurableSet s :=
      (measurableSet_singleton r).compl.preimage (hθ_aemeas n).measurable_mk
    have heq : H n = s.indicator (fun ω ↦ U n ω / (√(n : ℝ) * (θhat n ω - r))) +
        sᶜ.indicator (fun _ ↦ egdFisherInfo r) := by
      ext ω
      dsimp only [H, s]
      split_ifs with h <;> simp_all
    rw [heq]
    exact (((hU_aemeas n).div (((hθ_aemeas n).sub_const r).const_mul _)).indicator hs).add
      (aemeasurable_const.indicator hs.compl)
  have hH_ae_eq : ∀ n, H n =ᵐ[P] fun ω ↦
      if θhat n ω ≠ r then U n ω / (√(n : ℝ) * (θhat n ω - r)) else egdFisherInfo r := by
    intro n
    filter_upwards [(hθ_aemeas n).ae_eq_mk] with ω hmk
    dsimp [H]
    rw [← hmk]
  have hpos_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 < X k ω := by
    rw [ae_all_iff]
    intro k
    exact ((hX k).ae_iff (measurableSet_Ioi.mem)).mpr (ae_pos_egdMeasure r)
  have hhess_slln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      egdNegHessTerm r (X k ω)) atTop (𝓝 (egdFisherInfo r)) := by
    have hNh_meas : Measurable (egdNegHessTerm r) := measurable_egdNegHessTerm_eval r
    have hNh_law : ∀ k, HasLaw (fun ω ↦ egdNegHessTerm r (X k ω))
        ((egdMeasure r).map (egdNegHessTerm r)) P := fun k ↦ hasLaw_comp_measurable (hX k) hNh_meas
    have hNh_int : Integrable (fun ω ↦ egdNegHessTerm r (X 0 ω)) P :=
      (hX 0).integrable_comp (integrable_egdNegHessTerm hr)
    have hNh_indep : Pairwise fun j k ↦
        (fun ω ↦ egdNegHessTerm r (X j ω)) ⟂ᵢ[P] (fun ω ↦ egdNegHessTerm r (X k ω)) :=
      fun _ _ hij ↦ (hindep.comp (fun _ ↦ egdNegHessTerm r) (fun _ ↦ hNh_meas)).indepFun hij
    have hNh_ident : ∀ k, IdentDistrib (fun ω ↦ egdNegHessTerm r (X k ω))
        (fun ω ↦ egdNegHessTerm r (X 0 ω)) P P := fun k ↦
      { aemeasurable_fst := (hNh_law k).aemeasurable
        aemeasurable_snd := (hNh_law 0).aemeasurable
        map_eq := (hNh_law k).map_eq.trans (hNh_law 0).map_eq.symm }
    have hNh_mean : ∫ ω, egdNegHessTerm r (X 0 ω) ∂P = egdFisherInfo r :=
      ((hX 0).integral_comp hNh_meas.aestronglyMeasurable).trans (egdFisherInfo_def r).symm
    simpa only [smul_eq_mul, hNh_mean, div_eq_inv_mul] using
      strong_law_ae_real (fun k ω ↦ egdNegHessTerm r (X k ω)) hNh_int hNh_indep hNh_ident
  have hH_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ H n ω) atTop (𝓝 (egdFisherInfo r)) := by
    have hH_all : ∀ᵐ ω ∂P, ∀ n : ℕ, H n ω =
        if θhat n ω ≠ r then U n ω / (√(n : ℝ) * (θhat n ω - r)) else egdFisherInfo r :=
      ae_all_iff.mpr hH_ae_eq
    filter_upwards [hpos_ae, egdMLE_tendsto_ae hr hindep hX, hhess_slln, hH_all] with
      ω hpos hmle hhess hH_pt
    rw [Metric.tendsto_atTop] at hmle hhess ⊢
    intro ε hε
    have hr2 : 0 < r / 2 := half_pos hr
    have hlip_pos : 0 < 64 / r ^ 3 := by positivity
    obtain ⟨N1, hN1⟩ := hmle (r / 2) hr2
    obtain ⟨N2, hN2⟩ := hmle ((ε / 2) / (64 / r ^ 3)) (div_pos (half_pos hε) hlip_pos)
    obtain ⟨N3, hN3⟩ := hhess (ε / 2) (half_pos hε)
    refine ⟨max 1 (max N1 (max N2 N3)), fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hn)
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : N2 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn3 : N3 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_cast_pos).ne'
    have hθ_r2 : r / 2 ≤ θhat n ω := by
      have h := hN1 n hn1
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hx_pos : ∀ i : Fin n, 0 < X i.1 ω := fun i ↦ hpos i.1
    rw [Real.dist_eq, hH_pt n]
    by_cases heq : θhat n ω = r
    · simp [heq, hε]
    · have hH_eq : (if θhat n ω ≠ r then U n ω / (√(n : ℝ) * (θhat n ω - r)) else egdFisherInfo r) =
          U n ω / (√(n : ℝ) * (θhat n ω - r)) := by simp [heq]
      let samp : Fin n → ℝ := fun i ↦ X i.1 ω
      have hscore_zero : egdScore1 samp (θhat n ω) = 0 := egdScore1_egdMLE hn_pos hx_pos
      have hU_eq : U n ω = (√(n : ℝ))⁻¹ * egdScore1 samp r := by
        simp only [U, S, egdScore1_def, ← Fin.sum_univ_eq_sum_range, samp]
      obtain ⟨ξ, hξ_btwn, hξ_eq⟩ : ∃ ξ : ℝ,
          (min r (θhat n ω) < ξ ∧ ξ < max r (θhat n ω)) ∧
            egdScore1 samp r = egdNegHess1 samp ξ * (θhat n ω - r) := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (egdScore1 samp)
            (fun t ↦ -egdNegHess1 samp t) hlt
            ((continuousOn_egdScore1 samp).mono fun t ht ↦ lt_of_lt_of_le (egdMLE_pos samp) ht.1)
            (fun t ht ↦ hasDerivAt_egdScore1 samp (lt_trans (egdMLE_pos samp) ht.1))
          rw [min_eq_right hlt.le, max_eq_left hlt.le]
          refine ⟨ξ, hξ, ?_⟩
          rw [hscore_zero, sub_zero, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
          linarith
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (egdScore1 samp)
            (fun t ↦ -egdNegHess1 samp t) hgt
            ((continuousOn_egdScore1 samp).mono fun t ht ↦ lt_of_lt_of_le hr ht.1)
            (fun t ht ↦ hasDerivAt_egdScore1 samp (lt_trans hr ht.1))
          rw [min_eq_left hgt.le, max_eq_right hgt.le]
          refine ⟨ξ, hξ, ?_⟩
          rw [hscore_zero, zero_sub, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
          linarith
      have hξ_r2 : r / 2 ≤ ξ := by
        have hmin : r / 2 ≤ min r (θhat n ω) := le_min (by linarith) hθ_r2
        linarith [hξ_btwn.1]
      have hξ_sub : |ξ - r| ≤ |θhat n ω - r| := by
        rcases le_or_gt r (θhat n ω) with hle | hgt
        · rw [min_eq_left hle, max_eq_right hle] at hξ_btwn
          rw [abs_of_nonneg (by linarith [hξ_btwn.1]), abs_of_nonneg (by linarith)]
          linarith [hξ_btwn.2]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hξ_btwn
          rw [abs_of_neg (by linarith [hξ_btwn.2]), abs_of_neg (by linarith)]
          linarith [hξ_btwn.1]
      have hH_hess : U n ω / (√(n : ℝ) * (θhat n ω - r)) = (n : ℝ)⁻¹ * egdNegHess1 samp ξ := by
        rw [hU_eq, hξ_eq]
        have hdiff_ne : θhat n ω - r ≠ 0 := sub_ne_zero.mpr heq
        have hsqrt_sq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_cast_pos.le
        field_simp [hsqrt_ne, hdiff_ne]
        calc egdNegHess1 samp ξ * (n : ℝ)
            = egdNegHess1 samp ξ * (√(n : ℝ) * √(n : ℝ)) := by rw [hsqrt_sq]
          _ = √(n : ℝ) ^ 2 * egdNegHess1 samp ξ := by ring
      have hlip_sum : |(n : ℝ)⁻¹ * egdNegHess1 samp ξ - (n : ℝ)⁻¹ * egdNegHess1 samp r| ≤
          (64 / r ^ 3) * |θhat n ω - r| := by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_cast_pos), egdNegHess1_def,
          egdNegHess1_def, ← Finset.sum_sub_distrib]
        have hsum_le : |∑ i : Fin n, (egdNegHessTerm ξ (samp i) - egdNegHessTerm r (samp i))| ≤
            (n : ℝ) * ((64 / r ^ 3) * |ξ - r|) := by
          calc |∑ i : Fin n, (egdNegHessTerm ξ (samp i) - egdNegHessTerm r (samp i))|
              ≤ ∑ i : Fin n, |egdNegHessTerm ξ (samp i) - egdNegHessTerm r (samp i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin n, (64 / r ^ 3) * |ξ - r| :=
                Finset.sum_le_sum fun i _ ↦
                  abs_egdNegHessTerm_sub_le hr hξ_r2 (by linarith) (samp i)
            _ = (n : ℝ) * ((64 / r ^ 3) * |ξ - r|) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, (egdNegHessTerm ξ (samp i) - egdNegHessTerm r (samp i))|
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((64 / r ^ 3) * |ξ - r|)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_cast_pos.le)
          _ = (64 / r ^ 3) * |ξ - r| := inv_mul_cancel_left₀ hn_cast_pos.ne' _
          _ ≤ (64 / r ^ 3) * |θhat n ω - r| :=
              mul_le_mul_of_nonneg_left hξ_sub hlip_pos.le
      have h1_lt : (64 / r ^ 3) * |θhat n ω - r| < ε / 2 := by
        have h := hN2 n hn2
        rw [Real.dist_eq, lt_div_iff₀' hlip_pos] at h
        exact h
      have h2_lt : |(n : ℝ)⁻¹ * egdNegHess1 samp r - egdFisherInfo r| < ε / 2 := by
        have h := hN3 n hn3
        rw [Real.dist_eq] at h
        simpa only [egdNegHess1_def, ← Fin.sum_univ_eq_sum_range, samp] using h
      rw [hH_eq, hH_hess]
      have htri : |(n : ℝ)⁻¹ * egdNegHess1 samp ξ - egdFisherInfo r| ≤
          |(n : ℝ)⁻¹ * egdNegHess1 samp ξ - (n : ℝ)⁻¹ * egdNegHess1 samp r| +
            |(n : ℝ)⁻¹ * egdNegHess1 samp r - egdFisherInfo r| := abs_sub_le _ _ _
      linarith
  have hH_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |H n ω - egdFisherInfo r|}) atTop (𝓝 0) := by
    intro ε hε
    have htm : TendstoInMeasure P H atTop (fun _ ↦ egdFisherInfo r) :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ (hH_aemeas n).aestronglyMeasurable) hH_ae
    have ht0 := htm (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have hcast := (ENNReal.tendsto_toReal (by simp)).comp ht0
    simp only [ENNReal.toReal_zero] at hcast
    refine hcast.congr fun n ↦ ?_
    rw [Function.comp_apply, measureReal_def]
    congr 2
    ext ω
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  have hdiv : TendstoInDistribution (fun n ω ↦ U n ω / H n ω) atTop
      (fun ω' ↦ Z0 ω' / egdFisherInfo r) (fun _ ↦ P) (gaussianReal 0 Var[S 0; P].toNNReal) :=
    hU_clt.div_of_tendsto_measure_abs_sub_ge hfish_pos.ne' hH_aemeas hH_prob
  have hdiv_congr : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (θhat n ω - r)) atTop
      (fun ω' ↦ Z0 ω' / egdFisherInfo r) (fun _ ↦ P) (gaussianReal 0 Var[S 0; P].toNNReal) := by
    refine tendstoInDistribution_congr_eventually_ae ?_
      (fun n ↦ ((hθ_aemeas n).sub_const r).const_mul _) hdiv
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    filter_upwards [hpos_ae, hH_ae_eq n] with ω hpos hH_pt
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    rw [hH_pt]
    by_cases heq : θhat n ω = r
    · have hU0 : U n ω = 0 := by
        have hs0 : egdScore1 (fun i : Fin n ↦ X i.1 ω) r = 0 := by
          rw [← heq]; exact egdScore1_egdMLE hn_pos fun i ↦ hpos i.1
        simp only [U, S, egdScore1_def, ← Fin.sum_univ_eq_sum_range] at hs0 ⊢
        rw [hs0, mul_zero]
      simp [heq, hU0]
    · have hH_eq : (if θhat n ω ≠ r then U n ω / (√(n : ℝ) * (θhat n ω - r)) else egdFisherInfo r) =
          U n ω / (√(n : ℝ) * (θhat n ω - r)) := by simp [heq]
      have hU_ne : U n ω ≠ 0 := by
        intro hU0
        have hs0 : egdScore1 (fun i : Fin n ↦ X i.1 ω) r = 0 := by
          simp only [U, S, egdScore1_def, ← Fin.sum_univ_eq_sum_range] at hU0 ⊢
          exact (mul_eq_zero.mp hU0).resolve_left (inv_ne_zero hsqrt_ne)
        exact heq (egdMLE_eq_of_egdScore1_eq_zero hn_pos (fun i ↦ hpos i.1) hr hs0)
      rw [hH_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hU_ne]
  have hZ_law : HasLaw (fun ω' ↦ Z0 ω' / egdFisherInfo r)
      (gaussianReal 0 (NNReal.mk (egdFisherInfo r)⁻¹ (inv_pos.mpr hfish_pos).le))
      (gaussianReal 0 Var[S 0; P].toNNReal) := by
    have hv_eq : Var[S 0; P].toNNReal =
        NNReal.mk (egdFisherInfo r) hfish_pos.le := by
      apply NNReal.coe_injective
      simp [hS0_var, Real.coe_toNNReal _ hfish_pos.le]
    have hlaw_base : HasLaw Z0 (gaussianReal 0 (NNReal.mk (egdFisherInfo r) hfish_pos.le))
        (gaussianReal 0 Var[S 0; P].toNNReal) := hv_eq ▸ hZ0_law
    have hdiv_law := gaussianReal_div_const hlaw_base (egdFisherInfo r)
    have hv_div : (NNReal.mk (egdFisherInfo r) hfish_pos.le) /
        NNReal.mk ((egdFisherInfo r) ^ 2) (sq_nonneg _) =
        NNReal.mk (egdFisherInfo r)⁻¹ (inv_pos.mpr hfish_pos).le := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_div, NNReal.coe_mk]
      field_simp [hfish_pos.ne']
    simpa only [zero_div, hv_div] using hdiv_law
  exact tendstoInDistribution_congr_target_law hZ_law.aemeasurable hW.aemeasurable
    (hZ_law.map_eq.trans hW.map_eq.symm) hdiv_congr

private lemma tendstoInDistribution_subseq {Ω Ω' E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {Z : Ω' → E} {u : ℕ → ℕ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (hu : Tendsto u atTop atTop) :
    TendstoInDistribution (fun k ↦ X (u k)) atTop Z (fun _ ↦ P) P' :=
  ⟨fun k ↦ h.forall_aemeasurable (u k), h.aemeasurable_limit, h.tendsto.comp hu⟩

/-- **Joint two-dimensional MLE asymptotic normality**: for independent i.i.d. sequences
$X_i \sim EGD(3, \lambda_1)$ and $Y_j \sim EGD(3, \lambda_2)$ with sample sizes $(n_k, m_k)$
satisfying $n_k + m_k \to \infty$ and $n_k / (n_k + m_k) \to p \in (0, 1)$,
$\sqrt{n_k + m_k}((\hat{\lambda}_{1,k}, \hat{\lambda}_{2,k}) - (\lambda_1, \lambda_2))$ converges in
distribution to $\mathcal{N}_2(\mathbf{0}, \Sigma(p, \lambda_1, \lambda_2))$ where
$\Sigma(p, \lambda_1, \lambda_2) = \mathrm{diag}((p I_1(\lambda_1))^{-1},
((1 - p) I_1(\lambda_2))^{-1})$. -/
theorem tendstoInDistribution_egdMLE_2d {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {n m : ℕ → ℕ} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hN_top : Tendsto (fun k ↦ (n k : ℝ) + (m k : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 p))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (egdMeasure l1) P)
    (hY : ∀ j, HasLaw (Y j) (egdMeasure l2) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (egdAsympCovMatrix p l1 l2)) P') :
    TendstoInDistribution
      (fun k ω ↦ √((n k : ℝ) + (m k : ℝ)) •
        (WithLp.toLp 2 ![egdMLE (fun i : Fin (n k) ↦ X i.1 ω),
            egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)] -
          WithLp.toLp 2 ![l1, l2]))
      atTop Z (fun _ ↦ P) P' := by
  have hS_psd : (egdAsympCovMatrix p l1 l2).PosSemidef :=
    (posDef_egdAsympCovMatrix hp0 hp1 hl1 hl2).posSemidef
  have hX_indep : iIndepFun X P :=
    hindep.precomp (g := Sum.inl) Sum.inl_injective
  have hY_indep : iIndepFun Y P :=
    hindep.precomp (g := Sum.inr) Sum.inr_injective
  have hq_lim : Tendsto (fun k ↦ (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) := by
    have h1 : Tendsto (fun k ↦ 1 - (n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) atTop (𝓝 (1 - p)) :=
      tendsto_const_nhds.sub hp_lim
    obtain ⟨K0, hK0⟩ := tendsto_atTop_atTop.mp hN_top 1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop K0] with k hk
    have hN_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := lt_of_lt_of_le zero_lt_one (hK0 k hk)
    field_simp [hN_pos.ne']
    ring
  have hn_top : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hprod : Tendsto (fun k ↦ ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        ((n k : ℝ) + (m k : ℝ))) atTop atTop :=
      hp_lim.pos_mul_atTop hp0 hN_top
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hprod (b : ℝ)
    obtain ⟨K0, hK0⟩ := tendsto_atTop_atTop.mp hN_top 1
    refine ⟨max K K0, fun k hk ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hK0 k (le_trans (le_max_right _ _) hk))
    have h1 := hK k (le_trans (le_max_left _ _) hk)
    rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
    exact Nat.cast_le.mp h1
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hprod : Tendsto (fun k ↦ ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
        ((n k : ℝ) + (m k : ℝ))) atTop atTop :=
      hq_lim.pos_mul_atTop (sub_pos.mpr hp1) hN_top
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hprod (b : ℝ)
    obtain ⟨K0, hK0⟩ := tendsto_atTop_atTop.mp hN_top 1
    refine ⟨max K K0, fun k hk ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hK0 k (le_trans (le_max_right _ _) hk))
    have h1 := hK k (le_trans (le_max_left _ _) hk)
    rw [div_mul_cancel₀ _ hN_pos.ne'] at h1
    exact Nat.cast_le.mp h1
  let A : ℕ → Ω → ℝ := fun k ω ↦
    √((n k : ℝ) + (m k : ℝ)) * (egdMLE (fun i : Fin (n k) ↦ X i.1 ω) - l1)
  let B : ℕ → Ω → ℝ := fun k ω ↦
    √((n k : ℝ) + (m k : ℝ)) * (egdMLE (fun j : Fin (m k) ↦ Y j.1 ω) - l2)
  have hA_aemeas : ∀ k, AEMeasurable (A k) P := fun k ↦
    (((measurable_egdMLE (n k)).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hX i.1).aemeasurable)).sub_const l1).const_mul _
  have hB_aemeas : ∀ k, AEMeasurable (B k) P := fun k ↦
    (((measurable_egdMLE (m k)).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hY j.1).aemeasurable)).sub_const l2).const_mul _
  let v1 : ℝ≥0 := NNReal.mk (p * egdFisherInfo l1)⁻¹
    (inv_pos.mpr (mul_pos hp0 (egdFisherInfo_pos hl1))).le
  let v2 : ℝ≥0 := NNReal.mk ((1 - p) * egdFisherInfo l2)⁻¹
    (inv_pos.mpr (mul_pos (sub_pos.mpr hp1) (egdFisherInfo_pos hl2))).le
  have hA_clt : TendstoInDistribution A atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v1) := by
    let v1_0 : ℝ≥0 := NNReal.mk (egdFisherInfo l1)⁻¹ (inv_pos.mpr (egdFisherInfo_pos hl1)).le
    have h1d := tendstoInDistribution_subseq
      (tendstoInDistribution_egdMLE_1d (P' := gaussianReal 0 v1_0) (W := id)
        hl1 hX_indep hX HasLaw.id) hn_top
    let c1 : ℕ → ℝ := fun k ↦ √(((n k : ℝ) + (m k : ℝ)) / (n k : ℝ))
    have hc1_lim : Tendsto c1 atTop (𝓝 (√(p⁻¹))) :=
      ((hp_lim.inv₀ hp0.ne').sqrt).congr fun k ↦ by simp [c1, inv_div]
    have hmul := h1d.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := √(p⁻¹))
      (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (continuous_snd.mul continuous_fst)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc1_lim ε hε
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
        have hlt : dist (c1 k) (√(p⁻¹)) < ε := hK k hk
        have hemp : {ω : Ω | ε ≤ dist (c1 k) (√(p⁻¹))} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hlt
        rw [hemp, measureReal_empty]
    have hA_eq : TendstoInDistribution A atTop
        (fun x : ℝ ↦ √(p⁻¹) * x) (fun _ ↦ P) (gaussianReal 0 v1_0) := by
      refine tendstoInDistribution_congr_eventually_ae ?_ hA_aemeas hmul
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hn_top 1
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      refine ae_of_all _ fun ω ↦ ?_
      have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hK k hk))
      have hNk_nn : (0 : ℝ) ≤ (n k : ℝ) + (m k : ℝ) := by positivity
      dsimp [A, c1]
      rw [Real.sqrt_div hNk_nn, div_mul_eq_mul_div, mul_comm (√(n k : ℝ)), ← mul_assoc,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hnk_pos).ne']
    have hZ1_law : HasLaw (fun x : ℝ ↦ √(p⁻¹) * x) (gaussianReal 0 v1) (gaussianReal 0 v1_0) := by
      have h := gaussianReal_const_mul (HasLaw.id : HasLaw id (gaussianReal 0 v1_0) _) (√(p⁻¹))
      have hv_eq : NNReal.mk ((√(p⁻¹)) ^ 2) (sq_nonneg _) * v1_0 = v1 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_mk, v1_0, v1,
          Real.sq_sqrt (inv_pos.mpr hp0).le]
        field_simp [hp0.ne', (egdFisherInfo_pos hl1).ne']
      simpa only [id_eq, mul_zero, hv_eq] using h
    exact tendstoInDistribution_congr_target_law hZ1_law.aemeasurable aemeasurable_id
      (by simpa only [Measure.map_id] using hZ1_law.map_eq) hA_eq
  have hB_clt : TendstoInDistribution B atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v2) := by
    let v2_0 : ℝ≥0 := NNReal.mk (egdFisherInfo l2)⁻¹ (inv_pos.mpr (egdFisherInfo_pos hl2)).le
    have h1d := tendstoInDistribution_subseq
      (tendstoInDistribution_egdMLE_1d (P' := gaussianReal 0 v2_0) (W := id)
        hl2 hY_indep hY HasLaw.id) hm_top
    let c2 : ℕ → ℝ := fun k ↦ √(((n k : ℝ) + (m k : ℝ)) / (m k : ℝ))
    have hc2_lim : Tendsto c2 atTop (𝓝 (√((1 - p)⁻¹))) :=
      ((hq_lim.inv₀ (sub_pos.mpr hp1).ne').sqrt).congr fun k ↦ by simp [c2, inv_div]
    have hmul := h1d.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := √((1 - p)⁻¹))
      (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (continuous_snd.mul continuous_fst)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc2_lim ε hε
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
        have hlt : dist (c2 k) (√((1 - p)⁻¹)) < ε := hK k hk
        have hemp : {ω : Ω | ε ≤ dist (c2 k) (√((1 - p)⁻¹))} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact hlt
        rw [hemp, measureReal_empty]
    have hB_eq : TendstoInDistribution B atTop
        (fun x : ℝ ↦ √((1 - p)⁻¹) * x) (fun _ ↦ P) (gaussianReal 0 v2_0) := by
      refine tendstoInDistribution_congr_eventually_ae ?_ hB_aemeas hmul
      obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hm_top 1
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      refine ae_of_all _ fun ω ↦ ?_
      have hmk_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hK k hk))
      have hNk_nn : (0 : ℝ) ≤ (n k : ℝ) + (m k : ℝ) := by positivity
      dsimp [B, c2]
      rw [Real.sqrt_div hNk_nn, div_mul_eq_mul_div, mul_comm (√(m k : ℝ)), ← mul_assoc,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hmk_pos).ne']
    have hZ2_law : HasLaw (fun x : ℝ ↦ √((1 - p)⁻¹) * x)
        (gaussianReal 0 v2) (gaussianReal 0 v2_0) := by
      have h := gaussianReal_const_mul
        (HasLaw.id : HasLaw id (gaussianReal 0 v2_0) _) (√((1 - p)⁻¹))
      have hv_eq : NNReal.mk ((√((1 - p)⁻¹)) ^ 2) (sq_nonneg _) * v2_0 = v2 := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_mul, NNReal.coe_mk, v2_0, v2,
          Real.sq_sqrt (inv_pos.mpr (sub_pos.mpr hp1)).le]
        field_simp [(sub_pos.mpr hp1).ne', (egdFisherInfo_pos hl2).ne']
      simpa only [id_eq, mul_zero, hv_eq] using h
    exact tendstoInDistribution_congr_target_law hZ2_law.aemeasurable aemeasurable_id
      (by simpa only [Measure.map_id] using hZ2_law.map_eq) hB_eq
  have hAB_indep : ∀ k, A k ⟂ᵢ[P] B k := by
    intro k
    let emb1 : Fin (n k) ↪ ℕ ⊕ ℕ :=
      ⟨fun i ↦ Sum.inl i.1, fun i j h ↦ Fin.ext (Sum.inl.inj h)⟩
    let emb2 : Fin (m k) ↪ ℕ ⊕ ℕ :=
      ⟨fun j ↦ Sum.inr j.1, fun i j h ↦ Fin.ext (Sum.inr.inj h)⟩
    let S1 : Finset (ℕ ⊕ ℕ) := (Finset.univ : Finset (Fin (n k))).map emb1
    let S2 : Finset (ℕ ⊕ ℕ) := (Finset.univ : Finset (Fin (m k))).map emb2
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_map.mp hs1 with ⟨i, _, hi⟩
      rcases Finset.mem_map.mp hs2 with ⟨j, _, hj⟩
      have hj' : (emb2 : Fin (m k) → ℕ ⊕ ℕ) j = (emb1 : Fin (n k) → ℕ ⊕ ℕ) i := hj.trans hi.symm
      change Sum.inr j.1 = Sum.inl i.1 at hj'
      cases hj'
    have hblock : (fun ω (s : S1) ↦ Sum.elim X Y s.1 ω) ⟂ᵢ[P]
        (fun ω (s : S2) ↦ Sum.elim X Y s.1 ω) :=
      hindep.indepFun_finset₀ S1 S2 hdisj fun s ↦ by
        rcases s with i | j
        · exact (hX i).aemeasurable
        · exact (hY j).aemeasurable
    let g1 : (S1 → ℝ) → ℝ := fun u ↦
      √((n k : ℝ) + (m k : ℝ)) *
        (egdMLE (fun i : Fin (n k) ↦ u ⟨emb1 i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) -
          l1)
    let g2 : (S2 → ℝ) → ℝ := fun v ↦
      √((n k : ℝ) + (m k : ℝ)) *
        (egdMLE (fun j : Fin (m k) ↦ v ⟨emb2 j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) -
          l2)
    have hg1 : Measurable g1 := measurable_const.mul
      (((measurable_egdMLE (n k)).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).sub_const l1)
    have hg2 : Measurable g2 := measurable_const.mul
      (((measurable_egdMLE (m k)).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).sub_const l2)
    exact hblock.comp hg1 hg2
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    √((n k : ℝ) + (m k : ℝ)) •
      (WithLp.toLp 2 ![egdMLE (fun i : Fin (n k) ↦ X i.1 ω),
          egdMLE (fun j : Fin (m k) ↦ Y j.1 ω)] -
        WithLp.toLp 2 ![l1, l2])
  have hV_aemeas : ∀ k, AEMeasurable (V k) P := by
    intro k
    let e : (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph
    have hpi : AEMeasurable (fun ω (i : Fin 2) ↦ ![A k ω, B k ω] i) P := by
      refine AEMeasurable.of_eval fun i ↦ ?_
      fin_cases i
      · exact hA_aemeas k
      · exact hB_aemeas k
    have heq : V k = fun ω ↦ e ![A k ω, B k ω] := by
      ext ω i
      fin_cases i <;> simp [V, A, B, e]
    rw [heq]
    exact e.measurable.comp_aemeasurable hpi
  rw [tendstoInDistribution_multivariateGaussian_iff hS_psd hV_aemeas hZ]
  intro u
  have hvu_eq : u.ofLp ⬝ᵥ (egdAsympCovMatrix p l1 l2).mulVec u.ofLp =
      (u 0) ^ 2 * (v1 : ℝ) + (u 1) ^ 2 * (v2 : ℝ) := by
    dsimp [v1, v2]
    rw [egdAsympCovMatrix_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      add_zero, zero_add]
    ring
  have hinner_eq : ∀ k ω, ⟪V k ω, u⟫_ℝ = u 0 * A k ω + u 1 * B k ω := by
    intro k ω
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [V, A, B, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  let vu : ℝ≥0 := ⟨u.ofLp ⬝ᵥ (egdAsympCovMatrix p l1 l2).mulVec u.ofLp,
    hS_psd.dotProduct_mulVec_nonneg u.ofLp⟩
  have : IsProbabilityMeasure (gaussianReal ⟪0, u⟫_ℝ vu) := inferInstance
  have hproj_aemeas : ∀ k, AEMeasurable (fun ω ↦ ⟪V k ω, u⟫_ℝ) P := fun k ↦
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hV_aemeas k)
  change TendstoInDistribution (fun k ω ↦ ⟪V k ω, u⟫_ℝ) atTop id (fun _ ↦ P)
    (gaussianReal ⟪0, u⟫_ℝ vu)
  rw [tendstoInDistribution_iff_tendsto_charFun hproj_aemeas aemeasurable_id]
  intro t
  have hcfA := (tendstoInDistribution_iff_tendsto_charFun hA_aemeas aemeasurable_id).mp
    hA_clt (t * u 0)
  have hcfB := (tendstoInDistribution_iff_tendsto_charFun hB_aemeas aemeasurable_id).mp
    hB_clt (t * u 1)
  rw [Measure.map_id, charFun_gaussianReal] at hcfA hcfB ⊢
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hcfA hcfB ⊢
  have hcf_mul_const : ∀ (c : ℝ) {Y : Ω → ℝ} (hY_m : AEMeasurable Y P),
      charFun (P.map (fun ω ↦ c * Y ω)) t = charFun (P.map Y) (t * c) := by
    intro c Y hY_m
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (hY_m.const_mul c) (by fun_prop), integral_map hY_m (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    congr 1
    push_cast
    ring
  have hcf_prod : ∀ k : ℕ,
      charFun (P.map (fun ω ↦ ⟪V k ω, u⟫_ℝ)) t =
        charFun (P.map (A k)) (t * u.ofLp 0) * charFun (P.map (B k)) (t * u.ofLp 1) := by
    intro k
    have hfun : (fun ω ↦ ⟪V k ω, u⟫_ℝ) =
        (fun ω ↦ u.ofLp 0 * A k ω) + (fun ω ↦ u.ofLp 1 * B k ω) := by
      ext ω; exact hinner_eq k ω
    have hind : (fun ω ↦ u.ofLp 0 * A k ω) ⟂ᵢ[P] (fun ω ↦ u.ofLp 1 * B k ω) :=
      (hAB_indep k).comp
        (by fun_prop : Measurable fun x : ℝ ↦ u.ofLp 0 * x)
        (by fun_prop : Measurable fun y : ℝ ↦ u.ofLp 1 * y)
    rw [hfun, hind.charFun_map_add_eq_mul ((hA_aemeas k).const_mul _) ((hB_aemeas k).const_mul _),
      Pi.mul_apply, hcf_mul_const (u.ofLp 0) (hA_aemeas k), hcf_mul_const (u.ofLp 1) (hB_aemeas k)]
  simp_rw [hcf_prod]
  convert hcfA.mul hcfB using 2
  rw [← Complex.exp_add]
  congr 1
  have hvu_coe : (vu : ℝ) = u.ofLp ⬝ᵥ (egdAsympCovMatrix p l1 l2).mulVec u.ofLp := rfl
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hvu_coe, hvu_eq]
  push_cast
  ring

end

end Papers.arxiv_2212_07940
