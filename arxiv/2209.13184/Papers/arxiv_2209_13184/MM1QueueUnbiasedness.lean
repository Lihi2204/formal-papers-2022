module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v3),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.MM1Queue
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Unbiasedness of the Single-Run M/M/1 FCFS Queue ISWD Estimator

Formalizes the unbiasedness proof and closed-form verification from Section 3.3 ("ISWD estimator in
M/M/1 FCFS queue") of Cheng Jie and Michael C. Fu, *Using Importance Sampling in Estimating Weak
Derivative* (`arXiv:2209.13184v3`):
1. **Unbiasedness of the M/M/1 ISWD estimator** (`hasDerivAt_integral_fcfsSystemTime_exp`):
   unconditional proof via dominated parametric differentiation
   (`integral_iswdIidEstimator_eq_deriv`) that for all $N \ge 0$, $\theta > 0$, and interarrival
   times $A_1, \dots, A_N \ge 0$,
   $\frac{d}{d\theta} \mathbb{E}[T_N(\mathbf{X}, \mathbf{A})] =
   \frac{1}{\theta} \sum_{i=1}^N \mathbb{E}\bigl[T_N(\mathbf{X}, \mathbf{A})
   (\frac{X_i}{\theta} - 1)\bigr]$.
2. **Closed-form $N = 1$ verification** (`mm1_one_customer_iswd_check`):
   direct calculation showing $\mathbb{E}[T_1(X, A)] = \theta$ and
   $\mathbb{E}[\theta^{-1} T_1(X, A)(X_1/\theta - 1)] = 1 = \frac{d}{d\theta}\theta$.

## Main declarations

- `Papers.arxiv_2209_13184.hasDerivAt_integral_fcfsSystemTime_exp`: exact derivative identity
  for $\mathbb{E}[T_N(X, A)]$ under i.i.d. $\mathrm{Exp}(\theta)$ service times.
- `Papers.arxiv_2209_13184.mm1_one_customer_iswd_check`: closed-form verification for $N = 1$.

## Source correspondence

- `main.tex`, Section 3.3 (lines 574–621):
  - ISWD estimator unbiasedness, Equation (17) (lines 581–603):
    `hasDerivAt_integral_fcfsSystemTime_exp`.
  - Single-customer analytic consistency check: `mm1_one_customer_iswd_check`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2209_13184

section MM1Unbiasedness

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

private lemma mm1_exp_ball_bounds {θ t : ℝ} (hθ : 0 < θ) (ht : t ∈ Metric.ball θ (θ / 2)) :
    θ / 2 < t ∧ t < 3 * θ / 2 ∧ 0 < t ∧ 2 / (3 * θ) ≤ t⁻¹ ∧ t⁻¹ ≤ 2 / θ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have hlt1 : θ / 2 < t := by linarith
  have hlt2 : t < 3 * θ / 2 := by linarith
  have ht_pos : 0 < t := by linarith
  have hr1 : 2 / (3 * θ) ≤ t⁻¹ := by
    have h1 : (3 * θ / 2)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by linarith)
    have h2 : (2 : ℝ) / (3 * θ) = (3 * θ / 2)⁻¹ := by field_simp [ne_of_gt hθ]
    rwa [h2]
  have hr2 : t⁻¹ ≤ 2 / θ := by
    have h1 : t⁻¹ ≤ (θ / 2)⁻¹ := inv_anti₀ (half_pos hθ) (by linarith)
    have h2 : (θ / 2)⁻¹ = 2 / θ := by field_simp [ne_of_gt hθ]
    rwa [h2] at h1
  exact ⟨hlt1, hlt2, ht_pos, hr1, hr2⟩

private lemma mm1_exp_value_dom_bound {N : ℕ} {θ t : ℝ} (hθ : 0 < θ)
    (ht : t ∈ Metric.ball θ (θ / 2)) {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (x : Fin N → ℝ) :
    ‖fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x‖ ≤
      ∑ k : Fin N, (2 / θ) ^ N *
        ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j) := by
  obtain ⟨_, _, ht_pos, hr1, hr2⟩ := mm1_exp_ball_bounds hθ ht
  let r₀ : ℝ := 2 / (3 * θ)
  have hr₀ : 0 < r₀ := by positivity
  by_cases hx_nonneg : ∀ j : Fin N, 0 ≤ x j
  · have hT_nonneg : 0 ≤ fcfsSystemTime x A := fcfsSystemTime_nonneg hx_nonneg
    have hT_le : fcfsSystemTime x A ≤ ∑ k : Fin N, x k := fcfsSystemTime_le_sum hx_nonneg hA
    have hprod_nonneg : 0 ≤ prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x :=
      prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j)
    have hprod_le : prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x ≤
        (2 / θ) ^ N * ∏ j : Fin N, expMomentKernel r₀ 0 (x j) := by
      have hfac : ∀ j : Fin N,
          exponentialPDFReal t⁻¹ (x j) ≤ (2 / θ) * expMomentKernel r₀ 0 (x j) := by
        intro j
        simp only [exponentialPDFReal, gammaPDFReal, expMomentKernel_apply, hx_nonneg j, ite_true,
          sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one, pow_zero,
          one_mul]
        refine mul_le_mul hr2 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        nlinarith [hx_nonneg j]
      calc ∏ j : Fin N, exponentialPDFReal t⁻¹ (x j) ≤
            ∏ j : Fin N, ((2 / θ) * expMomentKernel r₀ 0 (x j)) :=
          finset_prod_le_prod_real univ
            (fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j))
            (fun j _ ↦ hfac j)
        _ = (2 / θ) ^ N * ∏ j : Fin N, expMomentKernel r₀ 0 (x j) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [Real.norm_of_nonneg (mul_nonneg hT_nonneg hprod_nonneg)]
    calc fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x ≤
          (∑ k : Fin N, x k) * ((2 / θ) ^ N * ∏ j : Fin N, expMomentKernel r₀ 0 (x j)) :=
        mul_le_mul hT_le hprod_le hprod_nonneg (sum_nonneg fun k _ ↦ hx_nonneg k)
      _ = ∑ k : Fin N,
            (2 / θ) ^ N * (x k * ∏ j : Fin N, expMomentKernel r₀ 0 (x j)) := by
        rw [sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin N,
            (2 / θ) ^ N * ∏ j : Fin N, expMomentKernel r₀ (if j = k then 1 else 0) (x j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_prod_expMomentKernel_eq r₀ (fun _ ↦ 0) k (hx_nonneg k)]
        simp
  · push Not at hx_nonneg
    obtain ⟨j₀, hj₀⟩ := hx_nonneg
    have hprod0 : prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x = 0 :=
      prod_eq_zero (mem_univ j₀)
        (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
    rw [hprod0, mul_zero, norm_zero]
    refine sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ?_
    exact prod_nonneg fun j _ ↦ expMomentKernel_nonneg r₀ _ (x j)

private noncomputable def mm1DerivKernel (N : ℕ) (θ : ℝ) (i k : Fin N) (x : Fin N → ℝ) : ℝ :=
  ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
    ((2 / θ) * ∏ j : Fin N,
        expMomentKernel (2 / (3 * θ)) ((if j = i then 1 else 0) + (if j = k then 1 else 0)) (x j) +
      ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j))

private lemma mm1DerivKernel_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (i k : Fin N) (x : Fin N → ℝ) :
    0 ≤ mm1DerivKernel N θ i k x := by
  dsimp only [mm1DerivKernel]
  refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) ?_) ?_)
  · exact prod_nonneg fun j _ ↦ expMomentKernel_nonneg _ _ (x j)
  · exact prod_nonneg fun j _ ↦ expMomentKernel_nonneg _ _ (x j)

private lemma integrable_mm1DerivKernel {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (i k : Fin N) :
    Integrable (mm1DerivKernel N θ i k) := by
  have hr₀ : 0 < 2 / (3 * θ) := by positivity
  exact (((integrable_prod_expMomentKernel hr₀ _).const_mul (2 / θ)).add
    (integrable_prod_expMomentKernel hr₀ _)).const_mul _

private lemma mm1_exp_coord_deriv_bound {N : ℕ} {θ t : ℝ} (hθ : 0 < θ)
    (ht : t ∈ Metric.ball θ (θ / 2)) (i : Fin N) (x : Fin N → ℝ) :
    |expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))| *
      prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x ≤
      if ∀ j : Fin N, 0 ≤ x j then
        ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
          ((2 / θ) * ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
            ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j))
      else 0 := by
  obtain ⟨_, _, ht_pos, hr1, hr2⟩ := mm1_exp_ball_bounds hθ ht
  let r₀ : ℝ := 2 / (3 * θ)
  have hr₀ : 0 < r₀ := by positivity
  split_ifs with hx_nonneg
  · have hdi_eq : expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i)) =
        t⁻¹ * ((x i / t - 1) * exponentialPDFReal t⁻¹ (x i)) := by
      by_cases hxi0 : x i = 0
      · simp [expWeakCoeff_apply, expPosDensity_apply, expNegDensity_apply, gammaPDFReal,
          exponentialPDFReal, hxi0]
        norm_num
      · have hx_pos : 0 < x i := lt_of_le_of_ne (hx_nonneg i) (Ne.symm hxi0)
        have hf_pos := exponentialPDFReal_pos (inv_pos.mpr ht_pos) hx_pos
        have h1 := exp_likelihoodRatio_pos ht_pos hx_pos
        have h2 := exp_likelihoodRatio_neg ht_pos hx_pos
        rw [div_eq_iff (ne_of_gt hf_pos)] at h1 h2
        simp only [expWeakCoeff_apply]
        rw [h1, h2]
        ring
    have hdi_abs : |expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))| ≤
        (4 / θ ^ 2) * ((2 / θ) * expMomentKernel r₀ 1 (x i) + expMomentKernel r₀ 0 (x i)) := by
      rw [hdi_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht_pos),
        abs_of_nonneg (exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x i))]
      have hsub_abs : |x i / t - 1| ≤ (2 / θ) * x i + 1 := by
        calc |x i / t - 1| ≤ |x i / t| + |1| := abs_sub _ _
          _ = x i * t⁻¹ + 1 := by
            rw [div_eq_mul_inv,
              abs_of_nonneg (mul_nonneg (hx_nonneg i) (inv_nonneg.mpr (le_of_lt ht_pos))),
              abs_one]
          _ ≤ (2 / θ) * x i + 1 := by nlinarith [hx_nonneg i]
      have hexp_le : exponentialPDFReal t⁻¹ (x i) ≤ (2 / θ) * Real.exp (-(r₀ * x i)) := by
        simp only [exponentialPDFReal, gammaPDFReal, hx_nonneg i, ite_true, sub_self,
          Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one]
        refine mul_le_mul hr2 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        nlinarith [hx_nonneg i]
      have ht_inv_sq : t⁻¹ * (2 / θ) ≤ 4 / θ ^ 2 := by
        calc t⁻¹ * (2 / θ) ≤ (2 / θ) * (2 / θ) := mul_le_mul_of_nonneg_right hr2 (by positivity)
          _ = 4 / θ ^ 2 := by ring
      have h_lin_nonneg : 0 ≤ (2 / θ) * x i + 1 := by
        have : 0 ≤ x i := hx_nonneg i
        positivity
      calc t⁻¹ * (|x i / t - 1| * exponentialPDFReal t⁻¹ (x i)) ≤
            t⁻¹ * (((2 / θ) * x i + 1) * ((2 / θ) * Real.exp (-(r₀ * x i)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt ht_pos))
              exact mul_le_mul hsub_abs hexp_le
                (exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x i)) h_lin_nonneg
        _ = (t⁻¹ * (2 / θ)) * (((2 / θ) * x i + 1) * Real.exp (-(r₀ * x i))) := by ring
        _ ≤ (4 / θ ^ 2) * (((2 / θ) * x i + 1) * Real.exp (-(r₀ * x i))) := by
          refine mul_le_mul_of_nonneg_right ht_inv_sq ?_
          have : 0 ≤ x i := hx_nonneg i
          positivity
        _ = (4 / θ ^ 2) * ((2 / θ) * expMomentKernel r₀ 1 (x i) +
              expMomentKernel r₀ 0 (x i)) := by
          simp only [expMomentKernel_apply, hx_nonneg i, ite_true, pow_one, pow_zero, one_mul]
          ring
    have hexcept_nonneg : 0 ≤ prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x :=
      prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j)
    have hexcept_le : prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x ≤
        (2 / θ) ^ (N - 1) * ∏ j ∈ univ.erase i, expMomentKernel r₀ 0 (x j) := by
      have hfac : ∀ j ∈ univ.erase i,
          exponentialPDFReal t⁻¹ (x j) ≤ (2 / θ) * expMomentKernel r₀ 0 (x j) := by
        intro j _
        simp only [exponentialPDFReal, gammaPDFReal, expMomentKernel_apply, hx_nonneg j, ite_true,
          sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one, pow_zero,
          one_mul]
        refine mul_le_mul hr2 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
        nlinarith [hx_nonneg j]
      calc ∏ j ∈ univ.erase i, exponentialPDFReal t⁻¹ (x j) ≤
            ∏ j ∈ univ.erase i, ((2 / θ) * expMomentKernel r₀ 0 (x j)) :=
          finset_prod_le_prod_real (univ.erase i)
            (fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j)) hfac
        _ = (2 / θ) ^ (N - 1) * ∏ j ∈ univ.erase i, expMomentKernel r₀ 0 (x j) := by
          rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ,
            Fintype.card_fin]
    have hm1 := mul_prod_expMomentKernel_eq r₀ (fun _ ↦ 0) i (hx_nonneg i)
    simp only [zero_add] at hm1
    have hm0 := mul_prod_erase univ (fun j ↦ expMomentKernel r₀ 0 (x j)) (mem_univ i)
    have hexp1 : expMomentKernel r₀ 1 (x i) = x i * expMomentKernel r₀ 0 (x i) := by
      simp only [expMomentKernel_apply, hx_nonneg i, ite_true, pow_one, pow_zero, one_mul]
    have h_left_nonneg :
        0 ≤ (4 / θ ^ 2) * ((2 / θ) * expMomentKernel r₀ 1 (x i) +
          expMomentKernel r₀ 0 (x i)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity)
        (expMomentKernel_nonneg r₀ 1 (x i))) (expMomentKernel_nonneg r₀ 0 (x i)))
    calc |expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))| *
            prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x ≤
          ((4 / θ ^ 2) * ((2 / θ) * expMomentKernel r₀ 1 (x i) +
            expMomentKernel r₀ 0 (x i))) *
          ((2 / θ) ^ (N - 1) * ∏ j ∈ univ.erase i, expMomentKernel r₀ 0 (x j)) :=
        mul_le_mul hdi_abs hexcept_le hexcept_nonneg h_left_nonneg
      _ = ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * (x i * (expMomentKernel r₀ 0 (x i) *
              ∏ j ∈ univ.erase i, expMomentKernel r₀ 0 (x j))) +
            (expMomentKernel r₀ 0 (x i) *
              ∏ j ∈ univ.erase i, expMomentKernel r₀ 0 (x j))) := by
        rw [hexp1]
        ring
      _ = ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * ∏ j : Fin N, expMomentKernel r₀ (if j = i then 1 else 0) (x j) +
              ∏ j : Fin N, expMomentKernel r₀ 0 (x j)) := by
        rw [hm0, hm1]
  · push Not at hx_nonneg
    obtain ⟨j₀, hj₀⟩ := hx_nonneg
    by_cases hij : j₀ = i
    · subst hij
      simp [expPosDensity_apply, expNegDensity_apply, gammaPDFReal, exponentialPDFReal,
        not_le.mpr hj₀]
    · have hex0 : prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hij, mem_univ j₀⟩)
          (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
      rw [hex0, mul_zero]

private lemma mm1_exp_pointwise_deriv {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) (x : Fin N → ℝ) (hxS : ∀ i : Fin N, x i ∉ ({0} : Set ℝ))
    {t : ℝ} (ht : t ∈ Metric.ball θ (θ / 2)) :
    ∃ d, HasDerivAt
      (fun s ↦ fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal s⁻¹ y) x)
      d t ∧ ‖d‖ ≤ ∑ i : Fin N, ∑ k : Fin N, mm1DerivKernel N θ i k x := by
  obtain ⟨_, _, ht_pos, _, _⟩ := mm1_exp_ball_bounds hθ ht
  have hxi_ne : ∀ i : Fin N, x i ≠ 0 := fun i ↦ hxS i
  let d_i : Fin N → ℝ := fun i ↦
    expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))
  let d : ℝ := fcfsSystemTime x A *
    ∑ i : Fin N, d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x
  refine ⟨d, ?_, ?_⟩
  · have hprod_deriv : HasDerivAt (fun s ↦ prodDensity (fun _ y ↦ exponentialPDFReal s⁻¹ y) x)
        (∑ i : Fin N, d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x) t :=
      hasDerivAt_finset_prod_real univ fun i _ ↦
        hasDerivAt_exponentialPDFReal ht_pos (hxi_ne i)
    exact hprod_deriv.const_mul (fcfsSystemTime x A)
  · by_cases hx_nonneg : ∀ j : Fin N, 0 ≤ x j
    · have hT_nonneg : 0 ≤ fcfsSystemTime x A := fcfsSystemTime_nonneg hx_nonneg
      have hT_le : fcfsSystemTime x A ≤ ∑ k : Fin N, x k := fcfsSystemTime_le_sum hx_nonneg hA
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hT_nonneg]
      have hsum_abs :
          |∑ i : Fin N, d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x| ≤
            ∑ i : Fin N, ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
              ((2 / θ) * ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
                ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) := by
        calc |∑ i : Fin N, d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x| ≤
              ∑ i : Fin N, |d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x| :=
            abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin N,
                |d_i i| * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hex_nonneg : 0 ≤ prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x :=
              prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j)
            rw [abs_mul, abs_of_nonneg hex_nonneg]
          _ ≤ ∑ i : Fin N, ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
                ((2 / θ) * ∏ j : Fin N,
                    expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
                  ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hci := mm1_exp_coord_deriv_bound hθ ht i x
            split_ifs at hci
            exact hci
      calc fcfsSystemTime x A *
            |∑ i : Fin N, d_i i * prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x| ≤
            (∑ k : Fin N, x k) * ∑ i : Fin N, ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
              ((2 / θ) * ∏ j : Fin N,
                  expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
                ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) :=
          mul_le_mul hT_le hsum_abs (abs_nonneg _) (sum_nonneg fun k _ ↦ hx_nonneg k)
        _ = ∑ i : Fin N, ∑ k : Fin N, mm1DerivKernel N θ i k x := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [mm1DerivKernel]
          have hm1 := mul_prod_expMomentKernel_eq (2 / (3 * θ)) (fun j ↦ if j = i then 1 else 0) k
            (hx_nonneg k)
          have hm0 := mul_prod_expMomentKernel_eq (2 / (3 * θ)) (fun _ ↦ 0) k (hx_nonneg k)
          simp only [zero_add] at hm0
          calc x k * (((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
                ((2 / θ) * ∏ j : Fin N,
                    expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
                  ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j))) =
              ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
                ((2 / θ) * (x k * ∏ j : Fin N,
                    expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j)) +
                  x k * ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) := by ring
            _ = ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
                ((2 / θ) * ∏ j : Fin N,
                    expMomentKernel (2 / (3 * θ))
                      ((if j = i then 1 else 0) + if j = k then 1 else 0) (x j) +
                  ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j)) := by
              rw [hm1, hm0]
    · have hd0 : d = 0 := by
        dsimp only [d, d_i]
        have hsum0 : ∑ i : Fin N,
            expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i)) *
              prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x = 0 := by
          refine sum_eq_zero fun i _ ↦ ?_
          have hci := mm1_exp_coord_deriv_bound hθ ht i x
          split_ifs at hci
          have hex_nonneg : 0 ≤ prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x :=
            prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr ht_pos) (x j)
          have hnonneg : 0 ≤ |expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))| *
              prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x :=
            mul_nonneg (abs_nonneg _) hex_nonneg
          have hzero : |expWeakCoeff t * (expPosDensity t (x i) - expNegDensity t (x i))| *
              prodDensityExcept (fun _ y ↦ exponentialPDFReal t⁻¹ y) i x = 0 :=
            le_antisymm hci hnonneg
          rw [← abs_of_nonneg hex_nonneg, ← abs_mul, abs_eq_zero] at hzero
          exact hzero
        rw [hsum0, mul_zero]
      rw [hd0, norm_zero]
      exact sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ mm1DerivKernel_nonneg hθ i k x

private lemma mm1_exp_support_cond {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (A : Fin N → ℝ) (i : Fin N)
    (x : Fin N → ℝ)
    (hx : fcfsSystemTime x A * (expPosDensity θ (x i) - expNegDensity θ (x i)) *
      prodDensityExcept (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i x ≠ 0) :
    exponentialPDFReal θ⁻¹ (x i) ≠ 0 := by
  by_contra h0
  have hxi : x i < 0 := by
    by_contra hge
    push Not at hge
    simp only [exponentialPDFReal, gammaPDFReal, hge, ite_true, sub_self,
      Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one, mul_one] at h0
    have hpos_val : 0 < θ⁻¹ * Real.exp (-(θ⁻¹ * x i)) := by positivity
    exact ne_of_gt hpos_val h0
  apply hx
  simp [expPosDensity_apply, expNegDensity_apply, gammaPDFReal, exponentialPDFReal,
    not_le.mpr hxi]

private lemma mm1_exp_iswd_coord_integrable {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i)
    (hbound_int :
      Integrable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, ∑ k : Fin N, mm1DerivKernel N θ i k x))
    (i : Fin N) :
    Integrable
      (fun x : Fin N → ℝ ↦ iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) := by
  have hε : 0 < θ / 2 := half_pos hθ
  have hm : AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦ iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) volume := by
    have hm1 : Measurable (fun x : Fin N → ℝ ↦ fcfsSystemTime x A) :=
      measurable_fcfsSystemTime_left N A
    have hm_fi : Measurable (fun x : Fin N → ℝ ↦ exponentialPDFReal θ⁻¹ (x i)) :=
      (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply i)
    have hm_fp : Measurable (fun x : Fin N → ℝ ↦ expPosDensity θ (x i)) :=
      (measurable_gammaPDFReal 2 θ⁻¹).comp (measurable_pi_apply i)
    have hm_fn : Measurable (fun x : Fin N → ℝ ↦ expNegDensity θ (x i)) :=
      (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply i)
    have hm_prod : Measurable (fun x : Fin N → ℝ ↦
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) :=
      Finset.measurable_prod univ fun j _ ↦
        (measurable_exponentialPDFReal θ⁻¹).comp (measurable_pi_apply j)
    exact (((measurable_const.mul hm1).mul
      ((hm_fp.div hm_fi).sub (hm_fn.div hm_fi))).mul hm_prod).aestronglyMeasurable
  refine hbound_int.mono' hm (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx_nonneg : ∀ j : Fin N, 0 ≤ x j
  · have hrew := iswdCoordEstimator_mul_prodDensity_eq (fun _ ↦ expWeakCoeff θ)
      (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
      (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i
      (mm1_exp_support_cond hθ A i) x
    have hrew2 : iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x =
        fcfsSystemTime x A *
          (expWeakCoeff θ * (expPosDensity θ (x i) - expNegDensity θ (x i)) *
            prodDensityExcept (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i x) := by
      rw [hrew, prodDensity_update_eq (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i _ x,
        prodDensity_update_eq (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i _ x]
      ring
    rw [hrew2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fcfsSystemTime_nonneg hx_nonneg)]
    have hT_le : fcfsSystemTime x A ≤ ∑ k : Fin N, x k := fcfsSystemTime_le_sum hx_nonneg hA
    have hci := mm1_exp_coord_deriv_bound hθ (Metric.mem_ball_self hε) i x
    split_ifs at hci
    have hex_nonneg : 0 ≤ prodDensityExcept (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i x :=
      prod_nonneg fun j _ ↦ exponentialPDFReal_nonneg (inv_pos.mpr hθ) (x j)
    have hci_abs :
        |expWeakCoeff θ * (expPosDensity θ (x i) - expNegDensity θ (x i)) *
          prodDensityExcept (fun _ y ↦ exponentialPDFReal θ⁻¹ y) i x| ≤
        ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
          ((2 / θ) * ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
            ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) := by
      rw [abs_mul, abs_of_nonneg hex_nonneg]
      exact hci
    have hle_sum :
        (∑ k : Fin N, x k) *
          (((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * ∏ j : Fin N,
                expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
              ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j))) =
        ∑ k : Fin N, mm1DerivKernel N θ i k x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [mm1DerivKernel]
      have hm1 := mul_prod_expMomentKernel_eq (2 / (3 * θ)) (fun j ↦ if j = i then 1 else 0) k
        (hx_nonneg k)
      have hm0 := mul_prod_expMomentKernel_eq (2 / (3 * θ)) (fun _ ↦ 0) k (hx_nonneg k)
      simp only [zero_add] at hm0
      calc x k * (((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * ∏ j : Fin N,
                expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j) +
              ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j))) =
          ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * (x k * ∏ j : Fin N,
                expMomentKernel (2 / (3 * θ)) (if j = i then 1 else 0) (x j)) +
              x k * ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) 0 (x j)) := by ring
        _ = ((4 / θ ^ 2) * (2 / θ) ^ (N - 1)) *
            ((2 / θ) * ∏ j : Fin N,
                expMomentKernel (2 / (3 * θ))
                  ((if j = i then 1 else 0) + if j = k then 1 else 0) (x j) +
              ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j)) := by
          rw [hm1, hm0]
    exact le_trans
      (mul_le_mul hT_le hci_abs (abs_nonneg _) (sum_nonneg fun k _ ↦ hx_nonneg k))
      (le_trans (le_of_eq hle_sum) (single_le_sum
        (fun m _ ↦ sum_nonneg fun k _ ↦ mm1DerivKernel_nonneg hθ m k x) (mem_univ i)))
  · push Not at hx_nonneg
    obtain ⟨j₀, hj₀⟩ := hx_nonneg
    have hg0 : iswdCoordEstimator (fun _ ↦ expWeakCoeff θ)
        (fun _ y ↦ exponentialPDFReal θ⁻¹ y) (fun _ y ↦ expPosDensity θ y)
        (fun _ y ↦ expNegDensity θ y) (fun z ↦ fcfsSystemTime z A) i x *
        prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x = 0 := by
      simp only [iswdCoordEstimator_apply]
      by_cases hji : j₀ = i
      · subst hji
        simp [expPosDensity_apply, expNegDensity_apply, gammaPDFReal, exponentialPDFReal,
          not_le.mpr hj₀]
      · have hp0 : prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x = 0 :=
          prod_eq_zero (mem_univ j₀)
            (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hj₀])
        rw [hp0, mul_zero]
    rw [hg0, norm_zero]
    exact sum_nonneg fun m _ ↦ sum_nonneg fun k _ ↦ mm1DerivKernel_nonneg hθ m k x

/-- **M/M/1 FCFS Queue ISWD Unbiasedness Theorem** (Equation (17), `main.tex`, Section 3.3,
lines 574–603):
For any number of customers $N$, mean service time $\theta > 0$, and nonnegative interarrival
times $A_1, \dots, A_N \ge 0$, differentiating the expected $N$-th customer system time
$\mathbb{E}[T_N(\mathbf{X}, \mathbf{A})]$ under i.i.d. $\mathrm{Exp}(\theta)$ service times
equals the expectation of the single-run M/M/1 ISWD estimator:
$\frac{d}{d\theta} \mathbb{E}[T_N(\mathbf{X}, \mathbf{A})] =
\frac{1}{\theta} \sum_{i=1}^N \mathbb{E}\bigl[T_N(\mathbf{X}, \mathbf{A})
\bigl(\frac{X_i}{\theta} - 1\bigr)\bigr]$. -/
theorem hasDerivAt_integral_fcfsSystemTime_exp {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {A : Fin N → ℝ} (hA : ∀ i, 0 ≤ A i) :
    HasDerivAt
      (fun t ↦ ∫ x : Fin N → ℝ,
        fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x)
      (∫ x : Fin N → ℝ,
        mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x)
      θ := by
  have hwd := hasWeakDensityDeriv_exponential hθ
  have hε : 0 < θ / 2 := half_pos hθ
  have hr₀ : 0 < 2 / (3 * θ) := by positivity
  have h_meas : ∀ t ∈ Metric.ball θ (θ / 2), AEStronglyMeasurable
      (fun x : Fin N → ℝ ↦
        fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) volume := by
    intro t _
    have hm1 := measurable_fcfsSystemTime_left N A
    have hm2 : Measurable (fun x : Fin N → ℝ ↦
        prodDensity (fun _ y ↦ exponentialPDFReal t⁻¹ y) x) :=
      Finset.measurable_prod univ fun j _ ↦
        (measurable_exponentialPDFReal t⁻¹).comp (measurable_pi_apply j)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint_dom_val : Integrable (fun x : Fin N → ℝ ↦
      ∑ k : Fin N, (2 / θ) ^ N *
        ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j)) := by
    have hsum : ∀ s : Finset (Fin N), Integrable (fun x : Fin N → ℝ ↦
        ∑ k ∈ s, (2 / θ) ^ N *
          ∏ j : Fin N, expMomentKernel (2 / (3 * θ)) (if j = k then 1 else 0) (x j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [sum_insert ha]
        exact ((integrable_prod_expMomentKernel hr₀ _).const_mul _).add ih
    exact hsum univ
  have h_int : Integrable (fun x : Fin N → ℝ ↦
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) :=
    hint_dom_val.mono' (h_meas θ (Metric.mem_ball_self hε))
      (Filter.Eventually.of_forall fun x ↦
        mm1_exp_value_dom_bound hθ (Metric.mem_ball_self hε) hA x)
  have hbound_int : Integrable
      (fun x : Fin N → ℝ ↦ ∑ i : Fin N, ∑ k : Fin N, mm1DerivKernel N θ i k x) := by
    have hinner : ∀ i : Fin N, ∀ s : Finset (Fin N), Integrable (fun x : Fin N → ℝ ↦
        ∑ k ∈ s, mm1DerivKernel N θ i k x) := by
      intro i s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [sum_insert ha]
        exact (integrable_mm1DerivKernel hθ i a).add ih
    have houter : ∀ s : Finset (Fin N), Integrable (fun x : Fin N → ℝ ↦
        ∑ i ∈ s, ∑ k : Fin N, mm1DerivKernel N θ i k x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [sum_insert ha]
        exact (hinner a univ).add ih
    exact houter univ
  have hmain := integral_iswdIidEstimator_eq_deriv
    (fun x t ↦ exponentialPDFReal t⁻¹ x)
    (fun x t ↦ expPosDensity t x)
    (fun x t ↦ expNegDensity t x)
    expWeakCoeff θ hwd (fun x ↦ fcfsSystemTime x A) (mm1_exp_support_cond hθ A) hε h_meas h_int
    hbound_int (mm1_exp_pointwise_deriv hθ hA) (mm1_exp_iswd_coord_integrable hθ hA hbound_int)
  have hcongr_int :
      (∫ x : Fin N → ℝ,
        iswdIidEstimator (expWeakCoeff θ) (fun y ↦ exponentialPDFReal θ⁻¹ y)
          (expPosDensity θ) (expNegDensity θ) (fun z ↦ fcfsSystemTime z A) x *
          prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) =
      ∫ x : Fin N → ℝ,
        mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x := by
    congr 1 with x
    by_cases hx_neg : ∃ i : Fin N, x i < 0
    · obtain ⟨i₀, hi₀⟩ := hx_neg
      have hp0 : prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x = 0 :=
        prod_eq_zero (mem_univ i₀)
          (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hi₀])
      rw [hp0, mul_zero, mul_zero]
    · push Not at hx_neg
      have hsum0 : iswdIidEstimator (expWeakCoeff θ) (fun y ↦ exponentialPDFReal θ⁻¹ y)
          (expPosDensity θ) (expNegDensity θ) (fun z ↦ fcfsSystemTime z A) x =
          mm1ExpIswdEstimator θ x A := by
        simp only [iswdIidEstimator_apply, mm1ExpIswdEstimator_apply, expWeakCoeff_apply]
        rw [mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi0 : x i = 0
        · simp [expPosDensity_apply, expNegDensity_apply, gammaPDFReal, exponentialPDFReal, hxi0,
            div_self (ne_of_gt (inv_pos.mpr hθ))]
          norm_num
        · have hxi_gt : 0 < x i := lt_of_le_of_ne (hx_neg i) (Ne.symm hxi0)
          rw [exp_likelihoodRatio_pos hθ hxi_gt, exp_likelihoodRatio_neg hθ hxi_gt]
          ring
      rw [hsum0]
  rw [hcongr_int] at hmain
  exact hmain

/-- Non-vacuous closed-form verification for $N = 1$ customer:
with i.i.d. $\mathrm{Exp}(\theta)$ service time ($\theta > 0$), $\mathbb{E}[T_1(X, A)] = \theta$
and the single-run M/M/1 ISWD estimator has expectation $1 = \frac{d}{d\theta}\theta$. -/
theorem mm1_one_customer_iswd_check {θ : ℝ} (hθ : 0 < θ) (A : Fin 1 → ℝ) :
    (∫ x : Fin 1 → ℝ,
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) = θ ∧
    (∫ x : Fin 1 → ℝ,
      mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) = 1 := by
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have h1 : (∫ x : Fin 1 → ℝ,
      fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) = θ := by
    have hfun : (fun x : Fin 1 → ℝ ↦
        fcfsSystemTime x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) =
        fun x : Fin 1 → ℝ ↦ ∏ j : Fin 1, (θ⁻¹ * expMomentKernel θ⁻¹ 1 (x j)) := by
      ext x
      simp only [fcfsSystemTime_one, prodDensity_apply, Fin.prod_univ_one, exponentialPDFReal,
        gammaPDFReal, expMomentKernel_apply, sub_self, Real.rpow_zero, Real.rpow_one,
        Real.Gamma_one, div_one, mul_one, pow_one]
      split_ifs <;> ring
    rw [hfun, integral_fintype_prod_volume_eq_prod (f := fun _ y ↦ θ⁻¹ * expMomentKernel θ⁻¹ 1 y)]
    simp only [Fin.prod_univ_one, integral_const_mul, integral_expMomentKernel hr 1]
    norm_num [Nat.factorial]
    field_simp [hθ_ne]
  have h2 : (∫ x : Fin 1 → ℝ,
      mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) = 1 := by
    have hfun : (fun x : Fin 1 → ℝ ↦
        mm1ExpIswdEstimator θ x A * prodDensity (fun _ y ↦ exponentialPDFReal θ⁻¹ y) x) =
        fun x : Fin 1 → ℝ ↦
          (θ⁻¹ ^ 3) * (∏ j : Fin 1, expMomentKernel θ⁻¹ 2 (x j)) -
          (θ⁻¹ ^ 2) * (∏ j : Fin 1, expMomentKernel θ⁻¹ 1 (x j)) := by
      ext x
      simp only [mm1ExpIswdEstimator_apply, Fin.sum_univ_one, fcfsSystemTime_one,
        prodDensity_apply, Fin.prod_univ_one, exponentialPDFReal, gammaPDFReal,
        expMomentKernel_apply, sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one, div_one,
        mul_one, pow_one]
      split_ifs
      · field_simp [hθ_ne]
      · simp
    have hint2 : Integrable (fun x : Fin 1 → ℝ ↦
        (θ⁻¹ ^ 3) * (∏ j : Fin 1, expMomentKernel θ⁻¹ 2 (x j))) :=
      (integrable_prod_expMomentKernel hr (fun _ ↦ 2)).const_mul _
    have hint1 : Integrable (fun x : Fin 1 → ℝ ↦
        (θ⁻¹ ^ 2) * (∏ j : Fin 1, expMomentKernel θ⁻¹ 1 (x j))) :=
      (integrable_prod_expMomentKernel hr (fun _ ↦ 1)).const_mul _
    rw [hfun, integral_sub hint2 hint1, integral_const_mul, integral_const_mul,
      integral_fintype_prod_volume_eq_prod (f := fun _ y ↦ expMomentKernel θ⁻¹ 2 y),
      integral_fintype_prod_volume_eq_prod (f := fun _ y ↦ expMomentKernel θ⁻¹ 1 y)]
    simp only [Fin.prod_univ_one, integral_expMomentKernel hr 2, integral_expMomentKernel hr 1]
    norm_num [Nat.factorial]
    field_simp [hθ_ne]
    ring
  exact ⟨h1, h2⟩

end MM1Unbiasedness

end Papers.arxiv_2209_13184
