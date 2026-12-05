module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2205_09291.LimitChar

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Characterization of Limit Measures and the Laplace Principle Upper Bound

This module completes Lemma 7 ( (c)–(e)) and proves Theorem 8
(, Section 3) of Budhiraja and Waterbury (`arXiv:2205.09291v1`):

1. **Lemma 7(c)–(e) and combined limit-point characterization**:
   - `limitPoint_gamma_eq_beta`: `γ^* = β^*` `P_star`-almost surely ( (c));
   - `limitPoint_gamma_eq_discountedControlMeasure` and `limitPoint_gamma_real_singleton_Iic`:
     `γ^* = discountedControlMeasure (actionDisint Λ̌^*) _` `P_star`-almost surely
     ( (d));
   - `limitPoint_theta_eq_discountedKernelMeasure` and `limitPoint_theta_real_singleton_Iic`:
     `θ^* = discountedKernelMeasure A hA Ľ^*` `P_star`-almost surely ( (e));
   - `limitPoint_char`: combined `P_star`-a.s. conjunction of Lemma 7(a)–(e).
2. **Section 3 (Theorem 8, )**:
   - `laplace_upper_bound`: for every reinforced chain `(P, X)` driven by a strictly positive
     stochastic matrix `A` and every `F : ProbabilityMeasure (Fin d) →ᵇ ℝ`,
     `inf_{m} (F(m) + I(m)) ≤ liminf_{n → ∞} -n⁻¹ log E[exp(-n F(L^{n+1}))]`.

## Main declarations

- `Papers.arxiv_2205_09291.discountedKernelMeasure_real_singleton_Iic`
- `Papers.arxiv_2205_09291.limitPoint_gamma_eq_beta`
- `Papers.arxiv_2205_09291.limitPoint_gamma_eq_discountedControlMeasure`,
  `Papers.arxiv_2205_09291.limitPoint_gamma_real_singleton_Iic`
- `Papers.arxiv_2205_09291.limitPoint_theta_eq_discountedKernelMeasure`,
  `Papers.arxiv_2205_09291.limitPoint_theta_real_singleton_Iic`
- `Papers.arxiv_2205_09291.limitPoint_char`
- `Papers.arxiv_2205_09291.laplace_upper_bound`

## Source correspondence

- Section 2.1 (Lemma 7,  (c)–(e), ,
  , ): `limitPoint_gamma_eq_beta`,
  `limitPoint_gamma_eq_discountedControlMeasure`, `limitPoint_gamma_real_singleton_Iic`,
  `limitPoint_theta_eq_discountedKernelMeasure`, `limitPoint_theta_real_singleton_Iic`,
  `limitPoint_char`.
- Section 3 (, Theorem 8, ,
  ): `laplace_upper_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2205_09291

local instance instSecondCountableProbProd {d : ℕ} :
    SecondCountableTopology (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  MeasureTheory.ProbabilityMeasure.instSecondCountableTopology

local instance instBorelSpaceProbProd {d : ℕ} :
    BorelSpace (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

local instance instSecondCountableProbFin {d : ℕ} :
    SecondCountableTopology (ProbabilityMeasure (Fin d)) :=
  MeasureTheory.ProbabilityMeasure.instSecondCountableTopology

local instance instBorelSpaceProbFin {d : ℕ} :
    BorelSpace (ProbabilityMeasure (Fin d)) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

local instance instCountableNNRat'' : Countable ℚ≥0 :=
  Subtype.countable

/-! ### 1. Lemma 7(c)–(e) and Combined Limit-Point Certificate -/

section LimitMeasures

variable {d : ℕ}

private lemma eq_of_forall_rampProdBCF_eq {μ ν : ProbabilityMeasure (Fin d × ℝ≥0)}
    (h : ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ),
      ∫ p, rampProdBCF x q m p ∂(μ : Measure (Fin d × ℝ≥0)) =
        ∫ p, rampProdBCF x q m p ∂(ν : Measure (Fin d × ℝ≥0))) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_prod_fin_eq_of_Iic_rat (fun _ _ ↦ measure_ne_top _ _) fun x q ↦ ?_
  have hlhs := tendsto_integral_rampProdBCF_prob μ x q
  have hrhs := tendsto_integral_rampProdBCF_prob ν x q
  rw [show (fun m ↦ ∫ p, rampProdBCF x q m p ∂(μ : Measure _)) =
      fun m ↦ ∫ p, rampProdBCF x q m p ∂(ν : Measure _) from funext (h x q)] at hlhs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique hlhs hrhs)

private lemma bddAbove_stepWeight_sub_exp (n : ℕ) (T : ℝ) :
    BddAbove ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) ''
      Set.Icc 0 T) := by
  refine ⟨(n : ℝ)⁻¹ * stepWeight (timeNode n) + 1, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 : |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)| ≤
      |(n : ℝ)⁻¹ * stepWeight (timeNode n - s)| + |Real.exp (-s)| := abs_sub _ _
  have hmono : stepWeight (timeNode n - s) ≤ stepWeight (timeNode n) := by
    rw [stepWeight_def, stepWeight_def]
    have := monotone_timeIndex (show timeNode n - s ≤ timeNode n by linarith [hs.1])
    gcongr
  have h2 : |(n : ℝ)⁻¹ * stepWeight (timeNode n - s)| ≤ (n : ℝ)⁻¹ * stepWeight (timeNode n) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (stepWeight_nonneg _))]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have h3 : |Real.exp (-s)| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hs.1])
  linarith

private lemma integral_swap_compProd_rampProdBCF {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → ProbabilityMeasure (Fin d)) (x : Fin d) (q : ℚ≥0) (m : ℕ)
    (hT_tn : (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) ≤ timeNode n) :
    ∫ p, rampProdBCF x q m p ∂((stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map
      Prod.swap) =
      ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ),
        ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) *
          (probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal) := by
  let T : ℝ≥0 := (q : ℝ≥0) + 1
  have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
    change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
  have hbd (p : Fin d × ℝ≥0) : |rampProdBCF x q m p| ≤ 1 := by
    rw [rampProdBCF_apply]
    by_cases hpx : p.1 = x
    · simp [hpx, abs_of_nonneg (rampFun_nonneg q m p.2), rampFun_le_one q m p.2]
    · simp [hpx]
  rw [integral_swap_compProd_stepWeightRev hn f (rampProdBCF x q m).continuous.measurable hbd]
  have hsum_eq (s : ℝ) :
      ∑ y : Fin d, probVec (f (timeIndex (timeNode n - s))) y * rampProdBCF x q m (y, s.toNNReal) =
        probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal := by
    rw [Finset.sum_eq_single x]
    · simp [rampProdBCF_apply]
    · intro y _ hyx; simp [rampProdBCF_apply, hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  simp_rw [hsum_eq]
  have hm_k : Measurable (fun s : ℝ ↦ probVec (f (timeIndex (timeNode n - s))) x) :=
    ((measurable_probVec x).comp measurable_from_nat).comp
      (measurable_timeIndex.comp (measurable_const.sub measurable_id))
  have hint (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦
      stepWeight (timeNode n - s) *
        (probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal)) volume a b := by
    refine intervalIntegrable_of_bound_on (f := fun s : ℝ ↦
        stepWeight (timeNode n - s) *
          (probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal))
      ((measurable_stepWeight.comp (measurable_const.sub measurable_id)).mul
        (hm_k.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable))
      (C := stepWeight (timeNode n - min a b)) fun s hs ↦ ?_
    have hs_ge : min a b ≤ s := by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab] at hs; exact (min_le_left a b).trans hs.1
      · rw [Set.uIcc_of_ge hba] at hs; exact (min_le_right a b).trans hs.1
    rw [abs_mul, abs_of_nonneg (stepWeight_nonneg _)]
    have h1 : |probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (probVec_nonneg _ _) (rampFun_nonneg q m s.toNNReal))]
      exact (mul_le_mul (probVec_le_one _ _) (rampFun_le_one q m s.toNNReal)
        (rampFun_nonneg q m s.toNNReal) zero_le_one).trans_eq (one_mul 1)
    have hmono : stepWeight (timeNode n - s) ≤ stepWeight (timeNode n - min a b) := by
      rw [stepWeight_def, stepWeight_def]
      have := monotone_timeIndex (show timeNode n - s ≤ timeNode n - min a b by linarith)
      gcongr
    exact ((mul_le_mul_of_nonneg_left h1 (stepWeight_nonneg _)).trans_eq (mul_one _)).trans hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (T : ℝ))
    (hint (T : ℝ) (timeNode n))]
  have htail : ∫ s in (T : ℝ)..timeNode n, stepWeight (timeNode n - s) *
      (probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal) = 0 := by
    rw [intervalIntegral.integral_of_le hT_tn]
    have h0 : ∀ s ∈ Set.Ioc (T : ℝ) (timeNode n), stepWeight (timeNode n - s) *
        (probVec (f (timeIndex (timeNode n - s))) x * rampFun q m s.toNNReal) = 0 := by
      intro s hs
      have hs0 : 0 ≤ s := (NNReal.coe_nonneg T).trans hs.1.le
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs0]; linarith [hs.1, hT_coe]
      rw [rampFun_eq_zero_of_ge q m hge, mul_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
  rw [htail, add_zero, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma tendsto_integral_exp_rampFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (M : C(ℝ≥0, ProbabilityMeasure (Fin d)))
    (x : Fin d) (q : ℚ≥0) :
    Tendsto (fun m : ℕ ↦
        ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ),
          (Real.exp (-s) * rampFun q m s.toNNReal) * probVec (kernelMap A hA (M s.toNNReal)) x)
      atTop (𝓝 (∫ s in (0 : ℝ)..(q : ℝ),
        Real.exp (-s) * probVec (kernelMap A hA (M s.toNNReal)) x)) := by
  let T : ℝ≥0 := (q : ℝ≥0) + 1
  have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
    change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hqT : (q : ℝ) ≤ (T : ℝ) := by linarith [hT_coe]
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg ((q : ℝ≥0) + 1))]
  have htarget :
      ∫ s in (0 : ℝ)..(q : ℝ), Real.exp (-s) * probVec (kernelMap A hA (M s.toNNReal)) x =
        ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
          (Real.exp (-s) * if s.toNNReal ≤ (q : ℝ≥0) then (1 : ℝ) else 0) *
            probVec (kernelMap A hA (M s.toNNReal)) x := by
    have hsub : Set.Ioc (0 : ℝ) (q : ℝ) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) := Set.Ioc_subset_Ioc_right hqT
    rw [intervalIntegral.integral_of_le hq0,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (T : ℝ)
    · by_cases hsq : s ≤ (q : ℝ)
      · have hsnn : s.toNNReal ≤ (q : ℝ≥0) := by
          rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast hsq
        have hmem : s ∈ Set.Ioc (0 : ℝ) (q : ℝ) := ⟨hs.1, hsq⟩
        simp only [hs, hmem, hsnn, Set.indicator_of_mem, ↓reduceIte]; ring
      · have hsnn : ¬ s.toNNReal ≤ (q : ℝ≥0) := fun h ↦ hsq (by
          have := Real.toNNReal_le_iff_le_coe.mp h; exact_mod_cast this)
        have hnot : s ∉ Set.Ioc (0 : ℝ) (q : ℝ) := fun h ↦ hsq h.2
        simp [hs, hnot, hsnn]
    · have hnot : s ∉ Set.Ioc (0 : ℝ) (q : ℝ) := fun h ↦ hs (hsub h)
      simp [hs, hnot]
  rw [htarget]
  have _hfin : Fact (volume (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro m
    exact (((Real.continuous_exp.comp continuous_neg).mul
      ((continuous_rampFun q m).comp continuous_real_toNNReal)).mul
        ((continuous_probVec x).comp ((continuous_kernelMap A hA).comp
          (M.continuous.comp continuous_real_toNNReal)))).measurable.aestronglyMeasurable
  · refine fun m ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (rampFun_nonneg q m s.toNNReal)) (probVec_nonneg _ _))]
    have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hprod_le : Real.exp (-s) * rampFun q m s.toNNReal ≤ 1 :=
      (mul_le_mul hexp1 (rampFun_le_one q m s.toNNReal) (rampFun_nonneg q m s.toNNReal)
        zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul hprod_le (probVec_le_one _ _) (probVec_nonneg _ _) zero_le_one).trans_eq
      (one_mul 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    exact (tendsto_const_nhds.mul (tendsto_rampFun_atTop q s.toNNReal)).mul tendsto_const_nhds

/-- Discounted kernel measure evaluation on `{x} ×ˢ Set.Iic t`. -/
theorem discountedKernelMeasure_real_singleton_Iic (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (M : C(ℝ≥0, ProbabilityMeasure (Fin d)))
    (x : Fin d) (t : ℝ≥0) :
    (discountedKernelMeasure A hA M : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * probVec (kernelMap A hA (M s.toNNReal)) x := by
  rw [discountedKernelMeasure_def]
  exact discountedControlMeasure_real_singleton_Iic _ (measurable_kernelMap_path A hA M) x t

/-- For any weak limit `P_star` of `feedbackTupleLaw` along `N : ℕ → ℕ` with `N k → ∞`,
`z.2.2.1 = z.2.2.2.1` (`γ^* = β^*`) holds for `P_star`-almost every `z`. -/
theorem limitPoint_gamma_eq_beta (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), z.2.2.1 = z.2.2.2.1 := by
  have hqm : ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ), ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0)) =
        ∫ p, rampProdBCF x q m p ∂(z.2.2.2.1 : Measure (Fin d × ℝ≥0)) := by
    intro x q m
    let φ : LimitSpace d → ℝ := fun z ↦
      (∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0))) -
        ∫ p, rampProdBCF x q m p ∂(z.2.2.2.1 : Measure (Fin d × ℝ≥0))
    have hφ : Continuous φ :=
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (rampProdBCF x q m)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (rampProdBCF x q m)).comp
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    suffices hae0 : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 by
      filter_upwards [hae0] with z hz using sub_eq_zero.mp hz
    refine ae_eq_zero_of_tendsto_integral_min_sq hlim hφ ?_
    have herr_tend : Tendsto (fun k ↦ 4 * (N k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN_top))
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _))
      (fun k ↦ ?_) herr_tend
    rw [integral_feedbackTupleLaw_min_sq A hA x₀ (hN_pos k) (π k) hφ]
    have hProb : IsProbabilityMeasure (controlledPathLaw x₀ (N k) (π k)) :=
      (isControlledChain_controlledPathLaw x₀ (N k) (π k)).1
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun w ↦ ?_).trans
      (integral_sq_rampProd_gamma_sub_beta_le x₀ (hN_pos k) (π k) x q m)
    rw [controlledTuple_def]
    exact min_le_right _ _
  have hall : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0)) =
        ∫ p, rampProdBCF x q m p ∂(z.2.2.2.1 : Measure (Fin d × ℝ≥0)) :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ hqm x q m
  filter_upwards [hall] with z hz using eq_of_forall_rampProdBCF_eq hz

/-- For any weak limit `P_star` of `feedbackTupleLaw` along `N : ℕ → ℕ` with `N k → ∞`,
`z.2.2.1 = discountedControlMeasure (actionDisint z.2.1) (measurable_actionDisint z.2.1)` holds for
`P_star`-almost every `z`. -/
theorem limitPoint_gamma_eq_discountedControlMeasure [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      z.2.2.1 = discountedControlMeasure (actionDisint z.2.1) (measurable_actionDisint z.2.1) := by
  have hsnd_ae := limitPoint_snd_eq_lebNNReal A hA x₀ hN_pos hN_top π hlim
  have hqm : ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ), ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0)) =
        ∫ p, rampExpProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0)) := by
    intro x q m
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
    let φ : LimitSpace d → ℝ := fun z ↦
      (∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0))) -
        ∫ p, rampExpProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))
    have hφ : Continuous φ :=
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (rampProdBCF x q m)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
      ((LocallyFiniteMeasure.continuous_integral (rampExpProdCc x q m)).comp
        (continuous_fst.comp continuous_snd))
    suffices hae0 : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 by
      filter_upwards [hae0] with z hz using sub_eq_zero.mp hz
    let supErr : ℕ → ℝ := fun n ↦
      sSup ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) ''
        Set.Icc 0 (T : ℝ))
    have herr_tend : Tendsto (fun k ↦ (T : ℝ) * supErr (N k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, supErr, mul_zero] using
        (tendsto_const_nhds (x := (T : ℝ))).mul
          ((tendsto_sup_abs_inv_mul_stepWeight_sub hT0).comp hN_top)
    refine ae_eq_zero_of_tendsto_integral_min_sq hlim hφ
      (tendsto_integral_feedback_min_sq_zero_of_bound A hA x₀ hN_pos π hφ herr_tend ?_)
    filter_upwards [(tendsto_timeNode_atTop.comp hN_top).eventually_ge_atTop (T : ℝ)] with k hk w
    let ind : ℝ → ℝ := fun s ↦
      if w ⟨min (timeIndex (timeNode (N k) - s) + 1) (N k),
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0
    have hm_ind : Measurable ind :=
      (measurable_from_nat (f := fun j : ℕ ↦
        if w ⟨min (j + 1) (N k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
          (1 : ℝ) else 0)).comp (measurable_timeIndex.comp (measurable_const.sub measurable_id))
    have hgamma :
        ∫ p, rampProdBCF x q m p ∂(gammaMeasure (N k) (hN_pos k) w : Measure (Fin d × ℝ≥0)) =
          ∫ s in (0 : ℝ)..(T : ℝ),
            ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) *
              (ind s * rampFun q m s.toNNReal) := by
      rw [gammaMeasure_def, integral_swap_compProd_rampProdBCF (hN_pos k) _ x q m hk]
      simp only [probVec_revDiracProb, ind]; rfl
    have hrev :
        ∫ p, rampExpProdCc x q m p ∂(revActionMeasure (N k) w : Measure (Fin d × ℝ≥0)) =
          ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-s) * (ind s * rampFun q m s.toNNReal) := by
      have hbd (p : Fin d × ℝ≥0) : |rampExpProdCc x q m p| ≤ 1 := by
        rw [rampExpProdCc_apply]
        have hexp1 : Real.exp (-(p.2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.2.2)
        have hnn : 0 ≤ Real.exp (-(p.2 : ℝ)) * rampFun q m p.2 :=
          mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m p.2)
        have hle : Real.exp (-(p.2 : ℝ)) * rampFun q m p.2 ≤ 1 :=
          (mul_le_mul hexp1 (rampFun_le_one q m p.2) (rampFun_nonneg q m p.2)
            zero_le_one).trans_eq (one_mul 1)
        by_cases hpx : p.1 = x <;> simp [hpx, abs_of_nonneg hnn, hle]
      rw [integral_revActionMeasure (N k) w (g := fun p ↦ rampExpProdCc x q m p)
        (rampExpProdCc x q m).continuous.measurable hbd]
      have hint (a b : ℝ) : IntervalIntegrable
          (fun s : ℝ ↦ ind s * (Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal))
          volume a b := by
        refine intervalIntegrable_of_bound_on (f := fun s : ℝ ↦
            ind s * (Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal))
          (hm_ind.mul (((Real.continuous_exp.comp
            (NNReal.continuous_coe.comp continuous_real_toNNReal).neg).mul
            ((continuous_rampFun q m).comp continuous_real_toNNReal)).measurable))
          (C := 1) fun s _ ↦ ?_
        have hexp1 : Real.exp (-(s.toNNReal : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.toNNReal.2)
        have hnn : 0 ≤ Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal :=
          mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m s.toNNReal)
        have hle : Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal ≤ 1 :=
          (mul_le_mul hexp1 (rampFun_le_one q m s.toNNReal) (rampFun_nonneg q m s.toNNReal)
            zero_le_one).trans_eq (one_mul 1)
        dsimp only [ind]
        split_ifs
        · rw [one_mul, abs_of_nonneg hnn]; exact hle
        · simp
      change ∫ s in (0 : ℝ)..timeNode (N k),
          ind s * (Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (T : ℝ))
        (hint (T : ℝ) (timeNode (N k)))]
      have htail : ∫ s in (T : ℝ)..timeNode (N k),
          ind s * (Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal) = 0 := by
        rw [intervalIntegral.integral_of_le (show (T : ℝ) ≤ timeNode (N k) from hk)]
        have h0 : ∀ s ∈ Set.Ioc (T : ℝ) (timeNode (N k)),
            ind s * (Real.exp (-(s.toNNReal : ℝ)) * rampFun q m s.toNNReal) = 0 := by
          intro s hs
          have hs0 : 0 ≤ s := hT0.trans hs.1.le
          have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s.toNNReal : ℝ) := by
            rw [Real.coe_toNNReal s hs0]; linarith [hs.1, hT_coe]
          rw [rampFun_eq_zero_of_ge q m hge, mul_zero, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
      rw [htail, add_zero]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT0] at hs
      rw [Real.coe_toNNReal s hs.1]; ring
    rw [controlledTuple_def]
    dsimp only [φ]
    rw [hgamma, hrev]
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) *
          (ind s * rampFun q m s.toNNReal)) volume 0 (T : ℝ) :=
      intervalIntegrable_of_bound_on (f := fun s : ℝ ↦
          ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) * (ind s * rampFun q m s.toNNReal))
        (((measurable_const.mul (measurable_stepWeight.comp
          (measurable_const.sub measurable_id)))).mul
          (hm_ind.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable))
        (C := (N k : ℝ)⁻¹ * stepWeight (timeNode (N k))) fun s hs ↦ by
        rw [Set.uIcc_of_le hT0] at hs
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (stepWeight_nonneg _))]
        have h1 : |ind s * rampFun q m s.toNNReal| ≤ 1 := by
          dsimp only [ind]; split_ifs
          · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
          · simp
        have hmono : stepWeight (timeNode (N k) - s) ≤ stepWeight (timeNode (N k)) := by
          rw [stepWeight_def, stepWeight_def]
          have := monotone_timeIndex (show timeNode (N k) - s ≤ timeNode (N k) by linarith [hs.1])
          gcongr
        exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (stepWeight_nonneg _)) h1).trans
          (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-s) * (ind s * rampFun q m s.toNNReal)) volume 0 (T : ℝ) :=
      intervalIntegrable_of_bound_on (f := fun s : ℝ ↦
          Real.exp (-s) * (ind s * rampFun q m s.toNNReal))
        ((Real.continuous_exp.comp continuous_neg).measurable.mul
          (hm_ind.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable))
        (C := 1) fun s hs ↦ by
        rw [Set.uIcc_of_le hT0] at hs
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        have h1 : |ind s * rampFun q m s.toNNReal| ≤ 1 := by
          dsimp only [ind]; split_ifs
          · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
          · simp
        exact (mul_le_mul hexp1 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.abs_integral_le_integral_abs hT0).trans
      ((intervalIntegral.integral_mono_on hT0 (hint1.sub hint2).abs intervalIntegrable_const
        fun s hs ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
    rw [← sub_mul, abs_mul]
    have h1 : |ind s * rampFun q m s.toNNReal| ≤ 1 := by
      dsimp only [ind]; split_ifs
      · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
      · simp
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
      (le_csSup (bddAbove_stepWeight_sub_exp (N k) (T : ℝ)) ⟨s, hs, rfl⟩)
  have hall : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure (Fin d × ℝ≥0)) =
        ∫ p, rampExpProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0)) :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ hqm x q m
  filter_upwards [hsnd_ae, hall] with z hsnd hz_all
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_prod_fin_eq_of_Iic_rat (fun _ _ ↦ measure_ne_top _ _) fun x q ↦ ?_
  have hlhs := tendsto_integral_rampProdBCF_prob z.2.2.1 x q
  have hrhs := tendsto_integral_rampExpProdCc z.2.1 hsnd x q
  rw [show (fun m ↦ ∫ p, rampProdBCF x q m p ∂(z.2.2.1 : Measure _)) =
      fun m ↦ ∫ p, rampExpProdCc x q m p ∂(z.2.1 : Measure _) from funext (hz_all x q)] at hlhs
  have hreal_eq := tendsto_nhds_unique hlhs hrhs
  have hcoe_q : ((q : ℚ≥0) : ℝ) = ((q : ℝ≥0) : ℝ) := rfl
  rw [hcoe_q, ← discountedControlMeasure_real_singleton_Iic
    (actionDisint z.2.1) (measurable_actionDisint z.2.1) x (q : ℝ≥0)] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Interval evaluation of the limiting discounted action measure: `P_star`-almost surely, for all
`x : Fin d` and `t : ℝ≥0`,
`z.2.2.1.real ({x} ×ˢ Set.Iic t) = ∫ s in 0..t, exp (-s) * probVec (actionDisint z.2.1 s) x`. -/
theorem limitPoint_gamma_real_singleton_Iic [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), ∀ (x : Fin d) (t : ℝ≥0),
      (z.2.2.1 : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * probVec (actionDisint z.2.1 s) x := by
  filter_upwards [limitPoint_gamma_eq_discountedControlMeasure A hA x₀ hN_pos hN_top π hlim] with
    z hz x t
  rw [hz, discountedControlMeasure_real_singleton_Iic]

/-- For any weak limit `P_star` of `feedbackTupleLaw` along `N : ℕ → ℕ` with `N k → ∞`,
`z.2.2.2.2 = discountedKernelMeasure A hA z.1` holds for `P_star`-almost every `z`. -/
theorem limitPoint_theta_eq_discountedKernelMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      z.2.2.2.2 = discountedKernelMeasure A hA z.1 := by
  have hqm : ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ), ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.2.2 : Measure (Fin d × ℝ≥0)) =
        ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ),
          (Real.exp (-s) * rampFun q m s.toNNReal) *
            probVec (kernelMap A hA (z.1 s.toNNReal)) x := by
    intro x q m
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
    let post : C(ProbabilityMeasure (Fin d), ℝ) :=
      ⟨fun ν ↦ probVec (kernelMap A hA ν) x,
        (continuous_probVec x).comp (continuous_kernelMap A hA)⟩
    let wt : ℝ → ℝ := fun s ↦ Real.exp (-s) * rampFun q m s.toNNReal
    have hwt_cont : Continuous wt :=
      (Real.continuous_exp.comp continuous_neg).mul
        ((continuous_rampFun q m).comp continuous_real_toNNReal)
    have hwt_bd : ∀ s : ℝ, 0 ≤ s → |wt s| ≤ 1 := fun s hs ↦ by
      dsimp only [wt]
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m s.toNNReal))]
      exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (rampFun_le_one q m s.toNNReal)
        (rampFun_nonneg q m s.toNNReal) zero_le_one).trans_eq (one_mul 1)
    let φ : LimitSpace d → ℝ := fun z ↦
      (∫ p, rampProdBCF x q m p ∂(z.2.2.2.2 : Measure (Fin d × ℝ≥0))) -
        ∫ s in (0 : ℝ)..(T : ℝ), wt s * post (z.1 s.toNNReal)
    have hφ : Continuous φ :=
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (rampProdBCF x q m)).comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).sub
      ((continuous_weightedPathIntegral hwt_cont zero_le_one hwt_bd T).comp continuous_fst)
    suffices hae0 : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 by
      filter_upwards [hae0] with z hz using sub_eq_zero.mp hz
    let supErr : ℕ → ℝ := fun n ↦
      sSup ((fun s : ℝ ↦ |(n : ℝ)⁻¹ * stepWeight (timeNode n - s) - Real.exp (-s)|) ''
        Set.Icc 0 (T : ℝ))
    have herr_tend : Tendsto
        (fun k ↦ (T : ℝ) * supErr (N k) +
          2 * (T : ℝ) * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (T : ℝ) * supErr (N k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, supErr, mul_zero] using
          (tendsto_const_nhds (x := (T : ℝ))).mul
            ((tendsto_sup_abs_inv_mul_stepWeight_sub hT0).comp hN_top)
      have h2 : Tendsto (fun k ↦ 2 * (T : ℝ) * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := 2 * (T : ℝ))).mul
            ((tendsto_inv_add_two_warmup_zero hT0).comp hN_top)
      simpa only [add_zero] using h1.add h2
    refine ae_eq_zero_of_tendsto_integral_min_sq hlim hφ
      (tendsto_integral_feedback_min_sq_zero_of_bound A hA x₀ hN_pos π hφ herr_tend ?_)
    filter_upwards [(tendsto_timeNode_atTop.comp hN_top).eventually_ge_atTop (T : ℝ)] with k hk w
    let kd : ℝ → ℝ := fun s ↦
      probVec (kernelMap A hA (discreteEmp w (min (timeIndex (timeNode (N k) - s)) (N k - 1)))) x
    have hm_kd : Measurable kd :=
      (measurable_from_nat (f := fun j : ℕ ↦
        probVec (kernelMap A hA (discreteEmp w (min j (N k - 1)))) x)).comp
        (measurable_timeIndex.comp (measurable_const.sub measurable_id))
    have htheta :
        ∫ p, rampProdBCF x q m p
            ∂(thetaMeasure A hA (N k) (hN_pos k) w : Measure (Fin d × ℝ≥0)) =
          ∫ s in (0 : ℝ)..(T : ℝ),
            ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) * (kd s * rampFun q m s.toNNReal) := by
      rw [thetaMeasure_def]
      exact integral_swap_compProd_rampProdBCF (hN_pos k) _ x q m hk
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) *
          (kd s * rampFun q m s.toNNReal)) volume 0 (T : ℝ) :=
      intervalIntegrable_of_bound_on (f := fun s : ℝ ↦
          ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) * (kd s * rampFun q m s.toNNReal))
        (((measurable_const.mul (measurable_stepWeight.comp
          (measurable_const.sub measurable_id)))).mul
          (hm_kd.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable))
        (C := (N k : ℝ)⁻¹ * stepWeight (timeNode (N k))) fun s hs ↦ by
        rw [Set.uIcc_of_le hT0] at hs
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (stepWeight_nonneg _))]
        have h1 : |kd s * rampFun q m s.toNNReal| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (probVec_nonneg _ _) (rampFun_nonneg q m s.toNNReal))]
          exact (mul_le_mul (probVec_le_one _ _) (rampFun_le_one q m s.toNNReal)
            (rampFun_nonneg q m s.toNNReal) zero_le_one).trans_eq (one_mul 1)
        have hmono : stepWeight (timeNode (N k) - s) ≤ stepWeight (timeNode (N k)) := by
          rw [stepWeight_def, stepWeight_def]
          have := monotone_timeIndex (show timeNode (N k) - s ≤ timeNode (N k) by linarith [hs.1])
          gcongr
        exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (stepWeight_nonneg _)) h1).trans
          (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ wt s * post (revInterpEmp w s.toNNReal)) volume 0 (T : ℝ) :=
      (hwt_cont.mul (post.continuous.comp
        ((revInterpEmp w).continuous.comp continuous_real_toNNReal))).intervalIntegrable 0 (T : ℝ)
    rw [controlledTuple_def]
    dsimp only [φ]
    rw [htheta, ← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.abs_integral_le_integral_abs hT0).trans ?_
    have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))),
        |((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) * (kd s * rampFun q m s.toNNReal) -
          wt s * post (revInterpEmp w s.toNNReal)| ≤
          supErr (N k) + 2 * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hdiff_nn : 0 ≤ timeNode (N k) - s := sub_nonneg.mpr (hs.2.trans hk)
      have hdiff_lt : timeNode (N k) - s < timeNode (N k) := by linarith [hs.1]
      have hm_lt : timeIndex (timeNode (N k) - s) < N k := by
        by_contra hnm; push Not at hnm
        exact hdiff_lt.not_ge
          ((strictMono_timeNode.monotone hnm).trans (timeNode_timeIndex_le hdiff_nn))
      have hmin_eq : min (timeIndex (timeNode (N k) - s)) (N k - 1) =
          timeIndex (timeNode (N k) - s) :=
        Nat.min_eq_left (Nat.le_pred_of_lt hm_lt)
      have hkd_eq : kd s =
          probVec (kernelMap A hA (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal)) x := by
        dsimp only [kd]
        rw [hmin_eq, timeFloor_def]
        have htn_eq : (timeNode (timeIndex (timeNode (N k) - s))).toNNReal =
            ⟨timeNode (timeIndex (timeNode (N k) - s)), timeNode_nonneg _⟩ :=
          NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg _))
        rw [htn_eq, interpEmp_timeNode w hm_lt.le]
      have hpost_eq : post (revInterpEmp w s.toNNReal) =
          probVec (kernelMap A hA (interpEmp w (timeNode (N k) - s).toNNReal)) x := by
        dsimp only [post, ContinuousMap.coe_mk]
        rw [revInterpEmp_apply, Real.coe_toNNReal s hs0]
      have hsplit :
          ((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s)) * (kd s * rampFun q m s.toNNReal) -
              wt s * post (revInterpEmp w s.toNNReal) =
            (((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s) - Real.exp (-s)) *
              (kd s * rampFun q m s.toNNReal)) +
            wt s * (kd s - post (revInterpEmp w s.toNNReal)) := by
        dsimp only [wt]; ring
      rw [hsplit]
      have hp1 :
          |((N k : ℝ)⁻¹ * stepWeight (timeNode (N k) - s) - Real.exp (-s)) *
              (kd s * rampFun q m s.toNNReal)| ≤ supErr (N k) := by
        rw [abs_mul]
        have h1 : |kd s * rampFun q m s.toNNReal| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg (probVec_nonneg _ _) (rampFun_nonneg q m s.toNNReal))]
          exact (mul_le_mul (probVec_le_one _ _) (rampFun_le_one q m s.toNNReal)
            (rampFun_nonneg q m s.toNNReal) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans
          (le_csSup (bddAbove_stepWeight_sub_exp (N k) (T : ℝ)) ⟨s, ⟨hs0, hs.2⟩, rfl⟩)
      have hp2 :
          |wt s * (kd s - post (revInterpEmp w s.toNNReal))| ≤
            2 * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
        rw [abs_mul]
        have hk_diff : |kd s - post (revInterpEmp w s.toNNReal)| ≤
            2 * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
          rw [hkd_eq, hpost_eq, abs_sub_comm]
          calc
            |probVec (kernelMap A hA (interpEmp w (timeNode (N k) - s).toNNReal)) x -
                probVec (kernelMap A hA (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal)) x|
                ≤ l1Dist (kernelMap A hA (interpEmp w (timeNode (N k) - s).toNNReal))
                    (kernelMap A hA (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal)) :=
                  abs_probVec_sub_le_l1Dist _ _ x
            _ ≤ l1Dist (interpEmp w (timeNode (N k) - s).toNNReal)
                  (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal) :=
                  l1Dist_kernelMap_le A hA _ _
            _ ≤ 2 * ((timeIndex (timeNode (N k) - s) + 2 : ℕ) : ℝ)⁻¹ :=
                  l1Dist_interpEmp_timeFloor_le w hdiff_nn
            _ ≤ 2 * ((warmupIndex (T : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
                  rw [warmupIndex_def]
                  have hidx := monotone_timeIndex
                    (show timeNode (N k) - (T : ℝ) ≤ timeNode (N k) - s by linarith [hs.2])
                  gcongr
        exact (mul_le_mul (hwt_bd s hs0) hk_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
    rw [intervalIntegral.integral_of_le hT0]
    refine (integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mp
      (hint1.sub hint2).abs) (integrableOn_const measure_Ioc_lt_top.ne) hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT0]
    linarith
  have hall : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ),
      ∫ p, rampProdBCF x q m p ∂(z.2.2.2.2 : Measure (Fin d × ℝ≥0)) =
        ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ),
          (Real.exp (-s) * rampFun q m s.toNNReal) *
            probVec (kernelMap A hA (z.1 s.toNNReal)) x :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ hqm x q m
  filter_upwards [hall] with z hz_all
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_prod_fin_eq_of_Iic_rat (fun _ _ ↦ measure_ne_top _ _) fun x q ↦ ?_
  have hlhs := tendsto_integral_rampProdBCF_prob z.2.2.2.2 x q
  have hrhs := tendsto_integral_exp_rampFun A hA z.1 x q
  rw [show (fun m ↦ ∫ p, rampProdBCF x q m p ∂(z.2.2.2.2 : Measure _)) =
      fun m ↦ ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ),
        (Real.exp (-s) * rampFun q m s.toNNReal) * probVec (kernelMap A hA (z.1 s.toNNReal)) x
      from funext (hz_all x q)] at hlhs
  have hreal_eq := tendsto_nhds_unique hlhs hrhs
  have hcoe_q : ((q : ℚ≥0) : ℝ) = ((q : ℝ≥0) : ℝ) := rfl
  rw [hcoe_q, ← discountedKernelMeasure_real_singleton_Iic A hA z.1 x (q : ℝ≥0)] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

/-- Interval evaluation of the limiting discounted kernel measure: `P_star`-almost surely, for all
`x : Fin d` and `t : ℝ≥0`,
`z.2.2.2.2.real ({x} ×ˢ Set.Iic t) = ∫ s in 0..t, exp (-s) * probVec (K(z.1 s.toNNReal)) x`. -/
theorem limitPoint_theta_real_singleton_Iic (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), ∀ (x : Fin d) (t : ℝ≥0),
      (z.2.2.2.2 : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
        ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * probVec (kernelMap A hA (z.1 s.toNNReal)) x := by
  filter_upwards [limitPoint_theta_eq_discountedKernelMeasure A hA x₀ hN_pos hN_top π hlim] with
    z hz x t
  rw [hz, discountedKernelMeasure_real_singleton_Iic]

/-- Simultaneous `P_star`-almost-sure characterization of all five coordinates
`(Ľ^*, Λ̌^*, γ^*, β^*, θ^*)` of any weak limit point of `feedbackTupleLaw`. -/
theorem limitPoint_char [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      (z.2.1 : Measure (Fin d × ℝ≥0)).snd = lebNNReal ∧
      SolvesControlEq (z.1 0) (actionDisint z.2.1) z.1 ∧
      z.2.2.1 = z.2.2.2.1 ∧
      z.2.2.1 = discountedControlMeasure (actionDisint z.2.1) (measurable_actionDisint z.2.1) ∧
      z.2.2.2.2 = discountedKernelMeasure A hA z.1 := by
  filter_upwards [limitPoint_snd_eq_lebNNReal A hA x₀ hN_pos hN_top π hlim,
      limitPoint_solvesControlEq A hA x₀ hN_pos hN_top π hlim,
      limitPoint_gamma_eq_beta A hA x₀ hN_pos hN_top π hlim,
      limitPoint_gamma_eq_discountedControlMeasure A hA x₀ hN_pos hN_top π hlim,
      limitPoint_theta_eq_discountedKernelMeasure A hA x₀ hN_pos hN_top π hlim] with
    z ha hb hc hd he
  exact ⟨ha, hb, hc, hd, he⟩

end LimitMeasures

/-! ### 2. Theorem 8: Laplace Principle Upper Bound -/

section LaplaceUpperBound

variable {d : ℕ}

/-- Laplace principle upper bound for the empirical measure of a linearly reinforced Markov chain on
`Fin d` driven by a strictly positive stochastic matrix `A`:
`inf_{m} (F(m) + I(m)) ≤ liminf_{n → ∞} -n⁻¹ log E[exp(-n F(L^{n+1}))]`. -/
theorem laplace_upper_bound [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (F : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    ((sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m) : ℝ) :
        EReal) ≤
      liminf (fun n : ℕ ↦
          ((-(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P) : ℝ) :
            EReal))
        atTop := by
  let S_obj : Set ℝ := Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m
  let I_inf : ℝ := sInf S_obj
  have hF_abs (m : ProbabilityMeasure (Fin d)) : |F m| ≤ ‖F‖ := by
    rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm m
  have hbdd_S : BddBelow S_obj := by
    refine ⟨-‖F‖, ?_⟩
    rintro _ ⟨m, rfl⟩
    have h1 := (abs_le.mp (hF_abs m)).1
    have h2 := rateFun_nonneg A hA m
    linarith
  have hI_le (m : ProbabilityMeasure (Fin d)) : I_inf ≤ F m + rateFun A hA m :=
    csInf_le hbdd_S ⟨m, rfl⟩
  let a : ℕ → ℝ := fun n ↦
    -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P)
  change (I_inf : EReal) ≤ liminf (fun n : ℕ ↦ (a n : EReal)) atTop
  by_contra hlt
  push Not at hlt
  -- Find `ε > 0` with `liminf a < (I_inf - ε : EReal)`.
  obtain ⟨z', hz', hlt'⟩ := EReal.exists_between_coe_real hlt
  have hz'_lt : z' < I_inf := EReal.coe_lt_coe_iff.mp hlt'
  obtain ⟨ε, hε_pos, hlim_lt⟩ :
      ∃ ε : ℝ, 0 < ε ∧ liminf (fun n : ℕ ↦ (a n : EReal)) atTop < ((I_inf - ε : ℝ) : EReal) :=
    ⟨I_inf - z', by linarith, by simpa only [sub_sub_cancel] using hz'⟩
  have hfreq1 : ∃ᶠ n : ℕ in atTop, (a n : EReal) < ((I_inf - ε : ℝ) : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ a n < I_inf - ε := by
    refine (hfreq1.and_eventually (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    exact ⟨hn1, EReal.coe_lt_coe_iff.mp hn_lt⟩
  obtain ⟨N, hN_mono, hN_spec⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hN_pos : ∀ k : ℕ, 1 ≤ N k := fun k ↦ (hN_spec k).1
  have hN_lt : ∀ k : ℕ, a (N k) < I_inf - ε := fun k ↦ (hN_spec k).2
  have hN_top : Tendsto N atTop atTop := hN_mono.tendsto_atTop
  -- Choose optimal feedback policy `π k` at each horizon `N k` via variational representation.
  have hex_pol (k : ℕ) := exists_isControlledChain_eq_neg_inv_log A hA x₀ (hN_pos k) hX F
  choose π _ hπ_cost using hex_pol
  -- Extract weakly convergent subsequence of `feedbackTupleLaw` via Prokhorov compactness.
  have hcomp := isCompact_closure_range_controlledTupleLaw A hA N hN_pos
    (fun k ↦ controlledPathLaw x₀ (N k) (π k))
    (fun k i w ↦ w i) (fun _ i ↦ measurable_pi_apply i)
    (fun k j w ↦ π k j (pathPrefix w j.1 j.2.le)) (fun _ _ ↦ measurable_of_countable _)
  have : TopologicalSpace.PseudoMetrizableSpace (LimitSpace d) := inferInstance
  have : TopologicalSpace.SeparableSpace (LimitSpace d) := inferInstance
  have : OpensMeasurableSpace (LimitSpace d) := inferInstance
  obtain ⟨P_star, -, φ, hφ_mono, hP_lim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  have hsub_pos : ∀ k : ℕ, 1 ≤ N (φ k) := fun k ↦ hN_pos (φ k)
  have hsub_top : Tendsto (N ∘ φ) atTop atTop := hN_top.comp hφ_mono.tendsto_atTop
  -- Lower semicontinuity test on the metrizable projection `(Ľ(0), β, θ)`.
  let C_shift : ℝ := ‖F‖ + |I_inf| + ε + 1
  have hF_shift_nn (m : ProbabilityMeasure (Fin d)) : 0 ≤ F m + C_shift := by
    have h1 := (abs_le.mp (hF_abs m)).1
    have h2 : 0 ≤ |I_inf| := abs_nonneg _
    dsimp only [C_shift]; linarith
  let Triple :=
    ProbabilityMeasure (Fin d) × ProbabilityMeasure (Fin d × ℝ≥0) ×
      ProbabilityMeasure (Fin d × ℝ≥0)
  let proj : LimitSpace d → Triple := fun z ↦ (z.1 0, z.2.2.2.1, z.2.2.2.2)
  have hproj_cont : Continuous proj :=
    ((continuous_eval_const (0 : ℝ≥0)).comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  let ψ : Triple → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (F t.1 + C_shift) +
      InformationTheory.klDiv (t.2.1 : Measure (Fin d × ℝ≥0)) (t.2.2 : Measure (Fin d × ℝ≥0))
  have hψ_lsc : LowerSemicontinuous ψ := by
    have h1 : LowerSemicontinuous (fun t : Triple ↦ ENNReal.ofReal (F t.1 + C_shift)) :=
      (ENNReal.continuous_ofReal.comp ((F.continuous.comp continuous_fst).add
        continuous_const)).lowerSemicontinuous
    have h2 : LowerSemicontinuous (fun t : Triple ↦
        InformationTheory.klDiv (t.2.1 : Measure (Fin d × ℝ≥0))
          (t.2.2 : Measure (Fin d × ℝ≥0))) :=
      TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp continuous_snd
    exact h1.add h2
  let _ : MetricSpace Triple := TopologicalSpace.metrizableSpaceMetric _
  have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ P_star hP_lim
    hproj_cont
  have hfatou_raw := TauCeti.le_liminf_lintegral_of_tendsto_probabilityMeasure hψ_lsc hmap_lim
  have hrew_map (ν : ProbabilityMeasure (LimitSpace d)) :
      ∫⁻ y, ψ y ∂(ν.map proj : Measure Triple) =
        ∫⁻ z, ψ (proj z) ∂(ν : Measure (LimitSpace d)) := by
    have : AEMeasurable proj (ν : Measure (LimitSpace d)) := hproj_cont.aemeasurable
    rw [ProbabilityMeasure.toMeasure_map]
    exact lintegral_map hψ_lsc.measurable hproj_cont.measurable
  simp_rw [hrew_map] at hfatou_raw
  -- Upper bound along the convergent subsequence `φ k`.
  have hseq_le (k : ℕ) :
      ∫⁻ z, ψ (proj z)
          ∂(feedbackTupleLaw A hA x₀ (hsub_pos k) (π (φ k)) : Measure (LimitSpace d)) ≤
        ENNReal.ofReal (I_inf - ε + C_shift) := by
    set n := N (φ k)
    have hn : 1 ≤ n := hsub_pos k
    let Q := controlledPathLaw x₀ n (π (φ k))
    have hProbQ : IsProbabilityMeasure Q := (isControlledChain_controlledPathLaw x₀ n (π (φ k))).1
    have hmeas_psi_proj : Measurable (fun z : LimitSpace d ↦ ψ (proj z)) :=
      hψ_lsc.measurable.comp hproj_cont.measurable
    rw [toMeasure_controlledTupleLaw,
      lintegral_map hmeas_psi_proj
        (measurable_controlledTuple A hA hn (fun i ↦ measurable_pi_apply i)
          (fun _ ↦ measurable_of_countable _))]
    have hpt (w : Fin (n + 1) → Fin d) :
        ψ (proj (controlledTuple A hA n hn (fun i v ↦ v i)
            (fun j v ↦ π (φ k) j (pathPrefix v j.1 j.2.le)) w)) =
          ENNReal.ofReal
            ((F (discreteEmp w n) + (n : ℝ)⁻¹ * ∑ j : Fin n,
              relEnt (π (φ k) j (pathPrefix w j.1 j.2.le)) (kernelMap A hA (discreteEmp w j.1))) +
              C_shift) := by
      rw [controlledTuple_def]
      dsimp only [ψ, proj]
      rw [revInterpEmp_zero, klDiv_betaMeasure_thetaMeasure A hA hn]
      have hrel_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
          relEnt (π (φ k) j (pathPrefix w j.1 j.2.le)) (kernelMap A hA (discreteEmp w j.1)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ relEnt_nonneg _ _)
      rw [← ENNReal.ofReal_add (hF_shift_nn _) hrel_nn]
      congr 1; ring
    rw [lintegral_congr hpt]
    have hnn_int : 0 ≤ᵐ[Q] fun w : Fin (n + 1) → Fin d ↦
        (F (discreteEmp w n) + (n : ℝ)⁻¹ * ∑ j : Fin n,
          relEnt (π (φ k) j (pathPrefix w j.1 j.2.le)) (kernelMap A hA (discreteEmp w j.1))) +
          C_shift :=
      Eventually.of_forall fun w ↦ by
        simp only [Pi.zero_apply]
        have h1 := hF_shift_nn (discreteEmp w n)
        have h2 : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
            relEnt (π (φ k) j (pathPrefix w j.1 j.2.le)) (kernelMap A hA (discreteEmp w j.1)) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ relEnt_nonneg _ _)
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite hnn_int,
      integral_add Integrable.of_finite (integrable_const C_shift),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← controlledCost_eq_discreteEmp, hπ_cost (φ k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hN_lt (φ k)])
  have hliminf_le :
      liminf (fun k ↦ ∫⁻ z, ψ (proj z)
        ∂(feedbackTupleLaw A hA x₀ (hsub_pos k) (π (φ k)) : Measure (LimitSpace d))) atTop ≤
        ENNReal.ofReal (I_inf - ε + C_shift) :=
    Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ by
      obtain ⟨k, hk1, hk2⟩ := (hb.and (Eventually.of_forall hseq_le)).exists
      exact hk1.trans hk2
  -- Lower bound at `P_star` via Lemma 7 (`limitPoint_char`) and KL chain rule.
  have hchar := limitPoint_char A hA x₀ hsub_pos hsub_top (fun k ↦ π (φ k)) hP_lim
  have hae_ge : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ENNReal.ofReal (I_inf + C_shift) ≤ ψ (proj z) := by
    filter_upwards [hchar] with z ⟨_, hsol, hgb, hgd, hth⟩
    dsimp only [ψ, proj]
    rw [← hgb, hgd, hth,
      klDiv_discountedControlMeasure_discountedKernelMeasure A hA (measurable_actionDisint z.2.1)
        z.1,
      ← ENNReal.ofReal_add (hF_shift_nn (z.1 0)) (controlCost_nonneg A hA _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrate := rateFun_le_controlCost A hA hsol
    have hinf := hI_le (z.1 0)
    linarith
  have hstar_ge :
      ENNReal.ofReal (I_inf + C_shift) ≤ ∫⁻ z, ψ (proj z) ∂(P_star : Measure (LimitSpace d)) := by
    calc
      ENNReal.ofReal (I_inf + C_shift)
          = ∫⁻ _ : LimitSpace d, ENNReal.ofReal (I_inf + C_shift)
              ∂(P_star : Measure (LimitSpace d)) := by simp
      _ ≤ ∫⁻ z, ψ (proj z) ∂(P_star : Measure (LimitSpace d)) := lintegral_mono_ae hae_ge
  have hcontra : ENNReal.ofReal (I_inf + C_shift) ≤ ENNReal.ofReal (I_inf - ε + C_shift) :=
    (hstar_ge.trans hfatou_raw).trans hliminf_le
  have hpos_rhs : 0 ≤ I_inf - ε + C_shift := by
    have : -|I_inf| ≤ I_inf := neg_abs_le I_inf
    dsimp only [C_shift]; linarith [norm_nonneg F]
  have hreal_contra : I_inf + C_shift ≤ I_inf - ε + C_shift :=
    (ENNReal.ofReal_le_ofReal_iff hpos_rhs).mp hcontra
  linarith

end LaplaceUpperBound

end Papers.arxiv_2205_09291
