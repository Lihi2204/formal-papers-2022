module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.Initialization
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Multi-Client Bernoulli Mask Measure and Mixing Coefficient Moments (`AsyncDrop`)

This module formalizes under standard Lean axioms the i.i.d. multi-client Bernoulli$(\xi)$
dropout mask distribution `stepMaskMeasure`, column-wise independence, the exact expectations and
variances of the active-filter indicators $N_{r,t}^\perp$ and mixing coefficients
$\nu_{r,r',t}$ (Appendix D.4 of arXiv:2210.16105 (v1)), and a high-probability per-row Gaussian
initialization norm bound via Laurent–Massart.

## Main declarations

* `Papers.arxiv_2210_16105.stepMaskMeasure`: independent Bernoulli$(\xi)$ mask measure on
  $\{0, 1\}^{S \times m}$, together with column independence and a.e. binary support.
* `Papers.arxiv_2210_16105.integral_filterActiveInd`,
  `Papers.arxiv_2210_16105.integral_mixingCoeff_self`, and
  `Papers.arxiv_2210_16105.integral_mixingCoeff_of_ne`: exact expectations
  $\mathbb{E}[N_{r,t}^\perp] = \theta$ and $\mathbb{E}[\nu_{r, r', t}] = \xi \theta$ ($r' \ne r$).
* `Papers.arxiv_2210_16105.centeredMix`, `Papers.arxiv_2210_16105.surrogateMixVarBound`,
  `Papers.arxiv_2210_16105.integral_centeredMix_mul_of_ne`,
  `Papers.arxiv_2210_16105.integral_sq_centeredMix_of_ne_eq`, and
  `Papers.arxiv_2210_16105.integral_sq_centeredMix_of_ne_le`: covariance orthogonality and
  exact binomial variance of $N_{r,t}^\perp (\nu_{r,r',t} - \xi)$, bounded by
  $\min\{\xi(1-\xi)\theta,\, 2(1-\xi)/(S+1)\}$.
* `Papers.arxiv_2210_16105.prob_forall_norm_sq_filter_le`: Laurent–Massart per-row initialization
  bound $\forall r,\ \|\mathbf{w}_{0,r}\|_2^2 \le 2\kappa^2(d + 2t)$ with probability
  $\ge 1 - m e^{-t}$.

## Source correspondence

* Appendix D.4 (`AsyncDrop.tex`, lines 1263–1294): Bernoulli mask expectations, cross-column
  orthogonality, and mixing coefficient variance.

## Formalization Notes

* Appendix D.4 (`AsyncDrop.tex`, lines 1289–1292, 1309): the conditional variance
  $\mathrm{Var}(\nu_{r,r',t} \mid N_{r,t}^\perp = 1)$ equals
  $\xi(1-\xi)\mathbb{E}[N_{r,t}^{-1} \mid N_{r,t}^\perp = 1]$ rather than $(\theta - \xi^2)/S$
  (which can be either an overestimate or an underestimate depending on $S$ and $\xi$); we prove
  the exact binomial formula and the universal upper bound $2(1-\xi)/(S+1)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators unitInterval

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Multi-Client Bernoulli Dropout Mask Measure and Column Independence -/

/-- Single-filter Bernoulli$(\xi)$ mask measure across $S$ clients. -/
def colMaskMeasure (S : ℕ) (ξ : I) : Measure (Fin S → ℝ) :=
  Measure.pi fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ)

theorem colMaskMeasure_def (S : ℕ) (ξ : I) :
    colMaskMeasure S ξ = Measure.pi fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ) := rfl

instance isProbabilityMeasure_colMaskMeasure (S : ℕ) (ξ : I) :
    IsProbabilityMeasure (colMaskMeasure S ξ) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Multi-client i.i.d. Bernoulli$(\xi)$ dropout mask measure $\mathbb{P}_{\mathbf{M}}$ on
$S \times m$ real mask matrices $\mathbf{M} \in \{0, 1\}^{S \times m}$. -/
def stepMaskMeasure (S m : ℕ) (ξ : I) : Measure (Fin S → Fin m → ℝ) :=
  (Measure.pi fun _ : Fin m ↦ colMaskMeasure S ξ).map (fun (C : Fin m → Fin S → ℝ) s r ↦ C r s)

theorem stepMaskMeasure_def (S m : ℕ) (ξ : I) :
    stepMaskMeasure S m ξ =
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ)).map
        (fun (C : Fin m → Fin S → ℝ) s r ↦ C r s) := by
  simp only [stepMaskMeasure, colMaskMeasure_def]

private lemma measurable_colToMat (S m : ℕ) :
    Measurable (fun (C : Fin m → Fin S → ℝ) (s : Fin S) (r : Fin m) ↦ C r s) :=
  measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply s).comp (measurable_pi_apply r)

private lemma measurable_colEval {S m : ℕ} (r : Fin m) :
    Measurable (fun (M : Fin S → Fin m → ℝ) (s : Fin S) ↦ M s r) :=
  measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply r).comp (measurable_pi_apply s)

lemma measurable_maskEntry {S m : ℕ} (s : Fin S) (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ M s r) :=
  (measurable_pi_apply r).comp (measurable_pi_apply s)

instance isProbabilityMeasure_stepMaskMeasure (S m : ℕ) (ξ : I) :
    IsProbabilityMeasure (stepMaskMeasure S m ξ) := by
  rw [stepMaskMeasure]
  exact MeasureTheory.instIsProbabilityMeasureMap

theorem hasLaw_col_stepMaskMeasure (S m : ℕ) (ξ : I) (r : Fin m) :
    HasLaw (fun (M : Fin S → Fin m → ℝ) (s : Fin S) ↦ M s r) (colMaskMeasure S ξ)
      (stepMaskMeasure S m ξ) := by
  refine ⟨(measurable_colEval r).aemeasurable, ?_⟩
  rw [stepMaskMeasure, Measure.map_map (measurable_colEval r) (measurable_colToMat S m)]
  exact (measurePreserving_eval (fun _ : Fin m ↦ colMaskMeasure S ξ) r).map_eq

theorem hasLaw_eval_stepMaskMeasure (S m : ℕ) (ξ : I) (s : Fin S) (r : Fin m) :
    HasLaw (fun M : Fin S → Fin m → ℝ ↦ M s r) Ber((1 : ℝ), 0, ξ) (stepMaskMeasure S m ξ) := by
  have hev : HasLaw (fun v : Fin S → ℝ ↦ v s) Ber((1 : ℝ), 0, ξ) (colMaskMeasure S ξ) :=
    ⟨(measurable_pi_apply s).aemeasurable,
      (measurePreserving_eval (fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ)) s).map_eq⟩
  exact hev.comp (hasLaw_col_stepMaskMeasure S m ξ r)

theorem iIndepFun_cols_stepMaskMeasure (S m : ℕ) (ξ : I) :
    iIndepFun (fun r (M : Fin S → Fin m → ℝ) s ↦ M s r) (stepMaskMeasure S m ξ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun r ↦ (measurable_colEval r).aemeasurable)]
  have hm_cols : Measurable (fun (M : Fin S → Fin m → ℝ) (r : Fin m) (s : Fin S) ↦ M s r) :=
    measurable_pi_iff.mpr fun r ↦ measurable_colEval r
  rw [stepMaskMeasure, Measure.map_map hm_cols (measurable_colToMat S m)]
  simp only [Function.comp_def]
  rw [show (fun (C : Fin m → Fin S → ℝ) r s ↦ C r s) = id from rfl, Measure.map_id]
  refine congrArg Measure.pi (funext fun r ↦ ?_)
  exact ((hasLaw_col_stepMaskMeasure S m ξ r).map_eq).symm

theorem iIndepFun_col_eval_stepMaskMeasure (S m : ℕ) (ξ : I) (r : Fin m) :
    iIndepFun (fun s (M : Fin S → Fin m → ℝ) ↦ M s r) (stepMaskMeasure S m ξ) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (f := fun s (M : Fin S → Fin m → ℝ) ↦ M s r)
    fun s ↦ (measurable_maskEntry s r).aemeasurable]
  change Measure.map (fun M s ↦ M s r) (stepMaskMeasure S m ξ) =
    Measure.pi fun s ↦ Measure.map (fun M ↦ M s r) (stepMaskMeasure S m ξ)
  rw [(hasLaw_col_stepMaskMeasure S m ξ r).map_eq, colMaskMeasure]
  refine congrArg Measure.pi (funext fun s ↦ ?_)
  exact ((hasLaw_eval_stepMaskMeasure S m ξ s r).map_eq).symm

theorem ae_isBinaryMask_stepMaskMeasure (S m : ℕ) (ξ : I) :
    ∀ᵐ M ∂(stepMaskMeasure S m ξ), IsBinaryMask M := by
  have hae : ∀ (q : Fin S × Fin m),
      ∀ᵐ M ∂(stepMaskMeasure S m ξ), M q.1 q.2 = 0 ∨ M q.1 q.2 = 1 := by
    intro q
    have hlaw := hasLaw_eval_stepMaskMeasure S m ξ q.1 q.2
    have hmeas : MeasurableSet ({0, 1} : Set ℝ) := by measurability
    have he1 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ) = 1 := by
      rw [bernoulliMeasure_apply ξ hmeas]; simp
    have hae_ber : ∀ᵐ x ∂Ber((1 : ℝ), 0, ξ), x = 0 ∨ x = 1 := by
      have h0 : Ber((1 : ℝ), 0, ξ) ({0, 1} : Set ℝ)ᶜ = 0 := by
        rw [measure_compl hmeas (measure_ne_top _ _), measure_univ, he1, tsub_self]
      rw [ae_iff]
      convert h0 using 2
      ext x
      simp [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hiff := hlaw.ae_iff (p := fun x : ℝ ↦ x = 0 ∨ x = 1) (by measurability)
    exact hiff.mpr hae_ber
  simp_rw [isBinaryMask_iff]
  simpa [Prod.forall] using ae_all_iff.mpr hae

lemma measurable_filterCount {S m : ℕ} (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ filterCount M r) := by
  simp only [filterCount_def]
  exact Finset.measurable_sum Finset.univ fun s _ ↦ measurable_maskEntry s r

lemma measurable_filterNormalizer {S m : ℕ} (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ filterNormalizer M r) := by
  simp only [filterNormalizer_def]
  exact (measurable_filterCount r).max measurable_const

lemma measurable_filterActiveInd {S m : ℕ} (r : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) := by
  simp only [filterActiveInd_def]
  exact (measurable_filterCount r).min measurable_const

lemma measurable_mixingCoeff {S m : ℕ} (r r' : Fin m) :
    Measurable (fun M : Fin S → Fin m → ℝ ↦ mixingCoeff M r r') := by
  simp only [mixingCoeff_def]
  exact ((measurable_filterActiveInd r).div (measurable_filterNormalizer r)).mul
    (Finset.measurable_sum Finset.univ fun s _ ↦
      (measurable_maskEntry s r).mul (measurable_maskEntry s r'))

lemma abs_mixingCoeff_le_one_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r r' : Fin m) : |mixingCoeff M r r'| ≤ 1 := by
  rw [mixingCoeff_def]
  have h0 : 0 ≤ (filterActiveInd M r / filterNormalizer M r) * ∑ s : Fin S, M s r * M s r' :=
    mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
      (filterNormalizer_pos M r).le) (Finset.sum_nonneg fun s _ ↦
        mul_nonneg (hM.nonneg s r) (hM.nonneg s r'))
  rw [abs_of_nonneg h0]
  have hsum_le : ∑ s : Fin S, M s r * M s r' ≤ filterCount M r := by
    rw [filterCount_def]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right (hM.nonneg s r) (hM.le_one s r')
  calc
    (filterActiveInd M r / filterNormalizer M r) * ∑ s : Fin S, M s r * M s r'
      ≤ (filterActiveInd M r / filterNormalizer M r) * filterCount M r :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
          (filterNormalizer_pos M r).le)
    _ = filterActiveInd M r := filterActiveInd_div_filterNormalizer_mul_filterCount hM r
    _ ≤ 1 := filterActiveInd_le_one M r

/-! ### Part 2: Exact Expectations, Cross-Orthogonality, and Mixing Variance -/

theorem filterActiveInd_eq_one_sub_prod_of_isBinaryMask {S m : ℕ} {M : Fin S → Fin m → ℝ}
    (hM : IsBinaryMask M) (r : Fin m) :
    filterActiveInd M r = 1 - ∏ s : Fin S, (1 - M s r) := by
  by_cases hzero : ∀ s : Fin S, M s r = 0
  · have hcnt : filterCount M r = 0 := by
      rw [filterCount_def]
      exact Finset.sum_eq_zero fun s _ ↦ hzero s
    rw [filterActiveInd_def, hcnt, min_eq_left zero_le_one]
    have hprod : ∏ s : Fin S, (1 - M s r) = 1 :=
      Finset.prod_eq_one fun s _ ↦ by rw [hzero s, sub_zero]
    rw [hprod, sub_self]
  · push Not at hzero
    rcases hzero with ⟨s₀, hs₀⟩
    have hs1 : M s₀ r = 1 := (hM s₀ r).resolve_left hs₀
    have hge1 : 1 ≤ filterCount M r := by
      rw [filterCount_def]
      calc
        (1 : ℝ) = M s₀ r := hs1.symm
        _ ≤ ∑ s : Fin S, M s r :=
          Finset.single_le_sum (fun s _ ↦ hM.nonneg s r) (Finset.mem_univ s₀)
    rw [filterActiveInd_def, min_eq_right hge1]
    have hprod : ∏ s : Fin S, (1 - M s r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s₀) (by rw [hs1, sub_self])
    rw [hprod, sub_zero]

/-- Exact active-filter expectation:
$\mathbb{E}_{\mathbf{M}}[N_{r,t}^\perp] = \theta = 1 - (1 - \xi)^S$. -/
theorem integral_filterActiveInd (S m : ℕ) (ξ : I) (r : Fin m) :
    ∫ M, filterActiveInd M r ∂(stepMaskMeasure S m ξ) = activeProb (ξ : ℝ) S := by
  set μ := stepMaskMeasure S m ξ
  have hae : (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r) =ᵐ[μ]
      fun M ↦ 1 - ∏ s : Fin S, (1 - M s r) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact filterActiveInd_eq_one_sub_prod_of_isBinaryMask hM r
  rw [integral_congr_ae hae]
  have hind : iIndepFun (fun s (M : Fin S → Fin m → ℝ) ↦ 1 - M s r) μ :=
    (iIndepFun_col_eval_stepMaskMeasure S m ξ r).comp (fun _ x ↦ 1 - x)
      fun _ ↦ measurable_const.sub measurable_id
  have hmeas_s : ∀ s : Fin S, AEStronglyMeasurable (fun M : Fin S → Fin m → ℝ ↦ 1 - M s r) μ :=
    fun s ↦ (measurable_const.sub (measurable_maskEntry s r)).aestronglyMeasurable
  have hprod_int : Integrable (fun M : Fin S → Fin m → ℝ ↦ ∏ s : Fin S, (1 - M s r)) μ := by
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun s _ ↦ hmeas_s s) 1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (hM.le_one s r))]
    exact Finset.prod_le_one₀ (fun s _ ↦ sub_nonneg.mpr (hM.le_one s r)) fun s _ ↦
      sub_le_self 1 (hM.nonneg s r)
  rw [integral_sub (integrable_const 1) hprod_int, integral_const, smul_eq_mul, probReal_univ,
    one_mul, hind.integral_fun_prod_eq_prod_integral hmeas_s]
  have heach : ∀ s : Fin S, μ[fun M : Fin S → Fin m → ℝ ↦ 1 - M s r] = 1 - (ξ : ℝ) := by
    intro s
    have hlaw := hasLaw_eval_stepMaskMeasure S m ξ s r
    have hi_M : Integrable (fun M : Fin S → Fin m → ℝ ↦ M s r) μ :=
      hlaw.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ξ id)
    rw [show μ[fun M : Fin S → Fin m → ℝ ↦ 1 - M s r] = ∫ M, (1 - M s r) ∂μ from rfl,
      integral_sub (integrable_const 1) hi_M, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hlaw.integral_eq, integral_id_bernoulliMeasure]
  simp_rw [heach]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, activeProb_def]

theorem integral_mixingCoeff_self (S m : ℕ) (ξ : I) (r : Fin m) :
    ∫ M, mixingCoeff M r r ∂(stepMaskMeasure S m ξ) = activeProb (ξ : ℝ) S := by
  have hae : (fun M : Fin S → Fin m → ℝ ↦ mixingCoeff M r r) =ᵐ[stepMaskMeasure S m ξ]
      fun M ↦ filterActiveInd M r := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    exact mixingCoeff_self_of_isBinaryMask hM r
  rw [integral_congr_ae hae, integral_filterActiveInd]

theorem integral_mixingCoeff_of_ne (S m : ℕ) (ξ : I) {r r' : Fin m} (hrr' : r ≠ r') :
    ∫ M, mixingCoeff M r r' ∂(stepMaskMeasure S m ξ) = (ξ : ℝ) * activeProb (ξ : ℝ) S := by
  set μ := stepMaskMeasure S m ξ
  let w : Fin S → (Fin S → Fin m → ℝ) → ℝ :=
    fun s M ↦ (filterActiveInd M r / filterNormalizer M r) * M s r
  have hexpand : ∀ M : Fin S → Fin m → ℝ,
      mixingCoeff M r r' = ∑ s : Fin S, w s M * M s r' := fun M ↦ by
    simp only [mixingCoeff_def, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hw_meas : ∀ s : Fin S, Measurable (w s) := fun s ↦
    ((measurable_filterActiveInd r).div (measurable_filterNormalizer r)).mul
      (measurable_maskEntry s r)
  have hr'_meas : ∀ s : Fin S, Measurable (fun M : Fin S → Fin m → ℝ ↦ M s r') := fun s ↦
    measurable_maskEntry s r'
  have hint_prod : ∀ s : Fin S, Integrable (fun M : Fin S → Fin m → ℝ ↦ w s M * M s r') μ :=
    fun s ↦ by
      refine Integrable.of_bound ((hw_meas s).mul (hr'_meas s)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      have h0 : 0 ≤ w s M * M s r' :=
        mul_nonneg (mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
          (filterNormalizer_pos M r).le) (hM.nonneg s r)) (hM.nonneg s r')
      rw [Real.norm_of_nonneg h0]
      have hw1 : w s M ≤ 1 :=
        (mul_le_of_le_one_left (hM.nonneg s r) ((div_le_one (filterNormalizer_pos M r)).mpr
          ((filterActiveInd_le_one M r).trans (one_le_filterNormalizer M r)))).trans
          (hM.le_one s r)
      exact (mul_le_of_le_one_left (hM.nonneg s r') hw1).trans (hM.le_one s r')
  have hcol_indep : (fun (M : Fin S → Fin m → ℝ) s ↦ M s r) ⟂ᵢ[μ]
      fun M s ↦ M s r' := (iIndepFun_cols_stepMaskMeasure S m ξ).indepFun hrr'
  have heach : ∀ s : Fin S,
      ∫ M, w s M * M s r' ∂μ = (∫ M, w s M ∂μ) * (ξ : ℝ) := fun s ↦ by
    have hws_col : w s = (fun (v : Fin S → ℝ) ↦
          (min (∑ k : Fin S, v k) 1 / max (∑ k : Fin S, v k) 1) * v s) ∘
        fun (M : Fin S → Fin m → ℝ) k ↦ M k r := by
      funext M; simp [w, filterActiveInd_def, filterNormalizer_def, filterCount_def]
    have hrs_col : (fun (M : Fin S → Fin m → ℝ) ↦ M s r') =
        (fun v : Fin S → ℝ ↦ v s) ∘ fun M k ↦ M k r' := rfl
    have hm1 : Measurable (fun v : Fin S → ℝ ↦
        (min (∑ k : Fin S, v k) 1 / max (∑ k : Fin S, v k) 1) * v s) := by
      refine ((Measurable.min ?_ measurable_const).div
        (Measurable.max ?_ measurable_const)).mul (measurable_pi_apply s)
      · exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
      · exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
    have hind_s : (w s) ⟂ᵢ[μ] (fun M : Fin S → Fin m → ℝ ↦ M s r') := by
      rw [hws_col, hrs_col]
      exact hcol_indep.comp hm1 (measurable_pi_apply s)
    rw [hind_s.integral_fun_mul_eq_mul_integral (hw_meas s).aestronglyMeasurable
      (hr'_meas s).aestronglyMeasurable]
    congr 1
    rw [show μ[fun M : Fin S → Fin m → ℝ ↦ M s r'] = ∫ M, M s r' ∂μ from rfl,
      (hasLaw_eval_stepMaskMeasure S m ξ s r').integral_eq, integral_id_bernoulliMeasure]
  have hsum_w : (fun M : Fin S → Fin m → ℝ ↦ ∑ s : Fin S, w s M) =ᵐ[μ]
      fun M ↦ filterActiveInd M r := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    have heq : ∑ s : Fin S, w s M =
        (filterActiveInd M r / filterNormalizer M r) * filterCount M r := by
      simp only [w, filterCount_def, Finset.mul_sum]
    rw [heq, filterActiveInd_div_filterNormalizer_mul_filterCount hM r]
  have hint_w : ∀ s : Fin S, Integrable (w s) μ := fun s ↦ by
    refine Integrable.of_bound (hw_meas s).aestronglyMeasurable 1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
      (filterNormalizer_pos M r).le) (hM.nonneg s r))]
    exact (mul_le_of_le_one_left (hM.nonneg s r) ((div_le_one (filterNormalizer_pos M r)).mpr
      ((filterActiveInd_le_one M r).trans (one_le_filterNormalizer M r)))).trans
      (hM.le_one s r)
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint_prod s]
  simp_rw [heach]
  rw [← Finset.sum_mul, ← integral_finsetSum Finset.univ fun s _ ↦ hint_w s,
    integral_congr_ae hsum_w, integral_filterActiveInd, mul_comm]

/-- Centered mixing deviation $N_{r,t}^\perp (\nu_{r, r', t} - \xi)$ weighted by the active-filter
indicator $N_{r,t}^\perp$. -/
def centeredMix {S m : ℕ} (ξ : ℝ) (r r' : Fin m) (M : Fin S → Fin m → ℝ) : ℝ :=
  filterActiveInd M r * (mixingCoeff M r r' - ξ)

theorem centeredMix_def {S m : ℕ} (ξ : ℝ) (r r' : Fin m) (M : Fin S → Fin m → ℝ) :
    centeredMix ξ r r' M = filterActiveInd M r * (mixingCoeff M r r' - ξ) := rfl

lemma measurable_centeredMix {S m : ℕ} (ξ : ℝ) (r r' : Fin m) :
    Measurable (centeredMix (S := S) ξ r r') :=
  (measurable_filterActiveInd r).mul ((measurable_mixingCoeff r r').sub_const ξ)

lemma abs_centeredMix_le_of_isBinaryMask {S m : ℕ} {ξ : ℝ} (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1)
    {M : Fin S → Fin m → ℝ} (hM : IsBinaryMask M) (r r' : Fin m) :
    |centeredMix ξ r r' M| ≤ 1 := by
  rw [centeredMix_def, abs_mul]
  have h1 : |filterActiveInd M r| ≤ 1 := by
    rw [abs_of_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)]
    exact filterActiveInd_le_one M r
  have h2 : |mixingCoeff M r r' - ξ| ≤ 1 := by
    have hm0 : 0 ≤ mixingCoeff M r r' := by
      rw [mixingCoeff_def]
      exact mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
        (filterNormalizer_pos M r).le) (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (hM.nonneg s r) (hM.nonneg s r'))
    have hm1 : mixingCoeff M r r' ≤ 1 :=
      (le_abs_self _).trans (abs_mixingCoeff_le_one_of_isBinaryMask hM r r')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2

/-- Cross-covariance orthogonality of centered mixing coefficients: for any distinct $r' \ne r''$,
$\mathbb{E}_{\mathbf{M}}[N_{r,t}^\perp (\nu_{r,r',t} - \xi)(\nu_{r,r'',t} - \xi)] = 0$. -/
theorem integral_centeredMix_mul_of_ne (S m : ℕ) (ξ : I) (r : Fin m) {r' r'' : Fin m}
    (hrr : r' ≠ r'') :
    ∫ M, centeredMix (S := S) (ξ : ℝ) r r' M * centeredMix (ξ : ℝ) r r'' M
        ∂(stepMaskMeasure S m ξ) = 0 := by
  set μ := stepMaskMeasure S m ξ
  have hsymm : ∀ a b : Fin m, a ≠ b → b ≠ r →
      ∫ M, centeredMix (S := S) (ξ : ℝ) r a M * centeredMix (ξ : ℝ) r b M ∂μ = 0 := by
    intro a b hab hbr
    let T : Finset (Fin m) := {r, a}
    have hbT : b ∉ T := by simp [T, hbr, hab.symm]
    have hdisj : Disjoint T {b} := Finset.disjoint_singleton_right.mpr hbT
    have hind_sets := (iIndepFun_cols_stepMaskMeasure S m ξ).indepFun_finset T {b} hdisj
      fun q ↦ measurable_colEval q
    let w : Fin S → (Fin S → Fin m → ℝ) → ℝ :=
      fun s M ↦ (filterActiveInd M r / filterNormalizer M r) * M s r
    have hae : (fun M : Fin S → Fin m → ℝ ↦
          centeredMix (ξ : ℝ) r a M * centeredMix (ξ : ℝ) r b M) =ᵐ[μ]
        fun M ↦ ∑ s : Fin S, (centeredMix (ξ : ℝ) r a M * w s M) * (M s b - (ξ : ℝ)) := by
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      have hcb : centeredMix (ξ : ℝ) r b M = ∑ s : Fin S, w s M * (M s b - (ξ : ℝ)) := by
        have hws : ∑ s : Fin S, w s M = filterActiveInd M r := by
          have : ∑ s : Fin S, w s M =
              (filterActiveInd M r / filterNormalizer M r) * filterCount M r := by
            simp only [w, filterCount_def, Finset.mul_sum]
          rw [this, filterActiveInd_div_filterNormalizer_mul_filterCount hM r]
        have hmul : filterActiveInd M r * mixingCoeff M r b = mixingCoeff M r b := by
          rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
          · rw [mixingCoeff_eq_zero_of_filterActiveInd_eq_zero M b h0, h0, mul_zero]
          · rw [h1, one_mul]
        calc
          centeredMix (ξ : ℝ) r b M
            = filterActiveInd M r * mixingCoeff M r b - filterActiveInd M r * (ξ : ℝ) := by
                rw [centeredMix_def, mul_sub]
          _ = mixingCoeff M r b - filterActiveInd M r * (ξ : ℝ) := by rw [hmul]
          _ = (∑ s : Fin S, w s M * M s b) - (∑ s : Fin S, w s M) * (ξ : ℝ) := by
                rw [hws, mixingCoeff_def]
                congr 1
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
          _ = ∑ s : Fin S, w s M * (M s b - (ξ : ℝ)) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hcb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [integral_congr_ae hae]
    have hint_s : ∀ s : Fin S, Integrable (fun M : Fin S → Fin m → ℝ ↦
        (centeredMix (ξ : ℝ) r a M * w s M) * (M s b - (ξ : ℝ))) μ := by
      intro s
      have hm_s : Measurable (fun M : Fin S → Fin m → ℝ ↦
          (centeredMix (ξ : ℝ) r a M * w s M) * (M s b - (ξ : ℝ))) :=
        ((measurable_centeredMix _ r a).mul (((measurable_filterActiveInd r).div
          (measurable_filterNormalizer r)).mul (measurable_maskEntry s r))).mul
          ((measurable_maskEntry s b).sub_const _)
      refine Integrable.of_bound hm_s.aestronglyMeasurable 1 ?_
      filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
      have hc1 := abs_centeredMix_le_of_isBinaryMask ξ.2.1 ξ.2.2 hM r a
      have hw1 : |w s M| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
          (filterNormalizer_pos M r).le) (hM.nonneg s r))]
        exact (mul_le_of_le_one_left (hM.nonneg s r) ((div_le_one (filterNormalizer_pos M r)).mpr
          ((filterActiveInd_le_one M r).trans (one_le_filterNormalizer M r)))).trans
          (hM.le_one s r)
      have hb1 : |M s b - (ξ : ℝ)| ≤ 1 := by
        rcases hM s b with h0 | h1 <;> rw [abs_le] <;> constructor <;> linarith [ξ.2.1, ξ.2.2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) hc1).trans hw1)).trans hb1
    rw [integral_finsetSum Finset.univ fun s _ ↦ hint_s s]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    let hrT : (r ∈ T) := Finset.mem_insert_self r {a}
    let haT : (a ∈ T) := Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
    let hb_mem : (b ∈ ({b} : Finset (Fin m))) := Finset.mem_singleton_self b
    let φ : (T → Fin S → ℝ) → ℝ := fun f ↦
      (min (∑ k : Fin S, f ⟨r, hrT⟩ k) 1 *
        ((min (∑ k : Fin S, f ⟨r, hrT⟩ k) 1 / max (∑ k : Fin S, f ⟨r, hrT⟩ k) 1) *
          (∑ k : Fin S, f ⟨r, hrT⟩ k * f ⟨a, haT⟩ k) - (ξ : ℝ))) *
      ((min (∑ k : Fin S, f ⟨r, hrT⟩ k) 1 / max (∑ k : Fin S, f ⟨r, hrT⟩ k) 1) * f ⟨r, hrT⟩ s)
    let ψ : (({b} : Finset (Fin m)) → Fin S → ℝ) → ℝ := fun g ↦ g ⟨b, hb_mem⟩ s - (ξ : ℝ)
    have hφ_meas : Measurable φ := by
      have m_pi : ∀ idx : T, ∀ k : Fin S, Measurable (fun f : T → Fin S → ℝ ↦ f idx k) :=
        fun idx k ↦ (measurable_pi_apply k).comp (measurable_pi_apply idx)
      have m_sum : ∀ idx : T, Measurable (fun f : T → Fin S → ℝ ↦ ∑ k : Fin S, f idx k) :=
        fun idx ↦ Finset.measurable_sum Finset.univ fun k _ ↦ m_pi idx k
      have m_ind : Measurable (fun f : T → Fin S → ℝ ↦ min (∑ k : Fin S, f ⟨r, hrT⟩ k) 1) :=
        (m_sum ⟨r, hrT⟩).min measurable_const
      have m_norm : Measurable (fun f : T → Fin S → ℝ ↦ max (∑ k : Fin S, f ⟨r, hrT⟩ k) 1) :=
        (m_sum ⟨r, hrT⟩).max measurable_const
      have m_dot : Measurable (fun f : T → Fin S → ℝ ↦
          ∑ k : Fin S, f ⟨r, hrT⟩ k * f ⟨a, haT⟩ k) :=
        Finset.measurable_sum Finset.univ fun k _ ↦ (m_pi ⟨r, hrT⟩ k).mul (m_pi ⟨a, haT⟩ k)
      exact (m_ind.mul (((m_ind.div m_norm).mul m_dot).sub_const _)).mul
        ((m_ind.div m_norm).mul (m_pi ⟨r, hrT⟩ s))
    have hψ_meas : Measurable ψ :=
      ((measurable_pi_apply s).comp
        (measurable_pi_apply (⟨b, hb_mem⟩ : ({b} : Finset (Fin m))))).sub_const _
    have hleft_eq : (fun M : Fin S → Fin m → ℝ ↦ centeredMix (ξ : ℝ) r a M * w s M) =
        φ ∘ fun M (q : T) k ↦ M k q.1 := by
      funext M
      simp [φ, centeredMix_def, filterActiveInd_def, filterNormalizer_def, filterCount_def,
        mixingCoeff_def, w]
    have hright_eq : (fun M : Fin S → Fin m → ℝ ↦ M s b - (ξ : ℝ)) =
        ψ ∘ fun M (q : ({b} : Finset (Fin m))) k ↦ M k q.1 := rfl
    have hind_s : (fun M : Fin S → Fin m → ℝ ↦ centeredMix (ξ : ℝ) r a M * w s M) ⟂ᵢ[μ]
        fun M ↦ M s b - (ξ : ℝ) := by
      rw [hleft_eq, hright_eq]
      exact hind_sets.comp hφ_meas hψ_meas
    have hm_left : Measurable (fun M : Fin S → Fin m → ℝ ↦ centeredMix (ξ : ℝ) r a M * w s M) :=
      hleft_eq ▸ hφ_meas.comp (measurable_pi_iff.mpr fun q ↦ measurable_colEval q.1)
    have hm_right : Measurable (fun M : Fin S → Fin m → ℝ ↦ M s b - (ξ : ℝ)) :=
      (measurable_maskEntry s b).sub_const _
    rw [hind_s.integral_fun_mul_eq_mul_integral hm_left.aestronglyMeasurable
      hm_right.aestronglyMeasurable]
    have hzero : μ[fun M : Fin S → Fin m → ℝ ↦ M s b - (ξ : ℝ)] = 0 := by
      have hlaw := hasLaw_eval_stepMaskMeasure S m ξ s b
      have hi : Integrable (fun M : Fin S → Fin m → ℝ ↦ M s b) μ :=
        hlaw.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ξ id)
      rw [show μ[fun M : Fin S → Fin m → ℝ ↦ M s b - (ξ : ℝ)] = ∫ M, (M s b - (ξ : ℝ)) ∂μ from rfl,
        integral_sub hi (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul,
        hlaw.integral_eq, integral_id_bernoulliMeasure, sub_self]
    rw [hzero, mul_zero]
  by_cases hr'' : r'' = r
  · have hr' : r' ≠ r := hr'' ▸ hrr
    have h0 := hsymm r'' r' hrr.symm hr'
    simpa [mul_comm] using h0
  · exact hsymm r' r'' hrr hr''

theorem integral_sq_centeredMix_self (S m : ℕ) (ξ : I) (r : Fin m) :
    ∫ M, (centeredMix (S := S) (ξ : ℝ) r r M) ^ 2 ∂(stepMaskMeasure S m ξ) =
      (1 - (ξ : ℝ)) ^ 2 * activeProb (ξ : ℝ) S := by
  have hae : (fun M : Fin S → Fin m → ℝ ↦ (centeredMix (S := S) (ξ : ℝ) r r M) ^ 2) =ᵐ[
      stepMaskMeasure S m ξ]
      fun M ↦ (1 - (ξ : ℝ)) ^ 2 * filterActiveInd M r := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
    · simp [centeredMix_def, h0]
    · rw [centeredMix_def, mixingCoeff_self_of_filterActiveInd_eq_one hM h1, h1]
      ring
  rw [integral_congr_ae hae, integral_const_mul, integral_filterActiveInd]

private theorem integral_filterActiveInd_div_filterNormalizer (S m : ℕ) (ξ : I) (r : Fin m) :
    ∫ M, filterActiveInd M r / filterNormalizer M r ∂(stepMaskMeasure S m ξ) =
      ∑ k ∈ Finset.Icc 1 S,
        (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹ := by
  let μN : Measure (Fin S → ℕ) := Measure.pi fun _ : Fin S ↦ Ber((1 : ℕ), 0, ξ)
  have : IsProbabilityMeasure μN := Measure.pi.instIsProbabilityMeasure _
  have hm_cast : Measurable (fun (b : Fin S → ℕ) (s : Fin S) ↦ (b s : ℝ)) :=
    measurable_pi_iff.mpr fun s ↦ Measurable.of_discrete.comp (measurable_pi_apply s)
  have hcol_law : μN.map (fun b s ↦ (b s : ℝ)) = colMaskMeasure S ξ := by
    rw [colMaskMeasure]
    have hmap : Measure.pi (fun _ : Fin S ↦ Ber((1 : ℝ), 0, ξ)) =
        Measure.pi fun _ : Fin S ↦ (Ber((1 : ℕ), 0, ξ)).map (Nat.cast : ℕ → ℝ) := by
      refine congrArg Measure.pi (funext fun _ ↦ ?_)
      simp [map_bernoulliMeasure]
    rw [hmap]
    exact Measure.pi_map_pi (f := fun (_ : Fin S) (k : ℕ) ↦ (k : ℝ))
      (μ := fun _ : Fin S ↦ Ber((1 : ℕ), 0, ξ)) fun _ ↦ Measurable.of_discrete.aemeasurable
  let g : (Fin S → ℝ) → ℝ := fun v ↦
    min (∑ s : Fin S, v s) 1 / max (∑ s : Fin S, v s) 1
  have hg_meas : Measurable g :=
    ((Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s).min measurable_const).div
      ((Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s).max measurable_const)
  have hL : ∫ M, filterActiveInd M r / filterNormalizer M r ∂(stepMaskMeasure S m ξ) =
      ∫ v, g v ∂(colMaskMeasure S ξ) := by
    have hcomp : (fun M : Fin S → Fin m → ℝ ↦ filterActiveInd M r / filterNormalizer M r) =
        g ∘ fun M s ↦ M s r := by
      funext M; simp [g, filterActiveInd_def, filterNormalizer_def, filterCount_def]
    rw [hcomp, (hasLaw_col_stepMaskMeasure S m ξ r).integral_comp hg_meas.aestronglyMeasurable]
  rw [hL, ← hcol_law, integral_map hm_cast.aemeasurable hg_meas.aestronglyMeasurable]
  have hcompN : (fun b : Fin S → ℕ ↦ g (fun s ↦ (b s : ℝ))) =
      (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (k : ℝ)⁻¹) ∘
        (fun b : Fin S → ℕ ↦ ∑ s : Fin S, b s) := by
    funext b
    dsimp [g, Function.comp_def]
    simp_rw [← Nat.cast_sum]
    cases hsum : ∑ s : Fin S, b s with
    | zero => simp
    | succ k =>
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [min_eq_right hk1, max_eq_left hk1, one_div]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hindN : iIndepFun (fun s (b : Fin S → ℕ) ↦ b s) μN :=
    iIndepFun_pi (X := fun _ : Fin S ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hlaw_s : ∀ s : Fin S, HasLaw (fun b : Fin S → ℕ ↦ b s) Ber((1 : ℕ), 0, ξ) μN := fun s ↦
    ⟨(measurable_pi_apply s).aemeasurable,
      (measurePreserving_eval (fun _ : Fin S ↦ Ber((1 : ℕ), 0, ξ)) s).map_eq⟩
  have hbin : HasLaw (fun b : Fin S → ℕ ↦ ∑ s : Fin S, b s) Bin(S, ξ) μN := by
    simpa [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindN hlaw_s
  rw [hcompN, hbin.integral_comp Measurable.of_discrete.aestronglyMeasurable, integral_binomial]
  have hIic : Finset.Iic S = insert 0 (Finset.Icc 1 S) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul,
    ite_true, smul_eq_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  simp [hk0]

/-- Exact binomial formula for the off-diagonal centered mixing variance
$\mathbb{E}_{\mathbf{M}}[N_{r,t}^\perp (\nu_{r, r', t} - \xi)^2]$ ($r' \ne r$). -/
theorem integral_sq_centeredMix_of_ne_eq (S m : ℕ) (ξ : I) {r r' : Fin m} (hrr' : r ≠ r') :
    ∫ M, (centeredMix (S := S) (ξ : ℝ) r r' M) ^ 2 ∂(stepMaskMeasure S m ξ) =
      (ξ : ℝ) * (1 - (ξ : ℝ)) * ∑ k ∈ Finset.Icc 1 S,
        (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹ := by
  set μ := stepMaskMeasure S m ξ
  let w : Fin S → (Fin S → Fin m → ℝ) → ℝ :=
    fun s M ↦ (filterActiveInd M r / filterNormalizer M r) * M s r
  have hae : (fun M : Fin S → Fin m → ℝ ↦ (centeredMix (S := S) (ξ : ℝ) r r' M) ^ 2) =ᵐ[μ]
      fun M ↦ ∑ s : Fin S, ∑ s' : Fin S,
        (w s M * w s' M) * ((M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ))) := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    have hc : centeredMix (ξ : ℝ) r r' M = ∑ s : Fin S, w s M * (M s r' - (ξ : ℝ)) := by
      have hws : ∑ s : Fin S, w s M = filterActiveInd M r := by
        have : ∑ s : Fin S, w s M =
            (filterActiveInd M r / filterNormalizer M r) * filterCount M r := by
          simp only [w, filterCount_def, Finset.mul_sum]
        rw [this, filterActiveInd_div_filterNormalizer_mul_filterCount hM r]
      have hmul : filterActiveInd M r * mixingCoeff M r r' = mixingCoeff M r r' := by
        rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
        · rw [mixingCoeff_eq_zero_of_filterActiveInd_eq_zero M r' h0, h0, mul_zero]
        · rw [h1, one_mul]
      calc
        centeredMix (ξ : ℝ) r r' M
          = filterActiveInd M r * mixingCoeff M r r' - filterActiveInd M r * (ξ : ℝ) := by
              rw [centeredMix_def, mul_sub]
        _ = mixingCoeff M r r' - filterActiveInd M r * (ξ : ℝ) := by rw [hmul]
        _ = (∑ s : Fin S, w s M * M s r') - (∑ s : Fin S, w s M) * (ξ : ℝ) := by
              rw [hws, mixingCoeff_def]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
        _ = ∑ s : Fin S, w s M * (M s r' - (ξ : ℝ)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hc, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [integral_congr_ae hae]
  have hw_meas : ∀ s : Fin S, Measurable (w s) := fun s ↦
    ((measurable_filterActiveInd r).div (measurable_filterNormalizer r)).mul
      (measurable_maskEntry s r)
  have hr'_meas : ∀ s : Fin S, Measurable (fun M : Fin S → Fin m → ℝ ↦ M s r' - (ξ : ℝ)) :=
    fun s ↦ (measurable_maskEntry s r').sub_const _
  have hint_ss' : ∀ s s' : Fin S, Integrable (fun M : Fin S → Fin m → ℝ ↦
      (w s M * w s' M) * ((M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ)))) μ := by
    intro s s'
    refine Integrable.of_bound
      (((hw_meas s).mul (hw_meas s')).mul ((hr'_meas s).mul (hr'_meas s'))).aestronglyMeasurable
      1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    have hw1 : ∀ k : Fin S, |w k M| ≤ 1 := fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
        (filterNormalizer_pos M r).le) (hM.nonneg k r))]
      exact (mul_le_of_le_one_left (hM.nonneg k r) ((div_le_one (filterNormalizer_pos M r)).mpr
        ((filterActiveInd_le_one M r).trans (one_le_filterNormalizer M r)))).trans
        (hM.le_one k r)
    have hxi1 : ∀ k : Fin S, |M k r' - (ξ : ℝ)| ≤ 1 := fun k ↦ by
      rcases hM k r' with h0 | h1 <;> rw [abs_le] <;> constructor <;> linarith [ξ.2.1, ξ.2.2]
    simp only [Real.norm_eq_abs, abs_mul]
    have h1 : |w s M| * |w s' M| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (hw1 s)).trans (hw1 s')
    have h2 : |M s r' - (ξ : ℝ)| * |M s' r' - (ξ : ℝ)| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (hxi1 s)).trans (hxi1 s')
    calc
      |w s M| * |w s' M| * (|M s r' - (ξ : ℝ)| * |M s' r' - (ξ : ℝ)|)
        ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := mul_one 1
  rw [integral_finsetSum Finset.univ fun s _ ↦ integrable_finsetSum Finset.univ fun s' _ ↦
    hint_ss' s s']
  have hcol_indep : (fun (M : Fin S → Fin m → ℝ) s ↦ M s r) ⟂ᵢ[μ]
      fun M s ↦ M s r' := (iIndepFun_cols_stepMaskMeasure S m ξ).indepFun hrr'
  have hcross : ∀ s s' : Fin S,
      ∫ M, (w s M * w s' M) * ((M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ))) ∂μ =
        if s = s' then ((ξ : ℝ) * (1 - (ξ : ℝ))) * ∫ M, (w s M) ^ 2 ∂μ else 0 := by
    intro s s'
    let φ : (Fin S → ℝ) → ℝ := fun v ↦
      ((min (∑ k : Fin S, v k) 1 / max (∑ k : Fin S, v k) 1) * v s) *
        ((min (∑ k : Fin S, v k) 1 / max (∑ k : Fin S, v k) 1) * v s')
    let ψ : (Fin S → ℝ) → ℝ := fun v ↦ (v s - (ξ : ℝ)) * (v s' - (ξ : ℝ))
    have hm_sum : Measurable (fun v : Fin S → ℝ ↦ ∑ k : Fin S, v k) :=
      Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
    have hm_φ : Measurable φ :=
      (((hm_sum.min measurable_const).div (hm_sum.max measurable_const)).mul
        (measurable_pi_apply s)).mul
        (((hm_sum.min measurable_const).div (hm_sum.max measurable_const)).mul
          (measurable_pi_apply s'))
    have hm_ψ : Measurable ψ :=
      ((measurable_pi_apply s).sub_const _).mul ((measurable_pi_apply s').sub_const _)
    have hleft : (fun M : Fin S → Fin m → ℝ ↦ w s M * w s' M) = φ ∘ fun M k ↦ M k r := by
      funext M; simp [φ, w, filterActiveInd_def, filterNormalizer_def, filterCount_def]
    have hright : (fun M : Fin S → Fin m → ℝ ↦ (M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ))) =
        ψ ∘ fun M k ↦ M k r' := rfl
    have hind_ss' : (fun M : Fin S → Fin m → ℝ ↦ w s M * w s' M) ⟂ᵢ[μ]
        fun M ↦ (M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ)) := by
      rw [hleft, hright]; exact hcol_indep.comp hm_φ hm_ψ
    rw [hind_ss'.integral_fun_mul_eq_mul_integral
      ((hw_meas s).mul (hw_meas s')).aestronglyMeasurable
      ((hr'_meas s).mul (hr'_meas s')).aestronglyMeasurable]
    by_cases hss' : s = s'
    · subst hss'
      simp only [ite_true]
      have hvar : ∫ M, (M s r' - (ξ : ℝ)) * (M s r' - (ξ : ℝ)) ∂μ =
          (ξ : ℝ) * (1 - (ξ : ℝ)) := by
        have hlaw := hasLaw_eval_stepMaskMeasure S m ξ s r'
        have hsq_eq : (fun M : Fin S → Fin m → ℝ ↦
              (M s r' - (ξ : ℝ)) * (M s r' - (ξ : ℝ))) =
            (fun x : ℝ ↦ (x - (ξ : ℝ)) ^ 2) ∘ fun M ↦ M s r' := by
          funext M; exact (sq _).symm
        rw [hsq_eq, hlaw.integral_comp (Continuous.aestronglyMeasurable (by fun_prop))]
        have hmean : ∫ x, x ∂Ber((1 : ℝ), 0, ξ) = (ξ : ℝ) := integral_id_bernoulliMeasure ξ
        have hvar_ber : Var[id; Ber((1 : ℝ), 0, ξ)] = (ξ : ℝ) * (1 - (ξ : ℝ)) :=
          variance_id_bernoulliMeasure ξ
        rw [variance_eq_integral (by fun_prop)] at hvar_ber
        simp only [id_eq] at hvar_ber
        rwa [hmean] at hvar_ber
      change (∫ M, w s M * w s M ∂μ) *
          (∫ M, (M s r' - (ξ : ℝ)) * (M s r' - (ξ : ℝ)) ∂μ) =
        (ξ : ℝ) * (1 - (ξ : ℝ)) * ∫ M, (w s M) ^ 2 ∂μ
      rw [hvar, mul_comm]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun M ↦ (sq _).symm)
    · simp only [hss', ite_false]
      have hind_r' : (fun M : Fin S → Fin m → ℝ ↦ M s r' - (ξ : ℝ)) ⟂ᵢ[μ]
          fun M ↦ M s' r' - (ξ : ℝ) :=
        ((iIndepFun_col_eval_stepMaskMeasure S m ξ r').indepFun hss').comp
          (measurable_id.sub_const _) (measurable_id.sub_const _)
      have hzero_mean : ∀ k : Fin S, μ[fun M : Fin S → Fin m → ℝ ↦ M k r' - (ξ : ℝ)] = 0 := by
        intro k
        have hlaw := hasLaw_eval_stepMaskMeasure S m ξ k r'
        have hi : Integrable (fun M : Fin S → Fin m → ℝ ↦ M k r') μ :=
          hlaw.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ξ id)
        rw [show μ[fun M : Fin S → Fin m → ℝ ↦ M k r' - (ξ : ℝ)] =
            ∫ M, (M k r' - (ξ : ℝ)) ∂μ from rfl,
          integral_sub hi (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
          one_mul, hlaw.integral_eq, integral_id_bernoulliMeasure, sub_self]
      have hprod0 :
          μ[fun M : Fin S → Fin m → ℝ ↦ (M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ))] = 0 := by
        change ∫ M, (M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ)) ∂μ = 0
        rw [hind_r'.integral_fun_mul_eq_mul_integral (hr'_meas s).aestronglyMeasurable
          (hr'_meas s').aestronglyMeasurable, hzero_mean s, zero_mul]
      rw [hprod0, mul_zero]
  have hcollapse : ∀ s : Fin S,
      (∫ M, ∑ s' : Fin S, (w s M * w s' M) * ((M s r' - (ξ : ℝ)) * (M s' r' - (ξ : ℝ))) ∂μ) =
        ((ξ : ℝ) * (1 - (ξ : ℝ))) * ∫ M, (w s M) ^ 2 ∂μ := by
    intro s
    rw [integral_finsetSum Finset.univ fun s' _ ↦ hint_ss' s s']
    simp_rw [hcross s]
    simp
  simp_rw [hcollapse, ← Finset.mul_sum]
  have hint_w2 : ∀ s : Fin S, Integrable (fun M : Fin S → Fin m → ℝ ↦ (w s M) ^ 2) μ := fun s ↦ by
    refine Integrable.of_bound ((hw_meas s).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    have hw1 : |w s M| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (filterActiveInd_nonneg_of_isBinaryMask hM r)
        (filterNormalizer_pos M r).le) (hM.nonneg s r))]
      exact (mul_le_of_le_one_left (hM.nonneg s r) ((div_le_one (filterNormalizer_pos M r)).mpr
        ((filterActiveInd_le_one M r).trans (one_le_filterNormalizer M r)))).trans
        (hM.le_one s r)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact hw1
  rw [← integral_finsetSum Finset.univ fun s _ ↦ hint_w2 s]
  have hae_w2 : (fun M : Fin S → Fin m → ℝ ↦ ∑ s : Fin S, (w s M) ^ 2) =ᵐ[μ]
      fun M ↦ filterActiveInd M r / filterNormalizer M r := by
    filter_upwards [ae_isBinaryMask_stepMaskMeasure S m ξ] with M hM
    calc
      ∑ s : Fin S, (w s M) ^ 2
        = ∑ s : Fin S, (filterActiveInd M r / filterNormalizer M r) ^ 2 * M s r := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            dsimp [w]; rw [mul_pow, hM.sq_eq_self s r]
      _ = (filterActiveInd M r / filterNormalizer M r) *
            ((filterActiveInd M r / filterNormalizer M r) * filterCount M r) := by
            rw [← Finset.mul_sum, filterCount_def, sq]; ring
      _ = (filterActiveInd M r / filterNormalizer M r) * filterActiveInd M r := by
            rw [filterActiveInd_div_filterNormalizer_mul_filterCount hM r]
      _ = filterActiveInd M r / filterNormalizer M r := by
            rcases filterActiveInd_eq_zero_or_one hM r with h0 | h1
            · rw [h0, zero_div, zero_mul]
            · rw [h1, mul_one]
  rw [integral_congr_ae hae_w2, integral_filterActiveInd_div_filterNormalizer]

/-- Universal variance bound $\min\{\xi(1-\xi)\theta,\, 2(1-\xi)/(S+1)\}$ on
$\mathbb{E}_{\mathbf{M}}[N_{r,t}^\perp (\nu_{r,r',t} - \xi)^2]$ ($r' \ne r$). -/
def surrogateMixVarBound (ξ : ℝ) (S : ℕ) : ℝ :=
  min (ξ * (1 - ξ) * activeProb ξ S) (2 * (1 - ξ) / (S + 1))

theorem surrogateMixVarBound_def (ξ : ℝ) (S : ℕ) :
    surrogateMixVarBound ξ S =
      min (ξ * (1 - ξ) * activeProb ξ S) (2 * (1 - ξ) / (S + 1)) := rfl

theorem surrogateMixVarBound_nonneg {ξ : ℝ} (hξ₀ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (S : ℕ) :
    0 ≤ surrogateMixVarBound ξ S :=
  le_min (mul_nonneg (mul_nonneg hξ₀ (sub_nonneg.mpr hξ₁)) (activeProb_nonneg hξ₀ hξ₁ S))
    (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hξ₁)) (by positivity))

theorem surrogateMixVarBound_le_prob (ξ : ℝ) (S : ℕ) :
    surrogateMixVarBound ξ S ≤ ξ * (1 - ξ) * activeProb ξ S := min_le_left _ _

theorem surrogateMixVarBound_le_div (ξ : ℝ) (S : ℕ) :
    surrogateMixVarBound ξ S ≤ 2 * (1 - ξ) / (S + 1) := min_le_right _ _

@[simp] theorem surrogateMixVarBound_one (S : ℕ) : surrogateMixVarBound 1 S = 0 := by
  simp [surrogateMixVarBound_def]

private lemma sum_Icc_binomial_inv_le_activeProb (S : ℕ) (ξ : I) :
    ∑ k ∈ Finset.Icc 1 S,
        (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹ ≤
      activeProb (ξ : ℝ) S := by
  have hle : ∑ k ∈ Finset.Icc 1 S,
        (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹ ≤
      ∑ k ∈ Finset.Icc 1 S, (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ξ.2.1 k))
        (pow_nonneg (sub_nonneg.mpr ξ.2.2) _))
      (inv_le_one_of_one_le₀ hk1)
  have hadd := add_pow (ξ : ℝ) (1 - (ξ : ℝ)) S
  have hsum1 :
      ∑ k ∈ Finset.Iic S, (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) = 1 := by
    rw [← Nat.range_succ_eq_Iic]
    simpa [one_pow, add_sub_cancel, mul_assoc, mul_comm, mul_left_comm] using hadd.symm
  have hsplit : Finset.Iic S = insert 0 (Finset.Icc 1 S) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul] at hsum1
  rw [activeProb_def]
  linarith

private lemma xi_mul_sum_Icc_binomial_inv_le (S : ℕ) (ξ : I) :
    (ξ : ℝ) * ∑ k ∈ Finset.Icc 1 S,
        (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹ ≤
      2 / (S + 1 : ℝ) := by
  rw [Finset.mul_sum]
  let f : ℕ → ℝ := fun j ↦
    ((S + 1).choose j : ℝ) * (ξ : ℝ) ^ j * (1 - (ξ : ℝ)) ^ ((S + 1) - j)
  have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ξ.2.1 j))
      (pow_nonneg (sub_nonneg.mpr ξ.2.2) _)
  have hle : ∑ k ∈ Finset.Icc 1 S, (ξ : ℝ) *
        ((S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹) ≤
      (2 / (S + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 S, f (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkp1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hS1_ne : ((S : ℝ) + 1) ≠ 0 := by positivity
    have hchoose : ((S + 1 : ℕ) : ℝ) * (S.choose k : ℝ) =
        ((S + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq S k
    have hchoose' : (S.choose k : ℝ) / ((k : ℝ) + 1) =
        ((S + 1).choose (k + 1) : ℝ) / ((S : ℝ) + 1) := by
      rw [div_eq_div_iff hkp1_ne hS1_ne]
      push_cast at hchoose
      linarith
    have hinv : (k : ℝ)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      linarith
    have hexp_sub : S - k = (S + 1) - (k + 1) := by omega
    calc
      (ξ : ℝ) * ((S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹)
        ≤ (ξ : ℝ) * ((S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) *
            (2 / ((k : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv ?_) ξ.2.1
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ξ.2.1 k))
              (pow_nonneg (sub_nonneg.mpr ξ.2.2) _)
      _ = (2 / (S + 1 : ℝ)) * f (k + 1) := by
            dsimp [f]
            rw [hexp_sub, pow_succ (ξ : ℝ) k]
            rw [show (ξ : ℝ) * ((S.choose k : ℝ) * (ξ : ℝ) ^ k *
                  (1 - (ξ : ℝ)) ^ (S + 1 - (k + 1)) * (2 / ((k : ℝ) + 1))) =
                2 * ((S.choose k : ℝ) / ((k : ℝ) + 1)) * ((ξ : ℝ) ^ k * (ξ : ℝ)) *
                  (1 - (ξ : ℝ)) ^ (S + 1 - (k + 1)) by ring, hchoose']
            ring
  have hsub_sum : ∑ k ∈ Finset.Icc 1 S, f (k + 1) ≤ 1 := by
    have himg : ∑ k ∈ Finset.Icc 1 S, f (k + 1) =
        ∑ j ∈ (Finset.Icc 1 S).image (· + 1), f j := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    have hsubset : (Finset.Icc 1 S).image (· + 1) ⊆ Finset.Iic (S + 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Iic]
      omega
    have hle1 : ∑ j ∈ (Finset.Icc 1 S).image (· + 1), f j ≤ ∑ j ∈ Finset.Iic (S + 1), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset fun j _ _ ↦ hf_nonneg j
    have hfull : ∑ j ∈ Finset.Iic (S + 1), f j = 1 := by
      have hpow := (add_pow (ξ : ℝ) (1 - (ξ : ℝ)) (S + 1)).symm
      rw [add_sub_cancel, one_pow, Nat.range_succ_eq_Iic] at hpow
      rw [← hpow]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
    linarith
  calc
    ∑ k ∈ Finset.Icc 1 S, (ξ : ℝ) *
        ((S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹)
      ≤ (2 / (S + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 S, f (k + 1) := hle
    _ ≤ (2 / (S + 1 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsub_sum (by positivity)
    _ = 2 / (S + 1 : ℝ) := mul_one _

theorem integral_sq_centeredMix_of_ne_le (S m : ℕ) (ξ : I) {r r' : Fin m} (hrr' : r ≠ r') :
    ∫ M, (centeredMix (S := S) (ξ : ℝ) r r' M) ^ 2 ∂(stepMaskMeasure S m ξ) ≤
      surrogateMixVarBound (ξ : ℝ) S := by
  rw [integral_sq_centeredMix_of_ne_eq S m ξ hrr', surrogateMixVarBound_def]
  refine le_min ?_ ?_
  · gcongr
    · exact mul_nonneg ξ.2.1 (sub_nonneg.mpr ξ.2.2)
    · exact sum_Icc_binomial_inv_le_activeProb S ξ
  · calc
      (ξ : ℝ) * (1 - (ξ : ℝ)) * ∑ k ∈ Finset.Icc 1 S,
          (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹
        = (1 - (ξ : ℝ)) * ((ξ : ℝ) * ∑ k ∈ Finset.Icc 1 S,
            (S.choose k : ℝ) * (ξ : ℝ) ^ k * (1 - (ξ : ℝ)) ^ (S - k) * (k : ℝ)⁻¹) := by ring
      _ ≤ (1 - (ξ : ℝ)) * (2 / (S + 1 : ℝ)) := by
            gcongr
            · exact sub_nonneg.mpr ξ.2.2
            · exact xi_mul_sum_Icc_binomial_inv_le S ξ
      _ = 2 * (1 - (ξ : ℝ)) / (S + 1) := by ring

/-- High-probability per-row Gaussian initialization bound via Laurent–Massart:
for $\kappa > 0$ and $t \ge 0$, with probability at least $1 - m e^{-t}$ over $\mathbf{W}_0$,
$\|\mathbf{w}_{0,r}\|_2^2 \le 2\kappa^2(d + 2t)$ simultaneously for all $r \in [m]$. -/
theorem prob_forall_norm_sq_filter_le {m d : ℕ} {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    1 - (m : ℝ) * Real.exp (-t) ≤
      (weightInitMeasure m d κ).real
        {W₀ | ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ 2 * κ ^ 2 * (d + 2 * t)} := by
  set B : Fin m → Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun r ↦ {W₀ | 2 * κ ^ 2 * (d + 2 * t) < ‖W₀ r‖ ^ 2}
  have hcompl : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
        ∀ r : Fin m, ‖W₀ r‖ ^ 2 ≤ 2 * κ ^ 2 * (d + 2 * t)} = (⋃ r : Fin m, B r)ᶜ := by
    ext W₀; simp [B]
  have hmeas_B : ∀ r : Fin m, MeasurableSet (B r) := fun r ↦
    measurableSet_lt measurable_const (((continuous_apply r).norm.pow 2).measurable)
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas_B)]
  refine sub_le_sub_left ?_ 1
  have hsingle : ∀ r : Fin m, (weightInitMeasure m d κ).real (B r) ≤ Real.exp (-t) := by
    intro r
    set Pstd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    have hind : iIndepFun (fun (k : Fin d) (z : Fin d → ℝ) ↦ z k) Pstd :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hZ : ∀ k : Fin d, HasLaw (fun z : Fin d → ℝ ↦ z k) (gaussianReal 0 1) Pstd := fun k ↦
      ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
    have htail := measureReal_sum_sq_gt_gaussianReal_le hind hZ ht
    have hm_scale : Measurable (fun z : Fin d → ℝ ↦ κ • toLp 2 z) :=
      ((continuous_const_smul κ).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable
    have hmap : Pstd.map (fun z : Fin d → ℝ ↦ κ • toLp 2 z) = filterInitMeasure d κ := by
      rw [filterInitMeasure_def, ← map_pi_eq_stdGaussian,
        Measure.map_map (continuous_const_smul κ).measurable (PiLp.continuous_toLp _ _).measurable]
      rfl
    have hlaw_r := hasLaw_eval_weightInitMeasure m d κ r
    have hprob_r : (weightInitMeasure m d κ).real (B r) =
        Pstd.real {z : Fin d → ℝ | 2 * κ ^ 2 * (d + 2 * t) < ‖κ • toLp 2 z‖ ^ 2} := by
      have hpre : B r = (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦ W₀ r) ⁻¹'
          {w₀ : EuclideanSpace ℝ (Fin d) | 2 * κ ^ 2 * (d + 2 * t) < ‖w₀‖ ^ 2} := rfl
      have hmeas_w : MeasurableSet {w₀ : EuclideanSpace ℝ (Fin d) |
          2 * κ ^ 2 * (d + 2 * t) < ‖w₀‖ ^ 2} :=
        measurableSet_lt measurable_const (continuous_norm.pow 2).measurable
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply r) hmeas_w, hlaw_r.map_eq, ← hmap,
        map_measureReal_apply hm_scale hmeas_w]
      rfl
    have hsub : {z : Fin d → ℝ | 2 * κ ^ 2 * (d + 2 * t) < ‖κ • toLp 2 z‖ ^ 2} ⊆
        {z : Fin d → ℝ | (Fintype.card (Fin d) : ℝ) +
          2 * Real.sqrt ((Fintype.card (Fin d) : ℝ) * t) + 2 * t <
          ∑ k : Fin d, z k ^ 2} := by
      intro z hz
      simp only [Set.mem_ofPred_eq, Fintype.card_fin] at hz ⊢
      have hnorm : ‖κ • toLp 2 z‖ ^ 2 = κ ^ 2 * ∑ k : Fin d, z k ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp
      have hdt : 2 * Real.sqrt ((d : ℝ) * t) ≤ d + t := by
        have hsq : 0 ≤ (Real.sqrt d - Real.sqrt t) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
        have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
        have hs3 : Real.sqrt d * Real.sqrt t = Real.sqrt ((d : ℝ) * t) :=
          (Real.sqrt_mul (Nat.cast_nonneg d) t).symm
        nlinarith
      have hthresh : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * t) + 2 * t ≤ 2 * ((d : ℝ) + 2 * t) := by
        linarith
      have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ
      have hlt_std : 2 * ((d : ℝ) + 2 * t) < ∑ k : Fin d, z k ^ 2 := by
        rw [hnorm] at hz
        nlinarith
      linarith
    rw [hprob_r]
    exact (measureReal_mono hsub).trans htail
  calc
    (weightInitMeasure m d κ).real (⋃ r : Fin m, B r)
      ≤ ∑ r : Fin m, (weightInitMeasure m d κ).real (B r) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ _r : Fin m, Real.exp (-t) := Finset.sum_le_sum fun r _ ↦ hsingle r
    _ = (m : ℝ) * Real.exp (-t) := by simp

end

end Papers.arxiv_2210_16105
