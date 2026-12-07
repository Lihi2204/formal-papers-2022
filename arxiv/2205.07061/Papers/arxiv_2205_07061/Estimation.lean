module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.Discriminator
public import Papers.arxiv_2205_07061.Supervised
public import Papers.arxiv_2205_07061.SupervisedDecoding

import Mathlib.Analysis.Convex.Integral
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Density

/-!
# Estimation of Achieved Information Rate and Decoding Error Probability

Section 5 (, `MIND.tex`, `arXiv:2205.07061v2`; Monte Carlo in
`MonteCarlo.lean`) under standard Lean axioms: entropy/rate (Eq. 18), posterior recovery
($0 \le p_X(i) p_{Y|X}(i, y)$), integrability, `PaperLib` bridges, and Eq. 23 optimality.

## Main declarations

* `sourceEntropyBits`, `discriminatorPosterior`, `conditionalEntropyBits`,
  `normalizedMutualInfoRate`, `integrable_condPosterior*`, `integrable_supPosterior`,
  `conditionalEntropyBits_eq_*`, `normalizedMutualInfoRate_eq_*`, `decodingErrorProb`,
  `toReal_mutualInfo_div_eq_sourceEntropyBits_sub`, `posteriorDecodingErrorProb`, and Eq. 23.

## Formalization notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2205_07061
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Source Entropy, Conditional Entropy, and Normalized Mutual Information Rate -/
section EntropyAndRate
/-- Discrete source entropy in bits: $H(X) = -\sum_i P_X(\mathbf{x}_i)\log_2 P_X(\mathbf{x}_i)$. -/
noncomputable def sourceEntropyBits {M : ℕ} (pX : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, pX i * Real.logb 2 (pX i)
/-- Definitional unfolding of `sourceEntropyBits`. -/
theorem sourceEntropyBits_def {M : ℕ} (pX : Fin M → ℝ) :
    sourceEntropyBits pX = -∑ i : Fin M, pX i * Real.logb 2 (pX i) := rfl
/-- Pointwise evaluation of `sourceEntropyBits`. -/
@[simp, grind =] theorem sourceEntropyBits_apply {M : ℕ} (pX : Fin M → ℝ) :
    sourceEntropyBits pX = -∑ i : Fin M, pX i * Real.logb 2 (pX i) := rfl
/-- Expression of `sourceEntropyBits` as expected self-information. -/
theorem sourceEntropyBits_eq_sum_selfInfo {M : ℕ} (pX : Fin M → ℝ) :
    sourceEntropyBits pX = ∑ i : Fin M, pX i * selfInfo pX i := by
  rw [sourceEntropyBits_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [selfInfo_apply]; ring
/-- Equality between `sourceEntropyBits` of a `PMF (Fin M)` and `pmfEntropyBase 2`. -/
theorem sourceEntropyBits_eq_pmfEntropyBase {M : ℕ} (pX : PMF (Fin M)) :
    sourceEntropyBits (fun i ↦ (pX i).toReal) = InformationTheory.pmfEntropyBase 2 pX := by
  rw [sourceEntropyBits_def, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, Real.negMulLog]; ring
/-- Bridge between `sourceEntropyBits` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem sourceEntropyBits_eq_pmfShannonEntropyReal_div {M : ℕ} (pX : PMF (Fin M)) :
    sourceEntropyBits (fun i ↦ (pX i).toReal) =
      InformationTheory.pmfShannonEntropyReal pX / Real.log 2 := by
  rw [sourceEntropyBits_eq_pmfEntropyBase, InformationTheory.pmfEntropyBase_def,
    InformationTheory.pmfShannonEntropyReal_def, Nat.cast_ofNat]
private noncomputable def probVecToPMF {M : ℕ} (pX : Fin M → ℝ)
    (hnn : ∀ i : Fin M, 0 ≤ pX i) (hsum : ∑ i : Fin M, pX i = 1) : PMF (Fin M) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (pX i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i), hsum, ENNReal.ofReal_one])
private lemma probVecToPMF_toReal {M : ℕ} (pX : Fin M → ℝ) (hnn : ∀ i : Fin M, 0 ≤ pX i)
    (hsum : ∑ i : Fin M, pX i = 1) : (fun i ↦ (probVecToPMF pX hnn hsum i).toReal) = pX :=
  funext fun i ↦ by simp [probVecToPMF, ENNReal.toReal_ofReal (hnn i)]
/-- Nonnegativity of `sourceEntropyBits` for any probability vector `pX` on `Fin M`. -/
theorem sourceEntropyBits_nonneg {M : ℕ} {pX : Fin M → ℝ} (hpX_nn : ∀ i, 0 ≤ pX i)
    (hpX_sum : ∑ i, pX i = 1) : 0 ≤ sourceEntropyBits pX := by
  rw [← probVecToPMF_toReal pX hpX_nn hpX_sum, sourceEntropyBits_eq_pmfEntropyBase]
  exact InformationTheory.pmfEntropyBase_nonneg 2 _
/-- Maximum-entropy upper bound: $H(X) \le \log_2 M$ for any probability vector `pX`. -/
theorem sourceEntropyBits_le_logb_card {M : ℕ} {pX : Fin M → ℝ} (hpX_nn : ∀ i, 0 ≤ pX i)
    (hpX_sum : ∑ i, pX i = 1) : sourceEntropyBits pX ≤ Real.logb 2 M := by
  rw [← probVecToPMF_toReal pX hpX_nn hpX_sum, sourceEntropyBits_eq_pmfShannonEntropyReal_div,
    Real.logb]
  have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (probVecToPMF pX hpX_nn hpX_sum)
  rw [Fintype.card_fin] at hle; exact div_le_div_of_nonneg_right hle (Real.log_pos (by norm_num)).le
/-- For a `k`-bit codebook of size $M = 2^k$, $H(X) \le k$ bits. -/
theorem sourceEntropyBits_le_of_card_pow_two {k : ℕ} {pX : Fin (2 ^ k) → ℝ}
    (hpX_nn : ∀ i, 0 ≤ pX i) (hpX_sum : ∑ i, pX i = 1) : sourceEntropyBits pX ≤ k :=
  (sourceEntropyBits_le_logb_card hpX_nn hpX_sum).trans_eq
    (by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]; simp)
/-- Discriminator posterior `(1 - D i y) / D i y`. -/
noncomputable def discriminatorPosterior {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) : ℝ := (1 - D i y) / D i y
/-- Definitional unfolding of `discriminatorPosterior`. -/
theorem discriminatorPosterior_def {M : ℕ} {β : Type*} (D : Fin M → β → ℝ) :
    discriminatorPosterior D = fun i y ↦ (1 - D i y) / D i y := rfl
/-- Pointwise evaluation of `discriminatorPosterior`. -/
@[simp, grind =] theorem discriminatorPosterior_apply {M : ℕ} {β : Type*}
    (D : Fin M → β → ℝ) (i : Fin M) (y : β) :
    discriminatorPosterior D i y = (1 - D i y) / D i y := rfl
/-- At `D*`, `discriminatorPosterior` recovers `pXgivenY` for `0 < pY y`, `0 ≤ pX * pYgivenX`. -/
theorem discriminatorPosterior_optimal_eq {M : ℕ} {β : Type*}
    {pY : β → ℝ} {pX : Fin M → ℝ} {pYgivenX pXgivenY : Fin M → β → ℝ} {i : Fin M} {y : β}
    (hy : 0 < pY y) (hjoint : 0 ≤ pX i * pYgivenX i y)
    (hbayes : pXgivenY i y * pY y = pX i * pYgivenX i y) :
    discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX) i y = pXgivenY i y :=
  (posterior_eq_of_optimalSupervisedDiscriminator hy hjoint hbayes).symm
private lemma condPosterior_le_one {M : ℕ} {β : Type*} (pXgivenY : Fin M → β → ℝ)
    (hnn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hsum : ∀ y : β, ∑ i : Fin M, pXgivenY i y = 1) (i : Fin M) (y : β) : pXgivenY i y ≤ 1 := by
  have h := Finset.single_le_sum (fun j _ ↦ hnn j y) (Finset.mem_univ i); linarith [hsum y]
private lemma measurable_fin_prod {M : ℕ} {β : Type*} [MeasurableSpace β] {E : Type*}
    [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] (f : Fin M → β → E)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun z : Fin M × β ↦ f z.1 z.2) := by
  rw [show (fun z : Fin M × β ↦ f z.1 z.2) = fun z ↦ ∑ i, if z.1 = i then f i z.2 else 0
    by ext z; simp]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_fst measurable_const) ((hf i).comp measurable_snd)
    measurable_const
section MeasCondEntropy
variable {M : ℕ} {β : Type*} [MeasurableSpace β]
/-- Conditional entropy $H(X \mid Y)$ in bits. -/
noncomputable def conditionalEntropyBits (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ) : ℝ :=
  -∫ y : β, (∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) ∂P_Y
/-- Definitional unfolding of `conditionalEntropyBits`. -/
theorem conditionalEntropyBits_def (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ) :
    conditionalEntropyBits P_Y pXgivenY =
      -∫ y : β, (∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) ∂P_Y := rfl
/-- Pointwise evaluation of `conditionalEntropyBits`. -/
@[simp, grind =] theorem conditionalEntropyBits_apply (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) : conditionalEntropyBits P_Y pXgivenY =
    -∫ y : β, (∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) ∂P_Y := rfl
/-- Expression of `conditionalEntropyBits` as expected a-posteriori information. -/
theorem conditionalEntropyBits_eq_integral_posteriorInfo (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) : conditionalEntropyBits P_Y pXgivenY =
    ∫ y : β, (∑ i : Fin M, pXgivenY i y * posteriorInfo pXgivenY i y) ∂P_Y := by
  rw [conditionalEntropyBits_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [posteriorInfo_apply]; ring
/-- Conditional entropy from `D*` equals `conditionalEntropyBits P_Y pXgivenY`. -/
theorem conditionalEntropyBits_optimalDiscriminator_eq (P_Y : Measure β) (pY : β → ℝ)
    (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (hpY : ∀ᵐ y ∂P_Y, 0 < pY y)
    (hjoint : ∀ i, ∀ᵐ y ∂P_Y, 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ i y, pXgivenY i y * pY y = pX i * pYgivenX i y) :
    conditionalEntropyBits P_Y
      (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) =
      conditionalEntropyBits P_Y pXgivenY := by
  rw [conditionalEntropyBits_def, conditionalEntropyBits_def]; congr 1
  refine integral_congr_ae ?_; filter_upwards [hpY, ae_all_iff.mpr hjoint] with y hy hj
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [discriminatorPosterior_optimal_eq hy (hj i) (hbayes i y)]
section PosteriorIntegrability
variable (P_Y : Measure β) [IsFiniteMeasure P_Y] (pXgivenY : Fin M → β → ℝ)
  (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
  (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1)
include P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum
/-- Joint integrability of `pXgivenY i` and `y ↦ pXgivenY i y * Real.log (pXgivenY i y)`. -/
theorem integrable_condPosterior_and_mul_log (i : Fin M) : Integrable (pXgivenY i) P_Y ∧
    Integrable (fun y : β ↦ pXgivenY i y * Real.log (pXgivenY i y)) P_Y := by
  have hle := condPosterior_le_one pXgivenY hpXgivenY_nn hpXgivenY_sum i
  refine ⟨Integrable.of_bound (hpXgivenY_meas i).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
    rw [Real.norm_of_nonneg (hpXgivenY_nn i y)]; exact hle y), Integrable.of_bound
    ((hpXgivenY_meas i).mul (Real.measurable_log.comp (hpXgivenY_meas i))).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ ?_)⟩
  rw [show pXgivenY i y * Real.log (pXgivenY i y) = -(pXgivenY i y).negMulLog
    by rw [Real.negMulLog]; ring, norm_neg, Real.norm_of_nonneg (Real.negMulLog_nonneg
    (hpXgivenY_nn i y) (hle y))]
  linarith [Real.negMulLog_le_one_sub_self (hpXgivenY_nn i y), hpXgivenY_nn i y]
/-- Automatic integrability of `pXgivenY i` for a valid conditional posterior. -/
theorem integrable_condPosterior (i : Fin M) : Integrable (pXgivenY i) P_Y :=
  (integrable_condPosterior_and_mul_log P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn
    hpXgivenY_sum i).1
private lemma integrable_condPosterior_mul_logb (i : Fin M) :
    Integrable (fun y : β ↦ pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y := by
  rw [show (fun y : β ↦ pXgivenY i y * Real.logb 2 (pXgivenY i y)) = fun y : β ↦ (Real.log 2)⁻¹ *
    (pXgivenY i y * Real.log (pXgivenY i y)) by ext y; rw [Real.logb]; ring]
  exact (integrable_condPosterior_and_mul_log P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn
    hpXgivenY_sum i).2.const_mul _
/-- Automatic integrability of the conditional-entropy integrand for a valid posterior. -/
theorem integrable_condEntropyIntegrand :
    Integrable (fun y : β ↦ ∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y :=
  integrable_finsetSum Finset.univ fun i _ ↦
    integrable_condPosterior_mul_logb P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum i
/-- Automatic integrability of `y ↦ sup_i pXgivenY i y` for a valid conditional posterior. -/
theorem integrable_supPosterior [NeZero M] : Integrable
    (fun y : β ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)) P_Y := by
  have hmeas : Measurable (fun y ↦ Finset.univ.sup' Finset.univ_nonempty (pXgivenY · y)) := by
    simpa only [← Finset.sup'_apply] using
      Finset.measurable_sup' Finset.univ_nonempty fun i _ ↦ hpXgivenY_meas i
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg ((hpXgivenY_nn 0 y).trans (Finset.le_sup' (pXgivenY · y) (by simp)))]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    condPosterior_le_one pXgivenY hpXgivenY_nn hpXgivenY_sum i y
/-- Automatic integrability of `y ↦ pXgivenY (g y) y` for a measurable decoder `g`. -/
theorem integrable_condPosterior_eval {g : β → Fin M} (hg : Measurable g) :
    Integrable (fun y : β ↦ pXgivenY (g y) y) P_Y := by
  refine Integrable.of_bound ((measurable_fin_prod pXgivenY hpXgivenY_meas).comp
    (hg.prodMk measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (hpXgivenY_nn (g y) y)]
  exact condPosterior_le_one pXgivenY hpXgivenY_nn hpXgivenY_sum (g y) y
end PosteriorIntegrability
/-- Nonnegativity of conditional entropy $H(X \mid Y) \ge 0$. -/
theorem conditionalEntropyBits_nonneg (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ)
    (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y) (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1) :
    0 ≤ conditionalEntropyBits P_Y pXgivenY := by
  rw [conditionalEntropyBits_def, ← integral_neg]; refine integral_nonneg fun y ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlog_np : Real.logb 2 (pXgivenY i y) ≤ 0 := by
    rw [Real.logb]; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hpXgivenY_nn i y)
      (condPosterior_le_one pXgivenY hpXgivenY_nn hpXgivenY_sum i y))
      (Real.log_pos (by norm_num)).le
  nlinarith [hpXgivenY_nn i y]
private lemma conditionalEntropyBits_eq_neg_div_log2 (P_Y : Measure β) [IsFiniteMeasure P_Y]
    (pXgivenY : Fin M → β → ℝ) (hmeas : ∀ i, Measurable (pXgivenY i))
    (hnn : ∀ i y, 0 ≤ pXgivenY i y) (hsum : ∀ y, ∑ i, pXgivenY i y = 1) :
    conditionalEntropyBits P_Y pXgivenY =
      -(∑ i : Fin M, ∫ y : β, pXgivenY i y * Real.log (pXgivenY i y) ∂P_Y) / Real.log 2 := by
  rw [conditionalEntropyBits_def, integral_finsetSum Finset.univ fun i _ ↦
    integrable_condPosterior_mul_logb P_Y pXgivenY hmeas hnn hsum i, neg_div, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y : β ↦ pXgivenY i y * Real.logb 2 (pXgivenY i y)) = fun y : β ↦ (Real.log 2)⁻¹ *
    (pXgivenY i y * Real.log (pXgivenY i y)) by ext y; rw [Real.logb]; ring, integral_const_mul,
    div_eq_inv_mul]
/-- Conditioning reduces entropy ($H(X \mid Y) \le H(X)$). -/
theorem conditionalEntropyBits_le_sourceEntropyBits (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ) (hpX_int : ∀ i, pX i = ∫ y, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1) :
    conditionalEntropyBits P_Y pXgivenY ≤ sourceEntropyBits pX := by
  have hlog_sum : (∑ i : Fin M, pX i * Real.logb 2 (pX i)) =
      (∑ i, pX i * Real.log (pX i)) / Real.log 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, mul_div_assoc]
  rw [conditionalEntropyBits_eq_neg_div_log2 P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn
      hpXgivenY_sum, sourceEntropyBits_def, hlog_sum, ← neg_div,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)), neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ⟨hfi, hgi⟩ := integrable_condPosterior_and_mul_log P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn
    hpXgivenY_sum i
  simpa only [Function.comp_def, ← hpX_int i] using Real.convexOn_mul_log.map_integral_le
    Real.continuous_mul_log.continuousOn isClosed_Ici (ae_of_all _ fun y ↦ hpXgivenY_nn i y) hfi hgi
/-- Normalized mutual information rate $I_n(X; Y) = \frac{1}{n}(H(X) - H(X \mid Y))$. -/
noncomputable def normalizedMutualInfoRate (n : ℕ) (pX : Fin M → ℝ) (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) : ℝ :=
  (sourceEntropyBits pX - conditionalEntropyBits P_Y pXgivenY) / n
/-- Definitional unfolding of `normalizedMutualInfoRate`. -/
theorem normalizedMutualInfoRate_def (n : ℕ) (pX : Fin M → ℝ) (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) : normalizedMutualInfoRate n pX P_Y pXgivenY =
    (sourceEntropyBits pX - conditionalEntropyBits P_Y pXgivenY) / n := rfl
/-- Pointwise evaluation of `normalizedMutualInfoRate`. -/
@[simp, grind =] theorem normalizedMutualInfoRate_apply (n : ℕ) (pX : Fin M → ℝ) (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) : normalizedMutualInfoRate n pX P_Y pXgivenY =
    (sourceEntropyBits pX - conditionalEntropyBits P_Y pXgivenY) / n := rfl
/-- Nonnegativity of $I_n(X; Y) \ge 0$. -/
theorem normalizedMutualInfoRate_nonneg (n : ℕ) (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ) (hpX_int : ∀ i, pX i = ∫ y, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1) :
    0 ≤ normalizedMutualInfoRate n pX P_Y pXgivenY :=
  div_nonneg (sub_nonneg.mpr (conditionalEntropyBits_le_sourceEntropyBits P_Y pX pXgivenY
    hpX_int hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum)) (Nat.cast_nonneg n)
end MeasCondEntropy
/-- Code-rate upper bound for any `(k, n)` binary block code ($M = 2^k$): $I_n(X; Y) \le k/n$. -/
theorem normalizedMutualInfoRate_le_codeRate {k n : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) (pX : Fin (2 ^ k) → ℝ) (pXgivenY : Fin (2 ^ k) → β → ℝ)
    (hpX_nn : ∀ i, 0 ≤ pX i) (hpX_sum : ∑ i, pX i = 1) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1) :
    normalizedMutualInfoRate n pX P_Y pXgivenY ≤ codeRate k n := by
  rw [normalizedMutualInfoRate_def, codeRate_apply]; exact div_le_div_of_nonneg_right
    (by linarith [sourceEntropyBits_le_of_card_pow_two hpX_nn hpX_sum,
      conditionalEntropyBits_nonneg P_Y pXgivenY hpXgivenY_nn hpXgivenY_sum]) (Nat.cast_nonneg n)
end EntropyAndRate

/-! ### Canonical `PaperLib` Bridges for Conditional Entropy and Mutual Information -/
section PaperLibBridges
open InformationTheory
section DiscreteBridges
variable {M : ℕ} {β : Type*}
private lemma jointPMF_apply (p : PMF (Fin M)) (W : Fin M → PMF β) (i : Fin M) (y : β) :
    (p.bind fun x ↦ (W x).map (x, ·)) (i, y) = p i * W i y := by
  rw [PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb
      simp [hb.symm]
  · intro x hx
    simp [PMF.map_apply, hx.symm]
private lemma map_fst_jointPMF (p : PMF (Fin M)) (W : Fin M → PMF β) :
    (p.bind fun x ↦ (W x).map (x, ·)).map Prod.fst = p := by
  ext i
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · simp [(W i).tsum_coe]
  · intro x hx
    simp [hx.symm]
private lemma map_snd_jointPMF (p : PMF (Fin M)) (W : Fin M → PMF β) :
    (p.bind fun x ↦ (W x).map (x, ·)).map Prod.snd = p.bind W := by
  rw [PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  exact PMF.map_id (W a)
private lemma toReal_bind_apply (p : PMF (Fin M)) (W : Fin M → PMF β) (y : β) :
    ((p.bind W) y).toReal = ∑ i : Fin M, (p i).toReal * (W i y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p i) (PMF.apply_ne_top (W i) y)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul
variable [MeasurableSpace β] [MeasurableSingletonClass β]
private lemma compProd_discreteChannelToKernel_eq [Finite β] (p : PMF (Fin M))
    (W : Fin M → PMF β) :
    p.toMeasure ⊗ₘ discreteChannelToKernel W = (p.bind fun x ↦ (W x).map (x, ·)).toMeasure := by
  refine Measure.ext_of_singleton fun z ↦ ?_
  rcases z with ⟨i, y⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), jointPMF_apply,
    Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype, Finset.sum_eq_single i]
  · rw [discreteChannelToKernel_apply,
      show Prod.mk i ⁻¹' {(i, y)} = {y} by ext b; simp,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  · intro x _ hx
    rw [show Prod.mk x ⁻¹' {(i, y)} = ∅ by ext b; simp [hx], measure_empty, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
/-- Bridge between `conditionalEntropyBits` for `(p, W)` and `pmfCondEntropyReal`. -/
theorem conditionalEntropyBits_eq_pmfCondEntropyReal_div [Fintype β] (p : PMF (Fin M))
    (W : Fin M → PMF β) :
    conditionalEntropyBits (p.bind W).toMeasure
      (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
    pmfCondEntropyReal (p.bind fun x ↦ (W x).map (x, ·)) / Real.log 2 := by
  rw [conditionalEntropyBits_def, PMF.integral_eq_sum, pmfCondEntropyReal_def,
    map_snd_jointPMF, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal = (p i).toReal * (W i y).toReal
    by rw [jointPMF_apply, ENNReal.toReal_mul]]
  by_cases hout0 : ((p.bind W) y).toReal = 0
  · have hle : (p i).toReal * (W i y).toReal ≤ 0 := (Finset.single_le_sum (fun _ _ ↦ by
      positivity) (Finset.mem_univ i)).trans_eq (hout0 ▸ (toReal_bind_apply p W y).symm)
    rw [hout0, le_antisymm hle (by positivity)]; norm_num
  · by_cases hq0 : (p i).toReal * (W i y).toReal = 0
    · rw [hq0]; norm_num
    · rw [Real.logb, Real.log_div hq0 hout0, Real.log_div hout0 hq0]; field_simp [hout0]; ring
/-- Bridge between `conditionalEntropyBits` for `(p, W)` and `condEntropyReal`. -/
theorem conditionalEntropyBits_eq_condEntropyReal_div [Fintype β] (p : PMF (Fin M))
    (W : Fin M → PMF β) :
    conditionalEntropyBits (p.bind W).toMeasure
      (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
    condEntropyReal (p.bind fun x ↦ (W x).map (x, ·)).toMeasure / Real.log 2 := by
  rw [conditionalEntropyBits_eq_pmfCondEntropyReal_div, condEntropyReal_toMeasure_eq_pmf]
/-- Bridge between `sourceEntropyBits - conditionalEntropyBits` and `mutualInfo / log 2`. -/
theorem sourceEntropyBits_sub_conditionalEntropyBits_eq_toReal_mutualInfo_div [Finite β]
    (p : PMF (Fin M)) (W : Fin M → PMF β) :
    sourceEntropyBits (fun i ↦ (p i).toReal) -
      conditionalEntropyBits (p.bind W).toMeasure
        (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
      (mutualInfo (p.bind fun x ↦ (W x).map (x, ·)).toMeasure).toReal / Real.log 2 := by
  let _ := Fintype.ofFinite β; let q := p.bind fun x ↦ (W x).map (x, ·)
  have hfst : q.toMeasure.fst = p.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_jointPMF]
  have hmi := toReal_mutualInfo_eq q.toMeasure
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal q.toMeasure
  rw [hfst, shannonEntropyReal_toMeasure] at hmi
  rw [sourceEntropyBits_eq_pmfShannonEntropyReal_div,
    conditionalEntropyBits_eq_condEntropyReal_div, ← sub_div]; congr 1; linarith
/-- Bridge between `sourceEntropyBits - conditionalEntropyBits` and `channelMutualInfo`. -/
theorem sourceEntropyBits_sub_conditionalEntropyBits_eq_channelMutualInfo [Finite β]
    (p : PMF (Fin M)) (W : Fin M → PMF β) :
    sourceEntropyBits (fun i ↦ (p i).toReal) -
      conditionalEntropyBits (p.bind W).toMeasure
        (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
      (channelMutualInfo p.toMeasure (discreteChannelToKernel W)).toReal / Real.log 2 := by
  rw [sourceEntropyBits_sub_conditionalEntropyBits_eq_toReal_mutualInfo_div,
    channelMutualInfo_def, compProd_discreteChannelToKernel_eq]
/-- Bridge between `normalizedMutualInfoRate` and `channelMutualInfo / log 2 / n`. -/
theorem normalizedMutualInfoRate_eq_channelMutualInfo_div [Finite β] (n : ℕ) (p : PMF (Fin M))
    (W : Fin M → PMF β) :
    normalizedMutualInfoRate n (fun i ↦ (p i).toReal) (p.bind W).toMeasure
      (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
    (channelMutualInfo p.toMeasure (discreteChannelToKernel W)).toReal / Real.log 2 / n := by
  rw [normalizedMutualInfoRate_def,
    sourceEntropyBits_sub_conditionalEntropyBits_eq_channelMutualInfo]
/-- Bridge between `normalizedMutualInfoRate` and `mutualInfo / log 2 / n`. -/
theorem normalizedMutualInfoRate_eq_toReal_mutualInfo_div [Finite β] (n : ℕ) (p : PMF (Fin M))
    (W : Fin M → PMF β) :
    normalizedMutualInfoRate n (fun i ↦ (p i).toReal) (p.bind W).toMeasure
      (fun i y ↦ ((p.bind fun x ↦ (W x).map (x, ·)) (i, y)).toReal / ((p.bind W) y).toReal) =
    (mutualInfo (p.bind fun x ↦ (W x).map (x, ·)).toMeasure).toReal / Real.log 2 / n := by
  rw [normalizedMutualInfoRate_def,
    sourceEntropyBits_sub_conditionalEntropyBits_eq_toReal_mutualInfo_div]
end DiscreteBridges
private lemma klFun_div_eq_sub_add {a b : ℝ} (hb : b ≠ 0) :
    klFun (a / b) = b⁻¹ * (a * Real.log a) - b⁻¹ * (Real.log b + 1) * a + 1 := by
  rw [klFun_apply]; by_cases ha : a = 0 <;> [simp [ha]; (rw [Real.log_div ha hb]; ring)]
/-- General measurable-space mutual-information identity via `klDiv_eq_integral_klFun`. -/
theorem toReal_mutualInfo_div_eq_sourceEntropyBits_sub {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y] (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ)
    (P_XY : Measure (Fin M × β)) (hpX_int : ∀ i, pX i = ∫ y, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y, ∑ i, pXgivenY i y = 1) (hPXY : P_XY =
      (Measure.count.prod P_Y).withDensity (fun z ↦ ENNReal.ofReal (pXgivenY z.1 z.2))) :
    (mutualInfo P_XY).toReal / Real.log 2 =
      sourceEntropyBits pX - conditionalEntropyBits P_Y pXgivenY := by
  have hint := fun i ↦ integrable_condPosterior_and_mul_log P_Y pXgivenY
    hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum i
  have hf_meas := measurable_fin_prod pXgivenY hpXgivenY_meas
  have hpX_nn : ∀ i, 0 ≤ pX i := fun i ↦ hpX_int i ▸ integral_nonneg (hpXgivenY_nn i)
  have hSnd : P_XY.snd = P_Y := by
    ext s hs; have hs' : MeasurableSet ((Set.univ : Set (Fin M)) ×ˢ s) := MeasurableSet.univ.prod hs
    rw [Measure.snd_apply hs, ← Set.univ_prod, hPXY, withDensity_apply _ hs', ← lintegral_indicator
      hs', lintegral_prod_symm _ (hf_meas.ennreal_ofReal.indicator hs').aemeasurable]
    simp_rw [lintegral_count, tsum_fintype, show ∀ y : β, (∑ i : Fin M, (Set.univ ×ˢ s).indicator
        (fun z : Fin M × β ↦ ENNReal.ofReal (pXgivenY z.1 z.2)) (i, y)) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y from fun y ↦ by by_cases hy : y ∈ s <;>
      simp [hy, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hpXgivenY_nn i y), hpXgivenY_sum y],
      lintegral_indicator hs, setLIntegral_one]
  have hFst : P_XY.fst = Measure.count.withDensity (fun i ↦ ENNReal.ofReal (pX i)) := by
    ext t ht; have ht' : MeasurableSet (t ×ˢ (Set.univ : Set β)) := ht.prod MeasurableSet.univ
    rw [Measure.fst_apply ht, ← Set.prod_univ, hPXY, withDensity_apply _ ht',
      ← lintegral_indicator ht', lintegral_prod _
        (hf_meas.ennreal_ofReal.indicator ht').aemeasurable,
      withDensity_apply _ ht, ← lintegral_indicator ht]
    refine lintegral_congr fun i ↦ ?_; by_cases hi : i ∈ t
    · simp only [mem_prod, hi, mem_univ, and_self, indicator_of_mem]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint i).1 (ae_of_all _ (hpXgivenY_nn i)),
        ← hpX_int i]
    · simp [hi]
  let ν : Measure (Fin M × β) := P_XY.fst.prod P_Y
  have hprobXY : IsProbabilityMeasure P_XY := ⟨by
    rw [← Set.preimage_univ (f := Prod.snd), ← Measure.snd_apply .univ, hSnd, measure_univ]⟩
  have := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hprobXY
  have hpx_meas : Measurable (fun z : Fin M × β ↦ ENNReal.ofReal (pX z.1)) :=
    (Measurable.of_discrete.comp measurable_fst).ennreal_ofReal
  have hg_meas : Measurable (fun z : Fin M × β ↦ ENNReal.ofReal (pXgivenY z.1 z.2 / pX z.1)) :=
    (hf_meas.div (Measurable.of_discrete.comp measurable_fst)).ennreal_ofReal
  have hPXY_dens : P_XY =
      ν.withDensity (fun z : Fin M × β ↦ ENNReal.ofReal (pXgivenY z.1 z.2 / pX z.1)) := by
    rw [show ν = (Measure.count.prod P_Y).withDensity (fun z ↦ ENNReal.ofReal (pX z.1)) by
      dsimp [ν]; rw [hFst, prod_withDensity_left Measurable.of_discrete.ennreal_ofReal],
      ← withDensity_mul _ hpx_meas hg_meas, hPXY]
    refine withDensity_congr_ae ((Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      hf_meas.ennreal_ofReal (hpx_meas.mul hg_meas))).mpr (ae_of_all _ fun i ↦ ?_))
    by_cases hi0 : pX i = 0
    · exact ((integral_eq_zero_iff_of_nonneg (hpXgivenY_nn i) (hint i).1).mp
        (hi0 ▸ (hpX_int i).symm)).mono fun y hy ↦ by simp [hi0, hy]
    · exact ae_of_all _ fun y ↦ by
        simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hpX_nn i), mul_div_cancel₀ _ hi0]
  have hac : P_XY ≪ ν := hPXY_dens ▸ withDensity_absolutelyContinuous _ _
  have hrn := hPXY_dens ▸ Measure.rnDeriv_withDensity ν hg_meas
  have hkl_meas : Measurable (fun z : Fin M × β ↦ klFun (pXgivenY z.1 z.2 / pX z.1)) := by
    have hm : Measurable (fun z : Fin M × β ↦ pXgivenY z.1 z.2 / pX z.1) :=
      hf_meas.div (Measurable.of_discrete.comp measurable_fst)
    simp_rw [klFun_apply]; exact ((hm.mul (Real.measurable_log.comp hm)).add_const 1).sub hm
  have hint_prod : Integrable (fun z : Fin M × β ↦ klFun (pXgivenY z.1 z.2 / pX z.1)) ν := by
    refine (integrable_prod_iff hkl_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun i ↦ ?_, Integrable.of_finite⟩
    by_cases hi0 : pX i = 0
    · simp only [hi0, div_zero, klFun_zero]; exact integrable_const _
    · simp_rw [klFun_div_eq_sub_add hi0]
      exact (((hint i).2.const_mul _).sub ((hint i).1.const_mul _)).add (integrable_const 1)
  have hmi_eq : (mutualInfo P_XY).toReal =
      ∑ i : Fin M, pX i * ∫ y : β, klFun (pXgivenY i y / pX i) ∂P_Y := by
    rw [mutualInfo_def, show P_XY.fst.prod P_XY.snd = ν by rw [hSnd],
      toReal_klDiv_eq_integral_klFun hac, integral_congr_ae (hrn.mono fun z hz ↦ by
        rw [hz, ENNReal.toReal_ofReal (div_nonneg (hpXgivenY_nn z.1 z.2) (hpX_nn z.1))]),
      integral_prod _ hint_prod]
    dsimp only [ν]; rw [hFst, TauCeti.Probability.integral_withDensity_ofReal
      Measurable.of_discrete.aemeasurable (ae_of_all _ hpX_nn), integral_count]
    simp only [smul_eq_mul]
  have hslice : ∀ i : Fin M, pX i * ∫ y : β, klFun (pXgivenY i y / pX i) ∂P_Y =
      (∫ y : β, pXgivenY i y * Real.log (pXgivenY i y) ∂P_Y) - pX i * Real.log (pX i) := fun i ↦ by
    by_cases hi0 : pX i = 0
    · have hzero := (integral_eq_zero_iff_of_nonneg (hpXgivenY_nn i) (hint i).1).mp
        (hi0 ▸ (hpX_int i).symm)
      rw [hi0, zero_mul, zero_mul, sub_zero,
        integral_eq_zero_of_ae (hzero.mono fun y h ↦ by simp [h])]
    · simp_rw [klFun_div_eq_sub_add hi0]
      have hsub : Integrable (fun y : β ↦ (pX i)⁻¹ * (pXgivenY i y * Real.log (pXgivenY i y)) -
          (pX i)⁻¹ * (Real.log (pX i) + 1) * pXgivenY i y) P_Y :=
        ((hint i).2.const_mul _).sub ((hint i).1.const_mul _)
      rw [integral_add hsub (integrable_const 1), integral_sub ((hint i).2.const_mul _)
        ((hint i).1.const_mul _), integral_const_mul, integral_const_mul, integral_const,
        probReal_univ, one_smul, ← hpX_int i]; field_simp [hi0]; ring
  rw [hmi_eq]; simp_rw [hslice, Finset.sum_sub_distrib]; rw [sourceEntropyBits_def,
    conditionalEntropyBits_eq_neg_div_log2 P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum]
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div]; ring
end PaperLibBridges

/-! ### Decoding Error Probability, MAP / MIND Optimality, and Strict Separation (Eq. 23) -/
section ErrorProbability
variable {M : ℕ} {β : Type*} [MeasurableSpace β]
/-- Joint-measure decoding error probability $P_e = 1 - P[\mathbf{x} = \hat{\mathbf{x}}(y)]$. -/
noncomputable def decodingErrorProb (P_XY : Measure (Fin M × β)) (g : β → Fin M) : ℝ :=
  1 - (P_XY {z : Fin M × β | z.1 = g z.2}).toReal
/-- Definitional unfolding of `decodingErrorProb`. -/
theorem decodingErrorProb_def (P_XY : Measure (Fin M × β)) (g : β → Fin M) :
    decodingErrorProb P_XY g = 1 - (P_XY {z : Fin M × β | z.1 = g z.2}).toReal := rfl
/-- Pointwise evaluation of `decodingErrorProb`. -/
@[simp, grind =] theorem decodingErrorProb_apply (P_XY : Measure (Fin M × β)) (g : β → Fin M) :
    decodingErrorProb P_XY g = 1 - (P_XY {z : Fin M × β | z.1 = g z.2}).toReal := rfl
/-- Posterior error probability $P_e = 1 - \mathbb{E}[P_{X|Y}(\hat{\mathbf{x}}(y) \mid y)]$. -/
noncomputable def posteriorDecodingErrorProb (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ)
    (g : β → Fin M) : ℝ := 1 - ∫ y : β, pXgivenY (g y) y ∂P_Y
/-- Definitional unfolding of `posteriorDecodingErrorProb`. -/
theorem posteriorDecodingErrorProb_def (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ)
    (g : β → Fin M) :
    posteriorDecodingErrorProb P_Y pXgivenY g = 1 - ∫ y : β, pXgivenY (g y) y ∂P_Y := rfl
/-- Pointwise evaluation of `posteriorDecodingErrorProb`. -/
@[simp, grind =] theorem posteriorDecodingErrorProb_apply (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) (g : β → Fin M) :
    posteriorDecodingErrorProb P_Y pXgivenY g = 1 - ∫ y : β, pXgivenY (g y) y ∂P_Y := rfl
/-- Equivalence between `decodingErrorProb` and `posteriorDecodingErrorProb`. -/
theorem decodingErrorProb_eq_posteriorDecodingErrorProb {μ_Y : Measure β} [SigmaFinite μ_Y]
    {P_Y : Measure β} {P_XY : Measure (Fin M × β)} {pY : β → ℝ} {pXY pXgivenY : Fin M → β → ℝ}
    (hpY_meas : Measurable pY) (hpY_nn : ∀ y, 0 ≤ pY y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y))) (hPXY : P_XY =
      (Measure.count.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (pXY z.1 z.2)))
    (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hbayes : ∀ i y, pXgivenY i y * pY y = pXY i y) (g : β → Fin M) (hg : Measurable g) :
    decodingErrorProb P_XY g = posteriorDecodingErrorProb P_Y pXgivenY g := by
  rw [decodingErrorProb_def, posteriorDecodingErrorProb_def]; congr 1
  let S : Set (Fin M × β) := {z : Fin M × β | z.1 = g z.2}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hS_ind : (fun z : Fin M × β ↦ S.indicator (fun w ↦ ENNReal.ofReal (pXY w.1 w.2)) z) =
      fun z ↦ if z.1 = g z.2 then ENNReal.ofReal (pXgivenY (g z.2) z.2 * pY z.2) else 0 := by
    ext ⟨i, y⟩; by_cases hi : i = g y <;> simp [S, hi, hbayes]
  have hg_eval : Measurable (fun y : β ↦ pXgivenY (g y) y) :=
    (measurable_fin_prod pXgivenY hpXgivenY_meas).comp (hg.prodMk measurable_id)
  have hlin : P_XY S = ∫⁻ y : β, ENNReal.ofReal (pXgivenY (g y) y * pY y) ∂μ_Y := by
    rw [hPXY, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas, hS_ind,
      lintegral_prod_symm _ (Measurable.ite hS_meas ((hg_eval.mul hpY_meas).comp measurable_snd :
        Measurable fun z ↦ pXgivenY (g z.2) z.2 * pY z.2).ennreal_ofReal
        measurable_const).aemeasurable]
    exact lintegral_congr fun y ↦ by
      rw [lintegral_count, tsum_eq_single (g y)] <;> [simp; (intro i hi; simp [hi])]
  have hRHS_lin : ∫⁻ y : β, ENNReal.ofReal (pXgivenY (g y) y) ∂P_Y =
      ∫⁻ y : β, ENNReal.ofReal (pXgivenY (g y) y * pY y) ∂μ_Y := by
    rw [hPY, lintegral_withDensity_eq_lintegral_mul₀ hpY_meas.ennreal_ofReal.aemeasurable
      hg_eval.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hpY_nn y)).symm.trans (by rw [mul_comm])
  rw [hlin, ← hRHS_lin, ← integral_toReal hg_eval.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ ENNReal.toReal_ofReal (hpXgivenY_nn (g y) y))
/-- Optimality of MAP decoding for decoding error probability. -/
theorem posteriorDecodingErrorProb_le_of_isMAP (P_Y : Measure β) (pXgivenY : Fin M → β → ℝ)
    (gStar g : β → Fin M) (hMAP : ∀ y i, pXgivenY i y ≤ pXgivenY (gStar y) y)
    (hintStar : Integrable (fun y ↦ pXgivenY (gStar y) y) P_Y)
    (hintG : Integrable (fun y ↦ pXgivenY (g y) y) P_Y) :
    posteriorDecodingErrorProb P_Y pXgivenY gStar ≤ posteriorDecodingErrorProb P_Y pXgivenY g :=
  sub_le_sub_left (integral_mono hintG hintStar fun y ↦ hMAP y (g y)) 1
/-- Exact Bayes minimum error probability identity for any MAP decoder `gStar`. -/
theorem posteriorDecodingErrorProb_optimal_eq [NeZero M] (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) (gStar : β → Fin M)
    (hMAP : ∀ (y : β) (i : Fin M), pXgivenY i y ≤ pXgivenY (gStar y) y) :
    posteriorDecodingErrorProb P_Y pXgivenY gStar =
      1 - ∫ y : β, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y) ∂P_Y := by
  rw [posteriorDecodingErrorProb_def]; congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ le_antisymm
    (Finset.le_sup' (pXgivenY · y) (Finset.mem_univ (gStar y)))
    (Finset.sup'_le Finset.univ_nonempty (pXgivenY · y) fun i _ ↦ hMAP y i))
/-- Supervised MIND decoders at `D*` minimize `posteriorDecodingErrorProb` under positivity. -/
theorem posteriorDecodingErrorProb_le_of_isSupervisedMINDDecoder (P_Y : Measure β) (pY : β → ℝ)
    (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (gStar g : β → Fin M)
    (hpY : ∀ y, 0 < pY y) (hjoint : ∀ i y, 0 < pX i * pYgivenX i y)
    (hbayes : ∀ i y, pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMIND : IsSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) gStar)
    (hintStar : Integrable (fun y ↦ pXgivenY (gStar y) y) P_Y)
    (hintG : Integrable (fun y ↦ pXgivenY (g y) y) P_Y) :
    posteriorDecodingErrorProb P_Y pXgivenY gStar ≤ posteriorDecodingErrorProb P_Y pXgivenY g := by
  have hMAP : ∀ (y : β) (i : Fin M), pXgivenY i y ≤ pXgivenY (gStar y) y := fun y i ↦ by
    have hscore := (isSupervisedMINDDecoder_iff _ _).mp hMIND y i
    rw [supervisedDecoderScore_optimal_eq (hpY y) (hjoint i y).le (hbayes i y),
      supervisedDecoderScore_optimal_eq (hpY y) (hjoint (gStar y) y).le (hbayes (gStar y) y),
      posteriorInfo_apply, posteriorInfo_apply, neg_neg, neg_neg, Real.logb, Real.logb,
      div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at hscore
    have hpos (j : Fin M) : 0 < pXgivenY j y :=
      (eq_div_of_mul_eq (hpY y).ne' (hbayes j y)).symm ▸ div_pos (hjoint j y) (hpY y)
    exact (Real.log_le_log_iff (hpos i) (hpos (gStar y))).mp hscore
  exact posteriorDecodingErrorProb_le_of_isMAP P_Y pXgivenY gStar g hMAP hintStar hintG
/-- Ratio supervised MIND decoders at `D*` minimize `posteriorDecodingErrorProb`. -/
theorem posteriorDecodingErrorProb_le_of_isRatioSupervisedMINDDecoder (P_Y : Measure β)
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (gStar g : β → Fin M)
    (hpY : ∀ y, 0 < pY y) (hjoint : ∀ i y, 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ i y, pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMIND : IsRatioSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) gStar)
    (hintStar : Integrable (fun y ↦ pXgivenY (gStar y) y) P_Y)
    (hintG : Integrable (fun y ↦ pXgivenY (g y) y) P_Y) :
    posteriorDecodingErrorProb P_Y pXgivenY gStar ≤ posteriorDecodingErrorProb P_Y pXgivenY g := by
  refine posteriorDecodingErrorProb_le_of_isMAP P_Y pXgivenY gStar g ?_ hintStar hintG
  simpa only [isLogMAPDecoder_iff, id_eq] using
    (isRatioSupervisedMINDDecoder_optimal_iff_isLogMAPDecoder pY pX pYgivenX pXgivenY gStar hpY
      hjoint hbayes).mp hMIND
/-- Measurable ratio supervised MIND decoders at `D*` minimize `decodingErrorProb P_XY`. -/
theorem decodingErrorProb_le_of_isRatioSupervisedMINDDecoder {μ_Y : Measure β} [SigmaFinite μ_Y]
    {P_Y : Measure β} {P_XY : Measure (Fin M × β)} (pY : β → ℝ) (pX : Fin M → ℝ)
    (pYgivenX : Fin M → β → ℝ) {pXY : Fin M → β → ℝ} (pXgivenY : Fin M → β → ℝ)
    (gStar g : β → Fin M) (hpY_meas : Measurable pY) (hpY : ∀ y, 0 < pY y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y))) (hPXY : P_XY =
      (Measure.count.prod μ_Y).withDensity (fun z ↦ ENNReal.ofReal (pXY z.1 z.2)))
    (hpXgivenY_meas : ∀ i, Measurable (pXgivenY i)) (hpXgivenY_nn : ∀ i y, 0 ≤ pXgivenY i y)
    (hjoint : ∀ i y, 0 ≤ pX i * pYgivenX i y) (hbayes_xy : ∀ i y, pXgivenY i y * pY y = pXY i y)
    (hbayes : ∀ i y, pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMIND : IsRatioSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) gStar)
    (hgStar : Measurable gStar) (hg : Measurable g)
    (hintStar : Integrable (fun y ↦ pXgivenY (gStar y) y) P_Y)
    (hintG : Integrable (fun y ↦ pXgivenY (g y) y) P_Y) :
    decodingErrorProb P_XY gStar ≤ decodingErrorProb P_XY g := by
  have heq (h : β → Fin M) (hh : Measurable h) := decodingErrorProb_eq_posteriorDecodingErrorProb
    hpY_meas (fun y ↦ (hpY y).le) hPY hPXY hpXgivenY_meas hpXgivenY_nn hbayes_xy h hh
  rw [heq gStar hgStar, heq g hg]
  exact posteriorDecodingErrorProb_le_of_isRatioSupervisedMINDDecoder P_Y pY pX pYgivenX pXgivenY
    gStar g hpY hjoint hbayes hMIND hintStar hintG
/-- Strict error-probability separation on a positive-measure set `S` (Eq. 23). -/
theorem posteriorDecodingErrorProb_lt_of_strict_on_pos_measure (P_Y : Measure β)
    (pXgivenY : Fin M → β → ℝ) (gStar g : β → Fin M) {S : Set β}
    (hMAP : ∀ y i, pXgivenY i y ≤ pXgivenY (gStar y) y)
    (hintStar : Integrable (fun y ↦ pXgivenY (gStar y) y) P_Y)
    (hintG : Integrable (fun y ↦ pXgivenY (g y) y) P_Y) (hS_meas : MeasurableSet S)
    (hS_pos : 0 < P_Y S) (hS_strict : ∀ y ∈ S, pXgivenY (g y) y < pXgivenY (gStar y) y) :
    posteriorDecodingErrorProb P_Y pXgivenY gStar < posteriorDecodingErrorProb P_Y pXgivenY g := by
  rw [posteriorDecodingErrorProb_def, posteriorDecodingErrorProb_def, sub_lt_sub_iff_left,
    ← sub_pos, ← integral_sub hintStar hintG]
  have hnn : ∀ y, 0 ≤ pXgivenY (gStar y) y - pXgivenY (g y) y := fun y ↦ sub_nonneg.mpr (hMAP y _)
  refine (lt_of_le_of_ne (setIntegral_nonneg hS_meas fun y _ ↦ hnn y) fun h0 ↦ ?_).trans_le
    (setIntegral_le_integral (s := S) (hintStar.sub hintG) (ae_of_all _ hnn))
  have hsub : S ⊆ {y | pXgivenY (gStar y) y - pXgivenY (g y) y ≠ 0} :=
    fun y hy ↦ (sub_pos.mpr (hS_strict y hy)).ne'
  exact hS_pos.ne' ((Measure.restrict_apply_self P_Y S).symm.trans (measure_mono_null hsub
    (ae_iff.mp ((integral_eq_zero_iff_of_nonneg hnn (hintStar.sub hintG).restrict).mp h0.symm))))
end ErrorProbability
end Papers.arxiv_2205_07061
