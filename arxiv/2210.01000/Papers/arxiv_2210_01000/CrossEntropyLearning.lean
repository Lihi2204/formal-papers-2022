module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
   Training Deep Learning Classification Systems", arXiv:2210.01000 (v1),
   https://arxiv.org/abs/2210.01000. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cross-Entropy Loss as Conditional Entropy Learning and Entropy Estimation Bounds

Formalization of Sections 3 and 4 (together with Appendices A2 and A3) of Yi, Zhang, Chen, Liu,
and Shao, *Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems* (`arXiv:2210.01000v1`).

## Main declarations

- Empirical distributions and loss objectives:
  - `oneHotCondPMF`, `oneHotCondPMF_apply`, `oneHotCondPMF_toReal`, `support_oneHotCondPMF`
  - `labelSmoothingCondPMF`, `labelSmoothingCondPMF_apply`, `labelSmoothingCondPMF_toReal`,
    `labelSmoothingCondPMF_zero`, `support_labelSmoothingCondPMF_of_lt`
  - `empiricalMarginalX`, `empiricalMarginalX_apply`, `empiricalMarginalX_toReal`,
    `empiricalMarginalX_apply_of_distinct`, `empiricalMarginalY`, `empiricalMarginalY_apply`,
    `empiricalMarginalY_toReal`, `empiricalCondY`, `empiricalCondY_apply`, `empiricalCondY_toReal`,
    `empiricalCondY_of_distinct`
  - `empiricalCelLoss`, `empiricalCelLoss_oneHot`, `empiricalCelLoss_labelSmoothing`,
    `learnedMarginalY`, `learnedMarginalY_uniform`, `learnedMarginalY_eq_sum_empiricalMarginalX`,
    `learnedMarginalPMF`, `empiricalMarginalCrossEnt`, `milMultiObjLoss`, `milRegularizedLoss`,
    `milEmpiricalMI`, `paretoOptimal_of_minimizes_milRegularizedLoss`
- Real cross-entropy, KL divergence, and Gibbs' inequality:
  - `crossEntropyReal`, `klDivReal`, `crossEntropyReal_self`, `klDivReal_self`,
    `klDivReal_eq_discreteKLDiv`, `klDivReal_nonneg`,
    `crossEntropyReal_eq_toReal_pmfCrossEntropy`,
    `crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal`, `klDivReal_eq_zero_iff`
  - `pmfShannonEntropyReal_le_crossEntropyReal`, `pmfShannonEntropyReal_le_crossEntropyReal_of_pos`,
    `crossEntropyReal_eq_pmfShannonEntropyReal_iff`, `sInf_crossEntropyReal_eq`,
    `sInf_crossEntropyReal_support_eq`, `pmfShannonEntropy_le_pmfCrossEntropy_fin`,
    `pmfCrossEntropy_eq_pmfShannonEntropy_fin_iff`, `sInf_pmfCrossEntropy_fin_eq`,
    `empiricalMarginalCrossEnt_eq_crossEntropyReal`,
    `pmfShannonEntropyReal_le_empiricalMarginalCrossEnt`,
    `avg_pmfShannonEntropyReal_le_empiricalCelLoss`
- Generalized cross-entropy and entropy estimation bounds:
  - `genCrossEntropy`, `genCrossEntropy_mul_ratio_eq`, `genCrossEntropy_mul_ratio_lt_entropy`,
    `genCrossEntropy_div_ratio_eq`, `pmfShannonEntropyReal_le_genCrossEntropy`,
    `pmfShannonEntropyReal_eq_genCrossEntropy_iff`, `sInf_genCrossEntropy_eq`,
    `sInf_genCrossEntropy_eq_entropy_iff`
  - `sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal`,
    `sum_sub_mul_log_inv_left_eq_entropy_sub_sub_klDivReal`,
    `sum_sub_mul_log_inv_le_entropy_sub`, `entropy_sub_le_sum_sub_mul_log_inv`,
    `entropy_sub_bounds`, `entropy_sub_eq_upper_iff`, `entropy_sub_eq_lower_iff`,
    `sum_sub_mul_log_inv_le_entropy_sub_of_pos`, `entropy_sub_le_sum_sub_mul_log_inv_of_pos`,
    `entropy_sub_bounds_of_pos`, `entropy_sub_eq_upper_iff_of_pos`,
    `entropy_sub_eq_lower_iff_of_pos`, `sum_sub_mul_log_inv_gap_eq_jeffreys`
- Concrete domain witness:
  - `exists_dataset_and_distributions_witness`

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- Section 3 (`\label{Sec:CrossEntropyLossTrainingAsConditionalEntropyEstimation}`):
  - `\label{Eq:CondEntLoss}`: `empiricalCelLoss`, `empiricalCelLoss_def`
  - `\label{Eq:EmpiricalLabelConditionalDistribution}`: `oneHotCondPMF`, `oneHotCondPMF_apply`
  - `\label{Eq:LabSmthReg}`: `labelSmoothingCondPMF`, `labelSmoothingCondPMF_apply`
  - `\label{Eq:CondEntLoss_OneHot}`: `empiricalCelLoss_oneHot`
  - `\label{Eq:XType}`: `empiricalMarginalX`, `empiricalMarginalX_apply`,
    `empiricalMarginalX_apply_of_distinct`
  - `\label{Eq:UType}`: `empiricalMarginalY`, `empiricalMarginalY_apply`
  - `\label{Thm:EntEstViaCrossEnt}` & Appendix A2:
    `pmfShannonEntropyReal_le_crossEntropyReal`, `crossEntropyReal_eq_pmfShannonEntropyReal_iff`,
    `sInf_crossEntropyReal_eq`, `genCrossEntropy`, `genCrossEntropy_mul_ratio_eq`,
    `genCrossEntropy_div_ratio_eq`, `pmfShannonEntropyReal_le_genCrossEntropy`,
    `pmfShannonEntropyReal_eq_genCrossEntropy_iff`, `sInf_genCrossEntropy_eq`
- Section 4 (`\label{Sec:TrainingClassifiersViaMutualInformationEstimation}`):
  - `\label{Eq:MarginalDistributionFromLearnedJointDistribution}`:
    `learnedMarginalY`, `learnedMarginalY_uniform`, `learnedMarginalY_eq_sum_empiricalMarginalX`
  - `\label{Eq:MIAlterEstParametericMethod_MargDistFromLearnedJointDist}`:
    `milMultiObjLoss`, `milEmpiricalMI`
  - `\label{Eq:MIAlterEstParametericMethodEquivalentRegluarizedForm}`:
    `milRegularizedLoss`, `milRegularizedLoss_eq`, `paretoOptimal_of_minimizes_milRegularizedLoss`
  - `\label{Eq:MutualInfoNaive}`: `empiricalCondY`, `empiricalCondY_apply`
  - `\label{Thm:EntEstBound}` & Appendix A3:
    `sum_sub_mul_log_inv_le_entropy_sub`, `entropy_sub_le_sum_sub_mul_log_inv`,
    `entropy_sub_bounds`, `entropy_sub_eq_upper_iff`, `entropy_sub_eq_lower_iff`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_01000

section EmpiricalDistributionsAndLosses

/-- One-hot empirical conditional label distribution $\hat{P}_{Y|X}(\cdot \mid x_i) = \delta_{y_i}$
on `Fin C`. -/
def oneHotCondPMF {C : ℕ} (y₀ : Fin C) : PMF (Fin C) := PMF.pure y₀

/-- Definitional unfolding of `oneHotCondPMF`. -/
lemma oneHotCondPMF_def {C : ℕ} (y₀ : Fin C) : oneHotCondPMF y₀ = PMF.pure y₀ := rfl

/-- Pointwise evaluation of `oneHotCondPMF y₀`. -/
@[simp, grind =] lemma oneHotCondPMF_apply {C : ℕ} (y₀ y : Fin C) :
    oneHotCondPMF y₀ y = if y = y₀ then 1 else 0 := by
  by_cases h : y = y₀ <;> simp [oneHotCondPMF_def, h]

/-- `oneHotCondPMF y₀` assigns mass `1` to `y₀`. -/
lemma oneHotCondPMF_apply_self {C : ℕ} (y₀ : Fin C) :
    oneHotCondPMF y₀ y₀ = 1 := by simp

/-- `oneHotCondPMF y₀` assigns mass `0` to every `y ≠ y₀`. -/
lemma oneHotCondPMF_apply_of_ne {C : ℕ} {y₀ y : Fin C} (hy : y ≠ y₀) :
    oneHotCondPMF y₀ y = 0 := by simp [hy]

/-- Real-valued pointwise evaluation of `oneHotCondPMF y₀`. -/
@[grind =] lemma oneHotCondPMF_toReal {C : ℕ} (y₀ y : Fin C) :
    (oneHotCondPMF y₀ y).toReal = if y = y₀ then 1 else 0 := by
  split_ifs with h <;> simp [h]

/-- Support of `oneHotCondPMF y₀` is the singleton `{y₀}`. -/
@[simp] lemma support_oneHotCondPMF {C : ℕ} (y₀ : Fin C) :
    (oneHotCondPMF y₀).support = {y₀} := PMF.support_pure y₀

private lemma labelSmoothingWeight_nonneg {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Fin C) :
    0 ≤ if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1) := by
  split_ifs
  · exact sub_nonneg.2 hε1
  · have hC1 : (0 : ℝ) < (C : ℝ) - 1 := by
      have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
      linarith
    exact div_nonneg hε0 hC1.le

private lemma sum_labelSmoothingWeight {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) (ε : ℝ) :
    ∑ y : Fin C, (if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) = 1 := by
  rw [← Finset.add_sum_erase Finset.univ
    (fun y ↦ if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) (Finset.mem_univ y₀)]
  have hself : (if y₀ = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) = 1 - ε := by simp
  have herase : ∑ y ∈ Finset.univ.erase y₀,
      (if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) = ε := by
    have hcongr : ∑ y ∈ Finset.univ.erase y₀,
        (if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) =
        ∑ _y ∈ Finset.univ.erase y₀, ε / ((C : ℝ) - 1) :=
      Finset.sum_congr rfl fun y hy ↦ by
        split_ifs with h
        · exact absurd h (Finset.ne_of_mem_erase hy)
        · rfl
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hC1_nat : 1 ≤ C := le_trans (by decide : 1 ≤ 2) hC
    have hC1_ne : (C : ℝ) - 1 ≠ 0 := by
      have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
      linarith
    rw [Nat.cast_sub hC1_nat, Nat.cast_one]
    exact mul_div_cancel₀ ε hC1_ne
  rw [hself, herase, sub_add_cancel]

/-- Label-smoothing conditional label distribution on `Fin C` (`2 ≤ C`, `0 ≤ ε ≤ 1`), assigning
mass `1 - ε` to `y₀` and `ε / (C - 1)` to each `y ≠ y₀`. -/
def labelSmoothingCondPMF {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (Fin C) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ labelSmoothingWeight_nonneg hC y₀ hε0 hε1 y,
      sum_labelSmoothingWeight hC y₀ ε, ENNReal.ofReal_one])

/-- Pointwise evaluation of `labelSmoothingCondPMF`. -/
@[simp, grind =] lemma labelSmoothingCondPMF_apply {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Fin C) :
    labelSmoothingCondPMF hC y₀ ε hε0 hε1 y =
      ENNReal.ofReal (if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1)) := rfl

/-- Real-valued pointwise evaluation of `labelSmoothingCondPMF`. -/
@[grind =] lemma labelSmoothingCondPMF_toReal {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Fin C) :
    (labelSmoothingCondPMF hC y₀ ε hε0 hε1 y).toReal =
      if y = y₀ then 1 - ε else ε / ((C : ℝ) - 1) := by
  rw [labelSmoothingCondPMF_apply]
  exact ENNReal.toReal_ofReal (labelSmoothingWeight_nonneg hC y₀ hε0 hε1 y)

/-- Real-valued mass assigned by `labelSmoothingCondPMF` to the target class `y₀`. -/
lemma labelSmoothingCondPMF_toReal_self {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (labelSmoothingCondPMF hC y₀ ε hε0 hε1 y₀).toReal = 1 - ε := by
  rw [labelSmoothingCondPMF_toReal]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Real-valued mass assigned by `labelSmoothingCondPMF` to any non-target class `y ≠ y₀`. -/
lemma labelSmoothingCondPMF_toReal_of_ne {C : ℕ} (hC : 2 ≤ C) {y₀ y : Fin C}
    (hy : y ≠ y₀) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (labelSmoothingCondPMF hC y₀ ε hε0 hε1 y).toReal = ε / ((C : ℝ) - 1) := by
  rw [labelSmoothingCondPMF_toReal]
  split_ifs with h
  · exact absurd h hy
  · rfl

/-- At `ε = 0`, `labelSmoothingCondPMF` reduces to `oneHotCondPMF`. -/
@[simp] lemma labelSmoothingCondPMF_zero {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) :
    labelSmoothingCondPMF hC y₀ 0 le_rfl zero_le_one = oneHotCondPMF y₀ := by
  ext y
  by_cases hy : y = y₀ <;> simp [hy]

/-- For `0 < ε < 1`, `labelSmoothingCondPMF` has full support `Set.univ`. -/
lemma support_labelSmoothingCondPMF_of_lt {C : ℕ} (hC : 2 ≤ C) (y₀ : Fin C) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (labelSmoothingCondPMF hC y₀ ε hε0.le hε1.le).support = Set.univ := by
  ext y
  simp only [PMF.mem_support_iff, labelSmoothingCondPMF_apply, Set.mem_univ, iff_true, ne_eq,
    ENNReal.ofReal_eq_zero, not_le]
  split_ifs
  · exact sub_pos.2 hε1
  · have hC1 : (0 : ℝ) < (C : ℝ) - 1 := by
      have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
      linarith
    exact div_pos hε0 hC1

/-- Empirical marginal distribution $\hat{P}_X$ on $\mathbb{R}^n$ induced by a dataset
`S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C`. -/
def empiricalMarginalX {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    PMF (EuclideanSpace ℝ (Fin n)) :=
  (PMF.uniformFintype (Fin N)).map (fun i ↦ (S i).1)

/-- Definitional unfolding of `empiricalMarginalX`. -/
lemma empiricalMarginalX_def {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMarginalX S = (PMF.uniformFintype (Fin N)).map (fun i ↦ (S i).1) := rfl

private lemma map_uniformFintype_apply {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (f : Fin N → α) (a : α) :
    ((PMF.uniformFintype (Fin N)).map f) a =
      ((Finset.univ.filter fun i : Fin N ↦ f i = a).card : ℝ≥0∞) / N := by
  rw [PMF.map_apply, tsum_fintype, Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : f i = a
  · simp [hi, PMF.uniformFintype_apply]
  · simp [hi, Ne.symm hi]

/-- Pointwise evaluation of `empiricalMarginalX S x` as empirical frequency `count(x) / N`. -/
@[simp, grind =] lemma empiricalMarginalX_apply {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (x : EuclideanSpace ℝ (Fin n)) :
    empiricalMarginalX S x =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ≥0∞) / N :=
  map_uniformFintype_apply (fun i ↦ (S i).1) x

/-- Real-valued pointwise evaluation of `empiricalMarginalX S x`. -/
@[grind =] lemma empiricalMarginalX_toReal {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (x : EuclideanSpace ℝ (Fin n)) :
    (empiricalMarginalX S x).toReal =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ) / N := by
  rw [empiricalMarginalX_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- When all sample inputs in `S` are pairwise distinct, `empiricalMarginalX S (S i).1 = N⁻¹`. -/
lemma empiricalMarginalX_apply_of_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) (i : Fin N) :
    empiricalMarginalX S (S i).1 = (N : ℝ≥0∞)⁻¹ := by
  classical
  rw [empiricalMarginalX_apply]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ (S j).1 = (S i).1) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by by_contra hne; exact hDistinct j i hne h, fun h ↦ h ▸ rfl⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]

/-- Real-valued evaluation of `empiricalMarginalX S (S i).1` for distinct sample inputs. -/
lemma empiricalMarginalX_toReal_of_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) (i : Fin N) :
    (empiricalMarginalX S (S i).1).toReal = (N : ℝ)⁻¹ := by
  rw [empiricalMarginalX_apply_of_distinct hDistinct i, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Empirical marginal label distribution $\hat{P}_Y$ on `Fin C` induced by dataset `S`. -/
def empiricalMarginalY {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    PMF (Fin C) :=
  (PMF.uniformFintype (Fin N)).map (fun i ↦ (S i).2)

/-- Definitional unfolding of `empiricalMarginalY`. -/
lemma empiricalMarginalY_def {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalMarginalY S = (PMF.uniformFintype (Fin N)).map (fun i ↦ (S i).2) := rfl

/-- Pointwise evaluation of `empiricalMarginalY S y` as empirical class frequency `count(y) / N`. -/
@[simp, grind =] lemma empiricalMarginalY_apply {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (y : Fin C) :
    empiricalMarginalY S y =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).2 = y).card : ℝ≥0∞) / N :=
  map_uniformFintype_apply (fun i ↦ (S i).2) y

/-- Real-valued pointwise evaluation of `empiricalMarginalY S y`. -/
@[grind =] lemma empiricalMarginalY_toReal {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (y : Fin C) :
    (empiricalMarginalY S y).toReal =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).2 = y).card : ℝ) / N := by
  rw [empiricalMarginalY_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Conditional empirical label distribution $\hat{P}_{Y|X}(\cdot \mid x)$ given an input `x`
appearing in `S`. -/
def empiricalCondY {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∃ i : Fin N, (S i).1 = x) : PMF (Fin C) :=
  by
    classical
    refine PMF.ofFintype (fun c ↦
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ≥0∞) /
        ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ≥0∞)) ?_
    obtain ⟨i₀, hi₀⟩ := hx
    set sX := Finset.univ.filter (fun i : Fin N ↦ (S i).1 = x)
    have hsX_pos : 0 < sX.card :=
      Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hsum_card : ∑ c : Fin C,
        (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card = sX.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter sX Finset.univ (fun i ↦ (S i).2)
      have h1 : ∑ c : Fin C,
          (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card =
          ∑ c : Fin C, {i ∈ sX | (S i).2 = c}.card :=
        Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card (by
          ext i
          simp only [sX, Finset.mem_filter, Finset.mem_univ, true_and])
      have h2 : {i ∈ sX | (S i).2 ∈ Finset.univ}.card = sX.card :=
        congrArg Finset.card (by ext i; simp)
      exact h1.trans (hfib.trans h2)
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_card,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hsX_pos.ne') (ENNReal.natCast_ne_top _)]

private lemma card_filter_eq {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Pointwise evaluation of `empiricalCondY S x hx c` as `count(x, c) / count(x)`. -/
@[simp, grind =] lemma empiricalCondY_apply {N n C : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (x : EuclideanSpace ℝ (Fin n))
    (hx : ∃ i : Fin N, (S i).1 = x) (c : Fin C) :
    empiricalCondY S x hx c =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ≥0∞) /
        ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ≥0∞) := by
  rw [empiricalCondY, PMF.ofFintype_apply]
  congr 2 <;> exact card_filter_eq _ _ _ _

/-- Real-valued pointwise evaluation of `empiricalCondY S x hx c`. -/
@[grind =] lemma empiricalCondY_toReal {N n C : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (x : EuclideanSpace ℝ (Fin n))
    (hx : ∃ i : Fin N, (S i).1 = x) (c : Fin C) :
    (empiricalCondY S x hx c).toReal =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ) /
        ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ) := by
  rw [empiricalCondY_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- When all sample inputs in `S` are pairwise distinct, `empiricalCondY` at `(S i).1` coincides
with `oneHotCondPMF (S i).2`. -/
lemma empiricalCondY_of_distinct {N n C : ℕ} {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) (i : Fin N) :
    empiricalCondY S (S i).1 ⟨i, rfl⟩ = oneHotCondPMF (S i).2 := by
  classical
  ext c
  rw [empiricalCondY_apply, oneHotCondPMF_apply]
  have hfiltX : Finset.univ.filter (fun j : Fin N ↦ (S j).1 = (S i).1) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by by_contra hne; exact hDistinct j i hne h, fun h ↦ h ▸ rfl⟩
  rw [hfiltX, Finset.card_singleton, Nat.cast_one, div_one]
  by_cases hc : c = (S i).2
  · subst hc
    have hfiltXC :
        Finset.univ.filter (fun j : Fin N ↦ (S j).1 = (S i).1 ∧ (S j).2 = (S i).2) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by by_contra hne; exact hDistinct j i hne h.1, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩
    rw [hfiltXC, Finset.card_singleton, Nat.cast_one]
    simp
  · have hfiltXC :
        Finset.univ.filter (fun j : Fin N ↦ (S j).1 = (S i).1 ∧ (S j).2 = c) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hj
      have hji : j = i := by by_contra hne; exact hDistinct j i hne hj
      exact fun hjc ↦ hc (hjc.symm.trans (hji ▸ rfl))
    rw [hfiltXC, Finset.card_empty, Nat.cast_zero]
    simp [hc]

/-- Empirical conditional entropy loss (cross-entropy training objective) on dataset `S` with
empirical conditional targets `hatP_YX` and predicted conditional probabilities `Q_YX`. -/
def empiricalCelLoss {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ c : Fin C, hatP_YX i c * Real.log (1 / Q_YX (S i).1 c)

/-- Definitional unfolding of `empiricalCelLoss`. -/
lemma empiricalCelLoss_def {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalCelLoss S hatP_YX Q_YX =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ c : Fin C, hatP_YX i c * Real.log (1 / Q_YX (S i).1 c) := rfl

/-- Under one-hot label encoding, `empiricalCelLoss` reduces to the average negative log-likelihood
of the target classes. -/
theorem empiricalCelLoss_oneHot {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalCelLoss S (fun i c ↦ (oneHotCondPMF (S i).2 c).toReal) Q_YX =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / Q_YX (S i).1 (S i).2) := by
  rw [empiricalCelLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (S i).2]
  · simp
  · intro c _ hc
    simp [hc]
  · intro hmem
    exact absurd (Finset.mem_univ (S i).2) hmem

/-- Under label-smoothing regularization, `empiricalCelLoss` decomposes into `(1 - ε)` times the
one-hot cross-entropy loss plus `ε / (C - 1)` times the off-target log-loss sum. -/
theorem empiricalCelLoss_labelSmoothing {N n C : ℕ} (hC : 2 ≤ C)
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalCelLoss S (fun i c ↦ (labelSmoothingCondPMF hC (S i).2 ε hε0 hε1 c).toReal) Q_YX =
      (1 - ε) * ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / Q_YX (S i).1 (S i).2)) +
        (ε / ((C : ℝ) - 1)) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ∑ c ∈ Finset.univ.erase (S i).2, Real.log (1 / Q_YX (S i).1 c)) := by
  rw [empiricalCelLoss_def]
  have hinner : ∀ i : Fin N,
      (∑ c : Fin C,
        (labelSmoothingCondPMF hC (S i).2 ε hε0 hε1 c).toReal * Real.log (1 / Q_YX (S i).1 c)) =
        (1 - ε) * Real.log (1 / Q_YX (S i).1 (S i).2) +
          (ε / ((C : ℝ) - 1)) * ∑ c ∈ Finset.univ.erase (S i).2, Real.log (1 / Q_YX (S i).1 c) :=
    fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (S i).2),
        labelSmoothingCondPMF_toReal_self]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [labelSmoothingCondPMF_toReal_of_ne hC (Finset.ne_of_mem_erase hc)]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Learned marginal label distribution $Q_Y(y) = \sum_{i=1}^N \hat{P}_X(i) Q_{Y|X}(y \mid i)$
induced by input weights `hatP_X` and conditional predictions `Q_YX`. -/
def learnedMarginalY {N C : ℕ} (hatP_X : Fin N → ℝ) (Q_YX : Fin N → Fin C → ℝ)
    (y : Fin C) : ℝ :=
  ∑ i : Fin N, hatP_X i * Q_YX i y

/-- Definitional unfolding of `learnedMarginalY`. -/
lemma learnedMarginalY_def {N C : ℕ} (hatP_X : Fin N → ℝ) (Q_YX : Fin N → Fin C → ℝ)
    (y : Fin C) :
    learnedMarginalY hatP_X Q_YX y = ∑ i : Fin N, hatP_X i * Q_YX i y := rfl

/-- With uniform sample weights `N⁻¹`, `learnedMarginalY` is the sample average of `Q_YX i y`. -/
lemma learnedMarginalY_uniform {N C : ℕ} (Q_YX : Fin N → Fin C → ℝ) (y : Fin C) :
    learnedMarginalY (fun _ : Fin N ↦ (N : ℝ)⁻¹) Q_YX y = (N : ℝ)⁻¹ * ∑ i : Fin N, Q_YX i y := by
  rw [learnedMarginalY_def, Finset.mul_sum]

/-- Grouping `learnedMarginalY` over distinct inputs in `S` recovers the
`empiricalMarginalX`-weighted sum over the input support of `S`. -/
theorem learnedMarginalY_eq_sum_empiricalMarginalX {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (y : Fin C) :
    learnedMarginalY (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun i c ↦ Q_YX (S i).1 c) y =
      ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        (empiricalMarginalX S x).toReal * Q_YX x y := by
  rw [learnedMarginalY_uniform]
  have hfib : ∑ i : Fin N, Q_YX (S i).1 y =
      ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), Q_YX (S i).1 y :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (fun i : Fin N ↦ (S i).1))
      (g := fun i : Fin N ↦ (S i).1)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (fun i ↦ Q_YX (S i).1 y)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), Q_YX (S i).1 y =
      ∑ _i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), Q_YX x y :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, empiricalMarginalX_toReal]
  ring

/-- `learnedMarginalY` is nonnegative whenever `hatP_X` and `Q_YX` are nonnegative. -/
lemma learnedMarginalY_nonneg {N C : ℕ} {hatP_X : Fin N → ℝ} {Q_YX : Fin N → Fin C → ℝ}
    (hX : ∀ i, 0 ≤ hatP_X i) (hQ : ∀ i y, 0 ≤ Q_YX i y) (y : Fin C) :
    0 ≤ learnedMarginalY hatP_X Q_YX y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX i) (hQ i y)

/-- `learnedMarginalY` sums to `1` whenever `hatP_X` and each conditional distribution `Q_YX i`
sum to `1`. -/
lemma sum_learnedMarginalY_eq_one {N C : ℕ} {hatP_X : Fin N → ℝ} {Q_YX : Fin N → Fin C → ℝ}
    (hX : ∑ i, hatP_X i = 1) (hQ : ∀ i, ∑ y, Q_YX i y = 1) :
    ∑ y : Fin C, learnedMarginalY hatP_X Q_YX y = 1 := by
  simp_rw [learnedMarginalY_def]
  rw [Finset.sum_comm]
  have hterm : ∑ i : Fin N, ∑ y : Fin C, hatP_X i * Q_YX i y = ∑ i : Fin N, hatP_X i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hQ i, mul_one]
  rw [hterm, hX]

/-- Learned marginal distribution `PMF (Fin C)` induced by `hatP_X : PMF (Fin N)` and
conditional distributions `Q_YX : Fin N → PMF (Fin C)`. -/
def learnedMarginalPMF {N C : ℕ} (hatP_X : PMF (Fin N)) (Q_YX : Fin N → PMF (Fin C)) :
    PMF (Fin C) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal
    (learnedMarginalY (fun i ↦ (hatP_X i).toReal) (fun i c ↦ (Q_YX i c).toReal) y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        learnedMarginalY_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg) y,
        sum_learnedMarginalY_eq_one (PMF.sum_toReal_eq_one hatP_X)
          fun i ↦ PMF.sum_toReal_eq_one (Q_YX i),
        ENNReal.ofReal_one])

/-- Real-valued pointwise evaluation of `learnedMarginalPMF`. -/
@[simp, grind =] lemma learnedMarginalPMF_toReal {N C : ℕ} (hatP_X : PMF (Fin N))
    (Q_YX : Fin N → PMF (Fin C)) (y : Fin C) :
    (learnedMarginalPMF hatP_X Q_YX y).toReal =
      learnedMarginalY (fun i ↦ (hatP_X i).toReal) (fun i c ↦ (Q_YX i c).toReal) y :=
  ENNReal.toReal_ofReal
    (learnedMarginalY_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg) y)

/-- Empirical marginal cross-entropy $H(\hat{P}_Y, Q_Y)$ between empirical label marginal
`empiricalMarginalY S` and learned marginal `learnedMarginalY`. -/
def empiricalMarginalCrossEnt {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, (empiricalMarginalY S y).toReal *
    Real.log (1 / learnedMarginalY (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun i c ↦ Q_YX (S i).1 c) y)

/-- Definitional unfolding of `empiricalMarginalCrossEnt`. -/
theorem empiricalMarginalCrossEnt_def {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalMarginalCrossEnt S Q_YX =
      ∑ y : Fin C, (empiricalMarginalY S y).toReal *
        Real.log (1 / learnedMarginalY (fun _ : Fin N ↦ (N : ℝ)⁻¹)
          (fun i c ↦ Q_YX (S i).1 c) y) := rfl

/-- Multi-objective mutual information learning loss pair
$(H(\hat{P}_{Y|X}, Q_{Y|X}), H(\hat{P}_Y, Q_Y))$. -/
def milMultiObjLoss {N n C : ℕ} [NeZero N] (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ × ℝ :=
  (empiricalCelLoss S hatP_YX Q_YX, empiricalMarginalCrossEnt S Q_YX)

/-- Scalarized regularized mutual information learning loss
$H(\hat{P}_{Y|X}, Q_{Y|X}) + \lambda_{\mathrm{ent}} H(\hat{P}_Y, Q_Y)$. -/
def milRegularizedLoss {N n C : ℕ} [NeZero N] (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (lam : ℝ) : ℝ :=
  empiricalCelLoss S hatP_YX Q_YX + lam * empiricalMarginalCrossEnt S Q_YX

/-- Difference-of-infima empirical mutual information estimate
$\inf_{\theta} H(\hat{P}_Y, Q_Y(\theta)) - \inf_{\theta} H(\hat{P}_{Y|X}, Q_{Y|X}(\theta))$. -/
def milEmpiricalMI {N n C : ℕ} [NeZero N] {Θ : Type*}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : Θ → EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  (⨅ θ : Θ, empiricalMarginalCrossEnt S (Q_YX θ)) -
    (⨅ θ : Θ, empiricalCelLoss S hatP_YX (Q_YX θ))

/-- Scalarized regularized MIL loss equals the weighted sum of the two components of
`milMultiObjLoss`. -/
lemma milRegularizedLoss_eq {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (lam : ℝ) :
    milRegularizedLoss S hatP_YX Q_YX lam =
      (milMultiObjLoss S hatP_YX Q_YX).1 + lam * (milMultiObjLoss S hatP_YX Q_YX).2 := rfl

/-- Any global minimizer of `milRegularizedLoss` with `0 < lam` is Pareto optimal for the
bi-objective loss `milMultiObjLoss`. -/
theorem paretoOptimal_of_minimizes_milRegularizedLoss {N n C : ℕ} [NeZero N] {Θ : Type*}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (hatP_YX : Fin N → Fin C → ℝ) (Q_YX : Θ → EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {θ₀ : Θ}
    (hmin : ∀ θ : Θ,
      milRegularizedLoss S hatP_YX (Q_YX θ₀) lam ≤ milRegularizedLoss S hatP_YX (Q_YX θ) lam) :
    ¬ ∃ θ : Θ,
      (milMultiObjLoss S hatP_YX (Q_YX θ)).1 ≤ (milMultiObjLoss S hatP_YX (Q_YX θ₀)).1 ∧
      (milMultiObjLoss S hatP_YX (Q_YX θ)).2 ≤ (milMultiObjLoss S hatP_YX (Q_YX θ₀)).2 ∧
      ((milMultiObjLoss S hatP_YX (Q_YX θ)).1 < (milMultiObjLoss S hatP_YX (Q_YX θ₀)).1 ∨
       (milMultiObjLoss S hatP_YX (Q_YX θ)).2 < (milMultiObjLoss S hatP_YX (Q_YX θ₀)).2) := by
  rintro ⟨θ, h1, h2, hstrict⟩
  have hθ := hmin θ
  rw [milRegularizedLoss_eq, milRegularizedLoss_eq] at hθ
  rcases hstrict with h1_lt | h2_lt
  · have hmul : lam * (milMultiObjLoss S hatP_YX (Q_YX θ)).2 ≤
        lam * (milMultiObjLoss S hatP_YX (Q_YX θ₀)).2 :=
      mul_le_mul_of_nonneg_left h2 hlam.le
    linarith
  · have hmul : lam * (milMultiObjLoss S hatP_YX (Q_YX θ)).2 <
        lam * (milMultiObjLoss S hatP_YX (Q_YX θ₀)).2 :=
      mul_lt_mul_of_pos_left h2_lt hlam
    linarith

end EmpiricalDistributionsAndLosses

section CrossEntropyAndGeneralizedCrossEntropy

/-- Real-valued discrete cross-entropy $H(P, Q) = \sum_{y} P(y) \log(1 / Q(y))$ on `Fin C`. -/
def crossEntropyReal {C : ℕ} (P Q : PMF (Fin C)) : ℝ :=
  ∑ y : Fin C, (P y).toReal * Real.log (1 / (Q y).toReal)

/-- Definitional unfolding of `crossEntropyReal`. -/
lemma crossEntropyReal_def {C : ℕ} (P Q : PMF (Fin C)) :
    crossEntropyReal P Q = ∑ y : Fin C, (P y).toReal * Real.log (1 / (Q y).toReal) := rfl

/-- Real-valued discrete Kullback–Leibler divergence
$D_{\mathrm{KL}}(P \Vert Q) = \sum_{y} P(y) \log(P(y) / Q(y))$ on `Fin C`. -/
def klDivReal {C : ℕ} (P Q : PMF (Fin C)) : ℝ :=
  ∑ y : Fin C, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal)

/-- Definitional unfolding of `klDivReal`. -/
lemma klDivReal_def {C : ℕ} (P Q : PMF (Fin C)) :
    klDivReal P Q = ∑ y : Fin C, (P y).toReal * Real.log ((P y).toReal / (Q y).toReal) := rfl

/-- Real-valued discrete cross-entropy of `P` with itself equals `pmfShannonEntropyReal P`. -/
@[simp] theorem crossEntropyReal_self {C : ℕ} (P : PMF (Fin C)) :
    crossEntropyReal P P = InformationTheory.pmfShannonEntropyReal P := by
  rw [crossEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [one_div, Real.log_inv, Real.negMulLog]
  ring

/-- `klDivReal P P = 0`. -/
@[simp] theorem klDivReal_self {C : ℕ} (P : PMF (Fin C)) : klDivReal P P = 0 := by
  rw [klDivReal_def]
  exact Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : (P y).toReal = 0 <;> simp [hy]

/-- `klDivReal P Q` coincides with `InformationTheory.discreteKLDiv` applied to the real point
masses of `P` and `Q`. -/
theorem klDivReal_eq_discreteKLDiv {C : ℕ} (P Q : PMF (Fin C)) :
    klDivReal P Q =
      InformationTheory.discreteKLDiv (fun y ↦ (P y).toReal) (fun y ↦ (Q y).toReal) :=
  (InformationTheory.discreteKLDiv_eq_sum (fun y ↦ (P y).toReal) (fun y ↦ (Q y).toReal)).symm

/-- Nonnegativity of `klDivReal P Q` whenever `P.support ⊆ Q.support`. -/
theorem klDivReal_nonneg {C : ℕ} {P Q : PMF (Fin C)} (hsub : P.support ⊆ Q.support) :
    0 ≤ klDivReal P Q := by
  rw [klDivReal_eq_discreteKLDiv]
  refine InformationTheory.discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one P) (PMF.sum_toReal_eq_one Q) fun y hQy ↦ ?_
  have hQ0 : Q y = 0 := ((ENNReal.toReal_eq_zero_iff (Q y)).1 hQy).resolve_right (Q.apply_ne_top y)
  have hP0 : P y = 0 := by
    by_contra hPne
    exact (hsub ((P.mem_support_iff y).2 hPne)) hQ0
  simp [hP0]

/-- When `P.support ⊆ Q.support`, `crossEntropyReal P Q` equals `(pmfCrossEntropy P Q).toReal`. -/
theorem crossEntropyReal_eq_toReal_pmfCrossEntropy {C : ℕ} {P Q : PMF (Fin C)}
    (hsub : P.support ⊆ Q.support) :
    crossEntropyReal P Q = (InformationTheory.pmfCrossEntropy P Q).toReal := by
  rw [InformationTheory.pmfCrossEntropy_fintype hsub, crossEntropyReal_def]
  have hcongr : (∑ x : Fin C, -(P x).toReal * Real.log (Q x).toReal) =
      ∑ y : Fin C, (P y).toReal * Real.log (1 / (Q y).toReal) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [one_div, Real.log_inv]; ring
  rw [hcongr, ENNReal.toReal_ofReal]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hPy : P y = 0
  · simp [hPy]
  · have hQy : Q y ≠ 0 := hsub ((P.mem_support_iff y).2 hPy)
    have hQpos : 0 < (Q y).toReal := ENNReal.toReal_pos hQy (Q.apply_ne_top y)
    have hQle1 : (Q y).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one y)
    have hlog : 0 ≤ Real.log (1 / (Q y).toReal) := by
      rw [one_div, Real.log_inv, neg_nonneg]
      exact Real.log_nonpos hQpos.le hQle1
    exact mul_nonneg ENNReal.toReal_nonneg hlog

/-- When `P.support ⊆ Q.support`, `ENNReal.ofReal (crossEntropyReal P Q) = pmfCrossEntropy P Q`. -/
theorem ofReal_crossEntropyReal_eq_pmfCrossEntropy {C : ℕ} {P Q : PMF (Fin C)}
    (hsub : P.support ⊆ Q.support) :
    ENNReal.ofReal (crossEntropyReal P Q) = InformationTheory.pmfCrossEntropy P Q := by
  rw [InformationTheory.pmfCrossEntropy_fintype hsub, crossEntropyReal_def]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [one_div, Real.log_inv]; ring

/-- Cross-entropy decomposition $H(P, Q) = H(P) + D_{\mathrm{KL}}(P \Vert Q)$ when
`P.support ⊆ Q.support`. -/
theorem crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal {C : ℕ} {P Q : PMF (Fin C)}
    (hsub : P.support ⊆ Q.support) :
    crossEntropyReal P Q = InformationTheory.pmfShannonEntropyReal P + klDivReal P Q := by
  rw [crossEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def, klDivReal_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hPy : P y = 0
  · simp [hPy]
  · have hQy : Q y ≠ 0 := hsub ((P.mem_support_iff y).2 hPy)
    have hPpos : (P y).toReal ≠ 0 := (ENNReal.toReal_pos hPy (P.apply_ne_top y)).ne'
    have hQpos : (Q y).toReal ≠ 0 := (ENNReal.toReal_pos hQy (Q.apply_ne_top y)).ne'
    rw [one_div, Real.log_inv, Real.log_div hPpos hQpos, Real.negMulLog]
    ring

/-- **Gibbs' cross-entropy inequality (real-valued)**: $H(P) \le H(P, Q)$ whenever
`P.support ⊆ Q.support`. -/
theorem pmfShannonEntropyReal_le_crossEntropyReal {C : ℕ} {P Q : PMF (Fin C)}
    (hsub : P.support ⊆ Q.support) :
    InformationTheory.pmfShannonEntropyReal P ≤ crossEntropyReal P Q := by
  rw [crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal hsub]
  exact le_add_of_nonneg_right (klDivReal_nonneg hsub)

/-- **Gibbs' cross-entropy inequality** for strictly positive target distribution `Q`. -/
theorem pmfShannonEntropyReal_le_crossEntropyReal_of_pos {C : ℕ} (P Q : PMF (Fin C))
    (hQ : ∀ y : Fin C, 0 < (Q y).toReal) :
    InformationTheory.pmfShannonEntropyReal P ≤ crossEntropyReal P Q :=
  pmfShannonEntropyReal_le_crossEntropyReal fun y _ ↦
    (Q.mem_support_iff y).2 (ENNReal.toReal_ne_zero.1 (hQ y).ne').1

/-- **Equality in Gibbs' cross-entropy inequality**: when `P.support ⊆ Q.support`,
$H(P, Q) = H(P) \iff P = Q$. -/
theorem crossEntropyReal_eq_pmfShannonEntropyReal_iff {C : ℕ} {P Q : PMF (Fin C)}
    (hsub : P.support ⊆ Q.support) :
    crossEntropyReal P Q = InformationTheory.pmfShannonEntropyReal P ↔ P = Q := by
  have hp_fin : InformationTheory.pmfShannonEntropy P ≠ ∞ :=
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal P ▸ ENNReal.ofReal_ne_top
  rw [← InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin,
    ← ofReal_crossEntropyReal_eq_pmfCrossEntropy hsub,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  have hce_nn : 0 ≤ crossEntropyReal P Q :=
    le_trans (InformationTheory.pmfShannonEntropyReal_nonneg P)
      (pmfShannonEntropyReal_le_crossEntropyReal hsub)
  exact (ENNReal.ofReal_eq_ofReal_iff
    hce_nn (InformationTheory.pmfShannonEntropyReal_nonneg P)).symm

/-- **Definiteness of discrete KL divergence**: when `P.support ⊆ Q.support`,
$D_{\mathrm{KL}}(P \Vert Q) = 0 \iff P = Q$. -/
theorem klDivReal_eq_zero_iff {C : ℕ} {P Q : PMF (Fin C)} (hsub : P.support ⊆ Q.support) :
    klDivReal P Q = 0 ↔ P = Q := by
  rw [← crossEntropyReal_eq_pmfShannonEntropyReal_iff hsub,
    crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Infimum characterization of Shannon entropy over distributions dominating `P.support`:
$\inf_{Q : \mathrm{supp}(P) \subseteq \mathrm{supp}(Q)} H(P, Q) = H(P)$. -/
theorem sInf_crossEntropyReal_support_eq {C : ℕ} (P : PMF (Fin C)) :
    sInf { crossEntropyReal P Q | (Q : PMF (Fin C)) (_ : P.support ⊆ Q.support) } =
      InformationTheory.pmfShannonEntropyReal P := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨InformationTheory.pmfShannonEntropyReal P, ?_⟩
      ⟨P, Subset.rfl, crossEntropyReal_self P⟩
    rintro _ ⟨Q, hsub, rfl⟩
    exact pmfShannonEntropyReal_le_crossEntropyReal hsub
  · refine le_csInf ⟨InformationTheory.pmfShannonEntropyReal P,
      ⟨P, Subset.rfl, crossEntropyReal_self P⟩⟩ ?_
    rintro _ ⟨Q, hsub, rfl⟩
    exact pmfShannonEntropyReal_le_crossEntropyReal hsub

/-- Infimum characterization of Shannon entropy over strictly positive distributions on `Fin C`:
$\inf_{Q > 0} H(P, Q) = H(P)$. -/
theorem sInf_crossEntropyReal_eq {C : ℕ} (P : PMF (Fin C)) :
    sInf { crossEntropyReal P Q | (Q : PMF (Fin C)) (_ : ∀ y : Fin C, 0 < (Q y).toReal) } =
      InformationTheory.pmfShannonEntropyReal P := by
  have hne_fin : Nonempty (Fin C) := P.support_nonempty.nonempty
  have hC_pos : 0 < C := by simpa using Fintype.card_pos_iff.2 hne_fin
  set S : Set ℝ :=
    { crossEntropyReal P Q | (Q : PMF (Fin C)) (_ : ∀ y : Fin C, 0 < (Q y).toReal) }
  have hbdd : BddBelow S := by
    refine ⟨InformationTheory.pmfShannonEntropyReal P, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact pmfShannonEntropyReal_le_crossEntropyReal_of_pos P Q hQ
  let U : PMF (Fin C) := PMF.uniformFintype (Fin C)
  have hunif_pos : ∀ y : Fin C, 0 < (U y).toReal := fun y ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin, inv_pos]
    exact Nat.cast_pos.2 hC_pos
  have hSne : S.Nonempty :=
    ⟨crossEntropyReal P U, U, hunif_pos, Eq.refl (crossEntropyReal P U)⟩
  refine le_antisymm ?_ (le_csInf hSne fun _ ⟨Q, hQ, hx⟩ ↦
    hx ▸ pmfShannonEntropyReal_le_crossEntropyReal_of_pos P Q hQ)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set t : ℝ := 1 - Real.exp (-ε / 2)
  have hexp_lt : Real.exp (-ε / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp_pos : 0 < Real.exp (-ε / 2) := Real.exp_pos _
  have ht_pos : 0 < t := sub_pos.2 hexp_lt
  have ht_lt : t < 1 := sub_lt_self 1 hexp_pos
  have h1mt_pos : 0 < 1 - t := sub_pos.2 ht_lt
  let a : ℝ≥0 := ⟨1 - t, h1mt_pos.le⟩
  let b : ℝ≥0 := ⟨t, ht_pos.le⟩
  have hab : a + b = 1 := by ext; change (1 - t) + t = 1; ring
  let Q : PMF (Fin C) := P.mix hab (PMF.uniformFintype (Fin C))
  have hQ_eq : ∀ y : Fin C, (Q y).toReal = (1 - t) * (P y).toReal + t * (C : ℝ)⁻¹ := fun y ↦ by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (P.apply_ne_top y))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.uniformFintype (Fin C)).apply_ne_top y)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
    change (1 - t) * (P y).toReal + t * ((PMF.uniformFintype (Fin C)) y).toReal =
      (1 - t) * (P y).toReal + t * (C : ℝ)⁻¹
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hQ_pos : ∀ y : Fin C, 0 < (Q y).toReal := fun y ↦ by
    rw [hQ_eq y]
    have h1 : 0 ≤ (1 - t) * (P y).toReal := mul_nonneg h1mt_pos.le ENNReal.toReal_nonneg
    have h2 : 0 < t * (C : ℝ)⁻¹ := mul_pos ht_pos (inv_pos.2 (Nat.cast_pos.2 hC_pos))
    linarith
  have hce_le : crossEntropyReal P Q ≤ InformationTheory.pmfShannonEntropyReal P + ε / 2 := by
    rw [crossEntropyReal_def]
    have hterm : ∀ y : Fin C,
        (P y).toReal * Real.log (1 / (Q y).toReal) ≤
          (P y).toReal * (-Real.log (1 - t) + Real.log (1 / (P y).toReal)) := fun y ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P y)) with hPy0 | hPy_pos
      · simp [← hPy0]
      · refine mul_le_mul_of_nonneg_left ?_ hPy_pos.le
        have hlow : (1 - t) * (P y).toReal ≤ (Q y).toReal := by
          rw [hQ_eq y]
          linarith [mul_nonneg ht_pos.le (inv_nonneg.2 (Nat.cast_nonneg C))]
        have hinv : 1 / (Q y).toReal ≤ (1 - t)⁻¹ * (1 / (P y).toReal) := by
          rw [show (1 - t)⁻¹ * (1 / (P y).toReal) = 1 / ((1 - t) * (P y).toReal) by ring]
          exact one_div_le_one_div_of_le (mul_pos h1mt_pos hPy_pos) hlow
        have hlog := Real.log_le_log (one_div_pos.2 (hQ_pos y)) hinv
        rwa [Real.log_mul (inv_ne_zero h1mt_pos.ne') (one_div_ne_zero hPy_pos.ne'),
          Real.log_inv] at hlog
    calc
      ∑ y : Fin C, (P y).toReal * Real.log (1 / (Q y).toReal)
          ≤ ∑ y : Fin C, (P y).toReal * (-Real.log (1 - t) + Real.log (1 / (P y).toReal)) :=
            Finset.sum_le_sum fun y _ ↦ hterm y
      _ = (∑ y : Fin C, (P y).toReal) * (-Real.log (1 - t)) + crossEntropyReal P P := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, crossEntropyReal_def]
      _ = InformationTheory.pmfShannonEntropyReal P + ε / 2 := by
            rw [PMF.sum_toReal_eq_one P, one_mul, crossEntropyReal_self,
              show 1 - t = Real.exp (-ε / 2) by simp [t], Real.log_exp]
            ring
  exact (csInf_le hbdd ⟨Q, hQ_pos, rfl⟩).trans_lt (by linarith)

/-- Extended `ℝ≥0∞`-valued Gibbs' cross-entropy inequality on `Fin C` without support
assumptions. -/
theorem pmfShannonEntropy_le_pmfCrossEntropy_fin {C : ℕ} (P Q : PMF (Fin C)) :
    InformationTheory.pmfShannonEntropy P ≤ InformationTheory.pmfCrossEntropy P Q :=
  InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy P Q

/-- Extended `ℝ≥0∞`-valued equality characterization for Gibbs' inequality on `Fin C` without
support assumptions. -/
theorem pmfCrossEntropy_eq_pmfShannonEntropy_fin_iff {C : ℕ} (P Q : PMF (Fin C)) :
    InformationTheory.pmfCrossEntropy P Q = InformationTheory.pmfShannonEntropy P ↔ P = Q :=
  InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff
    (InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal P ▸ ENNReal.ofReal_ne_top)

/-- Extended `ℝ≥0∞`-valued infimum characterization of Shannon entropy on `Fin C`. -/
theorem sInf_pmfCrossEntropy_fin_eq {C : ℕ} (P : PMF (Fin C)) :
    sInf { InformationTheory.pmfCrossEntropy P Q | Q : PMF (Fin C) } =
      InformationTheory.pmfShannonEntropy P := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨P, InformationTheory.pmfCrossEntropy_self P⟩
  · refine le_sInf ?_
    rintro _ ⟨Q, rfl⟩
    exact InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy P Q

/-- Generalized cross-entropy $H(\hat{P}^g, Q^g) = \sum_{y} \hat{P}^g(y) \log(1 / Q^g(y))$ for
arbitrary real-valued weight functions on `Fin C`. -/
def genCrossEntropy {C : ℕ} (Phat_g Q_g : Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, Phat_g y * Real.log (1 / Q_g y)

/-- Definitional unfolding of `genCrossEntropy`. -/
lemma genCrossEntropy_def {C : ℕ} (Phat_g Q_g : Fin C → ℝ) :
    genCrossEntropy Phat_g Q_g = ∑ y : Fin C, Phat_g y * Real.log (1 / Q_g y) := rfl

private lemma genCrossEntropy_rescaled_eq {C : ℕ} (P Phat Q : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hQ : ∀ y : Fin C, Q y ≠ 0)
    (s : ℤ) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g : Fin C → ℝ := fun y ↦ (Q y).toReal * (R y) ^ s
    genCrossEntropy Phat_g Q_g = crossEntropyReal P Q - (s : ℝ) * klDivReal P Phat := by
  intro R Phat_g Q_g
  rw [genCrossEntropy_def, crossEntropyReal_def, klDivReal_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hPy : (P y).toReal ≠ 0 := (ENNReal.toReal_pos (hP y) (P.apply_ne_top y)).ne'
  have hPhaty : (Phat y).toReal ≠ 0 := (ENNReal.toReal_pos (hPhat y) (Phat.apply_ne_top y)).ne'
  have hQy : (Q y).toReal ≠ 0 := (ENNReal.toReal_pos (hQ y) (Q.apply_ne_top y)).ne'
  have hRy : R y ≠ 0 := div_ne_zero hPy hPhaty
  have hPhat_eq : Phat_g y = (P y).toReal := by
    dsimp only [Phat_g, R]
    exact mul_div_cancel₀ (P y).toReal hPhaty
  have hlog : Real.log (1 / Q_g y) = Real.log (1 / (Q y).toReal) - (s : ℝ) * Real.log (R y) := by
    dsimp only [Q_g]
    rw [one_div, Real.log_inv, Real.log_mul hQy (zpow_ne_zero s hRy), Real.log_zpow, one_div,
      Real.log_inv]
    ring
  rw [hPhat_eq, hlog]
  dsimp only [R]
  ring

/-- Identity for the multiplicative rescaling $Q^g_{\mathrm{mul}}(y) = Q(y) R(y)$:
$H(\hat{P}^g, Q^g_{\mathrm{mul}}) = H(P, Q) - D_{\mathrm{KL}}(P \Vert \hat{P})$. -/
theorem genCrossEntropy_mul_ratio_eq {C : ℕ} (P Phat Q : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hQ : ∀ y : Fin C, Q y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g_mul : Fin C → ℝ := fun y ↦ (Q y).toReal * R y
    genCrossEntropy Phat_g Q_g_mul = crossEntropyReal P Q - klDivReal P Phat := by
  simpa using genCrossEntropy_rescaled_eq P Phat Q hP hPhat hQ 1

/-- Counterexample showing that for the multiplicative rescaling
$Q^g_{\mathrm{mul}}(y) = P(y) R(y)$,
$H(\hat{P}^g, Q^g_{\mathrm{mul}}) < H(P)$ whenever $P \neq \hat{P}$. -/
theorem genCrossEntropy_mul_ratio_lt_entropy {C : ℕ} (P Phat : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hne : P ≠ Phat) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g_mul : Fin C → ℝ := fun y ↦ (P y).toReal * R y
    genCrossEntropy Phat_g Q_g_mul < InformationTheory.pmfShannonEntropyReal P := by
  intro R Phat_g Q_g_mul
  have heq := genCrossEntropy_mul_ratio_eq P Phat P hP hPhat hP
  dsimp only at heq
  rw [crossEntropyReal_self] at heq
  have hsub : P.support ⊆ Phat.support := fun y _ ↦ (Phat.mem_support_iff y).2 (hPhat y)
  have hkl_pos : 0 < klDivReal P Phat :=
    lt_of_le_of_ne (klDivReal_nonneg hsub) (Ne.symm ((klDivReal_eq_zero_iff hsub).not.2 hne))
  dsimp only [Phat_g, Q_g_mul, R]
  linarith

/-- Generalized cross-entropy identity under divisive rescaling $Q^g(y) = Q(y) / R(y)$:
$H(\hat{P}^g, Q^g) = H(P, Q) + D_{\mathrm{KL}}(P \Vert \hat{P})$. -/
theorem genCrossEntropy_div_ratio_eq {C : ℕ} (P Phat Q : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hQ : ∀ y : Fin C, Q y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g : Fin C → ℝ := fun y ↦ (Q y).toReal / R y
    genCrossEntropy Phat_g Q_g = crossEntropyReal P Q + klDivReal P Phat := by
  have h := genCrossEntropy_rescaled_eq P Phat Q hP hPhat hQ (-1)
  simpa [div_eq_mul_inv] using h

/-- **Generalized Gibbs' inequality**: for full-support `P, Phat, Q` and divisive rescaling
$Q^g(y) = Q(y) / R(y)$, $H(P) \le H(\hat{P}^g, Q^g)$. -/
theorem pmfShannonEntropyReal_le_genCrossEntropy {C : ℕ} (P Phat Q : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hQ : ∀ y : Fin C, Q y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g : Fin C → ℝ := fun y ↦ (Q y).toReal / R y
    InformationTheory.pmfShannonEntropyReal P ≤ genCrossEntropy Phat_g Q_g := by
  intro R Phat_g Q_g
  have heq := genCrossEntropy_div_ratio_eq P Phat Q hP hPhat hQ
  dsimp only at heq
  have hsubQ : P.support ⊆ Q.support := fun y _ ↦ (Q.mem_support_iff y).2 (hQ y)
  have hsubPhat : P.support ⊆ Phat.support := fun y _ ↦ (Phat.mem_support_iff y).2 (hPhat y)
  have hce := pmfShannonEntropyReal_le_crossEntropyReal hsubQ
  have hkl := klDivReal_nonneg hsubPhat
  dsimp only [Phat_g, Q_g, R]
  linarith

/-- **Equality characterization for generalized Gibbs' inequality**: for full-support `P, Phat, Q`
and divisive rescaling $Q^g(y) = Q(y) / R(y)$,
$H(P) = H(\hat{P}^g, Q^g) \iff P = \hat{P} \land P = Q$. -/
theorem pmfShannonEntropyReal_eq_genCrossEntropy_iff {C : ℕ} (P Phat Q : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) (hQ : ∀ y : Fin C, Q y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    let Q_g : Fin C → ℝ := fun y ↦ (Q y).toReal / R y
    InformationTheory.pmfShannonEntropyReal P = genCrossEntropy Phat_g Q_g ↔
      P = Phat ∧ P = Q := by
  intro R Phat_g Q_g
  have heq := genCrossEntropy_div_ratio_eq P Phat Q hP hPhat hQ
  dsimp only at heq
  have hsubQ : P.support ⊆ Q.support := fun y _ ↦ (Q.mem_support_iff y).2 (hQ y)
  have hsubPhat : P.support ⊆ Phat.support := fun y _ ↦ (Phat.mem_support_iff y).2 (hPhat y)
  rw [crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal hsubQ] at heq
  have hklQ : 0 ≤ klDivReal P Q := klDivReal_nonneg hsubQ
  have hklPhat : 0 ≤ klDivReal P Phat := klDivReal_nonneg hsubPhat
  dsimp only [Phat_g, Q_g, R]
  rw [heq, ← klDivReal_eq_zero_iff hsubPhat, ← klDivReal_eq_zero_iff hsubQ]
  refine ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- **Infimum characterization for generalized cross-entropy**:
$\inf_{Q > 0} H(\hat{P}^g, Q / R) = H(P) + D_{\mathrm{KL}}(P \Vert \hat{P})$. -/
theorem sInf_genCrossEntropy_eq {C : ℕ} (P Phat : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    sInf { genCrossEntropy Phat_g (fun y ↦ (Q y).toReal / R y) |
        (Q : PMF (Fin C)) (_ : ∀ y : Fin C, Q y ≠ 0) } =
      InformationTheory.pmfShannonEntropyReal P + klDivReal P Phat := by
  intro R Phat_g
  have hval : ∀ (Q : PMF (Fin C)) (hQ : ∀ y : Fin C, Q y ≠ 0),
      genCrossEntropy Phat_g (fun y ↦ (Q y).toReal / R y) =
        crossEntropyReal P Q + klDivReal P Phat :=
    fun Q hQ ↦ genCrossEntropy_div_ratio_eq P Phat Q hP hPhat hQ
  have hP_val : genCrossEntropy Phat_g (fun y ↦ (P y).toReal / R y) =
      InformationTheory.pmfShannonEntropyReal P + klDivReal P Phat := by
    rw [hval P hP, crossEntropyReal_self]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨InformationTheory.pmfShannonEntropyReal P + klDivReal P Phat, ?_⟩
      ⟨P, hP, hP_val⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hval Q hQ]
    have hsubQ : P.support ⊆ Q.support := fun y _ ↦ (Q.mem_support_iff y).2 (hQ y)
    linarith [pmfShannonEntropyReal_le_crossEntropyReal hsubQ]
  · refine le_csInf ⟨InformationTheory.pmfShannonEntropyReal P + klDivReal P Phat,
      ⟨P, hP, hP_val⟩⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hval Q hQ]
    have hsubQ : P.support ⊆ Q.support := fun y _ ↦ (Q.mem_support_iff y).2 (hQ y)
    linarith [pmfShannonEntropyReal_le_crossEntropyReal hsubQ]

/-- The infimum $\inf_{Q > 0} H(\hat{P}^g, Q / R)$ equals $H(P)$ if and only if $P = \hat{P}$. -/
theorem sInf_genCrossEntropy_eq_entropy_iff {C : ℕ} (P Phat : PMF (Fin C))
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    let R : Fin C → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
    let Phat_g : Fin C → ℝ := fun y ↦ (Phat y).toReal * R y
    sInf { genCrossEntropy Phat_g (fun y ↦ (Q y).toReal / R y) |
        (Q : PMF (Fin C)) (_ : ∀ y : Fin C, Q y ≠ 0) } =
      InformationTheory.pmfShannonEntropyReal P ↔ P = Phat := by
  intro R Phat_g
  rw [sInf_genCrossEntropy_eq P Phat hP hPhat]
  have hsubPhat : P.support ⊆ Phat.support := fun y _ ↦ (Phat.mem_support_iff y).2 (hPhat y)
  rw [← klDivReal_eq_zero_iff hsubPhat]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For any conditional distribution family `Q_YX : EuclideanSpace ℝ (Fin n) → PMF (Fin C)`,
`empiricalMarginalCrossEnt` equals `crossEntropyReal (empiricalMarginalY S)` against the learned
marginal PMF `learnedMarginalPMF (PMF.uniformFintype (Fin N)) (fun i ↦ Q_YX (S i).1)`. -/
theorem empiricalMarginalCrossEnt_eq_crossEntropyReal {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_YX : EuclideanSpace ℝ (Fin n) → PMF (Fin C)) :
    empiricalMarginalCrossEnt S (fun x c ↦ (Q_YX x c).toReal) =
      crossEntropyReal (empiricalMarginalY S)
        (learnedMarginalPMF (PMF.uniformFintype (Fin N)) (fun i ↦ Q_YX (S i).1)) := by
  rw [empiricalMarginalCrossEnt, crossEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [learnedMarginalPMF_toReal]
  simp [PMF.uniformFintype_apply]

/-- **Lower bound on empirical marginal cross-entropy**: when `empiricalMarginalY S` is
support-dominated by the learned marginal PMF, $H(\hat{P}_Y) \le H(\hat{P}_Y, Q_Y)$. -/
theorem pmfShannonEntropyReal_le_empiricalMarginalCrossEnt {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_YX : EuclideanSpace ℝ (Fin n) → PMF (Fin C))
    (hsub : (empiricalMarginalY S).support ⊆
      (learnedMarginalPMF (PMF.uniformFintype (Fin N)) (fun i ↦ Q_YX (S i).1)).support) :
    InformationTheory.pmfShannonEntropyReal (empiricalMarginalY S) ≤
      empiricalMarginalCrossEnt S (fun x c ↦ (Q_YX x c).toReal) := by
  rw [empiricalMarginalCrossEnt_eq_crossEntropyReal]
  exact pmfShannonEntropyReal_le_crossEntropyReal hsub

/-- **Lower bound on empirical conditional cross-entropy loss**: for conditional PMFs `P_YX` and
`Q_YX` with `(P_YX i).support ⊆ (Q_YX (S i).1).support`, the average conditional entropy
$\frac{1}{N} \sum_{i=1}^N H(P_{Y|X}(\cdot \mid x_i))$ lower-bounds `empiricalCelLoss`. -/
theorem avg_pmfShannonEntropyReal_le_empiricalCelLoss {N n C : ℕ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (P_YX : Fin N → PMF (Fin C)) (Q_YX : EuclideanSpace ℝ (Fin n) → PMF (Fin C))
    (hsub : ∀ i : Fin N, (P_YX i).support ⊆ (Q_YX (S i).1).support) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, InformationTheory.pmfShannonEntropyReal (P_YX i) ≤
      empiricalCelLoss S (fun i c ↦ (P_YX i c).toReal) (fun x c ↦ (Q_YX x c).toReal) := by
  rw [empiricalCelLoss_def]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.2 (Nat.cast_nonneg N))
  rw [← crossEntropyReal_def]
  exact pmfShannonEntropyReal_le_crossEntropyReal (hsub i)

end CrossEntropyAndGeneralizedCrossEntropy

section EntropyEstimationBounds

/-- Exact KL-divergence remainder identity for the upper bound on entropy difference:
when `P.support ⊆ Phat.support`,
$\sum_y (P(y) - \hat{P}(y)) \log(1 / \hat{P}(y)) =
(H(P) - H(\hat{P})) + D_{\mathrm{KL}}(P \Vert \hat{P})$. -/
theorem sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal {C : ℕ} {P Phat : PMF (Fin C)}
    (hsub : P.support ⊆ Phat.support) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) =
      (InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat) +
        klDivReal P Phat := by
  have hsplit : ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) =
      crossEntropyReal P Phat - crossEntropyReal Phat Phat := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, crossEntropyReal_def]
  rw [hsplit, crossEntropyReal_self, crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal hsub]
  ring

/-- Exact KL-divergence remainder identity for the lower bound on entropy difference:
when `Phat.support ⊆ P.support`,
$\sum_y (P(y) - \hat{P}(y)) \log(1 / P(y)) =
(H(P) - H(\hat{P})) - D_{\mathrm{KL}}(\hat{P} \Vert P)$. -/
theorem sum_sub_mul_log_inv_left_eq_entropy_sub_sub_klDivReal {C : ℕ} {P Phat : PMF (Fin C)}
    (hsub : Phat.support ⊆ P.support) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) =
      (InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat) -
        klDivReal Phat P := by
  have hswap := sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal hsub
  have hneg : ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) =
      - ∑ y : Fin C, ((Phat y).toReal - (P y).toReal) * Real.log (1 / (P y).toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  linarith

/-- Lower bound on discrete Shannon entropy difference: when `P.support = Phat.support`,
$\sum_y (P(y) - \hat{P}(y)) \log(1 / P(y)) \le H(P) - H(\hat{P})$. -/
theorem sum_sub_mul_log_inv_le_entropy_sub {C : ℕ} {P Phat : PMF (Fin C)}
    (hsupp : P.support = Phat.support) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) ≤
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat := by
  rw [sum_sub_mul_log_inv_left_eq_entropy_sub_sub_klDivReal hsupp.superset]
  linarith [klDivReal_nonneg hsupp.superset]

/-- Upper bound on discrete Shannon entropy difference: when `P.support = Phat.support`,
$H(P) - H(\hat{P}) \le \sum_y (P(y) - \hat{P}(y)) \log(1 / \hat{P}(y))$. -/
theorem entropy_sub_le_sum_sub_mul_log_inv {C : ℕ} {P Phat : PMF (Fin C)}
    (hsupp : P.support = Phat.support) :
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ≤
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) := by
  rw [sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal hsupp.subset]
  linarith [klDivReal_nonneg hsupp.subset]

/-- Two-sided discrete Shannon entropy difference bounds: when `P.support = Phat.support`,
$\sum_y (P(y) - \hat{P}(y)) \log(1 / P(y)) \le H(P) - H(\hat{P}) \le
\sum_y (P(y) - \hat{P}(y)) \log(1 / \hat{P}(y))$. -/
theorem entropy_sub_bounds {C : ℕ} {P Phat : PMF (Fin C)} (hsupp : P.support = Phat.support) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) ≤
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ∧
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ≤
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) :=
  ⟨sum_sub_mul_log_inv_le_entropy_sub hsupp, entropy_sub_le_sum_sub_mul_log_inv hsupp⟩

/-- Upper-bound equality characterization for entropy difference: when `P.support = Phat.support`,
equality holds in the upper bound if and only if `P = Phat`. -/
theorem entropy_sub_eq_upper_iff {C : ℕ} {P Phat : PMF (Fin C)}
    (hsupp : P.support = Phat.support) :
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat =
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) ↔
      P = Phat := by
  rw [sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal hsupp.subset,
    ← klDivReal_eq_zero_iff hsupp.subset]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Lower-bound equality characterization for entropy difference: when `P.support = Phat.support`,
equality holds in the lower bound if and only if `P = Phat`. -/
theorem entropy_sub_eq_lower_iff {C : ℕ} {P Phat : PMF (Fin C)}
    (hsupp : P.support = Phat.support) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) =
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ↔
      P = Phat := by
  rw [sum_sub_mul_log_inv_left_eq_entropy_sub_sub_klDivReal hsupp.superset,
    eq_comm (a := P) (b := Phat), ← klDivReal_eq_zero_iff hsupp.superset]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma support_eq_of_forall_ne_zero {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    P.support = Phat.support := by
  ext y
  simp [PMF.mem_support_iff, hP y, hPhat y]

/-- Entropy difference lower bound for strictly positive distributions `P, Phat`. -/
theorem sum_sub_mul_log_inv_le_entropy_sub_of_pos {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) ≤
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat :=
  sum_sub_mul_log_inv_le_entropy_sub (support_eq_of_forall_ne_zero hP hPhat)

/-- Entropy difference upper bound for strictly positive distributions `P, Phat`. -/
theorem entropy_sub_le_sum_sub_mul_log_inv_of_pos {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ≤
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) :=
  entropy_sub_le_sum_sub_mul_log_inv (support_eq_of_forall_ne_zero hP hPhat)

/-- Two-sided entropy difference bounds for strictly positive distributions `P, Phat`. -/
theorem entropy_sub_bounds_of_pos {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) ≤
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ∧
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ≤
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) :=
  entropy_sub_bounds (support_eq_of_forall_ne_zero hP hPhat)

/-- Upper-bound equality characterization for strictly positive distributions `P, Phat`. -/
theorem entropy_sub_eq_upper_iff_of_pos {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat =
      ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) ↔
      P = Phat :=
  entropy_sub_eq_upper_iff (support_eq_of_forall_ne_zero hP hPhat)

/-- Lower-bound equality characterization for strictly positive distributions `P, Phat`. -/
theorem entropy_sub_eq_lower_iff_of_pos {C : ℕ} {P Phat : PMF (Fin C)}
    (hP : ∀ y : Fin C, P y ≠ 0) (hPhat : ∀ y : Fin C, Phat y ≠ 0) :
    ∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) =
      InformationTheory.pmfShannonEntropyReal P - InformationTheory.pmfShannonEntropyReal Phat ↔
      P = Phat :=
  entropy_sub_eq_lower_iff (support_eq_of_forall_ne_zero hP hPhat)

/-- The gap between the upper and lower entropy-difference bounds equals the Jeffreys divergence
$D_{\mathrm{KL}}(P \Vert \hat{P}) + D_{\mathrm{KL}}(\hat{P} \Vert P)$. -/
theorem sum_sub_mul_log_inv_gap_eq_jeffreys {C : ℕ} {P Phat : PMF (Fin C)}
    (hsupp : P.support = Phat.support) :
    (∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal)) -
      (∑ y : Fin C, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal)) =
      klDivReal P Phat + klDivReal Phat P := by
  rw [sum_sub_mul_log_inv_eq_entropy_sub_add_klDivReal hsupp.subset,
    sum_sub_mul_log_inv_left_eq_entropy_sub_sub_klDivReal hsupp.superset]
  ring

end EntropyEstimationBounds

section NonVacuityWitness

private def witnessDataset : Fin 4 → EuclideanSpace ℝ (Fin 2) × Fin 3
  | 0 => (!₂[(0 : ℝ), 0], 0)
  | 1 => (!₂[(1 : ℝ), 0], 1)
  | 2 => (!₂[(0 : ℝ), 1], 2)
  | 3 => (!₂[(1 : ℝ), 1], 0)

private def witnessTrueWeight : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 3
  | 2 => 1 / 6

private def witnessTruePMF : PMF (Fin 3) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (witnessTrueWeight y)) (by
    have hnn : ∀ y : Fin 3, 0 ≤ witnessTrueWeight y := fun y ↦ by
      fin_cases y <;> norm_num [witnessTrueWeight]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y, Fin.sum_univ_three]
    norm_num [witnessTrueWeight])

/-- Concrete domain-authentic non-vacuity witness: a 4-sample dataset in $\mathbb{R}^2 \times [3]$
with pairwise distinct feature vectors and full-support distributions `P`,
`Phat = empiricalMarginalY S`, and `Q = PMF.uniformFintype (Fin 3)` simultaneously witnessing
strict inequalities in Gibbs' inequality, the repaired generalized cross-entropy inequality, the
multiplicative-ratio counterexample, and both discrete entropy-difference bounds. -/
theorem exists_dataset_and_distributions_witness :
    ∃ (S : Fin 4 → EuclideanSpace ℝ (Fin 2) × Fin 3) (P Phat Q : PMF (Fin 3)),
      Phat = empiricalMarginalY S ∧
      (∀ i j : Fin 4, i ≠ j → (S i).1 ≠ (S j).1) ∧
      (∀ y : Fin 3, P y ≠ 0) ∧
      (∀ y : Fin 3, Phat y ≠ 0) ∧
      (∀ y : Fin 3, Q y ≠ 0) ∧
      P.support = Phat.support ∧
      P ≠ Phat ∧ P ≠ Q ∧
      InformationTheory.pmfShannonEntropyReal P < crossEntropyReal P Q ∧
      (let R : Fin 3 → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
       let Phat_g : Fin 3 → ℝ := fun y ↦ (Phat y).toReal * R y
       let Q_g : Fin 3 → ℝ := fun y ↦ (Q y).toReal / R y
       let Q_g_mul : Fin 3 → ℝ := fun y ↦ (P y).toReal * R y
       InformationTheory.pmfShannonEntropyReal P < genCrossEntropy Phat_g Q_g ∧
       genCrossEntropy Phat_g Q_g_mul < InformationTheory.pmfShannonEntropyReal P) ∧
      ∑ y : Fin 3, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) <
        InformationTheory.pmfShannonEntropyReal P -
          InformationTheory.pmfShannonEntropyReal Phat ∧
      InformationTheory.pmfShannonEntropyReal P -
          InformationTheory.pmfShannonEntropyReal Phat <
        ∑ y : Fin 3, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) := by
  let S := witnessDataset
  let P := witnessTruePMF
  let Phat := empiricalMarginalY S
  let Q := PMF.uniformFintype (Fin 3)
  have hDistinct : ∀ i j : Fin 4, i ≠ j → (S i).1 ≠ (S j).1 := by
    intro i j hij heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    fin_cases i <;> fin_cases j <;> simp_all [S, witnessDataset]
  have hP_pos : ∀ y : Fin 3, P y ≠ 0 := fun y ↦ by
    fin_cases y <;> simp [P, witnessTruePMF, witnessTrueWeight]
  have hPhat_pos : ∀ y : Fin 3, Phat y ≠ 0 := fun y ↦ by
    fin_cases y
    · have hmem : (0 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 ↦ (S i).2 = 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ 0, rfl⟩
      simp [Phat, empiricalMarginalY_apply, Finset.card_ne_zero_of_mem hmem]
    · have hmem : (1 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 ↦ (S i).2 = 1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ 1, rfl⟩
      simp [Phat, empiricalMarginalY_apply, Finset.card_ne_zero_of_mem hmem]
    · have hmem : (2 : Fin 4) ∈ Finset.univ.filter (fun i : Fin 4 ↦ (S i).2 = 2) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ 2, rfl⟩
      simp [Phat, empiricalMarginalY_apply, Finset.card_ne_zero_of_mem hmem]
  have hQ_pos : ∀ y : Fin 3, Q y ≠ 0 := fun y ↦ by
    simp [Q, PMF.uniformFintype_apply]
  have hsupp : P.support = Phat.support := support_eq_of_forall_ne_zero hP_pos hPhat_pos
  have hP1 : (P 1).toReal = 1 / 3 := by
    simp [P, witnessTruePMF, witnessTrueWeight]
  have hPhat1 : (Phat 1).toReal = 1 / 4 := by
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ (S i).2 = 1) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> simp [S, witnessDataset]
    rw [empiricalMarginalY_toReal, hfilt, Finset.card_singleton]
    norm_num
  have hPPhat : P ≠ Phat := fun h ↦ by
    have h1 := congrArg (fun r : PMF (Fin 3) ↦ (r 1).toReal) h
    rw [hP1, hPhat1] at h1
    norm_num at h1
  have hP0 : (P 0).toReal = 1 / 2 := by
    simp [P, witnessTruePMF, witnessTrueWeight]
  have hQ0 : (Q 0).toReal = 1 / 3 := by
    simp [Q, PMF.uniformFintype_apply]
  have hPQ : P ≠ Q := fun h ↦ by
    have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) h
    rw [hP0, hQ0] at h0
    norm_num at h0
  have hsubQ : P.support ⊆ Q.support := fun y _ ↦ (Q.mem_support_iff y).2 (hQ_pos y)
  have hce_lt : InformationTheory.pmfShannonEntropyReal P < crossEntropyReal P Q :=
    lt_of_le_of_ne (pmfShannonEntropyReal_le_crossEntropyReal hsubQ)
      (Ne.symm ((crossEntropyReal_eq_pmfShannonEntropyReal_iff hsubQ).not.2 hPQ))
  have hgen_lt :
      let R : Fin 3 → ℝ := fun y ↦ (P y).toReal / (Phat y).toReal
      let Phat_g : Fin 3 → ℝ := fun y ↦ (Phat y).toReal * R y
      let Q_g : Fin 3 → ℝ := fun y ↦ (Q y).toReal / R y
      InformationTheory.pmfShannonEntropyReal P < genCrossEntropy Phat_g Q_g := by
    intro R Phat_g Q_g
    exact lt_of_le_of_ne (pmfShannonEntropyReal_le_genCrossEntropy P Phat Q hP_pos hPhat_pos hQ_pos)
      ((pmfShannonEntropyReal_eq_genCrossEntropy_iff P Phat Q hP_pos hPhat_pos hQ_pos).not.2
        fun h ↦ hPPhat h.1)
  have hmul_lt := genCrossEntropy_mul_ratio_lt_entropy P Phat hP_pos hPhat_pos hPPhat
  have hlow_lt :
      ∑ y : Fin 3, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (P y).toReal) <
        InformationTheory.pmfShannonEntropyReal P -
          InformationTheory.pmfShannonEntropyReal Phat :=
    lt_of_le_of_ne (sum_sub_mul_log_inv_le_entropy_sub hsupp)
      ((entropy_sub_eq_lower_iff hsupp).not.2 hPPhat)
  have hupp_lt :
      InformationTheory.pmfShannonEntropyReal P -
          InformationTheory.pmfShannonEntropyReal Phat <
        ∑ y : Fin 3, ((P y).toReal - (Phat y).toReal) * Real.log (1 / (Phat y).toReal) :=
    lt_of_le_of_ne (entropy_sub_le_sum_sub_mul_log_inv hsupp)
      ((entropy_sub_eq_upper_iff hsupp).not.2 hPPhat)
  exact ⟨S, P, Phat, Q, rfl, hDistinct, hP_pos, hPhat_pos, hQ_pos, hsupp, hPPhat, hPQ,
    hce_lt, ⟨hgen_lt, hmul_lt⟩, hlow_lt, hupp_lt⟩

end NonVacuityWitness

end Papers.arxiv_2210_01000

end
