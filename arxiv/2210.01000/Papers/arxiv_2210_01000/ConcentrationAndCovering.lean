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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration Inequalities, Infimum Bounds, and Subspace Covering Numbers

Formalization of the probabilistic concentration, infimum-perturbation, and subspace covering
lemmas from Section 6 (`\label{Sec:EmpiricalEstimationGuarantees}`) and Appendices A5–A6 of
Yi, Zhang, Chen, Liu, and Shao (2022), *Mutual Information Learned Classifiers: an
Information-theoretic Viewpoint of Training Deep Learning Classification Systems*
(`arXiv:2210.01000v1`), proved under standard Lean axioms.

## Main declarations

- Hoeffding inequalities: `hoeffding_single_side`, `hoeffding_double_side`,
  `hoeffding_double_side_avg`.
- Empirical and population log-likelihoods and cross-entropies: `empCondLogLik`, `popCondLogLik`,
  `empCondCrossEnt`, `popCondCrossEnt`, `empLogLik`, `popLogLik`, `empCrossEnt`, `popCrossEnt`,
  and concentration inequalities `condCrossEntropy_point_concentration`,
  `crossEntropy_point_concentration`, `condCrossEntropy_uniform_concentration`,
  `condCrossEntropy_uniform_concentration_finset`, `condCrossEntropy_uniform_concentration_pi`,
  `crossEntropy_uniform_concentration`, `crossEntropy_uniform_concentration_finset`,
  `crossEntropy_uniform_concentration_pi`.
- Difference of infima: `abs_iInf_sub_iInf_le`, `abs_sInf_image_sub_sInf_image_le`,
  `abs_sInf_sub_sInf_le`.
- Subspace covering numbers: `externalCoveringNumber_subspace_le`,
  `externalCoveringNumber_subspace_le_nat`, `externalCoveringNumber_subspace_le_max_one`,
  `coveringNumber_subspace_le`, `coveringNumber_subspace_le_max_one`,
  `exists_ball_cover_subspace_card_le`, `exists_closedBall_cover_subspace_card_le`,
  `exists_ball_cover_subspace_card_le_max_one`.

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- `\label{Lem:HoeffdingIneqSingleSide}`: `hoeffding_single_side`.
- `\label{Cor:HoeffdingIneqDouble}` & Appendix A5 (`\label{Proof:HoeffdingIneqDouble}`):
  `hoeffding_double_side`, `hoeffding_double_side_avg`.
- `\label{Lem:ConcentrationIneq}` & Appendix A6 (`\label{Proof:ConcentrationIneq}`):
  `condCrossEntropy_uniform_concentration`, `condCrossEntropy_uniform_concentration_finset`,
  `condCrossEntropy_uniform_concentration_pi`.
- `\label{Lem:ConcentrationIneqCrossEnt}` (`\label{Proof:ConcentrationIneqCrossEnt}`):
  `crossEntropy_uniform_concentration`, `crossEntropy_uniform_concentration_finset`,
  `crossEntropy_uniform_concentration_pi`.
- `\label{Lem:IndpdtIneq}` (`\label{Proof:IndpdtIneq}`):
  `abs_iInf_sub_iInf_le`, `abs_sInf_image_sub_sInf_image_le`, `abs_sInf_sub_sInf_le`.
- `\label{Lem:SubspaceCoveringNumber}`:
  `externalCoveringNumber_subspace_le`, `externalCoveringNumber_subspace_le_nat`,
  `externalCoveringNumber_subspace_le_max_one`, `coveringNumber_subspace_le`,
  `coveringNumber_subspace_le_max_one`, `exists_ball_cover_subspace_card_le`,
  `exists_closedBall_cover_subspace_card_le`, `exists_ball_cover_subspace_card_le_max_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01000

/-! ### 1. Hoeffding Inequalities -/

section Hoeffding

/-- Single-sided Hoeffding inequality for independent bounded random variables. -/
theorem hoeffding_single_side {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, Measurable (X i))
    {a b : Fin n → ℝ} (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Y i) ((‖b i - a i‖₊ / 2) ^ 2) P :=
    fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i).aemeasurable (h_mem i)
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG ht.le).trans_eq ?_
  congr 1
  have h_denom : 2 * (((∑ i : Fin n, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (∑ i : Fin n, (b i - a i) ^ 2) / 2 := by
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]; ring
  rw [h_denom]; ring

/-- Double-sided Hoeffding inequality for independent bounded random variables. -/
theorem hoeffding_double_side {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, Measurable (X i))
    {a b : Fin n → ℝ} (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂P)
  have h_union : {ω | t ≤ |S ω|} = {ω | t ≤ S ω} ∪ {ω | t ≤ -S ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  have h_upper : P.real {ω | t ≤ S ω} ≤ Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) :=
    hoeffding_single_side h_indep h_meas h_mem ht
  have h_neg_indep : iIndepFun (fun i ω ↦ -X i ω) P :=
    h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_neg_mem : ∀ i, ∀ᵐ ω ∂P, -X i ω ∈ Set.Icc (-b i) (-a i) := fun i ↦ by
    filter_upwards [h_mem i] with ω ⟨h1, h2⟩; exact ⟨neg_le_neg h2, neg_le_neg h1⟩
  have h_lower : P.real {ω | t ≤ -S ω} ≤ Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by
    convert hoeffding_single_side h_neg_indep (fun i ↦ (h_meas i).neg) h_neg_mem ht using 2
    · ext ω; simp only [Set.mem_ofPred_eq, S, integral_neg, sub_neg_eq_add, neg_add_eq_sub,
        ← Finset.sum_neg_distrib, neg_sub]
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [h_union]
  calc
    P.real ({ω | t ≤ S ω} ∪ {ω | t ≤ -S ω})
      ≤ P.real {ω | t ≤ S ω} + P.real {ω | t ≤ -S ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) +
        Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := add_le_add h_upper h_lower
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin n, (b i - a i) ^ 2) := by ring

/-- Double-sided Hoeffding inequality for empirical averages of independent bounded random
variables with common expectation. -/
theorem hoeffding_double_side_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {Z : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Z P) (h_meas : ∀ i, Measurable (Z i))
    {a b : ℝ} (h_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b)
    {m_Z : ℝ} (h_mean : ∀ i, ∫ ω', Z i ω' ∂P = m_Z)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Z i ω - m_Z|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h_set : {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Z i ω - m_Z|} =
      {ω | (N : ℝ) * t ≤ |∑ i : Fin N, (Z i ω - ∫ ω', Z i ω' ∂P)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, h_mean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have h_eq : (1 / (N : ℝ)) * ∑ i : Fin N, Z i ω - m_Z =
        (1 / (N : ℝ)) * ((∑ i : Fin N, Z i ω) - (N : ℝ) * m_Z) := by field_simp
    rw [h_eq, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos), one_div, le_inv_mul_iff₀ hN_pos]
  rw [h_set]
  refine (hoeffding_double_side h_indep h_meas h_mem (mul_pos hN_pos ht)).trans_eq ?_
  congr 2
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  by_cases hba : b - a = 0
  · simp [hba]
  · field_simp

end Hoeffding

/-! ### 2. Uniform Concentration for Cross-Entropy Losses -/

section UniformConcentration

/-- Empirical conditional log-likelihood
$\frac{1}{N} \sum_{i=1}^N \log Q_{Y|X}(y_i \mid x_i; \theta)$. -/
def empCondLogLik {α : Type*} {C m N : ℕ} (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → α × Fin C) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_YX (S i).2 (S i).1 θ)

/-- Definitional unfolding of `empCondLogLik`. -/
theorem empCondLogLik_def {α : Type*} {C m N : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ) :
    empCondLogLik (N := N) Q_YX =
      fun S θ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_YX (S i).2 (S i).1 θ) := rfl

/-- Pointwise evaluation of `empCondLogLik`. -/
@[simp, grind =]
theorem empCondLogLik_apply {α : Type*} {C m N : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → α × Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    empCondLogLik Q_YX S θ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_YX (S i).2 (S i).1 θ) := rfl

/-- Population conditional log-likelihood $\mathbb{E}_\mu[\log Q_{Y|X}(Y \mid X; \theta)]$. -/
def popCondLogLik {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (α × Fin C)) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ p : α × Fin C, Real.log (Q_YX p.2 p.1 θ) ∂μ

/-- Definitional unfolding of `popCondLogLik`. -/
theorem popCondLogLik_def {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ) :
    popCondLogLik Q_YX = fun μ θ ↦ ∫ p : α × Fin C, Real.log (Q_YX p.2 p.1 θ) ∂μ := rfl

/-- Pointwise evaluation of `popCondLogLik`. -/
@[simp, grind =]
theorem popCondLogLik_apply {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (α × Fin C)) (θ : EuclideanSpace ℝ (Fin m)) :
    popCondLogLik Q_YX μ θ = ∫ p : α × Fin C, Real.log (Q_YX p.2 p.1 θ) ∂μ := rfl

/-- Empirical conditional cross-entropy
$\frac{1}{N} \sum_{i=1}^N -\log Q_{Y|X}(y_i \mid x_i; \theta)$. -/
def empCondCrossEnt {α : Type*} {C m N : ℕ} (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → α × Fin C) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_YX (S i).2 (S i).1 θ)

/-- Definitional unfolding of `empCondCrossEnt`. -/
theorem empCondCrossEnt_def {α : Type*} {C m N : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ) :
    empCondCrossEnt (N := N) Q_YX =
      fun S θ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_YX (S i).2 (S i).1 θ) := rfl

/-- Pointwise evaluation of `empCondCrossEnt`. -/
@[simp, grind =]
theorem empCondCrossEnt_apply {α : Type*} {C m N : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → α × Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    empCondCrossEnt Q_YX S θ =
      (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_YX (S i).2 (S i).1 θ) := rfl

/-- Population conditional cross-entropy $\mathbb{E}_\mu[-\log Q_{Y|X}(Y \mid X; \theta)]$. -/
def popCondCrossEnt {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (α × Fin C)) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ p : α × Fin C, -Real.log (Q_YX p.2 p.1 θ) ∂μ

/-- Definitional unfolding of `popCondCrossEnt`. -/
theorem popCondCrossEnt_def {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ) :
    popCondCrossEnt Q_YX = fun μ θ ↦ ∫ p : α × Fin C, -Real.log (Q_YX p.2 p.1 θ) ∂μ := rfl

/-- Pointwise evaluation of `popCondCrossEnt`. -/
@[simp, grind =]
theorem popCondCrossEnt_apply {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (α × Fin C)) (θ : EuclideanSpace ℝ (Fin m)) :
    popCondCrossEnt Q_YX μ θ = ∫ p : α × Fin C, -Real.log (Q_YX p.2 p.1 θ) ∂μ := rfl

/-- Empirical marginal log-likelihood $\frac{1}{N} \sum_{i=1}^N \log Q_Y(y_i; \gamma)$. -/
def empLogLik {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (S : Fin N → α × Fin C) (γ : EuclideanSpace ℝ (Fin m')) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_Y (S i).2 γ)

/-- Definitional unfolding of `empLogLik`. -/
theorem empLogLik_def {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ) :
    empLogLik (α := α) (N := N) Q_Y =
      fun S γ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_Y (S i).2 γ) := rfl

/-- Pointwise evaluation of `empLogLik`. -/
@[simp, grind =]
theorem empLogLik_apply {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (S : Fin N → α × Fin C) (γ : EuclideanSpace ℝ (Fin m')) :
    empLogLik Q_Y S γ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_Y (S i).2 γ) := rfl

/-- Population marginal log-likelihood $\mathbb{E}_\mu[\log Q_Y(Y; \gamma)]$. -/
def popLogLik {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (μ : Measure (α × Fin C)) (γ : EuclideanSpace ℝ (Fin m')) : ℝ :=
  ∫ p : α × Fin C, Real.log (Q_Y p.2 γ) ∂μ

/-- Definitional unfolding of `popLogLik`. -/
theorem popLogLik_def {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ) :
    popLogLik (α := α) Q_Y = fun μ γ ↦ ∫ p : α × Fin C, Real.log (Q_Y p.2 γ) ∂μ := rfl

/-- Pointwise evaluation of `popLogLik`. -/
@[simp, grind =]
theorem popLogLik_apply {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (μ : Measure (α × Fin C)) (γ : EuclideanSpace ℝ (Fin m')) :
    popLogLik Q_Y μ γ = ∫ p : α × Fin C, Real.log (Q_Y p.2 γ) ∂μ := rfl

/-- Empirical marginal cross-entropy $\frac{1}{N} \sum_{i=1}^N -\log Q_Y(y_i; \gamma)$. -/
def empCrossEnt {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (S : Fin N → α × Fin C) (γ : EuclideanSpace ℝ (Fin m')) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_Y (S i).2 γ)

/-- Definitional unfolding of `empCrossEnt`. -/
theorem empCrossEnt_def {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ) :
    empCrossEnt (α := α) (N := N) Q_Y =
      fun S γ ↦ (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_Y (S i).2 γ) := rfl

/-- Pointwise evaluation of `empCrossEnt`. -/
@[simp, grind =]
theorem empCrossEnt_apply {α : Type*} {C m' N : ℕ} (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (S : Fin N → α × Fin C) (γ : EuclideanSpace ℝ (Fin m')) :
    empCrossEnt Q_Y S γ = (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (Q_Y (S i).2 γ) := rfl

/-- Population marginal cross-entropy $\mathbb{E}_\mu[-\log Q_Y(Y; \gamma)]$. -/
def popCrossEnt {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (μ : Measure (α × Fin C)) (γ : EuclideanSpace ℝ (Fin m')) : ℝ :=
  ∫ p : α × Fin C, -Real.log (Q_Y p.2 γ) ∂μ

/-- Definitional unfolding of `popCrossEnt`. -/
theorem popCrossEnt_def {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ) :
    popCrossEnt (α := α) Q_Y = fun μ γ ↦ ∫ p : α × Fin C, -Real.log (Q_Y p.2 γ) ∂μ := rfl

/-- Pointwise evaluation of `popCrossEnt`. -/
@[simp, grind =]
theorem popCrossEnt_apply {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (μ : Measure (α × Fin C)) (γ : EuclideanSpace ℝ (Fin m')) :
    popCrossEnt Q_Y μ γ = ∫ p : α × Fin C, -Real.log (Q_Y p.2 γ) ∂μ := rfl

/-- Empirical conditional cross-entropy equals negated empirical conditional log-likelihood. -/
lemma empCondCrossEnt_eq_neg_empCondLogLik {α : Type*} {C m N : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (S : Fin N → α × Fin C) (θ : EuclideanSpace ℝ (Fin m)) :
    empCondCrossEnt Q_YX S θ = -empCondLogLik Q_YX S θ := by
  simp only [empCondCrossEnt_apply, empCondLogLik_apply, Finset.sum_neg_distrib]
  ring

/-- Population conditional cross-entropy equals negated population conditional log-likelihood. -/
lemma popCondCrossEnt_eq_neg_popCondLogLik {α : Type*} [MeasurableSpace α] {C m : ℕ}
    (Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ)
    (μ : Measure (α × Fin C)) (θ : EuclideanSpace ℝ (Fin m)) :
    popCondCrossEnt Q_YX μ θ = -popCondLogLik Q_YX μ θ := by
  simp only [popCondCrossEnt_apply, popCondLogLik_apply, integral_neg]

/-- Empirical marginal cross-entropy equals negated empirical marginal log-likelihood. -/
lemma empCrossEnt_eq_neg_empLogLik {α : Type*} {C m' N : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (S : Fin N → α × Fin C) (γ : EuclideanSpace ℝ (Fin m')) :
    empCrossEnt Q_Y S γ = -empLogLik Q_Y S γ := by
  simp only [empCrossEnt_apply, empLogLik_apply, Finset.sum_neg_distrib]
  ring

/-- Population marginal cross-entropy equals negated population marginal log-likelihood. -/
lemma popCrossEnt_eq_neg_popLogLik {α : Type*} [MeasurableSpace α] {C m' : ℕ}
    (Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ)
    (μ : Measure (α × Fin C)) (γ : EuclideanSpace ℝ (Fin m')) :
    popCrossEnt Q_Y μ γ = -popLogLik Q_Y μ γ := by
  simp only [popCrossEnt_apply, popLogLik_apply, integral_neg]

/-- Uncurrying measurability for a finite family of measurable functions indexed by `Fin C`. -/
lemma measurable_uncurry_fin {α : Type*} [MeasurableSpace α] {C : ℕ}
    {f : Fin C → α → ℝ} (hf : ∀ y, Measurable (f y)) :
    Measurable (fun p : α × Fin C ↦ f p.2 p.1) := by
  have h_eq : (fun p : α × Fin C ↦ f p.2 p.1) =
      fun p ↦ ∑ y : Fin C, if p.2 = y then f y p.1 else 0 := by
    ext ⟨x, y⟩
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
    simp
  rw [h_eq]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  exact Measurable.ite (measurable_snd (measurableSet_singleton y))
    ((hf y).comp measurable_fst) measurable_const

private lemma point_concentration_of_bounded_iid {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {g : α × Fin C → ℝ} (hg_meas : Measurable g)
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hg_mem : ∀ p, g p ∈ Set.Icc P_sharp 1)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (g (S i ω)) -
        ∫ p, Real.log (g p) ∂μ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) := by
  let Z : Fin N → Ω → ℝ := fun i ω ↦ Real.log (g (S i ω))
  have h_log_meas : Measurable (fun p : α × Fin C ↦ Real.log (g p)) :=
    Real.measurable_log.comp hg_meas
  have hZ_indep : iIndepFun Z P :=
    hS_indep.comp (fun _ p ↦ Real.log (g p)) (fun _ ↦ h_log_meas)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ h_log_meas.comp (hS_meas i)
  have hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (Real.log P_sharp) 0 := fun i ↦
    ae_of_all P fun ω ↦ by
      obtain ⟨h1, h2⟩ := hg_mem (S i ω)
      exact ⟨Real.log_le_log hP_pos h1, Real.log_nonpos (hP_pos.trans_le h1).le h2⟩
  have hZ_mean : ∀ i, ∫ ω', Z i ω' ∂P = ∫ p, Real.log (g p) ∂μ := fun i ↦ by
    rw [← hS_dist i, integral_map (hS_meas i).aemeasurable h_log_meas.aestronglyMeasurable]
  have h_bound := hoeffding_double_side_avg hZ_indep hZ_meas hZ_mem hZ_mean ht
  refine h_bound.trans_eq ?_
  congr 2
  ring

/-- Single-parameter concentration inequality for conditional cross-entropy. -/
theorem condCrossEntropy_point_concentration {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} (hQ_meas : ∀ y, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hQ_mem : ∀ x y, Q_YX y x θ ∈ Set.Icc P_sharp 1)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |empCondCrossEnt Q_YX (fun i ↦ S i ω) θ - popCondCrossEnt Q_YX μ θ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) := by
  have h_eq : {ω | t ≤ |empCondCrossEnt Q_YX (fun i ↦ S i ω) θ - popCondCrossEnt Q_YX μ θ|} =
      {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_YX (S i ω).2 (S i ω).1 θ) -
        ∫ p : α × Fin C, Real.log (Q_YX p.2 p.1 θ) ∂μ|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [empCondCrossEnt_eq_neg_empCondLogLik, popCondCrossEnt_eq_neg_popCondLogLik,
      neg_sub_neg, abs_sub_comm]; rfl
  rw [h_eq]
  exact point_concentration_of_bounded_iid hS_indep hS_meas hS_dist
    (measurable_uncurry_fin hQ_meas) hP_pos (fun p ↦ hQ_mem p.1 p.2) ht

/-- Single-parameter concentration inequality for marginal cross-entropy. -/
theorem crossEntropy_point_concentration {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m' : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ} {γ : EuclideanSpace ℝ (Fin m')}
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hQ_mem : ∀ y, Q_Y y γ ∈ Set.Icc P_sharp 1)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |empCrossEnt Q_Y (fun i ↦ S i ω) γ - popCrossEnt Q_Y μ γ|} ≤
      2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) := by
  have h_eq : {ω | t ≤ |empCrossEnt Q_Y (fun i ↦ S i ω) γ - popCrossEnt Q_Y μ γ|} =
      {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Q_Y (S i ω).2 γ) -
        ∫ p : α × Fin C, Real.log (Q_Y p.2 γ) ∂μ|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [empCrossEnt_eq_neg_empLogLik, popCrossEnt_eq_neg_popLogLik, neg_sub_neg, abs_sub_comm]; rfl
  rw [h_eq]
  exact point_concentration_of_bounded_iid hS_indep hS_meas hS_dist
    ((measurable_of_countable fun y : Fin C ↦ Q_Y y γ).comp measurable_snd)
    hP_pos (fun p ↦ hQ_mem p.2) ht

private lemma uniform_concentration_finset_aux {α Ω β : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    (s : Finset β) {F : α × Fin C → β → ℝ} (hF_meas : ∀ b ∈ s, Measurable (fun p ↦ F p b))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hF_mem : ∀ p, ∀ b ∈ s, F p b ∈ Set.Icc P_sharp 1)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ b ∈ s,
        t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i ω) b) -
          ∫ p, -Real.log (F p b) ∂μ|} ≤
      2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) := by
  have h_eq : {ω | ∃ b ∈ s,
        t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i ω) b) -
          ∫ p, -Real.log (F p b) ∂μ|} =
      ⋃ b ∈ s, {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (F (S i ω) b) -
        ∫ p, Real.log (F p b) ∂μ|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
    rw [Finset.sum_neg_distrib, mul_neg, integral_neg, neg_sub_neg, abs_sub_comm]
  rw [h_eq]
  calc
    P.real (⋃ b ∈ s, {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (F (S i ω) b) -
        ∫ p, Real.log (F p b) ∂μ|})
      ≤ ∑ b ∈ s, P.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (F (S i ω) b) -
          ∫ p, Real.log (F p b) ∂μ|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ s, 2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
        Finset.sum_le_sum fun b hb ↦ point_concentration_of_bounded_iid hS_indep hS_meas hS_dist
          (hF_meas b hb) hP_pos (fun p ↦ hF_mem p b hb) ht
    _ = 2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma uniform_concentration_countable_aux {α Ω β : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {B_c : Set β} (hB_count : B_c.Countable) {F : α × Fin C → β → ℝ}
    (hF_meas : ∀ b ∈ B_c, Measurable (fun p ↦ F p b))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp) (hF_mem : ∀ p, ∀ b ∈ B_c, F p b ∈ Set.Icc P_sharp 1)
    {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ b ∈ B_c,
        t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i ω) b) -
          ∫ p, -Real.log (F p b) ∂μ|} ≤
      ∑' (_ : B_c), ENNReal.ofReal
        (2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2)) := by
  have : Countable B_c := hB_count.to_subtype
  have h_eq : {ω | ∃ b ∈ B_c,
        t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (F (S i ω) b) -
          ∫ p, -Real.log (F p b) ∂μ|} =
      ⋃ b : B_c, {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (F (S i ω) b.1) -
        ∫ p, Real.log (F p b.1) ∂μ|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    refine exists_congr fun b ↦ and_congr_right fun _ ↦ ?_
    rw [Finset.sum_neg_distrib, mul_neg, integral_neg, neg_sub_neg, abs_sub_comm]
  rw [h_eq]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun b ↦ ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal (point_concentration_of_bounded_iid hS_indep hS_meas hS_dist
    (hF_meas b.1 b.2) hP_pos (fun p ↦ hF_mem p b.1 b.2) ht)

/-- Uniform concentration inequality for conditional cross-entropy over a finite parameter set. -/
theorem condCrossEntropy_uniform_concentration_finset {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    (s : Finset (EuclideanSpace ℝ (Fin m)))
    {Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ_meas : ∀ y, ∀ θ ∈ s, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ x y, ∀ θ ∈ s, Q_YX y x θ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ θ ∈ s,
        t ≤ |empCondCrossEnt Q_YX (fun i ↦ S i ω) θ - popCondCrossEnt Q_YX μ θ|} ≤
      2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
  uniform_concentration_finset_aux hS_indep hS_meas hS_dist s
    (F := fun p θ ↦ Q_YX p.2 p.1 θ) (fun θ hθ ↦ measurable_uncurry_fin fun y ↦ hQ_meas y θ hθ)
    hP_pos (fun p θ hθ ↦ hQ_mem p.1 p.2 θ hθ) ht

/-- Uniform concentration inequality for conditional cross-entropy over a countable parameter
set (in extended nonnegative reals). -/
theorem condCrossEntropy_uniform_concentration {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {Θ_c : Set (EuclideanSpace ℝ (Fin m))} (hΘ_count : Θ_c.Countable)
    {Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ_meas : ∀ y, ∀ θ ∈ Θ_c, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ x y, ∀ θ ∈ Θ_c, Q_YX y x θ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ θ ∈ Θ_c,
        t ≤ |empCondCrossEnt Q_YX (fun i ↦ S i ω) θ - popCondCrossEnt Q_YX μ θ|} ≤
      ∑' (_ : Θ_c), ENNReal.ofReal
        (2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2)) :=
  uniform_concentration_countable_aux hS_indep hS_meas hS_dist hΘ_count
    (F := fun p θ ↦ Q_YX p.2 p.1 θ) (fun θ hθ ↦ measurable_uncurry_fin fun y ↦ hQ_meas y θ hθ)
    hP_pos (fun p θ hθ ↦ hQ_mem p.1 p.2 θ hθ) ht

/-- Uniform concentration inequality for conditional cross-entropy on the canonical IID product
space `Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem condCrossEntropy_uniform_concentration_pi {α : Type*} [MeasurableSpace α]
    {N C m : ℕ} [NeZero N] {μ : Measure (α × Fin C)} [IsProbabilityMeasure μ]
    (s : Finset (EuclideanSpace ℝ (Fin m)))
    {Q_YX : Fin C → α → EuclideanSpace ℝ (Fin m) → ℝ}
    (hQ_meas : ∀ y, ∀ θ ∈ s, Measurable (fun x ↦ Q_YX y x θ))
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ x y, ∀ θ ∈ s, Q_YX y x θ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {S | ∃ θ ∈ s, t ≤ |empCondCrossEnt Q_YX S θ - popCondCrossEnt Q_YX μ θ|} ≤
      2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
  condCrossEntropy_uniform_concentration_finset
    (iIndepFun_pi fun _ ↦ aemeasurable_id) measurable_pi_apply
    (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq)
    s hQ_meas hP_pos hQ_mem ht

/-- Uniform concentration inequality for marginal cross-entropy over a finite parameter set. -/
theorem crossEntropy_uniform_concentration_finset {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m' : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    (s : Finset (EuclideanSpace ℝ (Fin m'))) {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ}
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ y, ∀ γ ∈ s, Q_Y y γ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ γ ∈ s,
        t ≤ |empCrossEnt Q_Y (fun i ↦ S i ω) γ - popCrossEnt Q_Y μ γ|} ≤
      2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
  uniform_concentration_finset_aux hS_indep hS_meas hS_dist s (F := fun p γ ↦ Q_Y p.2 γ)
    (fun γ _ ↦ (measurable_of_countable fun y : Fin C ↦ Q_Y y γ).comp measurable_snd)
    hP_pos (fun p γ hγ ↦ hQ_mem p.2 γ hγ) ht

/-- Uniform concentration inequality for marginal cross-entropy over a countable parameter set
(in extended nonnegative reals). -/
theorem crossEntropy_uniform_concentration {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N C m' : ℕ} [NeZero N] {S : Fin N → Ω → α × Fin C}
    (hS_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {μ : Measure (α × Fin C)} (hS_dist : ∀ i, P.map (S i) = μ)
    {Γ_c : Set (EuclideanSpace ℝ (Fin m'))} (hΓ_count : Γ_c.Countable)
    {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ} {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ y, ∀ γ ∈ Γ_c, Q_Y y γ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ γ ∈ Γ_c,
        t ≤ |empCrossEnt Q_Y (fun i ↦ S i ω) γ - popCrossEnt Q_Y μ γ|} ≤
      ∑' (_ : Γ_c), ENNReal.ofReal
        (2 * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2)) :=
  uniform_concentration_countable_aux hS_indep hS_meas hS_dist hΓ_count
    (F := fun p γ ↦ Q_Y p.2 γ)
    (fun γ _ ↦ (measurable_of_countable fun y : Fin C ↦ Q_Y y γ).comp measurable_snd)
    hP_pos (fun p γ hγ ↦ hQ_mem p.2 γ hγ) ht

/-- Uniform concentration inequality for marginal cross-entropy on the canonical IID product
space `Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem crossEntropy_uniform_concentration_pi {α : Type*} [MeasurableSpace α]
    {N C m' : ℕ} [NeZero N] {μ : Measure (α × Fin C)} [IsProbabilityMeasure μ]
    (s : Finset (EuclideanSpace ℝ (Fin m'))) {Q_Y : Fin C → EuclideanSpace ℝ (Fin m') → ℝ}
    {P_sharp : ℝ} (hP_pos : 0 < P_sharp)
    (hQ_mem : ∀ y, ∀ γ ∈ s, Q_Y y γ ∈ Set.Icc P_sharp 1) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {S | ∃ γ ∈ s, t ≤ |empCrossEnt Q_Y S γ - popCrossEnt Q_Y μ γ|} ≤
      2 * (s.card : ℝ) * Real.exp (-2 * (N : ℝ) * t ^ 2 / (Real.log P_sharp) ^ 2) :=
  crossEntropy_uniform_concentration_finset
    (iIndepFun_pi fun _ ↦ aemeasurable_id) measurable_pi_apply
    (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq)
    s hP_pos hQ_mem ht

end UniformConcentration

/-! ### 3. Difference of Infima Bound -/

section InfimaBound

/-- The absolute difference of the infima of two real-valued functions over a nonempty domain
is bounded above by the supremum of their pointwise absolute difference. -/
theorem abs_iInf_sub_iInf_le {ι : Type*} [Nonempty ι] (f g : ι → ℝ)
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (hfg : BddAbove (Set.range fun x ↦ |f x - g x|)) :
    |(⨅ x, f x) - (⨅ x, g x)| ≤ ⨆ x, |f x - g x| := by
  have h_le : ∀ (u v : ι → ℝ), BddBelow (Set.range u) →
      BddAbove (Set.range fun x ↦ |u x - v x|) →
      (⨅ x, u x) - (⨅ x, v x) ≤ ⨆ x, |u x - v x| := fun u v hu huv ↦
    sub_le_comm.1 <| le_ciInf fun x ↦
      (sub_le_sub (ciInf_le hu x) (le_ciSup huv x)).trans
        ((sub_le_sub_left (le_abs_self _) _).trans_eq (sub_sub_cancel (u x) (v x)))
  rw [abs_sub_le_iff]
  exact ⟨h_le f g hf hfg,
    by simpa only [abs_sub_comm] using h_le g f hg (by simpa only [abs_sub_comm] using hfg)⟩

/-- Set-image form of `abs_iInf_sub_iInf_le` over a nonempty subset `S : Set α`. -/
theorem abs_sInf_image_sub_sInf_image_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    (f g : α → ℝ) (hf : BddBelow (f '' S)) (hg : BddBelow (g '' S))
    (hfg : BddAbove ((fun x ↦ |f x - g x|) '' S)) :
    |sInf (f '' S) - sInf (g '' S)| ≤ sSup ((fun x ↦ |f x - g x|) '' S) := by
  have : Nonempty S := hS.to_subtype
  rw [Set.image_eq_range f S, Set.image_eq_range g S,
    Set.image_eq_range (fun x ↦ |f x - g x|) S]
  change |(⨅ x : S, f x.1) - (⨅ x : S, g x.1)| ≤ ⨆ x : S, |f x.1 - g x.1|
  exact abs_iInf_sub_iInf_le (fun x : S ↦ f x.1) (fun x : S ↦ g x.1)
    (by simpa only [Set.image_eq_range] using hf) (by simpa only [Set.image_eq_range] using hg)
    (by simpa only [Set.image_eq_range] using hfg)

/-- Real-domain specialization of `abs_sInf_image_sub_sInf_image_le` on a nonempty subset of `ℝ`. -/
theorem abs_sInf_sub_sInf_le {S : Set ℝ} (hS : S.Nonempty) (f g : ℝ → ℝ)
    (hf : BddBelow (f '' S)) (hg : BddBelow (g '' S))
    (hfg : BddAbove ((fun x ↦ |f x - g x|) '' S)) :
    |sInf (f '' S) - sInf (g '' S)| ≤ sSup ((fun x ↦ |f x - g x|) '' S) :=
  abs_sInf_image_sub_sInf_image_le hS f g hf hg hfg

end InfimaBound

/-! ### 4. Subspace Covering Number Bound -/

section SubspaceCoveringNumber

private def gridCoord (c : ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  -c + (2 * (k : ℝ) + 1) * c / K

private lemma exists_gridCoord_abs_sub_le {c : ℝ} (hc : 0 < c) {K : ℕ} (hK : 1 ≤ K)
    {y : ℝ} (hy_lo : -c ≤ y) (hy_hi : y ≤ c) :
    ∃ k : Fin K, |y - gridCoord c K k| ≤ c / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let u : ℝ := (y + c) * K / (2 * c)
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg K)) (by positivity)
  have hu_le : u ≤ K := by
    have hdiv : (y + c) / (2 * c) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have heq : u = (y + c) / (2 * c) * K := by dsimp [u]; ring
    rw [heq]
    calc
      (y + c) / (2 * c) * K ≤ 1 * K := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg K)
      _ = K := one_mul _
  let k₀ : ℕ := Nat.floor u
  by_cases hk₀ : k₀ < K
  · refine ⟨⟨k₀, hk₀⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · have h1 : (k₀ : ℝ) * (2 * c / K) ≤ y + c :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le hu_nn) (by positivity)).trans_eq
          (by dsimp [u]; field_simp)
      dsimp [gridCoord]
      linarith [show (2 * (k₀ : ℝ) + 1) * c / K = (k₀ : ℝ) * (2 * c / K) + c / K by ring]
    · have h1 : y + c ≤ ((k₀ : ℝ) + 1) * (2 * c / K) :=
        (show y + c = u * (2 * c / K) by dsimp [u]; field_simp).trans_le
          (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one u).le (by positivity))
      dsimp [gridCoord]
      linarith [show (2 * (k₀ : ℝ) + 1) * c / K = ((k₀ : ℝ) + 1) * (2 * c / K) - c / K by ring]
  · have hk_eq : k₀ = K :=
      le_antisymm (by simpa only [Nat.floor_natCast] using Nat.floor_mono hu_le)
        (Nat.le_of_not_lt hk₀)
    have hu_eq : u = K := le_antisymm hu_le (by rw [← hk_eq]; exact Nat.floor_le hu_nn)
    have hy_eq : y = c := by
      have h' : (y + c) * K = K * (2 * c) := (div_eq_iff (by positivity)).1 hu_eq
      rw [mul_comm] at h'; linarith [mul_left_cancel₀ hK_pos.ne' h']
    refine ⟨⟨K - 1, Nat.sub_lt hK one_pos⟩, ?_⟩
    have hgrid : gridCoord c K ⟨K - 1, Nat.sub_lt hK one_pos⟩ = c - c / K := by
      dsimp [gridCoord]; rw [Nat.cast_sub hK, Nat.cast_one]; field_simp; ring
    rw [hy_eq, hgrid, show c - (c - c / K) = c / K by ring, abs_of_nonneg (by positivity)]

/-- Covering number bound for a bounded subset `A` lying in a `d`-dimensional subspace `V` of
`EuclideanSpace ℝ (Fin m)` when `1 ≤ d` and `r ≤ 2 * c * √d`. -/
theorem exists_ball_cover_subspace_card_le {m d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c)
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ 2 * c * Real.sqrt d) :
    ∃ centers : Finset (EuclideanSpace ℝ (Fin m)),
      A ⊆ (⋃ z ∈ centers, Metric.ball z r) ∧
      (centers.card : ℝ) ≤ (2 * c * Real.sqrt d / r) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_ge : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  by_cases h_large : c * Real.sqrt d < r
  · refine ⟨{0}, fun a ha ↦ ?_, by
        simp only [Finset.card_singleton, Nat.cast_one]
        exact one_le_pow₀ ((one_le_div hr).2 hrc)⟩
    simpa [Metric.mem_ball, dist_zero_right] using
      (hAc a ha).trans_lt ((le_mul_of_one_le_right hc.le hsqrt_ge).trans_lt h_large)
  · have h_small : r ≤ c * Real.sqrt d := le_of_not_gt h_large
    let K : ℕ := Nat.floor (c * Real.sqrt d / r) + 1
    have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
    have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hKr : c * Real.sqrt d / K < r := by
      have h_lt : c * Real.sqrt d / r < (K : ℝ) := by push_cast [K]; exact Nat.lt_floor_add_one _
      exact (show c * Real.sqrt d / K = (c * Real.sqrt d / r) * (r / K) by field_simp).trans_lt
        ((mul_lt_mul_of_pos_right h_lt (by positivity)).trans_eq (by field_simp))
    have hK_ub : (K : ℝ) ≤ 2 * c * Real.sqrt d / r :=
      (show (K : ℝ) = (Nat.floor (c * Real.sqrt d / r) : ℝ) + 1 by push_cast [K]; rfl).trans_le
        ((add_le_add (Nat.floor_le (by positivity)) ((one_le_div hr).2 h_small)).trans_eq
          (by ring))
    let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
    let gridPt : (Fin d → Fin K) → EuclideanSpace ℝ (Fin m) :=
      fun f ↦ (e.symm (WithLp.toLp 2 (fun i : Fin d ↦ gridCoord c K (f i))) :
        EuclideanSpace ℝ (Fin m))
    refine ⟨Finset.univ.image gridPt, ?_, ?_⟩
    · intro a ha
      let aV : V := ⟨a, hAV ha⟩
      let x : EuclideanSpace ℝ (Fin d) := e aV
      have hx_norm : ‖x‖ ≤ c := by simpa [x, e, aV] using hAc a ha
      have hx_coord : ∀ i : Fin d, -c ≤ x i ∧ x i ≤ c := fun i ↦ abs_le.1 <|
        (show |x i| ≤ ‖x‖ by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hx_norm
      choose f hf using fun i : Fin d ↦
        exists_gridCoord_abs_sub_le hc hK_pos (hx_coord i).1 (hx_coord i).2
      refine Set.mem_iUnion.2 ⟨gridPt f, Set.mem_iUnion.2
        ⟨Finset.mem_image_of_mem gridPt (Finset.mem_univ f), ?_⟩⟩
      rw [Metric.mem_ball, dist_eq_norm]
      let gV : V := e.symm (WithLp.toLp 2 (fun i : Fin d ↦ gridCoord c K (f i)))
      have h_dist_eq : ‖a - gridPt f‖ =
          ‖x - WithLp.toLp 2 (fun i : Fin d ↦ gridCoord c K (f i))‖ := by
        rw [show ‖a - gridPt f‖ = ‖aV - gV‖ from rfl, ← e.norm_map, map_sub]; simp [x, gV]
      rw [h_dist_eq, EuclideanSpace.norm_eq]
      have h_sum_sq :
          ∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun i : Fin d ↦ gridCoord c K (f i))) i‖ ^ 2 ≤
            (c * Real.sqrt d / K) ^ 2 := by
        calc
          ∑ i : Fin d, ‖(x - WithLp.toLp 2 (fun i : Fin d ↦ gridCoord c K (f i))) i‖ ^ 2
            = ∑ i : Fin d, |x i - gridCoord c K (f i)| ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
          _ ≤ ∑ _i : Fin d, (c / K) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by gcongr; exact hf i
          _ = d * (c / K) ^ 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = (c * Real.sqrt d / K) ^ 2 := by
                rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
      exact (Real.sqrt_le_iff.2 ⟨by positivity, h_sum_sq⟩).trans_lt hKr
    · have hcard : ((Finset.univ.image gridPt).card : ℝ) ≤ (K : ℝ) ^ d := by
        exact_mod_cast (by simpa using Finset.card_image_le (f := gridPt) (s := Finset.univ))
      exact hcard.trans (pow_le_pow_left₀ hK_real_pos.le hK_ub d)

/-- Closed-ball covering number bound for a bounded subset `A` lying in a `d`-dimensional
subspace `V` of `EuclideanSpace ℝ (Fin m)`. -/
theorem exists_closedBall_cover_subspace_card_le {m d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c)
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ 2 * c * Real.sqrt d) :
    ∃ centers : Finset (EuclideanSpace ℝ (Fin m)),
      A ⊆ (⋃ z ∈ centers, Metric.closedBall z r) ∧
      (centers.card : ℝ) ≤ (2 * c * Real.sqrt d / r) ^ d := by
  obtain ⟨centers, hcov, hcard⟩ :=
    exists_ball_cover_subspace_card_le hd hdim hAV hc hAc hr hrc
  exact ⟨centers, hcov.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall), hcard⟩

/-- Unconditional covering number bound `max 1 ((2 * c * √d / r) ^ d)` valid for all `d : ℕ`
and all radii `0 < r`. -/
theorem exists_ball_cover_subspace_card_le_max_one {m d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c) {r : ℝ} (hr : 0 < r) :
    ∃ centers : Finset (EuclideanSpace ℝ (Fin m)),
      A ⊆ (⋃ z ∈ centers, Metric.ball z r) ∧
      (centers.card : ℝ) ≤ max 1 ((2 * c * Real.sqrt d / r) ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨{0}, fun a ha ↦ ?_, by simp⟩
    have ha0 : a = 0 := by simpa [Submodule.finrank_eq_zero.mp hdim] using hAV ha
    simp [ha0, hr]
  · by_cases hrc : r ≤ 2 * c * Real.sqrt d
    · obtain ⟨centers, hcov, hcard⟩ :=
        exists_ball_cover_subspace_card_le hd hdim hAV hc hAc hr hrc
      exact ⟨centers, hcov, hcard.trans (le_max_right _ _)⟩
    · have h_large : c * Real.sqrt d < r := by
        have hnn : 0 ≤ c * Real.sqrt d := by positivity
        linarith [lt_of_not_ge hrc]
      have hsqrt_ge : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
      refine ⟨{0}, fun a ha ↦ ?_, by simp⟩
      simpa [Metric.mem_ball, dist_zero_right] using
        (hAc a ha).trans_lt ((le_mul_of_one_le_right hc.le hsqrt_ge).trans_lt h_large)

private lemma externalCoveringNumber_le_ofReal_of_ball_cover
    {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))} {r B : ℝ} (hr : 0 < r)
    (h : ∃ centers : Finset (EuclideanSpace ℝ (Fin m)),
      A ⊆ (⋃ z ∈ centers, Metric.ball z r) ∧ (centers.card : ℝ) ≤ B) :
    (Metric.externalCoveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  obtain ⟨centers, hcov, hcard⟩ := h
  have hcov_closed : A ⊆ ⋃ z ∈ (centers : Set (EuclideanSpace ℝ (Fin m))),
      Metric.closedBall z (⟨r, hr.le⟩ : ℝ≥0) := by
    simpa using hcov.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  have his : Metric.IsCover ⟨r, hr.le⟩ A (centers : Set (EuclideanSpace ℝ (Fin m))) :=
    Metric.isCover_iff_subset_iUnion_closedBall.2 hcov_closed
  have hle_enat : Metric.externalCoveringNumber ⟨r, hr.le⟩ A ≤ centers.card := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using his.externalCoveringNumber_le_encard
  have hle_ennreal : (Metric.externalCoveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤ centers.card :=
    ENat.toENNReal_le.2 hle_enat
  exact hle_ennreal.trans (by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard)

/-- Verbatim subspace covering number bound for Mathlib's `Metric.externalCoveringNumber` when
`1 ≤ d` and `0 < r ≤ 2 * c * √d`. -/
theorem externalCoveringNumber_subspace_le {m d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c)
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ 2 * c * Real.sqrt d) :
    (Metric.externalCoveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * c * Real.sqrt d / r) ^ d) :=
  externalCoveringNumber_le_ofReal_of_ball_cover hr
    (exists_ball_cover_subspace_card_le hd hdim hAV hc hAc hr hrc)

/-- `ℕ∞`-valued subspace covering number bound `externalCoveringNumber ≤ ⌊(2 c √d / r)^d⌋` when
`1 ≤ d` and `0 < r ≤ 2 * c * √d`. -/
theorem externalCoveringNumber_subspace_le_nat {m d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c)
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ 2 * c * Real.sqrt d) :
    Metric.externalCoveringNumber ⟨r, hr.le⟩ A ≤
      Nat.floor ((2 * c * Real.sqrt d / r) ^ d) := by
  obtain ⟨centers, hcov, hcard⟩ :=
    exists_ball_cover_subspace_card_le hd hdim hAV hc hAc hr hrc
  have hcov_closed : A ⊆ ⋃ z ∈ (centers : Set (EuclideanSpace ℝ (Fin m))),
      Metric.closedBall z (⟨r, hr.le⟩ : ℝ≥0) := by
    simpa using hcov.trans (Set.iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  have his : Metric.IsCover ⟨r, hr.le⟩ A (centers : Set (EuclideanSpace ℝ (Fin m))) :=
    Metric.isCover_iff_subset_iUnion_closedBall.2 hcov_closed
  have hle_enat : Metric.externalCoveringNumber ⟨r, hr.le⟩ A ≤ centers.card := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using his.externalCoveringNumber_le_encard
  exact hle_enat.trans (by exact_mod_cast Nat.le_floor hcard)

/-- Unconditional `Metric.externalCoveringNumber` bound `max 1 ((2 * c * √d / r) ^ d)` valid
for all `d : ℕ` and all radii `0 < r`. -/
theorem externalCoveringNumber_subspace_le_max_one {m d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c) {r : ℝ} (hr : 0 < r) :
    (Metric.externalCoveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      ENNReal.ofReal (max 1 ((2 * c * Real.sqrt d / r) ^ d)) :=
  externalCoveringNumber_le_ofReal_of_ball_cover hr
    (exists_ball_cover_subspace_card_le_max_one hdim hAV hc hAc hr)

/-- Subspace bound for Mathlib's internal `Metric.coveringNumber` when `1 ≤ d` and
`0 < r ≤ 4 * c * √d`, deduced via `Metric.coveringNumber_two_mul_le_externalCoveringNumber`. -/
theorem coveringNumber_subspace_le {m d : ℕ} (hd : 1 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c)
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ 4 * c * Real.sqrt d) :
    (Metric.coveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * c * Real.sqrt d / r) ^ d) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hrc2 : r / 2 ≤ 2 * c * Real.sqrt d := by linarith
  have hmul : (2 : ℝ≥0) * ⟨r / 2, hr2.le⟩ = ⟨r, hr.le⟩ :=
    Subtype.ext (by change (2 : ℝ) * (r / 2) = r; ring)
  have hcmp : Metric.coveringNumber ⟨r, hr.le⟩ A ≤
      Metric.externalCoveringNumber ⟨r / 2, hr2.le⟩ A := by
    rw [← hmul]
    exact Metric.coveringNumber_two_mul_le_externalCoveringNumber ⟨r / 2, hr2.le⟩ A
  have h_enn : (Metric.coveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      (Metric.externalCoveringNumber ⟨r / 2, hr2.le⟩ A : ℝ≥0∞) := ENat.toENNReal_mono hcmp
  have heq : 2 * c * Real.sqrt d / (r / 2) = 4 * c * Real.sqrt d / r := by ring
  exact h_enn.trans <| by
    simpa only [heq] using externalCoveringNumber_subspace_le hd hdim hAV hc hAc hr2 hrc2

/-- Unconditional internal `Metric.coveringNumber` bound `max 1 ((4 * c * √d / r) ^ d)` valid
for all `d : ℕ` and all radii `0 < r`. -/
theorem coveringNumber_subspace_le_max_one {m d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {V : Submodule ℝ (EuclideanSpace ℝ (Fin m))}
    (hdim : Module.finrank ℝ V = d) (hAV : A ⊆ (V : Set (EuclideanSpace ℝ (Fin m))))
    {c : ℝ} (hc : 0 < c) (hAc : ∀ a ∈ A, ‖a‖ ≤ c) {r : ℝ} (hr : 0 < r) :
    (Metric.coveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      ENNReal.ofReal (max 1 ((4 * c * Real.sqrt d / r) ^ d)) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hmul : (2 : ℝ≥0) * ⟨r / 2, hr2.le⟩ = ⟨r, hr.le⟩ :=
    Subtype.ext (by change (2 : ℝ) * (r / 2) = r; ring)
  have hcmp : Metric.coveringNumber ⟨r, hr.le⟩ A ≤
      Metric.externalCoveringNumber ⟨r / 2, hr2.le⟩ A := by
    rw [← hmul]
    exact Metric.coveringNumber_two_mul_le_externalCoveringNumber ⟨r / 2, hr2.le⟩ A
  have h_enn : (Metric.coveringNumber ⟨r, hr.le⟩ A : ℝ≥0∞) ≤
      (Metric.externalCoveringNumber ⟨r / 2, hr2.le⟩ A : ℝ≥0∞) := ENat.toENNReal_mono hcmp
  have heq : 2 * c * Real.sqrt d / (r / 2) = 4 * c * Real.sqrt d / r := by ring
  exact h_enn.trans <| by
    simpa only [heq] using externalCoveringNumber_subspace_le_max_one hdim hAV hc hAc hr2

end SubspaceCoveringNumber

end Papers.arxiv_2210_01000

end
