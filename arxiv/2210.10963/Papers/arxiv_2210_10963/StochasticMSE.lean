module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Yong Zhou, Yuanming Shi, Chunxiao
   Jiang, Wei Zhang, "UAV-Assisted Multi-Cluster Over-the-Air Computation", arXiv:2210.10963
   (v1), https://arxiv.org/abs/2210.10963. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10963.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Stochastic AirComp Signal Model, Exact MSE, and Phase-Alignment Optimality

Probability-space AirComp signals, complex `L^2` orthogonality from independence, exact
instantaneous MSE derivation, phase-alignment lower bound and equality, and a non-vacuous proper
complex Gaussian stochastic witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10963.targetAverage`: Arithmetic mean target function `f_l[n]` of a
  cluster's preprocessed sensor data.
- `Papers.arxiv_2210_10963.receivedSignal`: Superposed wireless signal `y_m[n]` received at
  UAV `m` from all active clusters plus additive white Gaussian noise.
- `Papers.arxiv_2210_10963.estimatedAverage`: Post-processed AirComp estimate `\hat{f}_{l,m}[n]`
  at UAV `m`.
- `Papers.arxiv_2210_10963.integral_mul_star_eq_zero_of_indepFun`: Complex `L^2` orthogonality
  of independent zero-mean square-integrable random variables.
- `Papers.arxiv_2210_10963.expected_mse_eq_complexSlotMse_of_uncorrelated` and
  `Papers.arxiv_2210_10963.expected_mse_eq_complexSlotMse_of_indep`: Exact expected MSE
  identities matching `complexSlotMse`.
- `Papers.arxiv_2210_10963.complexSlotMse_ge_alignedSlotMse`,
  `Papers.arxiv_2210_10963.phaseAlignedPrecoder`, and
  `Papers.arxiv_2210_10963.complexSlotMse_eq_alignedSlotMse_of_phaseAligned`: Phase-alignment
  lower bound and optimal precoding equality.
- `Papers.arxiv_2210_10963.exists_properComplexGaussian_stochasticModel`: Jointly inhabited
  proper complex Gaussian witness on any `AirCompNetwork`.

## Source correspondence

`multiUAV_draft.tex` (`arXiv:2210.10963v1`, Section II.A–B):
- `\eqref{Eq: desired function}`: `targetAverage`.
- `\eqref{Eq:received signal}`: `receivedSignal`, `receivedSignal_eq_split`.
- `\eqref{Eq:estimated function}`: `estimatedAverage`.
- `\eqref{Eq:instant MSE-m}` (corrected with `‖·‖ ^ 2`):
  `expected_mse_eq_complexSlotMse_of_uncorrelated`, `expected_mse_eq_complexSlotMse_of_indep`.
- `\eqref{Neq:instantaneous MSE}`, `\eqref{Eq:instant MSE}`:
  `complexSlotMse_ge_alignedSlotMse`, `phaseAlignedPrecoder`,
  `complexSlotMse_eq_alignedSlotMse_of_phaseAligned`.
-/

public section

namespace Papers.arxiv_2210_10963

open Finset MeasureTheory ProbabilityTheory
open scoped ComplexOrder

section StochasticSignals

variable (P : AirCompNetwork)

/-- Target arithmetic average `f_l[n] = (1 / K_l) ∑_{k ∈ K_l} s_{l,k}` of cluster `l` data. -/
noncomputable def targetAverage
    {Ω : Type*} (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (l : Fin P.numClusters) (ω : Ω) : ℂ :=
  (∑ k : Fin (P.clusterSize l), s l k ω) / (P.clusterSize l : ℂ)

lemma targetAverage_def
    {Ω : Type*} (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (l : Fin P.numClusters) :
    targetAverage P s l =
      fun ω ↦ (∑ k : Fin (P.clusterSize l), s l k ω) / (P.clusterSize l : ℂ) := by rfl

@[simp]
lemma targetAverage_apply
    {Ω : Type*} (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (l : Fin P.numClusters) (ω : Ω) :
    targetAverage P s l ω =
      (∑ k : Fin (P.clusterSize l), s l k ω) / (P.clusterSize l : ℂ) := by rfl

/-- Superposed received signal `y_m[n]` at UAV `m` in slot `n` over active clusters `J(n)` plus
additive receiver noise `e`. -/
noncomputable def receivedSignal
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (m : Fin P.numUAVs) (n : Fin P.numSlots) (ω : Ω) : ℂ :=
  (∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1),
    ∑ i : Fin (P.clusterSize j),
      b j i n * channelCoeff P q j i m n * s j i ω) + e ω

lemma receivedSignal_def
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    receivedSignal P a b q s e m n = fun ω ↦
      (∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1),
        ∑ i : Fin (P.clusterSize j),
          b j i n * channelCoeff P q j i m n * s j i ω) + e ω := by rfl

@[simp]
lemma receivedSignal_apply
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (m : Fin P.numUAVs) (n : Fin P.numSlots) (ω : Ω) :
    receivedSignal P a b q s e m n ω =
      (∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1),
        ∑ i : Fin (P.clusterSize j),
          b j i n * channelCoeff P q j i m n * s j i ω) + e ω := by rfl

/-- When cluster `l` is active at slot `n`, the received signal splits into cluster `l`, the
remaining active clusters `J(n) \ {l}`, and receiver noise. -/
lemma receivedSignal_eq_split
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) {l : Fin P.numClusters} (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (hl : (∑ m' : Fin P.numUAVs, a l m' n) = 1) (ω : Ω) :
    receivedSignal P a b q s e m n ω =
      (∑ k : Fin (P.clusterSize l), b l k n * channelCoeff P q l k m n * s l k ω) +
        (∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l),
          ∑ i : Fin (P.clusterSize j),
            b j i n * channelCoeff P q j i m n * s j i ω) +
        e ω := by
  rw [receivedSignal_apply]
  have hmem : l ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1) :=
    mem_filter.mpr ⟨mem_univ l, hl⟩
  have herase :
      (univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1)).erase l =
        univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l) := by
    ext j
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    tauto
  rw [← add_sum_erase _ _ hmem, herase]

/-- Post-processed AirComp estimate `\hat{f}_{l,m}[n] = η_{l,m}[n] y_m[n] / K_l` of cluster `l`'s
target average at UAV `m` and slot `n`. -/
noncomputable def estimatedAverage
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (ω : Ω) : ℂ :=
  etaC l m n * receivedSignal P a b q s e m n ω / (P.clusterSize l : ℂ)

lemma estimatedAverage_def
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots) :
    estimatedAverage P a b etaC q s e l m n = fun ω ↦
      etaC l m n * receivedSignal P a b q s e m n ω / (P.clusterSize l : ℂ) := by rfl

@[simp]
lemma estimatedAverage_apply
    {Ω : Type*}
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (s : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Ω → ℂ)
    (e : Ω → ℂ) (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (ω : Ω) :
    estimatedAverage P a b etaC q s e l m n ω =
      etaC l m n * receivedSignal P a b q s e m n ω / (P.clusterSize l : ℂ) := by rfl

end StochasticSignals

section Orthogonality

/-- Independent zero-mean square-integrable complex random variables are `L^2`-orthogonal. -/
theorem integral_mul_star_eq_zero_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hEX : ∫ ω, X ω ∂μ = 0) (hEY : ∫ ω, Y ω ∂μ = 0) :
    ∫ ω, X ω * star (Y ω) ∂μ = 0 := by
  have hXstarY : X ⟂ᵢ[μ] (fun ω ↦ star (Y ω)) :=
    hXY.comp measurable_id continuous_star.measurable
  have hYstar : AEStronglyMeasurable (fun ω ↦ star (Y ω)) μ :=
    continuous_star.comp_aestronglyMeasurable hY.aestronglyMeasurable
  rw [hXstarY.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hYstar]
  change (∫ ω, X ω ∂μ) * ∫ ω, star (Y ω) ∂μ = 0
  rw [hEX, Complex.star_def, integral_conj, hEY]
  simp

private lemma integral_star_mul_eq_zero_of_mul_star_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ} (h : ∫ ω, X ω * star (Y ω) ∂μ = 0) :
    ∫ ω, Y ω * star (X ω) ∂μ = 0 := by
  have heq : (fun ω ↦ Y ω * star (X ω)) = fun ω ↦ star (X ω * star (Y ω)) := by
    funext ω
    simp [mul_comm]
  rw [heq, Complex.star_def, integral_conj]
  simpa [Complex.star_def] using congrArg star h

/-- Squared `L^2` norm of a finite linear combination of pairwise orthogonal `L^2` complex random
variables expands as the weighted sum of squared `L^2` norms. -/
theorem integral_norm_sq_sum_mul_eq_sum_of_orthogonal
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Finset ι) (c : ι → ℂ) (X : ι → Ω → ℂ)
    (hX : ∀ i ∈ T, MemLp (X i) 2 μ)
    (horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∫ ω, X i ω * star (X j ω) ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ T, c i * X i ω‖ ^ 2 ∂μ =
      ∑ i ∈ T, ‖c i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hint_prod : ∀ i ∈ T, ∀ j ∈ T,
      Integrable (fun ω ↦ (c i * star (c j)) * (X i ω * star (X j ω))) μ := by
    intro i hi j hj
    exact ((hX i hi).integrable_mul (hX j hj).star).const_mul (c i * star (c j))
  have hexpand : ∀ ω, (∑ i ∈ T, c i * X i ω) * star (∑ j ∈ T, c j * X j ω) =
      ∑ i ∈ T, ∑ j ∈ T, (c i * star (c j)) * (X i ω * star (X j ω)) := by
    intro ω
    rw [star_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']
    ring
  have hint_tot : Integrable
      (fun ω ↦ (∑ i ∈ T, c i * X i ω) * star (∑ j ∈ T, c j * X j ω)) μ := by
    simp_rw [hexpand]
    exact integrable_finsetSum T fun i hi ↦ integrable_finsetSum T fun j hj ↦ hint_prod i hi j hj
  have hnorm_re : ∀ ω,
      ‖∑ i ∈ T, c i * X i ω‖ ^ 2 =
        RCLike.re ((∑ i ∈ T, c i * X i ω) * star (∑ j ∈ T, c j * X j ω)) := by
    intro ω
    simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_re]
  rw [integral_re hint_tot]
  simp_rw [hexpand]
  rw [integral_finsetSum T fun i hi ↦
    integrable_finsetSum T fun j hj ↦ hint_prod i hi j hj]
  have hrow : ∀ i ∈ T,
      ∫ ω, (∑ j ∈ T, (c i * star (c j)) * (X i ω * star (X j ω))) ∂μ =
        ((‖c i‖ ^ 2 : ℝ) : ℂ) * ∫ ω, X i ω * star (X i ω) ∂μ := by
    intro i hi
    rw [integral_finsetSum T fun j hj ↦ hint_prod i hi j hj]
    trans ((c i * star (c i)) * ∫ ω, X i ω * star (X i ω) ∂μ)
    · rw [← integral_const_mul]
      exact sum_eq_single i (fun j hj hne ↦ by
        rw [integral_const_mul, horth i hi j hj hne.symm, mul_zero])
        (fun hni ↦ absurd hi hni)
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl hrow, map_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hii : Integrable (fun ω ↦ X i ω * star (X i ω)) μ :=
    (hX i hi).integrable_mul (hX i hi).star
  rw [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← RCLike.re_eq_complex_re, ← integral_re hii]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

end Orthogonality

section ExactMSE

variable (P : AirCompNetwork)

/-- Exact instantaneous MSE formula for general complex precoding and normalizing factor under
uncorrelated zero-mean unit-variance signals and orthogonal receiver noise
(`\eqref{Eq:instant MSE-m}`). -/
theorem expected_mse_eq_complexSlotMse_of_uncorrelated
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (hl : (∑ m' : Fin P.numUAVs, a l m' n) = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Ω → ℂ} {e : Ω → ℂ}
    (hs_mem : ∀ j i, MemLp (s j i) 2 μ)
    (he_mem : MemLp e 2 μ)
    (hs_var : ∀ j i, ∫ ω, ‖s j i ω‖ ^ 2 ∂μ = 1)
    (he_var : ∫ ω, ‖e ω‖ ^ 2 ∂μ = P.noiseVar)
    (hs_orth : ∀ j₁ i₁ j₂ i₂,
      (⟨j₁, i₁⟩ : Σ j, Fin (P.clusterSize j)) ≠ ⟨j₂, i₂⟩ →
        ∫ ω, s j₁ i₁ ω * star (s j₂ i₂ ω) ∂μ = 0)
    (hse_orth : ∀ j i, ∫ ω, s j i ω * star (e ω) ∂μ = 0) :
    ∫ ω, ‖estimatedAverage P a b etaC q s e l m n ω - targetAverage P s l ω‖ ^ 2 ∂μ =
      complexSlotMse P a b etaC q l m n := by
  classical
  let Dev := Σ j : Fin P.numClusters, Fin (P.clusterSize j)
  let Idx := Dev ⊕ Unit
  let X : Idx → Ω → ℂ := Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e)
  let c : Idx → ℂ := Sum.elim
    (fun p ↦
      if p.1 = l then
        etaC l m n * b p.1 p.2 n * channelCoeff P q p.1 p.2 m n - 1
      else if (∑ m' : Fin P.numUAVs, a p.1 m' n) = 1 then
        etaC l m n * b p.1 p.2 n * channelCoeff P q p.1 p.2 m n
      else 0)
    (fun _ ↦ etaC l m n)
  have hfilter :
      univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l) =
        (univ.erase l).filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  have herr_eq : ∀ ω,
      estimatedAverage P a b etaC q s e l m n ω - targetAverage P s l ω =
        (∑ idx : Idx, c idx * X idx ω) / (P.clusterSize l : ℂ) := by
    intro ω
    rw [estimatedAverage_apply, targetAverage_apply,
      receivedSignal_eq_split P a b q s e m n hl ω]
    have hnum :
        etaC l m n *
            ((∑ k : Fin (P.clusterSize l),
                b l k n * channelCoeff P q l k m n * s l k ω) +
              (∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l),
                ∑ i : Fin (P.clusterSize j),
                  b j i n * channelCoeff P q j i m n * s j i ω) + e ω) -
            ∑ k : Fin (P.clusterSize l), s l k ω =
          ∑ idx : Idx, c idx * X idx ω := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [X, c, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      have hsplit_l :
          (∑ j : Fin P.numClusters, ∑ i : Fin (P.clusterSize j),
            (if j = l then etaC l m n * b j i n * channelCoeff P q j i m n - 1
             else if (∑ m' : Fin P.numUAVs, a j m' n) = 1 then
               etaC l m n * b j i n * channelCoeff P q j i m n
             else 0) * s j i ω) =
            (∑ k : Fin (P.clusterSize l),
              (etaC l m n * b l k n * channelCoeff P q l k m n - 1) * s l k ω) +
              ∑ j ∈ univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l),
                ∑ i : Fin (P.clusterSize j),
                  (etaC l m n * b j i n * channelCoeff P q j i m n) * s j i ω := by
        rw [← add_sum_erase _ _ (mem_univ l)]
        congr 1
        · refine sum_congr rfl fun k _ ↦ ?_
          simp
        · rw [hfilter, sum_filter]
          refine sum_congr rfl fun j hj ↦ ?_
          have hjl : j ≠ l := (mem_erase.mp hj).1
          by_cases hact : (∑ m' : Fin P.numUAVs, a j m' n) = 1
          · simp [hjl, hact]
          · simp [hjl, hact]
      rw [hsplit_l]
      simp_rw [mul_add, mul_sum, sub_mul, one_mul, sum_sub_distrib]
      have hmul_assoc : ∀ (j : Fin P.numClusters) (i : Fin (P.clusterSize j)),
          etaC l m n * (b j i n * channelCoeff P q j i m n * s j i ω) =
            etaC l m n * b j i n * channelCoeff P q j i m n * s j i ω := fun _ _ ↦ by ring
      simp_rw [hmul_assoc]
      ring
    rw [div_sub_div_same, hnum]
  have hnorm_sq : ∀ ω,
      ‖estimatedAverage P a b etaC q s e l m n ω - targetAverage P s l ω‖ ^ 2 =
        ‖∑ idx : Idx, c idx * X idx ω‖ ^ 2 / (P.clusterSize l : ℝ) ^ 2 := by
    intro ω
    rw [herr_eq ω, norm_div, div_pow, Complex.norm_natCast]
  simp_rw [hnorm_sq, integral_div]
  have hX_mem : ∀ idx ∈ (univ : Finset Idx), MemLp (X idx) 2 μ := by
    rintro (⟨j, i⟩ | ⟨⟩) _
    · exact hs_mem j i
    · exact he_mem
  have hX_orth : ∀ idx₁ ∈ (univ : Finset Idx), ∀ idx₂ ∈ (univ : Finset Idx),
      idx₁ ≠ idx₂ → ∫ ω, X idx₁ ω * star (X idx₂ ω) ∂μ = 0 := by
    rintro (⟨j₁, i₁⟩ | ⟨⟩) _ (⟨j₂, i₂⟩ | ⟨⟩) _ hne
    · refine hs_orth j₁ i₁ j₂ i₂ ?_
      intro heq
      exact hne (congrArg Sum.inl heq)
    · exact hse_orth j₁ i₁
    · exact integral_star_mul_eq_zero_of_mul_star_eq_zero (hse_orth j₂ i₂)
    · exact absurd rfl hne
  rw [integral_norm_sq_sum_mul_eq_sum_of_orthogonal univ c X hX_mem hX_orth,
    complexSlotMse_def]
  congr 1
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [X, c, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, he_var]
  have hdev_eq :
      (∑ j : Fin P.numClusters, ∑ i : Fin (P.clusterSize j),
        ‖if j = l then etaC l m n * b j i n * channelCoeff P q j i m n - 1
          else if (∑ m' : Fin P.numUAVs, a j m' n) = 1 then
            etaC l m n * b j i n * channelCoeff P q j i m n
          else 0‖ ^ 2 * ∫ ω, ‖s j i ω‖ ^ 2 ∂μ) =
        (∑ k : Fin (P.clusterSize l),
            ‖etaC l m n * b l k n * channelCoeff P q l k m n - 1‖ ^ 2) +
          ‖etaC l m n‖ ^ 2 * activeInterference P a b q l m n := by
    simp_rw [hs_var, mul_one]
    rw [← add_sum_erase _ _ (mem_univ l)]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      simp
    · rw [activeInterference_def, hfilter, mul_sum, sum_filter]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjl : j ≠ l := (mem_erase.mp hj).1
      by_cases hact : (∑ m' : Fin P.numUAVs, a j m' n) = 1
      · simp only [hjl, ite_false, hact, ite_true, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_mul, mul_pow, mul_pow]
        ring
      · simp [hjl, hact]
  rw [hdev_eq]
  ring

/-- Exact instantaneous MSE formula from pairwise independence, zero mean, and second moments
(`\eqref{Eq:instant MSE-m}`). -/
theorem expected_mse_eq_complexSlotMse_of_indep
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (hl : (∑ m' : Fin P.numUAVs, a l m' n) = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Ω → ℂ} {e : Ω → ℂ}
    (h_indep : Pairwise fun u v : (Σ j : Fin P.numClusters, Fin (P.clusterSize j)) ⊕ Unit ↦
      IndepFun (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) u)
        (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) v) μ)
    (hs_mem : ∀ j i, MemLp (s j i) 2 μ)
    (he_mem : MemLp e 2 μ)
    (hs_mean : ∀ j i, ∫ ω, s j i ω ∂μ = 0)
    (he_mean : ∫ ω, e ω ∂μ = 0)
    (hs_var : ∀ j i, ∫ ω, ‖s j i ω‖ ^ 2 ∂μ = 1)
    (he_var : ∫ ω, ‖e ω‖ ^ 2 ∂μ = P.noiseVar) :
    ∫ ω, ‖estimatedAverage P a b etaC q s e l m n ω - targetAverage P s l ω‖ ^ 2 ∂μ =
      complexSlotMse P a b etaC q l m n := by
  refine expected_mse_eq_complexSlotMse_of_uncorrelated P a b etaC q l m n hl
    hs_mem he_mem hs_var he_var ?_ ?_
  · intro j₁ i₁ j₂ i₂ hne
    have hind : (s j₁ i₁) ⟂ᵢ[μ] (s j₂ i₂) :=
      h_indep (fun heq ↦ hne (Sum.inl.inj heq))
    exact integral_mul_star_eq_zero_of_indepFun hind (hs_mem j₁ i₁) (hs_mem j₂ i₂)
      (hs_mean j₁ i₁) (hs_mean j₂ i₂)
  · intro j i
    have hind : (s j i) ⟂ᵢ[μ] e := @h_indep (Sum.inl ⟨j, i⟩) (Sum.inr ()) (by simp)
    exact integral_mul_star_eq_zero_of_indepFun hind (hs_mem j i) he_mem (hs_mean j i) he_mean

end ExactMSE

section PhaseAlignment

variable (P : AirCompNetwork)

private lemma binarySchedule_nonneg
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a) (j : Fin P.numClusters) (m : Fin P.numUAVs)
    (n : Fin P.numSlots) :
    0 ≤ a j m n := by
  rw [isBinarySchedule_iff] at ha
  rcases ha.2.2 j m n with h0 | h1 <;> linarith

/-- Under a binary schedule, each cluster's UAV association sum at slot `n` is `0` or `1`. -/
lemma binarySchedule_sum_uav_eq_zero_or_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a) (j : Fin P.numClusters) (n : Fin P.numSlots) :
    (∑ m' : Fin P.numUAVs, a j m' n) = 0 ∨ (∑ m' : Fin P.numUAVs, a j m' n) = 1 := by
  have ha' := (isBinarySchedule_iff P).mp ha
  by_cases h : ∃ m', a j m' n = 1
  · rcases h with ⟨m', hm'⟩
    right
    have hge : 1 ≤ ∑ m'' : Fin P.numUAVs, a j m'' n := by
      calc (1 : ℝ) = a j m' n := hm'.symm
        _ ≤ ∑ m'' : Fin P.numUAVs, a j m'' n :=
          single_le_sum (f := fun m'' ↦ a j m'' n)
            (fun m'' _ ↦ binarySchedule_nonneg P ha j m'' n) (mem_univ m')
    exact le_antisymm (ha'.1 j n) hge
  · left
    push Not at h
    exact sum_eq_zero fun m' _ ↦ (ha'.2.2 j m' n).resolve_right (h m')

/-- Under a binary schedule, `a_{l,m}[n] = 1` forces `∑_{m'} a_{l,m'}[n] = 1` and all other
entries `a_{l,m'}[n]` (`m' ≠ m`) to vanish. -/
lemma binarySchedule_sum_uav_eq_one_of_eq_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a) {l : Fin P.numClusters} {m : Fin P.numUAVs}
    {n : Fin P.numSlots} (ham : a l m n = 1) :
    (∑ m' : Fin P.numUAVs, a l m' n) = 1 := by
  rcases binarySchedule_sum_uav_eq_zero_or_one P ha l n with h0 | h1
  · have hge : 1 ≤ ∑ m' : Fin P.numUAVs, a l m' n := by
      calc (1 : ℝ) = a l m n := ham.symm
        _ ≤ ∑ m' : Fin P.numUAVs, a l m' n :=
          single_le_sum (f := fun m' ↦ a l m' n)
            (fun m' _ ↦ binarySchedule_nonneg P ha l m' n) (mem_univ m)
    linarith
  · exact h1

/-- Under a binary schedule, if `a_{l,m}[n] = 1` then `a_{l,m'}[n] = 0` for every `m' ≠ m`. -/
lemma binarySchedule_eq_zero_of_ne_of_eq_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a) {l : Fin P.numClusters} {m m' : Fin P.numUAVs}
    {n : Fin P.numSlots} (ham : a l m n = 1) (hne : m' ≠ m) :
    a l m' n = 0 := by
  have hsum := binarySchedule_sum_uav_eq_one_of_eq_one P ha ham
  have ha' := (isBinarySchedule_iff P).mp ha
  rcases ha'.2.2 l m' n with h0 | h1
  · exact h0
  · exfalso
    have hle : (2 : ℝ) ≤ ∑ m'' : Fin P.numUAVs, a l m'' n := by
      have hsub : ({m, m'} : Finset (Fin P.numUAVs)) ⊆ univ := subset_univ _
      have h2 := sum_le_sum_of_subset_of_nonneg hsub
        (fun m'' _ _ ↦ binarySchedule_nonneg P ha l m'' n)
      rw [sum_pair hne.symm, ham, h1] at h2
      linarith
    linarith

/-- When cluster `l` is associated with UAV `m` at slot `n`, `MSE_{l,n} = mse_{l,m,n}`. -/
lemma clusterSlotMse_eq_alignedSlotMse_of_eq_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {m : Fin P.numUAVs} {n : Fin P.numSlots}
    (ham : a l m n = 1) :
    clusterSlotMse P a p eta q l n = alignedSlotMse P p eta q l m n := by
  rw [clusterSlotMse_def]
  trans (a l m n * alignedSlotMse P p eta q l m n)
  · exact sum_eq_single m (fun m' _ hne ↦ by
      rw [binarySchedule_eq_zero_of_ne_of_eq_one P ha ham hne, zero_mul])
      (fun hnm ↦ absurd (mem_univ m) hnm)
  · rw [ham, one_mul]

/-- When cluster `l` is unscheduled at slot `n`, `MSE_{l,n} = 0`. -/
lemma clusterSlotMse_eq_zero_of_sum_eq_zero
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {n : Fin P.numSlots}
    (hzero : (∑ m' : Fin P.numUAVs, a l m' n) = 0) :
    clusterSlotMse P a p eta q l n = 0 := by
  rw [clusterSlotMse_def]
  have ha' := (isBinarySchedule_iff P).mp ha
  refine sum_eq_zero fun m _ ↦ ?_
  have ham : a l m n = 0 := by
    rcases ha'.2.2 l m n with h0 | h1
    · exact h0
    · exfalso
      have hle : 1 ≤ ∑ m' : Fin P.numUAVs, a l m' n := by
        calc (1 : ℝ) = a l m n := h1.symm
          _ ≤ ∑ m' : Fin P.numUAVs, a l m' n :=
            single_le_sum (f := fun m' ↦ a l m' n)
              (fun m' _ ↦ binarySchedule_nonneg P ha l m' n) (mem_univ m)
      linarith
  rw [ham, zero_mul]

/-- Under a binary schedule where unscheduled clusters transmit zero power, active inter-cluster
interference equals total inter-cluster interference power `I_{l,m}[n]`. -/
lemma activeInterference_eq_interferencePower
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    {b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (hp : ∀ j i, p j i n = ‖b j i n‖ ^ 2)
    (hb_zero : ∀ j, (∑ m' : Fin P.numUAVs, a j m' n) = 0 → ∀ i, b j i n = 0) :
    activeInterference P a b q l m n = interferencePower P p q l m n := by
  rw [activeInterference_def, interferencePower_def]
  have hfilter :
      univ.filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1 ∧ j ≠ l) =
        (univ.erase l).filter (fun j ↦ (∑ m' : Fin P.numUAVs, a j m' n) = 1) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    tauto
  rw [hfilter, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hact : (∑ m' : Fin P.numUAVs, a j m' n) = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hact h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hp j i, norm_channelCoeff_sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hact]
    have h0 : (∑ m' : Fin P.numUAVs, a j m' n) = 0 :=
      (binarySchedule_sum_uav_eq_zero_or_one P ha j n).resolve_right hact
    symm
    refine sum_eq_zero fun i _ ↦ ?_
    rw [hp j i, hb_zero j h0 i, norm_zero, zero_pow two_ne_zero, zero_mul]

/-- Phase-alignment lower bound (`\eqref{Neq:instantaneous MSE}`): for any complex precoding `b` and
normalizing factor `η_C`, the phase-aligned real MSE with `p = ‖b‖²` and `η = ‖η_C‖` lower-bounds
`complexSlotMse`. -/
theorem complexSlotMse_ge_alignedSlotMse
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    {b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ}
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (hp : ∀ j i, p j i n = ‖b j i n‖ ^ 2)
    (heta : eta l m n = ‖etaC l m n‖)
    (hb_zero : ∀ j, (∑ m' : Fin P.numUAVs, a j m' n) = 0 → ∀ i, b j i n = 0) :
    alignedSlotMse P p eta q l m n ≤ complexSlotMse P a b etaC q l m n := by
  rw [alignedSlotMse_def, complexSlotMse_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hint :
      eta l m n ^ 2 * (interferencePower P p q l m n + P.noiseVar) =
        ‖etaC l m n‖ ^ 2 * (activeInterference P a b q l m n + P.noiseVar) := by
    rw [heta, activeInterference_eq_interferencePower P ha q l m n hp hb_zero]
  rw [hint]
  refine add_le_add (sum_le_sum fun k _ ↦ ?_) le_rfl
  have hsqrt : Real.sqrt (p l k n) = ‖b l k n‖ := by
    rw [hp l k, Real.sqrt_sq (norm_nonneg _)]
  rw [heta, hsqrt]
  have hnorm_prod :
      ‖etaC l m n‖ * ‖b l k n‖ * ‖channelCoeff P q l k m n‖ =
        ‖etaC l m n * b l k n * channelCoeff P q l k m n‖ := by
    rw [norm_mul, norm_mul]
  rw [hnorm_prod]
  have hrev := abs_norm_sub_norm_le (etaC l m n * b l k n * channelCoeff P q l k m n) 1
  rw [norm_one] at hrev
  calc (‖etaC l m n * b l k n * channelCoeff P q l k m n‖ - 1) ^ 2
      = |‖etaC l m n * b l k n * channelCoeff P q l k m n‖ - 1| ^ 2 := (sq_abs _).symm
    _ ≤ ‖etaC l m n * b l k n * channelCoeff P q l k m n - 1‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hrev 2

/-- Optimal phase-aligned transmit precoder
`b_{l,k}[n] = √(p_{l,k}[n]) h_{l,k,m}[n]† / |h_{l,k,m}[n]|` when cluster `l` is associated with
UAV `m` at slot `n`, and `0` when unscheduled. -/
noncomputable def phaseAlignedPrecoder
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l)) (n : Fin P.numSlots) : ℂ :=
  if h : ∃ m : Fin P.numUAVs, a l m n = 1 then
    let m := Classical.choose h
    ((Real.sqrt (p l k n) : ℝ) : ℂ) * star (channelCoeff P q l k m n) /
      ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ)
  else 0

lemma phaseAlignedPrecoder_def
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (k : Fin (P.clusterSize l)) (n : Fin P.numSlots) :
    phaseAlignedPrecoder P a p q l k n =
      if h : ∃ m : Fin P.numUAVs, a l m n = 1 then
        let m := Classical.choose h
        ((Real.sqrt (p l k n) : ℝ) : ℂ) * star (channelCoeff P q l k m n) /
          ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ)
      else 0 := by rfl

/-- Explicit formula for `phaseAlignedPrecoder` when cluster `l` is associated with UAV `m`. -/
lemma phaseAlignedPrecoder_eq_of_eq_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} (k : Fin (P.clusterSize l)) {m : Fin P.numUAVs}
    {n : Fin P.numSlots} (ham : a l m n = 1) :
    phaseAlignedPrecoder P a p q l k n =
      ((Real.sqrt (p l k n) : ℝ) : ℂ) * star (channelCoeff P q l k m n) /
        ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ) := by
  have hex : ∃ m', a l m' n = 1 := ⟨m, ham⟩
  rw [phaseAlignedPrecoder_def]
  split_ifs
  have hchoose : Classical.choose hex = m := by
    by_contra hne
    have h1 := Classical.choose_spec hex
    have h0 := binarySchedule_eq_zero_of_ne_of_eq_one P ha ham hne
    linarith
  rw [hchoose]

/-- When cluster `l` is unscheduled at slot `n`, `phaseAlignedPrecoder` vanishes. -/
lemma phaseAlignedPrecoder_eq_zero_of_sum_eq_zero
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} (k : Fin (P.clusterSize l)) {n : Fin P.numSlots}
    (hzero : (∑ m' : Fin P.numUAVs, a l m' n) = 0) :
    phaseAlignedPrecoder P a p q l k n = 0 := by
  have hnex : ¬ ∃ m : Fin P.numUAVs, a l m n = 1 := by
    rintro ⟨m, hm⟩
    have hsum := binarySchedule_sum_uav_eq_one_of_eq_one P ha hm
    linarith
  rw [phaseAlignedPrecoder_def, dite_eq_right_iff.mpr fun h ↦ absurd h hnex]

/-- Whenever a cluster is active, `‖phaseAlignedPrecoder‖ ^ 2 = p`. -/
lemma norm_phaseAlignedPrecoder_sq_of_exists
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {k : Fin (P.clusterSize l)} {n : Fin P.numSlots}
    (hp : 0 ≤ p l k n) (hex : ∃ m : Fin P.numUAVs, a l m n = 1) :
    ‖phaseAlignedPrecoder P a p q l k n‖ ^ 2 = p l k n := by
  rw [phaseAlignedPrecoder_def]
  split_ifs
  set m := Classical.choose hex
  have hne : ‖channelCoeff P q l k m n‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (channelCoeff_ne_zero P q l k m n)
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, norm_star,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
    mul_div_cancel_right₀ _ hne, Real.sq_sqrt hp]

/-- Unconditional upper bound `‖phaseAlignedPrecoder‖ ^ 2 ≤ p`. -/
lemma norm_phaseAlignedPrecoder_sq_le
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {k : Fin (P.clusterSize l)} {n : Fin P.numSlots}
    (hp : 0 ≤ p l k n) :
    ‖phaseAlignedPrecoder P a p q l k n‖ ^ 2 ≤ p l k n := by
  by_cases hex : ∃ m : Fin P.numUAVs, a l m n = 1
  · exact (norm_phaseAlignedPrecoder_sq_of_exists P a p q hp hex).le
  · rw [phaseAlignedPrecoder_def, dite_eq_right_iff.mpr fun h ↦ absurd h hex,
      norm_zero, zero_pow two_ne_zero]
    exact hp

/-- Under a binary schedule where unscheduled clusters have zero power,
`‖phaseAlignedPrecoder‖ ^ 2 = p`. -/
lemma norm_phaseAlignedPrecoder_sq
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    {l : Fin P.numClusters} {k : Fin (P.clusterSize l)} {n : Fin P.numSlots}
    (hp : 0 ≤ p l k n)
    (hp_zero : (∑ m' : Fin P.numUAVs, a l m' n) = 0 → p l k n = 0) :
    ‖phaseAlignedPrecoder P a p q l k n‖ ^ 2 = p l k n := by
  rcases binarySchedule_sum_uav_eq_zero_or_one P ha l n with h0 | h1
  · rw [phaseAlignedPrecoder_eq_zero_of_sum_eq_zero P ha p q k h0, hp_zero h0,
      norm_zero, zero_pow two_ne_zero]
  · by_cases hex : ∃ m : Fin P.numUAVs, a l m n = 1
    · exact norm_phaseAlignedPrecoder_sq_of_exists P a p q hp hex
    · exfalso
      rw [isBinarySchedule_iff] at ha
      push Not at hex
      have hsum0 : (∑ m' : Fin P.numUAVs, a l m' n) = 0 :=
        sum_eq_zero fun m' _ ↦ (ha.2.2 l m' n).resolve_right (hex m')
      linarith

/-- Total transmit power budget preservation for `phaseAlignedPrecoder`. -/
theorem withinPowerBudget_phaseAlignedPrecoder
    (a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (hp : WithinPowerBudget P p) :
    ∀ l k,
      (∑ n : Fin P.numSlots, ‖phaseAlignedPrecoder P a p q l k n‖ ^ 2) ≤ P.powerBudget l k := by
  rw [withinPowerBudget_iff] at hp
  intro l k
  calc (∑ n : Fin P.numSlots, ‖phaseAlignedPrecoder P a p q l k n‖ ^ 2)
      ≤ ∑ n : Fin P.numSlots, p l k n :=
        sum_le_sum fun n _ ↦ norm_phaseAlignedPrecoder_sq_le P a p q (hp.1 l k n)
    _ ≤ P.powerBudget l k := hp.2 l k

/-- Phase-alignment equality (`\eqref{Eq:instant MSE}`): with `phaseAlignedPrecoder` and real
nonnegative normalizing factors `η_C = (η : ℂ)`, `complexSlotMse` attains `alignedSlotMse`. -/
theorem complexSlotMse_eq_alignedSlotMse_of_phaseAligned
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (ham : a l m n = 1)
    (hp_nonneg : ∀ j i, 0 ≤ p j i n)
    (hp_zero : ∀ j, (∑ m' : Fin P.numUAVs, a j m' n) = 0 → ∀ i, p j i n = 0)
    (heta_nonneg : 0 ≤ eta l m n)
    (hetaC : etaC l m n = (eta l m n : ℂ)) :
    complexSlotMse P a (phaseAlignedPrecoder P a p q) etaC q l m n =
      alignedSlotMse P p eta q l m n := by
  rw [complexSlotMse_def, alignedSlotMse_def]
  have hint :
      activeInterference P a (phaseAlignedPrecoder P a p q) q l m n =
        interferencePower P p q l m n :=
    activeInterference_eq_interferencePower P ha q l m n
      (fun j i ↦ (norm_phaseAlignedPrecoder_sq P ha q (hp_nonneg j i)
        (fun h0 ↦ hp_zero j h0 i)).symm)
      (fun j h0 i ↦ phaseAlignedPrecoder_eq_zero_of_sum_eq_zero P ha p q i h0)
  have heta_norm : ‖etaC l m n‖ = eta l m n := by
    rw [hetaC, Complex.norm_real, Real.norm_of_nonneg heta_nonneg]
  rw [hint, heta_norm]
  congr 1
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [phaseAlignedPrecoder_eq_of_eq_one P ha p q k ham, hetaC]
  have hch_ne : ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (channelCoeff_ne_zero P q l k m n)
  have hprod :
      (eta l m n : ℂ) *
          (((Real.sqrt (p l k n) : ℝ) : ℂ) * star (channelCoeff P q l k m n) /
            ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ)) *
          channelCoeff P q l k m n =
        ((eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ : ℝ) : ℂ) := by
    have hconj : star (channelCoeff P q l k m n) * channelCoeff P q l k m n =
        ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc (eta l m n : ℂ) *
            (((Real.sqrt (p l k n) : ℝ) : ℂ) * star (channelCoeff P q l k m n) /
              ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ)) *
            channelCoeff P q l k m n
        = (eta l m n : ℂ) * ((Real.sqrt (p l k n) : ℝ) : ℂ) *
            (star (channelCoeff P q l k m n) * channelCoeff P q l k m n /
              ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ)) := by ring
      _ = (eta l m n : ℂ) * ((Real.sqrt (p l k n) : ℝ) : ℂ) *
            ((‖channelCoeff P q l k m n‖ : ℝ) : ℂ) := by
          rw [hconj, sq, mul_div_cancel_right₀ _ hch_ne]
      _ = ((eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ : ℝ) : ℂ) := by
          push_cast
          ring
  rw [hprod]
  have hsub :
      ((eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ : ℝ) : ℂ) - 1 =
        ((eta l m n * Real.sqrt (p l k n) * ‖channelCoeff P q l k m n‖ - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact instantaneous MSE formula when cluster `l` is associated with UAV `m` (`a_{l,m}[n] = 1`)
under a binary schedule (`\eqref{Eq:instant MSE-m}`). -/
theorem expected_mse_eq_complexSlotMse_of_indep_of_eq_one
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    (b : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℂ)
    (etaC : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℂ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (m : Fin P.numUAVs) (n : Fin P.numSlots)
    (ham : a l m n = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Ω → ℂ} {e : Ω → ℂ}
    (h_indep : Pairwise fun u v : (Σ j : Fin P.numClusters, Fin (P.clusterSize j)) ⊕ Unit ↦
      IndepFun (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) u)
        (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) v) μ)
    (hs_mem : ∀ j i, MemLp (s j i) 2 μ)
    (he_mem : MemLp e 2 μ)
    (hs_mean : ∀ j i, ∫ ω, s j i ω ∂μ = 0)
    (he_mean : ∫ ω, e ω ∂μ = 0)
    (hs_var : ∀ j i, ∫ ω, ‖s j i ω‖ ^ 2 ∂μ = 1)
    (he_var : ∫ ω, ‖e ω‖ ^ 2 ∂μ = P.noiseVar) :
    ∫ ω, ‖estimatedAverage P a b etaC q s e l m n ω - targetAverage P s l ω‖ ^ 2 ∂μ =
      complexSlotMse P a b etaC q l m n :=
  expected_mse_eq_complexSlotMse_of_indep P a b etaC q l m n
    (binarySchedule_sum_uav_eq_one_of_eq_one P ha ham) h_indep hs_mem he_mem
    hs_mean he_mean hs_var he_var

/-- Cluster slot MSE equals the `a_{l,m}[n]`-weighted sum of `complexSlotMse` under
phase-aligned precoding (`\eqref{Eq:instant MSE}`). -/
theorem clusterSlotMse_eq_sum_complexSlotMse_of_phaseAligned
    {a : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ}
    (ha : IsBinarySchedule P a)
    {p : (l : Fin P.numClusters) → Fin (P.clusterSize l) → Fin P.numSlots → ℝ}
    (eta : Fin P.numClusters → Fin P.numUAVs → Fin P.numSlots → ℝ)
    (q : Fin P.numUAVs → Fin (P.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (l : Fin P.numClusters) (n : Fin P.numSlots)
    (hp_nonneg : ∀ j i, 0 ≤ p j i n)
    (hp_zero : ∀ j, (∑ m' : Fin P.numUAVs, a j m' n) = 0 → ∀ i, p j i n = 0)
    (heta : IsNonnegNormFactor P eta) :
    clusterSlotMse P a p eta q l n =
      ∑ m : Fin P.numUAVs, a l m n *
        complexSlotMse P a (phaseAlignedPrecoder P a p q)
          (fun l' m' n' ↦ (eta l' m' n' : ℂ)) q l m n := by
  rw [clusterSlotMse_def]
  refine sum_congr rfl fun m _ ↦ ?_
  rcases ((isBinarySchedule_iff P).mp ha).2.2 l m n with h0 | h1
  · simp [h0]
  · rw [h1, one_mul, one_mul, complexSlotMse_eq_alignedSlotMse_of_phaseAligned P ha _ eta q l m n
      h1 hp_nonneg hp_zero (((isNonnegNormFactor_iff P).mp heta) l m n) rfl]

end PhaseAlignment

section NonVacuity

private lemma complex_re_mul_re_eq (x y : ℂ) :
    x.re * y.re = RCLike.re ((x * star y + x * y) / 2) := by
  simp only [RCLike.re_eq_complex_re, Complex.star_def]
  simp [Complex.mul_re, Complex.div_ofNat]

private lemma complex_im_mul_im_eq (x y : ℂ) :
    x.im * y.im = RCLike.re ((x * star y - x * y) / 2) := by
  simp only [RCLike.re_eq_complex_re, Complex.star_def]
  simp [Complex.mul_re, Complex.div_ofNat]

private lemma complex_re_mul_im_eq (x y : ℂ) :
    x.re * y.im = RCLike.im ((x * y - x * star y) / 2) := by
  simp only [RCLike.im_eq_complex_im, Complex.star_def]
  simp [Complex.mul_im, Complex.div_ofNat]

private lemma complex_im_mul_re_eq (x y : ℂ) :
    x.im * y.re = RCLike.im ((x * y + x * star y) / 2) := by
  simp only [RCLike.im_eq_complex_im, Complex.star_def]
  simp [Complex.mul_im, Complex.div_ofNat]
  ring

/-- Non-vacuity witness: for any `AirCompNetwork`, a zero-mean diagonal proper complex Gaussian
measure provides independent, square-integrable, zero-mean signals of variance `1` and AWGN noise of
variance `P.noiseVar`. -/
theorem exists_properComplexGaussian_stochasticModel (P : AirCompNetwork) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s : (j : Fin P.numClusters) → Fin (P.clusterSize j) → Ω → ℂ) (e : Ω → ℂ),
      (Pairwise fun u v : (Σ j : Fin P.numClusters, Fin (P.clusterSize j)) ⊕ Unit ↦
        IndepFun (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) u)
          (Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) v) μ) ∧
      (∀ j i, MemLp (s j i) 2 μ) ∧
      MemLp e 2 μ ∧
      (∀ j i, ∫ ω, s j i ω ∂μ = 0) ∧
      (∫ ω, e ω ∂μ = 0) ∧
      (∀ j i, ∫ ω, ‖s j i ω‖ ^ 2 ∂μ = 1) ∧
      (∫ ω, ‖e ω‖ ^ 2 ∂μ = P.noiseVar) := by
  let ι := (Σ j : Fin P.numClusters, Fin (P.clusterSize j)) ⊕ Unit
  let d : ι → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ (P.noiseVar : ℂ))
  let C : Matrix ι ι ℂ := Matrix.diagonal d
  have hC : C.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    rintro (p | ⟨⟩)
    · simp [d]
    · simp only [d, Sum.elim_inr]
      rw [Complex.nonneg_iff]
      exact ⟨P.noiseVar_pos.le, rfl⟩
  let μ : Measure (ι → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 C
  let s : (j : Fin P.numClusters) → Fin (P.clusterSize j) → (ι → ℂ) → ℂ :=
    fun j i z ↦ z (Sum.inl ⟨j, i⟩)
  let e : (ι → ℂ) → ℂ := fun z ↦ z (Sum.inr ())
  have hmem_coord : ∀ u : ι, MemLp (fun z : ι → ℂ ↦ z u) 2 μ := fun u ↦
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C u 2 (by simp)
  have hint_coord : ∀ u : ι, Integrable (fun z : ι → ℂ ↦ z u) μ := fun u ↦
    (hmem_coord u).integrable one_le_two
  have hmean_coord : ∀ u : ι, ∫ z : ι → ℂ, z u ∂μ = 0 := by
    intro u
    have hid_int : Integrable (id : (ι → ℂ) → (ι → ℂ)) μ :=
      (IsGaussian.memLp_id μ 2 (by simp)).integrable one_le_two
    have hproj := (ContinuousLinearMap.proj u : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm hid_int
    simpa [μ, TauCeti.Probability.integral_id_properComplexGaussianMeasure] using hproj
  have hvar_coord : ∀ u : ι, ∫ z : ι → ℂ, ‖z u‖ ^ 2 ∂μ = (C u u).re := by
    intro u
    simpa [μ] using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC u
  let L_coord : ι → (ι → ℂ) →L[ℝ] (Bool → ℝ) := fun u ↦
    ContinuousLinearMap.pi fun b ↦
      if b then Complex.imCLM.comp (ContinuousLinearMap.proj u)
      else Complex.reCLM.comp (ContinuousLinearMap.proj u)
  let L : (ι → ℂ) →L[ℝ] (ι → Bool → ℝ) := ContinuousLinearMap.pi L_coord
  have hgauss_L : HasGaussianLaw (fun z : ι → ℂ ↦ L z) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hL_false : ∀ z w, L z w false = (z w).re := fun z w ↦ by simp [L, L_coord]
  have hL_true : ∀ z w, L z w true = (z w).im := fun z w ↦ by simp [L, L_coord]
  have hindep_real : iIndepFun (fun u (z : ι → ℂ) a ↦ L z u a) μ := by
    refine hgauss_L.iIndepFun_of_covariance_eval fun u v huv a b ↦ ?_
    have hmem_L : ∀ w c, MemLp (fun z : ι → ℂ ↦ L z w c) 2 μ := by
      intro w c
      have hre : MemLp (fun z : ι → ℂ ↦ (z w).re) 2 μ :=
        (hmem_coord w).continuousLinearMap_comp Complex.reCLM
      have him : MemLp (fun z : ι → ℂ ↦ (z w).im) 2 μ :=
        (hmem_coord w).continuousLinearMap_comp Complex.imCLM
      cases c
      · simpa [hL_false] using hre
      · simpa [hL_true] using him
    have hmean_L : ∀ w c, ∫ z : ι → ℂ, L z w c ∂μ = 0 := by
      intro w c
      have hre : ∫ z : ι → ℂ, (z w).re ∂μ = 0 := by
        have h := Complex.reCLM.integral_comp_comm (hint_coord w)
        simpa [hmean_coord w] using h
      have him : ∫ z : ι → ℂ, (z w).im ∂μ = 0 := by
        have h := Complex.imCLM.integral_comp_comm (hint_coord w)
        simpa [hmean_coord w] using h
      cases c
      · simpa [hL_false] using hre
      · simpa [hL_true] using him
    rw [covariance_eq_sub (hmem_L u a) (hmem_L v b), hmean_L u a, hmean_L v b, mul_zero, sub_zero]
    have hconj_int : Integrable (fun z : ι → ℂ ↦ z u * star (z v)) μ := by
      simpa [μ] using
        TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 C u v
    have hmul_int : Integrable (fun z : ι → ℂ ↦ z u * z v) μ := by
      simpa [μ] using
        TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure 0 C u v
    have hconj_0 : ∫ z : ι → ℂ, z u * star (z v) ∂μ = 0 := by
      have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC u v
      simpa [μ, C, Matrix.diagonal_apply_ne _ huv] using h
    have hmul_0 : ∫ z : ι → ℂ, z u * z v ∂μ = 0 := by
      simpa [μ] using TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure 0 hC u v
    change ∫ z : ι → ℂ, L z u a * L z v b ∂μ = 0
    cases a <;> cases b
    · simp_rw [hL_false, complex_re_mul_re_eq]
      have h_int : Integrable (fun z : ι → ℂ ↦ (z u * star (z v) + z u * z v) / 2) μ :=
        (hconj_int.add hmul_int).div_const 2
      rw [integral_re h_int, integral_div, integral_add hconj_int hmul_int, hconj_0, hmul_0]
      simp
    · simp_rw [hL_false, hL_true, complex_re_mul_im_eq]
      have h_int : Integrable (fun z : ι → ℂ ↦ (z u * z v - z u * star (z v)) / 2) μ :=
        (hmul_int.sub hconj_int).div_const 2
      rw [integral_im h_int, integral_div, integral_sub hmul_int hconj_int, hmul_0, hconj_0]
      simp
    · simp_rw [hL_true, hL_false, complex_im_mul_re_eq]
      have h_int : Integrable (fun z : ι → ℂ ↦ (z u * z v + z u * star (z v)) / 2) μ :=
        (hmul_int.add hconj_int).div_const 2
      rw [integral_im h_int, integral_div, integral_add hmul_int hconj_int, hmul_0, hconj_0]
      simp
    · simp_rw [hL_true, complex_im_mul_im_eq]
      have h_int : Integrable (fun z : ι → ℂ ↦ (z u * star (z v) - z u * z v) / 2) μ :=
        (hconj_int.sub hmul_int).div_const 2
      rw [integral_re h_int, integral_div, integral_sub hconj_int hmul_int, hconj_0, hmul_0]
      simp
  let toComplex : (Bool → ℝ) → ℂ := fun v ↦ (v false : ℂ) + (v true : ℂ) * Complex.I
  have htoComplex_meas : Measurable toComplex := by fun_prop
  have hindep_complex : iIndepFun (fun u (z : ι → ℂ) ↦ z u) μ := by
    have hcomp := hindep_real.comp (fun _ ↦ toComplex) (fun _ ↦ htoComplex_meas)
    have hfn : (fun u z ↦ toComplex (L z u)) = fun u (z : ι → ℂ) ↦ z u := by
      funext u z
      apply Complex.ext <;> simp [toComplex, hL_false, hL_true]
    simpa [Function.comp_def, hfn] using hcomp
  refine ⟨ι → ℂ, inferInstance, μ, inferInstance, s, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have hind := hindep_complex.indepFun huv
    have hs_eq : Sum.elim (fun p ↦ s p.1 p.2) (fun _ ↦ e) = fun w (z : ι → ℂ) ↦ z w := by
      funext w z
      rcases w with ⟨j, i⟩ | ⟨⟩ <;> rfl
    simpa [hs_eq] using hind
  · intro j i
    exact hmem_coord (Sum.inl ⟨j, i⟩)
  · exact hmem_coord (Sum.inr ())
  · intro j i
    exact hmean_coord (Sum.inl ⟨j, i⟩)
  · exact hmean_coord (Sum.inr ())
  · intro j i
    simpa [C, d] using hvar_coord (Sum.inl ⟨j, i⟩)
  · simpa [C, d] using hvar_coord (Sum.inr ())

end NonVacuity

end Papers.arxiv_2210_10963
