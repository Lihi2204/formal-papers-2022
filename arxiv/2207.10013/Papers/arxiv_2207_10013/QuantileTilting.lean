module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v1),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Papers.arxiv_2207_10013.Defs
public import TauCeti.Probability.Quantile

import Mathlib.Data.Set.Card
import Mathlib.Probability.Moments.Tilted

/-!
# Entropic Tilting with Marginal Quantile Constraints

This module formalizes Section 5 (`\label{sec:QExamples}`) of Tallman and West, *On Entropic
Tilting and Predictive Conditioning* (`arXiv:2207.10013v1`), covering marginal quantile indicator
scores, universal exponential integrability, the closed-form analytic solution via
Sherman–Morrison inversion, coordinate monotonicity and cross-antitonicity, almost-exact
two-quantile constraints, and discrete $(q + 1)$-valued importance sampling weights.

## Main declarations

- `quantilePartitionEndpoint`, `quantileInterval`: extended endpoints $f_0 = -\infty$, $f_1 \le
  \dots \le f_q$, $f_{q+1} = \infty$ and half-open intervals $\mathcal{I}_i = (f_{i-1}, f_i]$
  (`ET.tex` §5.1).
- `quantileScore`, `norm_quantileScore_le_one`, `tiltedIntegrableExpSet_quantileScore_eq_univ`:
  indicator score vector $s_i(y) = I(\phi(y) \in \mathcal{I}_i)$ and universal existence of the
  tilted distribution for finite baseline measures (`ET.tex` §5.1).
- `cdf_map_scoreTiltedMeasure_quantileScore`, `quantile_map_scoreTiltedMeasure_equalQuantile`:
  marginal CDF and quantile characterization via `MeasureTheory.Measure.cdf` and `quantile`.
- `priorIntervalProbs`, `scoreCumulant_quantileScore`, `scoreMean_quantileScore`,
  `strictMono_scoreMean_quantileScore_self`, `strictAnti_scoreMean_quantileScore_ne`:
  closed-form cumulant generating function, inverse score-mean mapping, and coordinate
  monotonicity (`ET.tex` §5.3).
- `quantileSystemMatrix`, `quantileTiltingParam`, `inv_quantileSystemMatrix_mulVec`,
  `etMomentEq_quantileTiltingParam_eq_zero`, `scoreMean_quantileTiltingParam`,
  `quantileTiltingParam_unique`, `toReal_klDiv_quantileTiltingParam`: analytic tilting parameter
  $\tau_i = \log((s_{0,q+1} s_i) / (s_{q+1} s_{0,i}))$ (`eq:kuantileconstraintresult`),
  uniqueness via `Matrix.sherman_morrison_inv_add_smul_vecMulVec`, and closed-form KL divergence.
- `totalScore`, `fstScore`, `ratioScore`, `invRatioScore`, `range_exp_inner_quantileScore_subset`,
  `ncard_range_exp_inner_quantileScore_le`: §5.1/§5.4 score functions and $(q + 1)$-valued
  importance sampling weights (`ET.tex` §5.2, §5.4).

## Source correspondence

- `ET.tex` §5.1–§5.4 (lines 396–558).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2207_10013

section QuantilePartition

/-- Extended quantile partition endpoints $f_0 = -\infty < f_1 \le \dots \le f_q < f_{q+1} =
\infty$ in `EReal` (`ET.tex` §5.1). -/
noncomputable def quantilePartitionEndpoint {q : ℕ} (f : Fin q → ℝ) (k : Fin (q + 2)) : EReal :=
  Fin.lastCases ⊤ (Fin.cases ⊥ fun j ↦ (f j : EReal)) k

/-- Definitional expansion of `quantilePartitionEndpoint`. -/
lemma quantilePartitionEndpoint_def {q : ℕ} (f : Fin q → ℝ) (k : Fin (q + 2)) :
    quantilePartitionEndpoint f k =
      Fin.lastCases ⊤ (Fin.cases ⊥ fun j ↦ (f j : EReal)) k := by
  rfl

@[simp]
lemma quantilePartitionEndpoint_zero {q : ℕ} (f : Fin q → ℝ) :
    quantilePartitionEndpoint f 0 = ⊥ := by
  rw [quantilePartitionEndpoint_def]
  have h0 : (0 : Fin (q + 2)) = (0 : Fin (q + 1)).castSucc := rfl
  rw [h0, Fin.lastCases_castSucc, Fin.cases_zero]

@[simp]
lemma quantilePartitionEndpoint_last {q : ℕ} (f : Fin q → ℝ) :
    quantilePartitionEndpoint f (Fin.last (q + 1)) = ⊤ := by
  rw [quantilePartitionEndpoint_def, Fin.lastCases_last]

lemma quantilePartitionEndpoint_succ_castSucc {q : ℕ} (f : Fin q → ℝ) (j : Fin q) :
    quantilePartitionEndpoint f j.succ.castSucc = (f j : EReal) := by
  rw [quantilePartitionEndpoint_def, Fin.lastCases_castSucc, Fin.cases_succ]

@[simp]
lemma quantilePartitionEndpoint_castSucc_succ {q : ℕ} (f : Fin q → ℝ) (j : Fin q) :
    quantilePartitionEndpoint f j.castSucc.succ = (f j : EReal) := by
  have h : j.castSucc.succ = j.succ.castSucc := rfl
  rw [h, quantilePartitionEndpoint_succ_castSucc]

/-- Half-open quantile partition interval $\mathcal{I}_i = (f_{i-1}, f_i]$ for
$i \in \{0, \dots, q\}$ (`ET.tex` §5.1). -/
noncomputable def quantileInterval {q : ℕ} (f : Fin q → ℝ) (i : Fin (q + 1)) : Set ℝ :=
  {x : ℝ | quantilePartitionEndpoint f i.castSucc < (x : EReal) ∧
    (x : EReal) ≤ quantilePartitionEndpoint f i.succ}

/-- Definitional expansion of `quantileInterval`. -/
lemma quantileInterval_def {q : ℕ} (f : Fin q → ℝ) (i : Fin (q + 1)) :
    quantileInterval f i =
      {x : ℝ | quantilePartitionEndpoint f i.castSucc < (x : EReal) ∧
        (x : EReal) ≤ quantilePartitionEndpoint f i.succ} := by
  rfl

/-- Concrete form of the first interval $\mathcal{I}_1 = (-\infty, f_1]$ when $q = n + 1$. -/
lemma quantileInterval_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    quantileInterval f 0 = Set.Iic (f 0) := by
  ext x
  rw [quantileInterval_def, Set.mem_ofPred_eq, Set.mem_Iic]
  have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
  have h1 : (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).castSucc.succ := rfl
  rw [h0, h1, quantilePartitionEndpoint_zero, quantilePartitionEndpoint_castSucc_succ]
  simp [EReal.coe_le_coe_iff]

/-- Concrete form of the interior interval $\mathcal{I}_{j+2} = (f_j, f_{j+1}]$ for
$j \in \mathrm{Fin}\,n$ when $q = n + 1$. -/
lemma quantileInterval_interior {n : ℕ} (f : Fin (n + 1) → ℝ) (j : Fin n) :
    quantileInterval f j.castSucc.succ = Set.Ioc (f j.castSucc) (f j.succ) := by
  ext x
  rw [quantileInterval_def, Set.mem_ofPred_eq, Set.mem_Ioc]
  have h0 : j.castSucc.succ.castSucc = j.castSucc.succ.castSucc := rfl
  have h1 : j.castSucc.succ.succ = j.succ.castSucc.succ := rfl
  rw [h0, h1, quantilePartitionEndpoint_succ_castSucc, quantilePartitionEndpoint_castSucc_succ]
  simp [EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]

/-- Concrete form of the final interval $\mathcal{I}_{q+1} = (f_q, \infty)$ when $q = n + 1$. -/
lemma quantileInterval_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    quantileInterval f (Fin.last (n + 1)) = Set.Ioi (f (Fin.last n)) := by
  ext x
  rw [quantileInterval_def, Set.mem_ofPred_eq, Set.mem_Ioi]
  have h0 : (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc := rfl
  have h1 : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
  rw [h0, h1, quantilePartitionEndpoint_succ_castSucc, quantilePartitionEndpoint_last]
  simp [EReal.coe_lt_coe_iff]

/-- Every quantile partition interval is Borel measurable. -/
lemma measurableSet_quantileInterval {q : ℕ} (f : Fin q → ℝ) (i : Fin (q + 1)) :
    MeasurableSet (quantileInterval f i) := by
  rw [quantileInterval_def]
  have hset : {x : ℝ | quantilePartitionEndpoint f i.castSucc < (x : EReal) ∧
      (x : EReal) ≤ quantilePartitionEndpoint f i.succ} =
      (fun x : ℝ ↦ (x : EReal)) ⁻¹'
        Set.Ioc (quantilePartitionEndpoint f i.castSucc) (quantilePartitionEndpoint f i.succ) := rfl
  rw [hset]
  exact measurableSet_Ioc.preimage measurable_coe_real_ereal

/-- Monotonicity of `f` implies monotonicity of the extended partition endpoints. -/
lemma monotone_quantilePartitionEndpoint {q : ℕ} {f : Fin q → ℝ} (hf : Monotone f) :
    Monotone (quantilePartitionEndpoint f) := by
  intro a b hab
  cases b using Fin.lastCases with
  | last =>
    rw [quantilePartitionEndpoint_last]
    exact le_top
  | cast mb =>
    cases a using Fin.lastCases with
    | last =>
      exfalso
      exact not_lt_of_ge hab (Fin.castSucc_lt_last mb)
    | cast ma =>
      have hmn : ma ≤ mb := Fin.castSucc_le_castSucc_iff.mp hab
      rw [quantilePartitionEndpoint_def, quantilePartitionEndpoint_def,
        Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      cases mb using Fin.cases with
      | zero =>
        have hma0 : ma = 0 := le_antisymm hmn (Fin.zero_le ma)
        rw [hma0]
      | succ jb =>
        cases ma using Fin.cases with
        | zero =>
          rw [Fin.cases_zero]
          exact bot_le
        | succ ja =>
          rw [Fin.cases_succ, Fin.cases_succ, EReal.coe_le_coe_iff]
          exact hf (Fin.succ_le_succ_iff.mp hmn)

/-- When `f` is monotone, the quantile partition intervals $\mathcal{I}_0, \dots, \mathcal{I}_q$
are pairwise disjoint (`ET.tex` §5.1). -/
lemma pairwise_disjoint_quantileInterval {q : ℕ} {f : Fin q → ℝ} (hf : Monotone f) :
    Pairwise (fun i j ↦ Disjoint (quantileInterval f i) (quantileInterval f j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [quantileInterval_def] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact not_lt_of_ge (hxi.2.trans (monotone_quantilePartitionEndpoint hf hle)) hxj.1
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact not_lt_of_ge (hxj.2.trans (monotone_quantilePartitionEndpoint hf hle)) hxi.1

/-- The quantile partition intervals cover $\mathbb{R}$ (`ET.tex` §5.1). -/
lemma iUnion_quantileInterval {q : ℕ} (f : Fin q → ℝ) :
    (⋃ i : Fin (q + 1), quantileInterval f i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let S : Finset (Fin (q + 1)) :=
    Finset.univ.filter fun i : Fin (q + 1) ↦ (x : EReal) ≤ quantilePartitionEndpoint f i.succ
  have hS : S.Nonempty := by
    refine ⟨Fin.last q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast : (Fin.last q).succ = Fin.last (q + 1) := rfl
    rw [hlast, quantilePartitionEndpoint_last]
    exact le_top
  refine ⟨S.min' hS, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  generalize hi₀ : S.min' hS = i₀
  cases i₀ using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (q + 1)).castSucc = (0 : Fin (q + 2)) := rfl
    rw [h0, quantilePartitionEndpoint_zero]
    exact EReal.bot_lt_coe x
  | succ j =>
    by_contra hle
    rw [not_lt] at hle
    have hcast : j.castSucc.succ = j.succ.castSucc := rfl
    have hmem : j.castSucc ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast ▸ hle⟩
    have hmin : S.min' hS ≤ j.castSucc := Finset.min'_le S j.castSucc hmem
    rw [hi₀] at hmin
    exact not_lt_of_ge hmin (Fin.castSucc_lt_succ : j.castSucc < j.succ)

/-- Prefix union of quantile intervals up to `i.castSucc` equals `Set.Iic (f i)` when `f` is
monotone. -/
lemma biUnion_quantileInterval_Iic {q : ℕ} {f : Fin q → ℝ} (hf : Monotone f) (i : Fin q) :
    (⋃ j ∈ Finset.Iic i, quantileInterval f j.castSucc) = Set.Iic (f i) := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Iic, exists_prop, Set.mem_Iic]
  constructor
  · rintro ⟨j, hji, hxj⟩
    rw [quantileInterval_def] at hxj
    have hle : (x : EReal) ≤ (f i : EReal) := by
      calc (x : EReal) ≤ quantilePartitionEndpoint f j.castSucc.succ := hxj.2
        _ = (f j : EReal) := quantilePartitionEndpoint_castSucc_succ f j
        _ ≤ (f i : EReal) := EReal.coe_le_coe_iff.mpr (hf hji)
    exact EReal.coe_le_coe_iff.mp hle
  · intro hxi
    have hx_univ : x ∈ ⋃ k : Fin (q + 1), quantileInterval f k := by
      rw [iUnion_quantileInterval]
      exact Set.mem_univ x
    rcases Set.mem_iUnion.mp hx_univ with ⟨k, hxk⟩
    cases k using Fin.lastCases with
    | last =>
      exfalso
      rw [quantileInterval_def] at hxk
      have hgt : (f i : EReal) < (x : EReal) := by
        calc (f i : EReal) = quantilePartitionEndpoint f i.castSucc.succ :=
              (quantilePartitionEndpoint_castSucc_succ f i).symm
          _ ≤ quantilePartitionEndpoint f (Fin.last q).castSucc :=
              monotone_quantilePartitionEndpoint hf
                (Fin.succ_le_castSucc_iff.mpr (Fin.castSucc_lt_last i))
          _ < (x : EReal) := hxk.1
      exact not_lt_of_ge hxi (EReal.coe_lt_coe_iff.mp hgt)
    | cast j =>
      refine ⟨j, ?_, hxk⟩
      by_contra hji
      rw [not_le] at hji
      rw [quantileInterval_def] at hxk
      have hgt : (f i : EReal) < (x : EReal) := by
        calc (f i : EReal) = quantilePartitionEndpoint f i.castSucc.succ :=
              (quantilePartitionEndpoint_castSucc_succ f i).symm
          _ ≤ quantilePartitionEndpoint f j.castSucc.castSucc :=
              monotone_quantilePartitionEndpoint hf (Fin.succ_le_castSucc_iff.mpr
                (Fin.castSucc_lt_castSucc_iff.mpr hji))
          _ < (x : EReal) := hxk.1
      exact not_lt_of_ge hxi (EReal.coe_lt_coe_iff.mp hgt)

end QuantilePartition

section QuantileScore

variable {Ω : Type*} {q : ℕ}

/-- Quantile indicator score vector $s(y) = (I(\phi(y) \in \mathcal{I}_1), \dots,
I(\phi(y) \in \mathcal{I}_q))'$ (`ET.tex` §5.1). -/
noncomputable def quantileScore (φ : Ω → ℝ) (f : Fin q → ℝ) (y : Ω) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i : Fin q ↦
    (φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y

/-- Definitional expansion of `quantileScore`. -/
lemma quantileScore_def (φ : Ω → ℝ) (f : Fin q → ℝ) (y : Ω) :
    quantileScore φ f y =
      WithLp.toLp 2 fun i : Fin q ↦
        (φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y := by
  rfl

/-- Coordinate evaluation of `quantileScore`. -/
@[simp]
lemma quantileScore_apply (φ : Ω → ℝ) (f : Fin q → ℝ) (y : Ω) (i : Fin q) :
    quantileScore φ f y i =
      (φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y := by
  rw [quantileScore_def]

/-- When `f` is monotone, at most one indicator in `quantileScore φ f y` is nonzero, so
$\|s(y)\|_2 \le 1$ pointwise (`ET.tex` §5.1). -/
theorem norm_quantileScore_le_one {f : Fin q → ℝ} (hf : Monotone f) (φ : Ω → ℝ) (y : Ω) :
    ‖quantileScore φ f y‖ ≤ 1 := by
  have hsq : ‖quantileScore φ f y‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [quantileScore_apply, Real.norm_eq_abs, sq_abs]
    by_cases hex : ∃ j : Fin q, y ∈ φ ⁻¹' quantileInterval f j.castSucc
    · rcases hex with ⟨j, hj⟩
      have hsum : ∑ i : Fin q,
          ((φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [Set.indicator_of_mem hj]
        · intro i _ hij
          have hdisj : Disjoint (quantileInterval f i.castSucc) (quantileInterval f j.castSucc) :=
            pairwise_disjoint_quantileInterval hf ((Fin.castSucc_injective q).ne hij)
          have hnotmem : y ∉ φ ⁻¹' quantileInterval f i.castSucc := fun hxi ↦
            Set.disjoint_left.mp hdisj hxi hj
          simp [Set.indicator_of_notMem hnotmem]
        · intro hmem
          exact absurd (Finset.mem_univ j) hmem
      linarith
    · push Not at hex
      have hsum : ∑ i : Fin q,
          ((φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Set.indicator_of_notMem (hex i)]
      linarith
  nlinarith [norm_nonneg (quantileScore φ f y)]

section Measurable

variable [MeasurableSpace Ω]

/-- `quantileScore φ f` is measurable whenever `φ` is measurable. -/
lemma measurable_quantileScore {φ : Ω → ℝ} (hφ : Measurable φ) (f : Fin q → ℝ) :
    Measurable (quantileScore φ f) := by
  have hpi : Measurable fun (y : Ω) (i : Fin q) ↦
      (φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_const.indicator ((measurableSet_quantileInterval f i.castSucc).preimage hφ)
  have heq : quantileScore φ f =
      (WithLp.toLp 2) ∘ fun (y : Ω) (i : Fin q) ↦
        (φ ⁻¹' quantileInterval f i.castSucc).indicator (fun _ ↦ (1 : ℝ)) y := by
    ext y i
    rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 (Fin q → ℝ)).comp hpi

/-- Quantile indicator scores always yield universal exponential integrability for any finite
baseline measure (`ET.tex` §5.1, line 398). -/
theorem tiltedIntegrableExpSet_quantileScore_eq_univ (p : Measure Ω) [IsFiniteMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f) :
    tiltedIntegrableExpSet p (quantileScore φ f) = Set.univ :=
  tiltedIntegrableExpSet_eq_univ_of_bounded (measurable_quantileScore hφ f).aemeasurable
    (Filter.Eventually.of_forall (norm_quantileScore_le_one hf φ))

private lemma mem_tiltedIntegrableExpSet_quantileScore (p : Measure Ω) [IsFiniteMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) :
    τ ∈ tiltedIntegrableExpSet p (quantileScore φ f) := by
  rw [tiltedIntegrableExpSet_quantileScore_eq_univ p hφ hf]
  exact Set.mem_univ τ

private lemma integrable_quantileScore (p : Measure Ω) [IsFiniteMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f) :
    Integrable (quantileScore φ f) p :=
  Integrable.of_bound (measurable_quantileScore hφ f).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_quantileScore_le_one hf φ))

private lemma scoreMean_quantileScore_coord_eq_measureReal (p : Measure Ω)
    [IsProbabilityMeasure p] {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    scoreMean p (quantileScore φ f) τ j =
      (scoreTiltedMeasure p (quantileScore φ f) τ).real
        (φ ⁻¹' quantileInterval f j.castSucc) := by
  have : IsProbabilityMeasure (scoreTiltedMeasure p (quantileScore φ f) τ) :=
    isProbabilityMeasure_scoreTiltedMeasure
      (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
  have hmeas : MeasurableSet (φ ⁻¹' quantileInterval f j.castSucc) :=
    (measurableSet_quantileInterval f j.castSucc).preimage hφ
  rw [scoreMean_def]
  refine ((EuclideanSpace.proj j).integral_comp_comm
    (integrable_quantileScore (scoreTiltedMeasure p (quantileScore φ f) τ) hφ hf)).symm.trans ?_
  change ∫ x, quantileScore φ f x j ∂scoreTiltedMeasure p (quantileScore φ f) τ = _
  simp_rw [quantileScore_apply]
  rw [integral_indicator_const (μ := scoreTiltedMeasure p (quantileScore φ f) τ) (1 : ℝ) hmeas,
    smul_eq_mul, mul_one]

/-- Under any tilted measure $f_\tau$, the pushforward CDF of $\phi(y)$ at $f_i$ equals the
cumulative expected score $\sum_{j \le i} E_{f_\tau}[s_j(y)]$ (`ET.tex` §5.1). -/
theorem cdf_map_scoreTiltedMeasure_quantileScore (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    cdf ((scoreTiltedMeasure p (quantileScore φ f) τ).map φ) (f i) =
      ∑ j ∈ Finset.Iic i, scoreMean p (quantileScore φ f) τ j := by
  have : IsProbabilityMeasure (scoreTiltedMeasure p (quantileScore φ f) τ) :=
    isProbabilityMeasure_scoreTiltedMeasure
      (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
  rw [MeasureTheory.Measure.cdf_map _ φ hφ.aemeasurable, ← biUnion_quantileInterval_Iic hf i,
    Set.preimage_iUnion₂]
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Iic i)
      fun j : Fin q ↦ φ ⁻¹' quantileInterval f j.castSucc := by
    intro j₁ _ j₂ _ hij
    exact (pairwise_disjoint_quantileInterval hf ((Fin.castSucc_injective q).ne hij)).preimage φ
  have hmeas : ∀ j ∈ Finset.Iic i, MeasurableSet (φ ⁻¹' quantileInterval f j.castSucc) :=
    fun j _ ↦ (measurableSet_quantileInterval f j.castSucc).preimage hφ
  rw [measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (scoreMean_quantileScore_coord_eq_measureReal p hφ hf τ j).symm

/-- Equal quantile target probabilities $s_i = 1 / (q + 1)$ are strictly positive and sum to
$q / (q + 1) < 1$ (`ET.tex` §5.1, lines 420–423). -/
lemma equalQuantileProbs_pos_and_sum_lt_one (n : ℕ) :
    (∀ _ : Fin n, 0 < (1 / (n + 1 : ℝ))) ∧
      ∑ _ : Fin n, (1 / (n + 1 : ℝ)) < 1 := by
  have hq1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun _ ↦ one_div_pos.mpr hq1, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
  rw [← div_eq_mul_inv, div_lt_one hq1]
  linarith

/-- When $E_{f_\tau}[s_j(y)] = 1 / (q + 1)$ for all $j$, the tilted marginal CDF of $\phi(y)$ at
$f_i$ equals $(i + 1) / (q + 1)$ (`ET.tex` §5.1). -/
theorem cdf_map_scoreTiltedMeasure_equalQuantile (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {τ : EuclideanSpace ℝ (Fin q)}
    (hmean : scoreMean p (quantileScore φ f) τ =
      WithLp.toLp 2 (fun _ : Fin q ↦ (1 / (q + 1 : ℝ)))) (i : Fin q) :
    cdf ((scoreTiltedMeasure p (quantileScore φ f) τ).map φ) (f i) =
      ((i : ℕ) + 1 : ℝ) / (q + 1 : ℝ) := by
  rw [cdf_map_scoreTiltedMeasure_quantileScore p hφ hf τ i, hmean]
  simp [Fin.card_Iic, div_eq_mul_inv]

/-- Under strict monotonicity of the tilted marginal CDF, $f_i$ is the exact $((i+1)/(q+1))$-th
quantile of $(f_\tau) \circ \phi^{-1}$ (`ET.tex` §5.1). -/
theorem quantile_map_scoreTiltedMeasure_equalQuantile (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {τ : EuclideanSpace ℝ (Fin q)}
    (hmean : scoreMean p (quantileScore φ f) τ =
      WithLp.toLp 2 (fun _ : Fin q ↦ (1 / (q + 1 : ℝ))))
    (hmono : StrictMonoOn
      (cdf ((scoreTiltedMeasure p (quantileScore φ f) τ).map φ))
      (cdf ((scoreTiltedMeasure p (quantileScore φ f) τ).map φ) ⁻¹' Set.Ioo 0 1))
    (i : Fin q) :
    ((scoreTiltedMeasure p (quantileScore φ f) τ).map φ).quantile
        (((i : ℕ) + 1 : ℝ) / (q + 1 : ℝ)) = f i := by
  have hcdf := cdf_map_scoreTiltedMeasure_equalQuantile p hφ hf hmean i
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hi_lt : ((i : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr i.isLt
  have hmem : (((i : ℕ) + 1 : ℝ) / (q + 1 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by positivity) hq1, (div_lt_one hq1).mpr (by linarith)⟩
  exact MeasureTheory.Measure.quantile_eq_of_cdf_eq _ hmono hcdf hmem

end Measurable

end QuantileScore

section CumulantAndInverseMap

variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}

/-- Prior interval probabilities $s_{0,i} = P(\phi(y) \in \mathcal{I}_i)$ for
$i \in \{0, \dots, q\}$ (`ET.tex` §5.3). -/
noncomputable def priorIntervalProbs (p : Measure Ω) (φ : Ω → ℝ) (f : Fin q → ℝ)
    (i : Fin (q + 1)) : ℝ :=
  p.real (φ ⁻¹' quantileInterval f i)

/-- Definitional expansion of `priorIntervalProbs`. -/
lemma priorIntervalProbs_def (p : Measure Ω) (φ : Ω → ℝ) (f : Fin q → ℝ) (i : Fin (q + 1)) :
    priorIntervalProbs p φ f i = p.real (φ ⁻¹' quantileInterval f i) := by
  rfl

/-- Evaluation of `priorIntervalProbs`. -/
@[simp]
lemma priorIntervalProbs_apply (p : Measure Ω) (φ : Ω → ℝ) (f : Fin q → ℝ) (i : Fin (q + 1)) :
    priorIntervalProbs p φ f i = p.real (φ ⁻¹' quantileInterval f i) := by
  rw [priorIntervalProbs_def]

/-- Prior interval probabilities sum to $1$ (`ET.tex` §5.3). -/
theorem sum_priorIntervalProbs_eq_one (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f) :
    ∑ i : Fin (q + 1), priorIntervalProbs p φ f i = 1 := by
  simp only [priorIntervalProbs_apply]
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin (q + 1)))
      fun i : Fin (q + 1) ↦ φ ⁻¹' quantileInterval f i := by
    intro i _ j _ hij
    exact (pairwise_disjoint_quantileInterval hf hij).preimage φ
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
      MeasurableSet (φ ⁻¹' quantileInterval f i) :=
    fun i _ ↦ (measurableSet_quantileInterval f i).preimage hφ
  rw [← measureReal_biUnion_finset hdisj hmeas]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin (q + 1))), φ ⁻¹' quantileInterval f i) =
      Set.univ := by
    ext y
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ,
      iff_true]
    have hy : φ y ∈ ⋃ i : Fin (q + 1), quantileInterval f i := by
      rw [iUnion_quantileInterval]
      exact Set.mem_univ (φ y)
    exact Set.mem_iUnion.mp hy
  rw [huniv, probReal_univ]

/-- The final interval prior probability satisfies $s_{0,q+1} = 1 - \sum_{j=1}^q s_{0,j}$
(`ET.tex` §5.3). -/
lemma priorIntervalProbs_last_eq_one_sub_sum (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f) :
    priorIntervalProbs p φ f (Fin.last q) =
      1 - ∑ j : Fin q, priorIntervalProbs p φ f j.castSucc := by
  have hsum := sum_priorIntervalProbs_eq_one p hφ hf
  rw [Fin.sum_univ_castSucc] at hsum
  linarith

private lemma inner_quantileScore_of_mem_castSucc {α : Type*} {n : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) (φ : α → ℝ) (τ : EuclideanSpace ℝ (Fin n)) {y : α} {j : Fin n}
    (hy : y ∈ φ ⁻¹' quantileInterval f j.castSucc) :
    ⟪τ, quantileScore φ f y⟫_ℝ = τ j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, quantileScore_apply]
  rw [Finset.sum_eq_single j]
  · simp [Set.indicator_of_mem hy]
  · intro k _ hkj
    have hdisj := pairwise_disjoint_quantileInterval hf ((Fin.castSucc_injective n).ne hkj)
    have hnot : y ∉ φ ⁻¹' quantileInterval f k.castSucc := fun hk ↦
      Set.disjoint_left.mp hdisj hk hy
    simp [Set.indicator_of_notMem hnot]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

private lemma inner_quantileScore_of_mem_last {α : Type*} {n : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) (φ : α → ℝ) (τ : EuclideanSpace ℝ (Fin n)) {y : α}
    (hy : y ∈ φ ⁻¹' quantileInterval f (Fin.last n)) :
    ⟪τ, quantileScore φ f y⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, quantileScore_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hdisj := pairwise_disjoint_quantileInterval hf (Fin.castSucc_ne_last k)
  have hnot : y ∉ φ ⁻¹' quantileInterval f k.castSucc := fun hk ↦
    Set.disjoint_left.mp hdisj hk hy
  simp [Set.indicator_of_notMem hnot]

private lemma integrable_finset_sum_indicator_const (p : Measure Ω) [IsFiniteMeasure p]
    {ι : Type*} (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (c : ι → ℝ) :
    Integrable (fun y ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ c i) y) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((integrable_const (c a)).indicator (hA a (Finset.mem_insert_self a s))).add
      (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_indicator_const (p : Measure Ω) [IsFiniteMeasure p]
    {ι : Type*} (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (c : ι → ℝ) :
    ∫ y, ∑ i ∈ s, (A i).indicator (fun _ ↦ c i) y ∂p = ∑ i ∈ s, c i * p.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a : Integrable ((A a).indicator (fun _ ↦ c a)) p :=
      (integrable_const (c a)).indicator (hA a (Finset.mem_insert_self a s))
    have hint_s : Integrable (fun y ↦ ∑ i ∈ s, (A i).indicator (fun _ ↦ c i) y) p :=
      integrable_finset_sum_indicator_const p s A
        (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) c
    rw [integral_add hint_a hint_s,
      integral_indicator_const _ (hA a (Finset.mem_insert_self a s)), smul_eq_mul, mul_comm,
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]

private lemma integral_exp_inner_quantileScore (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) :
    ∫ y, Real.exp ⟪τ, quantileScore φ f y⟫_ℝ ∂p =
      priorIntervalProbs p φ f (Fin.last q) +
        ∑ j : Fin q, priorIntervalProbs p φ f j.castSucc * Real.exp (τ j) := by
  let w : Fin (q + 1) → ℝ := Fin.lastCases 1 (fun j : Fin q ↦ Real.exp (τ j))
  have hpart : (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ) =
      fun y ↦ ∑ i : Fin (q + 1), (φ ⁻¹' quantileInterval f i).indicator (fun _ ↦ w i) y := by
    ext y
    have hy : y ∈ ⋃ i : Fin (q + 1), φ ⁻¹' quantileInterval f i := by
      rw [← Set.preimage_iUnion, iUnion_quantileInterval]
      exact Set.mem_univ y
    rcases Set.mem_iUnion.mp hy with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀]
      cases i₀ using Fin.lastCases with
      | last =>
        simp [w, inner_quantileScore_of_mem_last hf φ τ hi₀]
      | cast j =>
        simp [w, inner_quantileScore_of_mem_castSucc hf φ τ hi₀]
    · intro i _ hii
      have hdisj := pairwise_disjoint_quantileInterval hf hii
      have hnot : y ∉ φ ⁻¹' quantileInterval f i := fun h ↦ Set.disjoint_left.mp hdisj h hi₀
      rw [Set.indicator_of_notMem hnot]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hpart, integral_finset_sum_indicator_const p Finset.univ
    (fun i ↦ φ ⁻¹' quantileInterval f i)
    (fun i _ ↦ (measurableSet_quantileInterval f i).preimage hφ) w]
  simp only [Fin.sum_univ_castSucc, w, Fin.lastCases_castSucc, Fin.lastCases_last,
    priorIntervalProbs_apply, one_mul, mul_comm, add_comm]

private lemma integral_exp_inner_mul_quantileScore_coord (p : Measure Ω)
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    ∫ y, Real.exp ⟪τ, quantileScore φ f y⟫_ℝ * quantileScore φ f y j ∂p =
      priorIntervalProbs p φ f j.castSucc * Real.exp (τ j) := by
  have heq : (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ * quantileScore φ f y j) =
      (φ ⁻¹' quantileInterval f j.castSucc).indicator (fun _ ↦ Real.exp (τ j)) := by
    ext y
    by_cases hy : y ∈ φ ⁻¹' quantileInterval f j.castSucc
    · simp [quantileScore_apply, Set.indicator_of_mem hy,
        inner_quantileScore_of_mem_castSucc hf φ τ hy]
    · simp [quantileScore_apply, Set.indicator_of_notMem hy]
  rw [heq, integral_indicator_const _ ((measurableSet_quantileInterval f j.castSucc).preimage hφ),
    smul_eq_mul, priorIntervalProbs_apply, mul_comm]

/-- Closed-form cumulant generating function $c(\tau) = \log(s_{0,q+1} + \sum_{j=1}^q s_{0,j}
e^{\tau_j})$ (`ET.tex` §5.3, eq. after `eq:kuantileconstraintresult`). -/
theorem scoreCumulant_quantileScore (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) :
    scoreCumulant p (quantileScore φ f) τ =
      Real.log (priorIntervalProbs p φ f (Fin.last q) +
        ∑ j : Fin q, priorIntervalProbs p φ f j.castSucc * Real.exp (τ j)) := by
  rw [scoreCumulant_def, integral_exp_inner_quantileScore p hφ hf τ]

/-- Equivalent centered form $c(\tau) = \log(1 + \sum_{j=1}^q s_{0,j}(e^{\tau_j} - 1))$
(`ET.tex` §5.3). -/
theorem scoreCumulant_quantileScore_eq_log_one_add (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) :
    scoreCumulant p (quantileScore φ f) τ =
      Real.log (1 + ∑ j : Fin q,
        priorIntervalProbs p φ f j.castSucc * (Real.exp (τ j) - 1)) := by
  rw [scoreCumulant_quantileScore p hφ hf τ, priorIntervalProbs_last_eq_one_sub_sum p hφ hf]
  congr 1
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- Closed-form inverse score-mean map $s_i = s_{0,i} \exp(\tau_i - c(\tau))$ (`ET.tex` §5.3). -/
theorem scoreMean_quantileScore (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    scoreMean p (quantileScore φ f) τ i =
      priorIntervalProbs p φ f i.castSucc *
        Real.exp (τ i - scoreCumulant p (quantileScore φ f) τ) := by
  have hτ := mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ
  have : IsProbabilityMeasure (scoreTiltedMeasure p (quantileScore φ f) τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  rw [scoreMean_def]
  change (EuclideanSpace.proj i)
      (∫ x, quantileScore φ f x ∂scoreTiltedMeasure p (quantileScore φ f) τ) = _
  rw [← (EuclideanSpace.proj i).integral_comp_comm
      (integrable_quantileScore (scoreTiltedMeasure p (quantileScore φ f) τ) hφ hf),
    scoreTiltedMeasure_def, integral_tilted]
  simp only [smul_eq_mul]
  change ∫ x, (Real.exp ⟪τ, quantileScore φ f x⟫_ℝ /
      ∫ z, Real.exp ⟪τ, quantileScore φ f z⟫_ℝ ∂p) * quantileScore φ f x i ∂p = _
  have hdiv : (fun y ↦ (Real.exp ⟪τ, quantileScore φ f y⟫_ℝ /
      ∫ z, Real.exp ⟪τ, quantileScore φ f z⟫_ℝ ∂p) * quantileScore φ f y i) =
      fun y ↦ (∫ z, Real.exp ⟪τ, quantileScore φ f z⟫_ℝ ∂p)⁻¹ *
        (Real.exp ⟪τ, quantileScore φ f y⟫_ℝ * quantileScore φ f y i) := by
    ext y
    ring
  rw [hdiv, integral_const_mul, integral_exp_inner_mul_quantileScore_coord p hφ hf τ i,
    Real.exp_sub, exp_scoreCumulant hτ]
  ring

/-- Helper ratio formula for `scoreMean p (quantileScore φ f) τ i`. -/
lemma scoreMean_quantileScore_eq_div (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    scoreMean p (quantileScore φ f) τ i =
      (priorIntervalProbs p φ f i.castSucc * Real.exp (τ i)) /
        (priorIntervalProbs p φ f (Fin.last q) +
          ∑ j : Fin q, priorIntervalProbs p φ f j.castSucc * Real.exp (τ j)) := by
  rw [scoreMean_quantileScore p hφ hf τ i, Real.exp_sub,
    exp_scoreCumulant (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ),
    integral_exp_inner_quantileScore p hφ hf τ]
  ring

/-- Self-monotonicity: $E_{f_\tau}[s_i(y)]$ is strictly increasing in $\tau_i$ when other
coordinates are held fixed (`ET.tex` §5.3, line 477). -/
theorem strictMono_scoreMean_quantileScore_self (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) {i : Fin q}
    (hsi : 0 < priorIntervalProbs p φ f i.castSucc)
    (hslast : 0 < priorIntervalProbs p φ f (Fin.last q)) :
    StrictMono fun t : ℝ ↦
      scoreMean p (quantileScore φ f) (WithLp.toLp 2 (Function.update (WithLp.ofLp τ) i t)) i := by
  intro t₁ t₂ ht
  simp only [scoreMean_quantileScore_eq_div p hφ hf, Function.update_self]
  let s₀ : Fin q → ℝ := fun j ↦ priorIntervalProbs p φ f j.castSucc
  let s₀Last : ℝ := priorIntervalProbs p φ f (Fin.last q)
  let R : ℝ := s₀Last + ∑ j ∈ Finset.univ.erase i, s₀ j * Real.exp (τ j)
  have hR : 0 < R := by
    refine add_pos_of_pos_of_nonneg hslast (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hden : ∀ t : ℝ,
      s₀Last + ∑ j : Fin q, s₀ j * Real.exp (Function.update (WithLp.ofLp τ) i t j) =
        R + s₀ i * Real.exp t := by
    intro t
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin q ↦ s₀ j * Real.exp (Function.update (WithLp.ofLp τ) i t j))
      (Finset.mem_univ i)
    have herase : ∑ j ∈ Finset.univ.erase i,
        s₀ j * Real.exp (Function.update (WithLp.ofLp τ) i t j) =
        ∑ j ∈ Finset.univ.erase i, s₀ j * Real.exp (τ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← hsplit, Function.update_self, herase]
    dsimp only [R]
    ring
  rw [hden t₁, hden t₂]
  have ha_lt : s₀ i * Real.exp t₁ < s₀ i * Real.exp t₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) hsi
  rw [div_lt_div_iff₀ (by linarith [mul_pos hsi (Real.exp_pos t₁)])
    (by linarith [mul_pos hsi (Real.exp_pos t₂)])]
  nlinarith

/-- Cross-antitonicity: $E_{f_\tau}[s_i(y)]$ is strictly decreasing in $\tau_j$ for $j \ne i$
when other coordinates are held fixed (`ET.tex` §5.3, line 477). -/
theorem strictAnti_scoreMean_quantileScore_ne (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) {i j : Fin q} (hji : j ≠ i)
    (hsi : 0 < priorIntervalProbs p φ f i.castSucc)
    (hsj : 0 < priorIntervalProbs p φ f j.castSucc) :
    StrictAnti fun t : ℝ ↦
      scoreMean p (quantileScore φ f) (WithLp.toLp 2 (Function.update (WithLp.ofLp τ) j t)) i := by
  intro t₁ t₂ ht
  simp only [scoreMean_quantileScore_eq_div p hφ hf, Function.update_of_ne hji.symm]
  let s₀ : Fin q → ℝ := fun k ↦ priorIntervalProbs p φ f k.castSucc
  let s₀Last : ℝ := priorIntervalProbs p φ f (Fin.last q)
  let R : ℝ := s₀Last + ∑ k ∈ Finset.univ.erase j, s₀ k * Real.exp (τ k)
  have hR : 0 ≤ R := by
    refine add_nonneg measureReal_nonneg (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hden : ∀ t : ℝ,
      s₀Last + ∑ k : Fin q, s₀ k * Real.exp (Function.update (WithLp.ofLp τ) j t k) =
        R + s₀ j * Real.exp t := by
    intro t
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin q ↦ s₀ k * Real.exp (Function.update (WithLp.ofLp τ) j t k))
      (Finset.mem_univ j)
    have herase : ∑ k ∈ Finset.univ.erase j,
        s₀ k * Real.exp (Function.update (WithLp.ofLp τ) j t k) =
        ∑ k ∈ Finset.univ.erase j, s₀ k * Real.exp (τ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [← hsplit, Function.update_self, herase]
    dsimp only [R]
    ring
  rw [hden t₁, hden t₂]
  have hnum : 0 < s₀ i * Real.exp (τ i) := mul_pos hsi (Real.exp_pos _)
  have hd₁ : 0 < R + s₀ j * Real.exp t₁ := by linarith [mul_pos hsj (Real.exp_pos t₁)]
  have hd_lt : R + s₀ j * Real.exp t₁ < R + s₀ j * Real.exp t₂ := by
    linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) hsj]
  exact div_lt_div_of_pos_left hnum hd₁ hd_lt

end CumulantAndInverseMap

section AnalyticSolution

variable {q : ℕ}

/-- Linear system matrix $\mathbf{S}_0 - \mathbf{s}\mathbf{s}_0'$ governing $\theta_i = e^{\tau_i}$
in `ET.tex` §5.3 (line 459). -/
def quantileSystemMatrix (s₀ s : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal s₀ - Matrix.vecMulVec s s₀

/-- Definitional expansion of `quantileSystemMatrix`. -/
lemma quantileSystemMatrix_def (s₀ s : Fin q → ℝ) :
    quantileSystemMatrix s₀ s = Matrix.diagonal s₀ - Matrix.vecMulVec s s₀ := by
  rfl

/-- Closed-form analytic tilting parameter $\tau_i = \log\{(s_{0,q+1} s_i) / (s_{q+1} s_{0,i})\}$
(`ET.tex` §5.3, eq. `eq:kuantileconstraintresult`). -/
noncomputable def quantileTiltingParam (s₀ : Fin q → ℝ) (s₀Last : ℝ) (s : Fin q → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i : Fin q ↦
    Real.log ((s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i))

/-- Definitional expansion of `quantileTiltingParam`. -/
lemma quantileTiltingParam_def (s₀ : Fin q → ℝ) (s₀Last : ℝ) (s : Fin q → ℝ) :
    quantileTiltingParam s₀ s₀Last s =
      WithLp.toLp 2 fun i : Fin q ↦
        Real.log ((s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i)) := by
  rfl

/-- Coordinate evaluation of `quantileTiltingParam`. -/
@[simp]
lemma quantileTiltingParam_apply (s₀ : Fin q → ℝ) (s₀Last : ℝ) (s : Fin q → ℝ) (i : Fin q) :
    quantileTiltingParam s₀ s₀Last s i =
      Real.log ((s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i)) := by
  rw [quantileTiltingParam_def]

/-- Rank-one factorization $\mathbf{S}_0 - \mathbf{s}\mathbf{s}_0' =
(\mathbf{I} - \mathbf{s}\mathbf{1}')\mathbf{S}_0$ (`ET.tex` §5.3, line 461). -/
lemma quantileSystemMatrix_eq_one_add_smul_vecMulVec_mul_diagonal (s₀ s : Fin q → ℝ) :
    quantileSystemMatrix s₀ s =
      (1 + (-1 : ℝ) • Matrix.vecMulVec s (fun _ : Fin q ↦ 1)) * Matrix.diagonal s₀ := by
  ext i j
  rw [quantileSystemMatrix_def, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply, ite_true, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_one]
    by_cases hij : i = j <;> simp [hij]; ring
  · intro k _ hkj
    simp [hkj]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Invertibility of $\mathbf{I} - \mathbf{s}\mathbf{1}'$ via
`Matrix.sherman_morrison_isUnit_add_smul_iff` (`ET.tex` §5.3, line 465). -/
lemma isUnit_one_sub_vecMulVec_ones {s : Fin q → ℝ} (hsum : ∑ j : Fin q, s j < 1) :
    IsUnit (1 + (-1 : ℝ) • Matrix.vecMulVec s (fun _ : Fin q ↦ 1)) := by
  rw [Matrix.sherman_morrison_isUnit_add_smul_iff isUnit_one]
  simp only [inv_one, Matrix.one_mulVec, dotProduct, one_mul, neg_mul]
  linarith

/-- Sherman–Morrison inverse $(\mathbf{I} - \mathbf{s}\mathbf{1}')^{-1} =
\mathbf{I} + \mathbf{s}\mathbf{1}' / s_{q+1}$ (`ET.tex` §5.3, line 462). -/
theorem inv_one_sub_vecMulVec_ones {s : Fin q → ℝ} (hsum : ∑ j : Fin q, s j < 1) :
    (1 + (-1 : ℝ) • Matrix.vecMulVec s (fun _ : Fin q ↦ 1))⁻¹ =
      1 + (1 - ∑ j : Fin q, s j)⁻¹ • Matrix.vecMulVec s (fun _ : Fin q ↦ 1) := by
  have hd : 1 + (-1 : ℝ) * ((fun _ : Fin q ↦ 1) ⬝ᵥ
      ((1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ *ᵥ s)) ≠ 0 := by
    simp only [inv_one, Matrix.one_mulVec, dotProduct, one_mul, neg_mul]
    linarith
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec isUnit_one (-1 : ℝ) hd]
  have hdot : 1 + (-1 : ℝ) * ((fun _ : Fin q ↦ 1) ⬝ᵥ
      ((1 : Matrix (Fin q) (Fin q) ℝ)⁻¹ *ᵥ s)) = 1 - ∑ j : Fin q, s j := by
    simp only [inv_one, Matrix.one_mulVec, dotProduct, one_mul, neg_mul]
    ring
  rw [hdot]
  ext i j
  simp only [inv_one, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_one]
  ring

/-- Invertibility of $\mathbf{S}_0 - \mathbf{s}\mathbf{s}_0'$ when $s_{0,i} \ne 0$ and
$\sum_j s_j < 1$ (`ET.tex` §5.3, lines 464–465). -/
theorem isUnit_quantileSystemMatrix {s₀ s : Fin q → ℝ} (hs₀ : ∀ i : Fin q, s₀ i ≠ 0)
    (hsum : ∑ j : Fin q, s j < 1) :
    IsUnit (quantileSystemMatrix s₀ s) := by
  rw [quantileSystemMatrix_eq_one_add_smul_vecMulVec_mul_diagonal]
  refine (isUnit_one_sub_vecMulVec_ones hsum).mul ?_
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs₀ i

/-- Closed-form matrix-vector product $(\mathbf{S}_0 - \mathbf{s}\mathbf{s}_0')^{-1}
(s_{0,q+1} \mathbf{s})$ via Sherman–Morrison inversion (`ET.tex` §5.3, lines 466–467). -/
theorem inv_quantileSystemMatrix_mulVec {s₀ s : Fin q → ℝ} (hs₀ : ∀ i : Fin q, s₀ i ≠ 0)
    (hsum : ∑ j : Fin q, s j < 1) (s₀Last : ℝ) (i : Fin q) :
    ((quantileSystemMatrix s₀ s)⁻¹ *ᵥ (s₀Last • s)) i =
      (s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i) := by
  have hdiag_inv : (Matrix.diagonal s₀)⁻¹ = Matrix.diagonal (fun j ↦ (s₀ j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply, mul_inv_cancel₀ (hs₀ b)]
  rw [quantileSystemMatrix_eq_one_add_smul_vecMulVec_mul_diagonal, Matrix.mul_inv_rev,
    inv_one_sub_vecMulVec_ones hsum, hdiag_inv, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, one_mul, op_smul_eq_smul]
  have hsLast : (1 - ∑ j : Fin q, s j) ≠ 0 := by linarith
  have hs₀i : s₀ i ≠ 0 := hs₀ i
  have hsum_s : ∑ j : Fin q, s₀Last * s j = s₀Last * ∑ j : Fin q, s j := by
    rw [Finset.mul_sum]
  rw [hsum_s]
  field_simp [hsLast, hs₀i]
  ring

/-- Exponentiating `quantileTiltingParam` solves $(\mathbf{S}_0 - \mathbf{s}\mathbf{s}_0')
\boldsymbol{\theta} = s_{0,q+1} \mathbf{s}$ (`ET.tex` §5.3, lines 459, 468). -/
theorem exp_quantileTiltingParam_solves_linear_system {s₀ s : Fin q → ℝ}
    (hs₀ : ∀ i : Fin q, 0 < s₀ i) {s₀Last : ℝ} (hs₀Last : 0 < s₀Last)
    (hs : ∀ i : Fin q, 0 < s i) (hsum : ∑ j : Fin q, s j < 1) :
    quantileSystemMatrix s₀ s *ᵥ
      (fun i : Fin q ↦ Real.exp (quantileTiltingParam s₀ s₀Last s i)) = s₀Last • s := by
  have hsLast : 0 < 1 - ∑ j : Fin q, s j := by linarith
  have hexp : (fun i : Fin q ↦ Real.exp (quantileTiltingParam s₀ s₀Last s i)) =
      (quantileSystemMatrix s₀ s)⁻¹ *ᵥ (s₀Last • s) := by
    ext i
    rw [quantileTiltingParam_apply,
      Real.exp_log (div_pos (mul_pos hs₀Last (hs i)) (mul_pos hsLast (hs₀ i))),
      inv_quantileSystemMatrix_mulVec (fun j ↦ (hs₀ j).ne') hsum s₀Last i]
  rw [hexp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_quantileSystemMatrix (fun j ↦ (hs₀ j).ne') hsum)),
    Matrix.one_mulVec]

section MeasureSolutions

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_exp_inner_smul_quantileScore (p : Measure Ω) [IsFiniteMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (τ : EuclideanSpace ℝ (Fin q)) :
    Integrable (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ • quantileScore φ f y) p := by
  have hτ' : Integrable (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p (quantileScore φ f) τ).1
      (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
  refine Integrable.mono' (hτ'.smul_const (1 : ℝ)) ?_ ?_
  · exact (((innerSL ℝ τ).continuous.measurable.comp (measurable_quantileScore hφ f)).exp.smul
      (measurable_quantileScore hφ f)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_quantileScore_le_one hf φ y) (Real.exp_pos _).le

/-- Coordinate formula for the ET estimating equation $\phi(\tau)$ (`eq:ETtau`) under quantile
indicator scores (`ET.tex` §5.3, lines 448–451). -/
lemma etMomentEq_quantileScore_apply (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    (s τ : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    etMomentEq p (quantileScore φ f) s τ i =
      (quantileSystemMatrix (fun j ↦ priorIntervalProbs p φ f j.castSucc) (WithLp.ofLp s) *ᵥ
        fun j : Fin q ↦ Real.exp (τ j)) i -
        s i * priorIntervalProbs p φ f (Fin.last q) := by
  have hτ' : Integrable (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ) p :=
    (mem_tiltedIntegrableExpSet_iff p (quantileScore φ f) τ).1
      (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
  have hscore_int := integrable_exp_inner_smul_quantileScore p hφ hf τ
  rw [etMomentEq_def]
  have hsub : (fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ • (quantileScore φ f y - s)) =
      fun y ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ • quantileScore φ f y -
        Real.exp ⟪τ, quantileScore φ f y⟫_ℝ • s := by
    ext y; simp [smul_sub]
  rw [hsub, integral_sub hscore_int (hτ'.smul_const s), integral_smul_const]
  have heval : (∫ y, Real.exp ⟪τ, quantileScore φ f y⟫_ℝ • quantileScore φ f y ∂p) i =
      ∫ y, Real.exp ⟪τ, quantileScore φ f y⟫_ℝ * quantileScore φ f y i ∂p := by
    simpa [smul_eq_mul] using ((EuclideanSpace.proj i).integral_comp_comm hscore_int).symm
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heval, integral_exp_inner_mul_quantileScore_coord p hφ hf τ i,
    integral_exp_inner_quantileScore p hφ hf τ, quantileSystemMatrix_def,
    Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.vecMulVec_mulVec]
  simp [dotProduct]
  ring

/-- The closed-form parameter `quantileTiltingParam` solves $\phi(\tau) = 0$ (`ET.tex` §5.3). -/
theorem etMomentEq_quantileTiltingParam_eq_zero (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i) (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q)) :
    etMomentEq p (quantileScore φ f) (WithLp.toLp 2 s)
      (quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
        (priorIntervalProbs p φ f (Fin.last q)) s) = 0 := by
  ext i
  rw [etMomentEq_quantileScore_apply p hφ hf]
  have hlin := congr_fun (exp_quantileTiltingParam_solves_linear_system hs₀ hs₀Last hs hsum) i
  simp only [Pi.smul_apply, smul_eq_mul] at hlin
  simp only [PiLp.zero_apply]
  linarith

/-- The closed-form parameter `quantileTiltingParam` achieves the exact target quantile
probabilities $E_{f_{\tau^*}}[s(y)] = s$ (`ET.tex` §5.3, eq. `eq:kuantileconstraintresult`). -/
theorem scoreMean_quantileTiltingParam (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i) (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q)) :
    scoreMean p (quantileScore φ f)
      (quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
        (priorIntervalProbs p φ f (Fin.last q)) s) = WithLp.toLp 2 s := by
  set τ := quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
    (priorIntervalProbs p φ f (Fin.last q)) s
  exact (etMomentEq_eq_zero_iff (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
    (integrable_exp_inner_smul_quantileScore p hφ hf τ)).1
    (etMomentEq_quantileTiltingParam_eq_zero p hφ hf hs hsum hs₀ hs₀Last)

/-- Uniqueness of the quantile-tilting parameter: if $E_{f_\tau}[s(y)] = s$, then $\tau$ equals
`quantileTiltingParam` (`ET.tex` §5.3). -/
theorem quantileTiltingParam_unique (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {s : Fin q → ℝ} (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    {τ : EuclideanSpace ℝ (Fin q)}
    (hmean : scoreMean p (quantileScore φ f) τ = WithLp.toLp 2 s) :
    τ = quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
      (priorIntervalProbs p φ f (Fin.last q)) s := by
  have het : etMomentEq p (quantileScore φ f) (WithLp.toLp 2 s) τ = 0 :=
    (etMomentEq_eq_zero_iff (mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ)
      (integrable_exp_inner_smul_quantileScore p hφ hf τ)).2 hmean
  let s₀ : Fin q → ℝ := fun j ↦ priorIntervalProbs p φ f j.castSucc
  let s₀Last : ℝ := priorIntervalProbs p φ f (Fin.last q)
  have hlin : quantileSystemMatrix s₀ s *ᵥ (fun j : Fin q ↦ Real.exp (τ j)) = s₀Last • s := by
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) het
    rw [etMomentEq_quantileScore_apply p hφ hf] at hi
    simp only [PiLp.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hunit : IsUnit (quantileSystemMatrix s₀ s) :=
    isUnit_quantileSystemMatrix (fun j ↦ (hs₀ j).ne') hsum
  have hdet : IsUnit (quantileSystemMatrix s₀ s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hθ : (fun j : Fin q ↦ Real.exp (τ j)) =
      (quantileSystemMatrix s₀ s)⁻¹ *ᵥ (s₀Last • s) := by
    rw [← hlin, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext i
  rw [quantileTiltingParam_apply,
    ← inv_quantileSystemMatrix_mulVec (fun j ↦ (hs₀ j).ne') hsum s₀Last i,
    ← congr_fun hθ i, Real.log_exp]

/-- Closed-form cumulant at the optimal quantile tilting parameter:
$c(\tau^*) = \log(s_{0,q+1} / s_{q+1})$. -/
theorem scoreCumulant_quantileTiltingParam (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i) (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q)) :
    scoreCumulant p (quantileScore φ f)
      (quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
        (priorIntervalProbs p φ f (Fin.last q)) s) =
      Real.log (priorIntervalProbs p φ f (Fin.last q) / (1 - ∑ j : Fin q, s j)) := by
  let s₀ : Fin q → ℝ := fun j ↦ priorIntervalProbs p φ f j.castSucc
  let s₀Last : ℝ := priorIntervalProbs p φ f (Fin.last q)
  have hsLast : 0 < 1 - ∑ j : Fin q, s j := by linarith
  rw [scoreCumulant_quantileScore p hφ hf]
  congr 1
  have hterm : ∀ j : Fin q,
      priorIntervalProbs p φ f j.castSucc *
        Real.exp (quantileTiltingParam s₀ s₀Last s j) =
        (s₀Last / (1 - ∑ k : Fin q, s k)) * s j := by
    intro j
    rw [quantileTiltingParam_apply,
      Real.exp_log (div_pos (mul_pos hs₀Last (hs j)) (mul_pos hsLast (hs₀ j)))]
    have hs₀j : priorIntervalProbs p φ f j.castSucc ≠ 0 := (hs₀ j).ne'
    have hsLast' : (1 - ∑ k : Fin q, s k) ≠ 0 := hsLast.ne'
    dsimp only [s₀, s₀Last]
    field_simp [hs₀j, hsLast']
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
  have hsLast' : (1 - ∑ k : Fin q, s k) ≠ 0 := hsLast.ne'
  field_simp [hsLast']
  ring

/-- Closed-form minimized KL divergence for quantile-constrained ET (`ET.tex` §1.2, §5.3):
$\mathrm{KL}_{p \mid f_{\tau^*}} = \sum_{i=1}^q s_i \log(s_i / s_{0,i}) +
s_{q+1} \log(s_{q+1} / s_{0,q+1})$. -/
theorem toReal_klDiv_quantileTiltingParam (p : Measure Ω) [IsProbabilityMeasure p]
    {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin q → ℝ} (hf : Monotone f)
    {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i) (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q)) :
    (klDiv (scoreTiltedMeasure p (quantileScore φ f)
      (quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
        (priorIntervalProbs p φ f (Fin.last q)) s)) p).toReal =
      (∑ i : Fin q, s i * Real.log (s i / priorIntervalProbs p φ f i.castSucc)) +
        (1 - ∑ j : Fin q, s j) *
          Real.log ((1 - ∑ j : Fin q, s j) / priorIntervalProbs p φ f (Fin.last q)) := by
  let s₀ : Fin q → ℝ := fun j ↦ priorIntervalProbs p φ f j.castSucc
  let s₀Last : ℝ := priorIntervalProbs p φ f (Fin.last q)
  set τ := quantileTiltingParam s₀ s₀Last s
  have hτ := mem_tiltedIntegrableExpSet_quantileScore p hφ hf τ
  have : IsProbabilityMeasure (scoreTiltedMeasure p (quantileScore φ f) τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  rw [toReal_klDiv_scoreTiltedMeasure hτ (integrable_quantileScore _ hφ hf),
    scoreMean_quantileTiltingParam p hφ hf hs hsum hs₀ hs₀Last,
    scoreCumulant_quantileTiltingParam p hφ hf hs hsum hs₀ hs₀Last]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hτ_coord : ∀ i : Fin q,
      τ i = Real.log ((s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i)) :=
    fun i ↦ quantileTiltingParam_apply s₀ s₀Last s i
  simp only [dotProduct, star_trivial, hτ_coord]
  have hsLast : 0 < 1 - ∑ j : Fin q, s j := by linarith
  have hlog : ∀ i : Fin q,
      s i * Real.log ((s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i)) =
        s i * Real.log (s i / s₀ i) + s i * Real.log (s₀Last / (1 - ∑ j : Fin q, s j)) := by
    intro i
    have hsplit : (s₀Last * s i) / ((1 - ∑ j : Fin q, s j) * s₀ i) =
        (s i / s₀ i) * (s₀Last / (1 - ∑ j : Fin q, s j)) := by
      have hs₀i : s₀ i ≠ 0 := (hs₀ i).ne'
      have hsLast' : (1 - ∑ j : Fin q, s j) ≠ 0 := hsLast.ne'
      field_simp [hs₀i, hsLast']
    rw [hsplit, Real.log_mul (div_pos (hs i) (hs₀ i)).ne' (div_pos hs₀Last hsLast).ne']
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hlog i, Finset.sum_add_distrib, ← Finset.sum_mul,
    Real.log_div hs₀Last.ne' hsLast.ne', Real.log_div hsLast.ne' hs₀Last.ne']
  ring

end MeasureSolutions

end AnalyticSolution

section ExamplesAndISWeights

/-- Sum score $\phi(\mathbf{y}) = \mathbf{1}'\mathbf{y} = y_1 + y_2$ on $\mathbb{R}^2$
(`ET.tex` §5.1, line 404, Examples 1–3). -/
def totalScore (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 0 + y 1

/-- Definitional expansion of `totalScore`. -/
lemma totalScore_def (y : EuclideanSpace ℝ (Fin 2)) :
    totalScore y = y 0 + y 1 := by
  rfl

/-- First-coordinate marginal score $\phi(\mathbf{y}) = y_1$ on $\mathbb{R}^2$
(`ET.tex` §5.1, line 405, Example 4). -/
def fstScore (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 0

/-- Definitional expansion of `fstScore`. -/
lemma fstScore_def (y : EuclideanSpace ℝ (Fin 2)) :
    fstScore y = y 0 := by
  rfl

/-- Ratio marginal score $\phi(\mathbf{y}) = y_1 / y_2$ on $\mathbb{R}^2$
(`ET.tex` §5.4, line 502, Example 5). -/
noncomputable def ratioScore (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 0 / y 1

/-- Definitional expansion of `ratioScore`. -/
lemma ratioScore_def (y : EuclideanSpace ℝ (Fin 2)) :
    ratioScore y = y 0 / y 1 := by
  rfl

/-- Inverse ratio marginal score $\phi(\mathbf{y}) = y_2 / y_1$ on $\mathbb{R}^2$
(`ET.tex` §5.1, line 407). -/
noncomputable def invRatioScore (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  y 1 / y 0

/-- Definitional expansion of `invRatioScore`. -/
lemma invRatioScore_def (y : EuclideanSpace ℝ (Fin 2)) :
    invRatioScore y = y 1 / y 0 := by
  rfl

lemma measurable_totalScore : Measurable totalScore :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

lemma measurable_fstScore : Measurable fstScore :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable

lemma measurable_ratioScore : Measurable ratioScore :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).div
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

lemma measurable_invRatioScore : Measurable invRatioScore :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable).div
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)

/-- Two-quantile specialization (`ET.tex` §5.2): constraining two extreme quantiles $f_0 \le f_1$
with small middle probability $\varepsilon > 0$ on $(f_0, f_1]$ yields
$(f_{\tau^*})\{\phi(y) \in (f_0, f_1]\} = \varepsilon$. -/
theorem twoQuantile_middle_prob_eq {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω)
    [IsProbabilityMeasure p] {φ : Ω → ℝ} (hφ : Measurable φ) {f : Fin 2 → ℝ} (hf : Monotone f)
    {pLow ε : ℝ} (hpLow : 0 < pLow) (hε : 0 < ε) (hsum : pLow + ε < 1)
    (hs₀ : ∀ i : Fin 2, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last 2)) :
    let s : Fin 2 → ℝ := ![pLow, ε]
    let τ := quantileTiltingParam (fun j ↦ priorIntervalProbs p φ f j.castSucc)
      (priorIntervalProbs p φ f (Fin.last 2)) s
    (scoreTiltedMeasure p (quantileScore φ f) τ).real (φ ⁻¹' Set.Ioc (f 0) (f 1)) = ε := by
  intro s τ
  have hs : ∀ i : Fin 2, 0 < s i := by
    intro i
    fin_cases i <;> simpa [s]
  have hsum' : ∑ j : Fin 2, s j < 1 := by
    simpa [s, Fin.sum_univ_two] using hsum
  have hmean := scoreMean_quantileTiltingParam p hφ hf hs hsum' hs₀ hs₀Last
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmean
  change scoreMean p (quantileScore φ f) τ 1 = ε at h1
  have hint1 : quantileInterval f (1 : Fin 2).castSucc = Set.Ioc (f 0) (f 1) :=
    quantileInterval_interior f 0
  rw [← hint1, ← scoreMean_quantileScore_coord_eq_measureReal p hφ hf τ 1, h1]

/-- For any tilting parameter $\tau$, the unnormalized ET importance weight function
$y \mapsto \exp\langle \tau, s(y) \rangle$ takes values in the discrete set
$\{1, e^{\tau_1}, \dots, e^{\tau_q}\}$ of cardinality at most $q + 1$ (`ET.tex` §5.4, line 486). -/
theorem range_exp_inner_quantileScore_subset {Ω : Type*} {q : ℕ} (φ : Ω → ℝ)
    {f : Fin q → ℝ} (hf : Monotone f) (τ : EuclideanSpace ℝ (Fin q)) :
    Set.range (fun y : Ω ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ) ⊆
      insert (1 : ℝ) (Set.range (fun i : Fin q ↦ Real.exp (τ i))) := by
  rintro _ ⟨y, rfl⟩
  dsimp only
  have hy : y ∈ ⋃ k : Fin (q + 1), φ ⁻¹' quantileInterval f k := by
    rw [← Set.preimage_iUnion, iUnion_quantileInterval]
    exact Set.mem_univ y
  rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
  cases k using Fin.lastCases with
  | last =>
    left
    rw [inner_quantileScore_of_mem_last hf φ τ hk, Real.exp_zero]
  | cast j =>
    right
    refine ⟨j, ?_⟩
    rw [inner_quantileScore_of_mem_castSucc hf φ τ hk]

/-- The unnormalized ET importance weights take at most $q + 1$ distinct values
(`ET.tex` §5.4, lines 486–487). -/
theorem ncard_range_exp_inner_quantileScore_le {Ω : Type*} {q : ℕ} (φ : Ω → ℝ)
    {f : Fin q → ℝ} (hf : Monotone f) (τ : EuclideanSpace ℝ (Fin q)) :
    Set.ncard (Set.range (fun y : Ω ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ)) ≤ q + 1 := by
  have hsub := range_exp_inner_quantileScore_subset φ hf τ
  have hfin : (insert (1 : ℝ) (Set.range (fun i : Fin q ↦ Real.exp (τ i)))).Finite :=
    (Set.finite_range _).insert 1
  have hrange_eq : Set.range (fun i : Fin q ↦ Real.exp (τ i)) =
      (fun i : Fin q ↦ Real.exp (τ i)) '' (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)) := by
    simp
  calc Set.ncard (Set.range (fun y : Ω ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ))
      ≤ Set.ncard (insert (1 : ℝ) (Set.range (fun i : Fin q ↦ Real.exp (τ i)))) :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ Set.ncard (Set.range (fun i : Fin q ↦ Real.exp (τ i))) + 1 :=
        Set.ncard_insert_le 1 _
    _ ≤ Fintype.card (Fin q) + 1 := by
        rw [hrange_eq]
        refine Nat.add_le_add_right ?_ 1
        simpa [Set.ncard_coe_finset] using
          Set.ncard_image_le (s := (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)))
            (f := fun i : Fin q ↦ Real.exp (τ i))
    _ = q + 1 := by simp

/-- Quartile specialization ($q = 3$): the ET importance weights take at most $4$ distinct values
(`ET.tex` §5.4, line 487). -/
theorem ncard_range_exp_inner_quantileScore_quartile_le {Ω : Type*} (φ : Ω → ℝ)
    {f : Fin 3 → ℝ} (hf : Monotone f) (τ : EuclideanSpace ℝ (Fin 3)) :
    Set.ncard (Set.range (fun y : Ω ↦ Real.exp ⟪τ, quantileScore φ f y⟫_ℝ)) ≤ 4 :=
  ncard_range_exp_inner_quantileScore_le φ hf τ

/-- Normalized likelihood ratio $\exp(\langle \tau^*, s(y)\rangle - c(\tau^*))$ equals
$s_i / s_{0,i}$ on $\phi^{-1}(\mathcal{I}_i)$ for $i \in \mathrm{Fin}\,q$
(`ET.tex` §5.4, lines 487–488). -/
theorem exp_sub_cumulant_quantileTiltingParam_of_mem_castSucc {Ω : Type*} [MeasurableSpace Ω]
    {q : ℕ} (p : Measure Ω) [IsProbabilityMeasure p] {φ : Ω → ℝ} (hφ : Measurable φ)
    {f : Fin q → ℝ} (hf : Monotone f) {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i)
    (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q))
    {y : Ω} {i : Fin q} (hy : y ∈ φ ⁻¹' quantileInterval f i.castSucc) :
    let s₀ := fun j : Fin q ↦ priorIntervalProbs p φ f j.castSucc
    let s₀L := priorIntervalProbs p φ f (Fin.last q)
    let τ := quantileTiltingParam s₀ s₀L s
    Real.exp (⟪τ, quantileScore φ f y⟫_ℝ - scoreCumulant p (quantileScore φ f) τ) =
      s i / priorIntervalProbs p φ f i.castSucc := by
  intro s₀ s₀L τ
  have hsLast : 0 < 1 - ∑ j : Fin q, s j := by linarith
  rw [inner_quantileScore_of_mem_castSucc hf φ τ hy,
    scoreCumulant_quantileTiltingParam p hφ hf hs hsum hs₀ hs₀Last,
    Real.exp_sub, quantileTiltingParam_apply,
    Real.exp_log (div_pos (mul_pos hs₀Last (hs i)) (mul_pos hsLast (hs₀ i))),
    Real.exp_log (div_pos hs₀Last hsLast)]
  have hs₀L' : priorIntervalProbs p φ f (Fin.last q) ≠ 0 := hs₀Last.ne'
  have hsLast' : (1 - ∑ j : Fin q, s j) ≠ 0 := hsLast.ne'
  have hs₀i' : priorIntervalProbs p φ f i.castSucc ≠ 0 := (hs₀ i).ne'
  field_simp [hs₀L', hsLast', hs₀i']

/-- Normalized likelihood ratio $\exp(\langle \tau^*, s(y)\rangle - c(\tau^*))$ equals
$s_{q+1} / s_{0,q+1}$ on $\phi^{-1}(\mathcal{I}_{q+1})$ (`ET.tex` §5.4, lines 487–488). -/
theorem exp_sub_cumulant_quantileTiltingParam_of_mem_last {Ω : Type*} [MeasurableSpace Ω]
    {q : ℕ} (p : Measure Ω) [IsProbabilityMeasure p] {φ : Ω → ℝ} (hφ : Measurable φ)
    {f : Fin q → ℝ} (hf : Monotone f) {s : Fin q → ℝ} (hs : ∀ i : Fin q, 0 < s i)
    (hsum : ∑ j : Fin q, s j < 1)
    (hs₀ : ∀ i : Fin q, 0 < priorIntervalProbs p φ f i.castSucc)
    (hs₀Last : 0 < priorIntervalProbs p φ f (Fin.last q))
    {y : Ω} (hy : y ∈ φ ⁻¹' quantileInterval f (Fin.last q)) :
    let s₀ := fun j : Fin q ↦ priorIntervalProbs p φ f j.castSucc
    let s₀L := priorIntervalProbs p φ f (Fin.last q)
    let τ := quantileTiltingParam s₀ s₀L s
    Real.exp (⟪τ, quantileScore φ f y⟫_ℝ - scoreCumulant p (quantileScore φ f) τ) =
      (1 - ∑ j : Fin q, s j) / priorIntervalProbs p φ f (Fin.last q) := by
  intro s₀ s₀L τ
  have hsLast : 0 < 1 - ∑ j : Fin q, s j := by linarith
  rw [inner_quantileScore_of_mem_last hf φ τ hy,
    scoreCumulant_quantileTiltingParam p hφ hf hs hsum hs₀ hs₀Last,
    Real.exp_sub, Real.exp_zero, Real.exp_log (div_pos hs₀Last hsLast), one_div, inv_div]

end ExamplesAndISWeights

end Papers.arxiv_2207_10013
