module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.Decision.BayesClassification
public import Papers.arxiv_2208_02127.ProbabilityModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Optimal Time-Dependent Probabilistic Classification

Formalizes Subsection 2.3 of Prajakta Bedekar, Anthony J. Kearsley, and
Paul N. Patrone, *Prevalence Estimation and Optimal Classification Methods to Account for Time
Dependence in Antibody Levels* (`arXiv:2208.02127v1`), specializing the canonical binary Bayes
classification framework of `PaperLib.Probability.Decision.BayesClassification`.

## Main declarations

- `Papers.arxiv_2208_02127.IsMeasurePartition`: measure-theoretic partition condition on
  $\Omega$ under $\mu_P$ and $\mu_N$, requiring $\mu_P(D_P \cup D_N) = \mu_N(D_P \cup D_N) = 1$
  and $\mu_P(D_P \cap D_N) = \mu_N(D_P \cap D_N) = 0$.
- `Papers.arxiv_2208_02127.classificationLoss`,
  `Papers.arxiv_2208_02127.cumulativeClassificationLoss`: pointwise prevalence-weighted error
  loss $\mathcal{L}(D_P(T), D_N(T))$ and cumulative multi-day loss
  $\mathcal{L}_\tau(\mathbf{D}_P, \mathbf{D}_N) = \sum_{T=0}^\tau \mathcal{L}(D_P(T), D_N(T))$.
- `Papers.arxiv_2208_02127.optimalPosDomain`, `Papers.arxiv_2208_02127.optimalNegDomain`,
  `Papers.arxiv_2208_02127.decisionBoundary`: optimal classification regions
  $D_P^*(T) = \{\mathbf{r} \in \Omega \mid q(T) P(\mathbf{r}, T) > (1 - q(T)) N(\mathbf{r})\}$,
  $D_N^*(T) = \{\mathbf{r} \in \Omega \mid (1 - q(T)) N(\mathbf{r}) > q(T) P(\mathbf{r}, T)\}$,
  and the equal-likelihood boundary set $B(T)$.
- `Papers.arxiv_2208_02127.optimalPosDomain_zero_eq_empty`,
  `Papers.arxiv_2208_02127.optimalNegDomain_zero_eq`: pre-pandemic / zero-prevalence
  classification ($q = 0$), showing $D_P^* = \emptyset$ when $N \ge 0$ on $\Omega$ and
  $D_N^* = \Omega$ when $N > 0$ on $\Omega$.
- `Papers.arxiv_2208_02127.isMeasurePartition_optimalDomains`,
  `Papers.arxiv_2208_02127.classificationLoss_optimalDomains_le`,
  `Papers.arxiv_2208_02127.cumulativeClassificationLoss_optimalDomains_le`: null-boundary
  partition validity and pointwise and cumulative Bayes optimality over all measure-theoretic
  partitions.
- `Papers.arxiv_2208_02127.randomizedClassificationLoss`,
  `Papers.arxiv_2208_02127.classificationLoss_eq_randomizedClassificationLoss`,
  `Papers.arxiv_2208_02127.randomizedClassificationLoss_optimalPosDomain_le`: optimality across
  all measurable $[0, 1]$-valued randomized classifiers.
- `Papers.arxiv_2208_02127.exists_nondegenerate_optimalClassification_model`: unconditional
  concrete non-vacuity witness on $[0, 1]$ verifying probability measure normalization, Lebesgue
  null decision boundary, optimal measure partition, and strict loss improvement over the trivial
  partition $(\Omega, \emptyset)$.

## Source correspondence

- Subsection 2.3:
  - Equations `(19)`--`(20)`: Borel probability measures (imported from
    `Papers.arxiv_2208_02127.ProbabilityModel`).
  - Equations `(21)`--`(22)`: `IsMeasurePartition`, `isMeasurePartition_iff`,
    `IsMeasurePartition.symm`.
  - Equation `(23)`: `classificationLoss`.
  - Equations `(24)`--`(25)`: `cumulativeClassificationLoss`.
  - Equations `(26)`--`(27)`: `optimalPosDomain`, `optimalNegDomain`, `decisionBoundary`,
    `isMeasurePartition_optimalDomains`, `classificationLoss_optimalDomains_le`.
  - Equations `(28)`--`(30)`: `cumulativeClassificationLoss_optimalDomains_le`.
- Pre-pandemic / zero-prevalence classification (Subsection 2.1 ,
  Subsection 3.2 , and Subsection 4.2 ):
  - `optimalPosDomain_zero_eq_empty`, `optimalNegDomain_zero_eq` ($q = 0$ yields $D_P^* = \emptyset$
    and $D_N^* = \Omega$).
-/

public section

namespace Papers.arxiv_2208_02127

open Finset MeasureTheory
open scoped ENNReal

section DecisionSets

variable {E : Type*}

/-- Optimal positive classification domain
$D_P^*(T) = \{\mathbf{r} \in \Omega \mid q(T) P(\mathbf{r}, T) > (1 - q(T)) N(\mathbf{r})\}$. -/
@[expose] def optimalPosDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  ProbabilityTheory.optimalBayesPosDomain Ω N P q

/-- Definitional unfolding of `Papers.arxiv_2208_02127.optimalPosDomain`. -/
lemma optimalPosDomain_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalPosDomain Ω N P q = {r ∈ Ω | (1 - q) * N r < q * P r} := rfl

/-- Membership characterization of `Papers.arxiv_2208_02127.optimalPosDomain`. -/
@[simp, grind =]
lemma mem_optimalPosDomain {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ optimalPosDomain Ω N P q ↔ r ∈ Ω ∧ (1 - q) * N r < q * P r := Iff.rfl

/-- Optimal negative classification domain
$D_N^*(T) = \{\mathbf{r} \in \Omega \mid (1 - q(T)) N(\mathbf{r}) > q(T) P(\mathbf{r}, T)\}$. -/
@[expose] def optimalNegDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  ProbabilityTheory.optimalBayesNegDomain Ω N P q

/-- Definitional unfolding of `Papers.arxiv_2208_02127.optimalNegDomain`. -/
lemma optimalNegDomain_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalNegDomain Ω N P q = {r ∈ Ω | q * P r < (1 - q) * N r} := rfl

/-- Membership characterization of `Papers.arxiv_2208_02127.optimalNegDomain`. -/
@[simp, grind =]
lemma mem_optimalNegDomain {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ optimalNegDomain Ω N P q ↔ r ∈ Ω ∧ q * P r < (1 - q) * N r := Iff.rfl

/-- Equal-likelihood classification boundary set
$B(T) = \{\mathbf{r} \in \Omega \mid q(T) P(\mathbf{r}, T) = (1 - q(T)) N(\mathbf{r})\}$. -/
@[expose] def decisionBoundary (Ω : Set E) (N P : E → ℝ) (q : ℝ) : Set E :=
  ProbabilityTheory.bayesDecisionBoundary Ω N P q

/-- Definitional unfolding of `Papers.arxiv_2208_02127.decisionBoundary`. -/
lemma decisionBoundary_def (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    decisionBoundary Ω N P q = {r ∈ Ω | q * P r = (1 - q) * N r} := rfl

/-- Membership characterization of `Papers.arxiv_2208_02127.decisionBoundary`. -/
@[simp, grind =]
lemma mem_decisionBoundary {Ω : Set E} {N P : E → ℝ} {q : ℝ} {r : E} :
    r ∈ decisionBoundary Ω N P q ↔ r ∈ Ω ∧ q * P r = (1 - q) * N r := Iff.rfl

/-- `Papers.arxiv_2208_02127.optimalPosDomain` is a subset of $\Omega$. -/
lemma optimalPosDomain_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalPosDomain Ω N P q ⊆ Ω :=
  ProbabilityTheory.optimalBayesPosDomain_subset Ω N P q

/-- `Papers.arxiv_2208_02127.optimalNegDomain` is a subset of $\Omega$. -/
lemma optimalNegDomain_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalNegDomain Ω N P q ⊆ Ω :=
  ProbabilityTheory.optimalBayesNegDomain_subset Ω N P q

/-- `Papers.arxiv_2208_02127.decisionBoundary` is a subset of $\Omega$. -/
lemma decisionBoundary_subset (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    decisionBoundary Ω N P q ⊆ Ω :=
  ProbabilityTheory.bayesDecisionBoundary_subset Ω N P q

/-- `Papers.arxiv_2208_02127.optimalPosDomain` and
`Papers.arxiv_2208_02127.optimalNegDomain` are disjoint. -/
lemma disjoint_optimalPosDomain_optimalNegDomain (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    Disjoint (optimalPosDomain Ω N P q) (optimalNegDomain Ω N P q) :=
  ProbabilityTheory.disjoint_optimalBayesPosDomain_optimalBayesNegDomain Ω N P q

/-- Union of `Papers.arxiv_2208_02127.optimalPosDomain` and
`Papers.arxiv_2208_02127.optimalNegDomain` equals $\Omega \setminus B(T)$. -/
lemma optimalPosDomain_union_optimalNegDomain_eq_diff (Ω : Set E) (N P : E → ℝ) (q : ℝ) :
    optimalPosDomain Ω N P q ∪ optimalNegDomain Ω N P q = Ω \ decisionBoundary Ω N P q :=
  ProbabilityTheory.optimalBayesPosDomain_union_optimalBayesNegDomain_eq_diff Ω N P q

/-- Pre-pandemic / zero-prevalence optimal positive classification domain: when $q = 0$ and
$N(\mathbf{r}) \ge 0$ on $\Omega$, no sample is classified as positive, so
$D_P^* = \emptyset$. -/
lemma optimalPosDomain_zero_eq_empty {Ω : Set E} {N : E → ℝ} (P : E → ℝ)
    (hN : ∀ r ∈ Ω, 0 ≤ N r) :
    optimalPosDomain Ω N P 0 = ∅ :=
  ProbabilityTheory.optimalBayesPosDomain_zero_eq_empty P hN

/-- Pre-pandemic / zero-prevalence optimal negative classification domain: when $q = 0$ and
$N(\mathbf{r}) > 0$ on $\Omega$, every sample in $\Omega$ is classified as negative, so
$D_N^* = \Omega$. -/
lemma optimalNegDomain_zero_eq {Ω : Set E} {N : E → ℝ} (P : E → ℝ)
    (hN : ∀ r ∈ Ω, 0 < N r) :
    optimalNegDomain Ω N P 0 = Ω :=
  ProbabilityTheory.optimalBayesNegDomain_zero_eq P hN

end DecisionSets

section PartitionAndLoss

variable {E : Type*} [MeasurableSpace E]

/-- Measure-theoretic partition condition on domain $\Omega$ under probability measures $\mu_P$
and $\mu_N$: $D_P, D_N \subseteq \Omega$ are measurable sets satisfying
$\mu_P(D_P \cup D_N) = \mu_N(D_P \cup D_N) = 1$ and
$\mu_P(D_P \cap D_N) = \mu_N(D_P \cap D_N) = 0$. -/
@[expose] def IsMeasurePartition (μP μN : Measure E) (Ω DP DN : Set E) : Prop :=
  ProbabilityTheory.BinaryMeasurePartition μP μN Ω DP DN

/-- Definitional unfolding of `Papers.arxiv_2208_02127.IsMeasurePartition`. -/
lemma isMeasurePartition_def (μP μN : Measure E) (Ω DP DN : Set E) :
    IsMeasurePartition μP μN Ω DP DN =
      (MeasurableSet DP ∧ MeasurableSet DN ∧ DP ⊆ Ω ∧ DN ⊆ Ω ∧
        μP.real (DP ∪ DN) = 1 ∧ μN.real (DP ∪ DN) = 1 ∧
        μP.real (DP ∩ DN) = 0 ∧ μN.real (DP ∩ DN) = 0) := rfl

/-- Equivalence characterization of `Papers.arxiv_2208_02127.IsMeasurePartition`. -/
@[simp, grind =]
lemma isMeasurePartition_iff {μP μN : Measure E} {Ω DP DN : Set E} :
    IsMeasurePartition μP μN Ω DP DN ↔
      MeasurableSet DP ∧ MeasurableSet DN ∧ DP ⊆ Ω ∧ DN ⊆ Ω ∧
        μP.real (DP ∪ DN) = 1 ∧ μN.real (DP ∪ DN) = 1 ∧
        μP.real (DP ∩ DN) = 0 ∧ μN.real (DP ∩ DN) = 0 := Iff.rfl

/-- Symmetry of `Papers.arxiv_2208_02127.IsMeasurePartition` in $(D_P, D_N)$. -/
lemma IsMeasurePartition.symm {μP μN : Measure E} {Ω DP DN : Set E}
    (h : IsMeasurePartition μP μN Ω DP DN) :
    IsMeasurePartition μP μN Ω DN DP :=
  ProbabilityTheory.BinaryMeasurePartition.symm h

/-- Pointwise prevalence-weighted classification loss at fixed day $T$:
$$\mathcal{L}(D_P, D_N) = (1 - q) \int_{D_P} N(\mathbf{r})\,d\rho(\mathbf{r}) +
  q \int_{D_N} P(\mathbf{r})\,d\rho(\mathbf{r}).$$ -/
@[expose] noncomputable def classificationLoss (ρ : Measure E) (N P : E → ℝ) (q : ℝ)
    (DP DN : Set E) : ℝ :=
  ProbabilityTheory.bayesClassificationLoss ρ N P q DP DN

/-- Definitional unfolding of `Papers.arxiv_2208_02127.classificationLoss`. -/
lemma classificationLoss_def (ρ : Measure E) (N P : E → ℝ) (q : ℝ) (DP DN : Set E) :
    classificationLoss ρ N P q DP DN =
      (1 - q) * (∫ r in DP, N r ∂ρ) + q * (∫ r in DN, P r ∂ρ) := rfl

/-- Cumulative multi-day classification loss over days $T = 0, \dots, \tau$:
$$\mathcal{L}_\tau(\mathbf{D}_P, \mathbf{D}_N) =
\sum_{T=0}^\tau \mathcal{L}(D_P(T), D_N(T)).$$ -/
@[expose] noncomputable def cumulativeClassificationLoss (ρ : Measure E) (N : E → ℝ)
    (P : E → ℕ → ℝ) (q : ℕ → ℝ) (DP DN : ℕ → Set E) (τ : ℕ) : ℝ :=
  ∑ T ∈ range (τ + 1), classificationLoss ρ N (fun r ↦ P r T) (q T) (DP T) (DN T)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.cumulativeClassificationLoss`. -/
lemma cumulativeClassificationLoss_def (ρ : Measure E) (N : E → ℝ) (P : E → ℕ → ℝ)
    (q : ℕ → ℝ) (DP DN : ℕ → Set E) (τ : ℕ) :
    cumulativeClassificationLoss ρ N P q DP DN τ =
      ∑ T ∈ range (τ + 1), classificationLoss ρ N (fun r ↦ P r T) (q T) (DP T) (DN T) := rfl

/-- Measurability of `Papers.arxiv_2208_02127.optimalPosDomain`. -/
lemma measurableSet_optimalPosDomain {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (optimalPosDomain Ω N P q) :=
  ProbabilityTheory.measurableSet_optimalBayesPosDomain hΩ hN hP q

/-- Measurability of `Papers.arxiv_2208_02127.optimalNegDomain`. -/
lemma measurableSet_optimalNegDomain {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (optimalNegDomain Ω N P q) :=
  ProbabilityTheory.measurableSet_optimalBayesNegDomain hΩ hN hP q

/-- Measurability of `Papers.arxiv_2208_02127.decisionBoundary`. -/
lemma measurableSet_decisionBoundary {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN : Measurable N) (hP : Measurable P) (q : ℝ) :
    MeasurableSet (decisionBoundary Ω N P q) :=
  ProbabilityTheory.measurableSet_bayesDecisionBoundary hΩ hN hP q

/-- When the boundary set $B(T) = \{\mathbf{r} \in \Omega \mid q(T) P(\mathbf{r}, T) =
(1 - q(T)) N(\mathbf{r})\}$ has $\rho$-measure zero, $(D_P^*(T), D_N^*(T))$ is a
measure-theoretic partition of $\Omega$ under $\mu_P(T)$ and $\mu_N$. -/
theorem isMeasurePartition_optimalDomains {ρ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r) (hP_int : IntegrableOn P Ω ρ)
    (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    {q : ℝ} (hρB : ρ (decisionBoundary Ω N P q) = 0) :
    IsMeasurePartition (domainDensityMeasure ρ Ω P) (domainDensityMeasure ρ Ω N) Ω
      (optimalPosDomain Ω N P q) (optimalNegDomain Ω N P q) :=
  ProbabilityTheory.binaryMeasurePartition_optimalBayesDomains hΩ hN_meas hP_meas hN_nonneg
    hN_int hN_one hP_nonneg hP_int hP_one hρB

/-- Randomized Bayes classification loss on $\Omega$ for a randomized decision rule
$\varphi : E \to [0, 1]$:
$$\mathcal{L}_{\mathrm{rand}}(\varphi) =
  (1 - q) \int_\Omega \varphi(\mathbf{r}) N(\mathbf{r})\,d\rho(\mathbf{r}) +
  q \int_\Omega (1 - \varphi(\mathbf{r})) P(\mathbf{r})\,d\rho(\mathbf{r}).$$ -/
@[expose] noncomputable def randomizedClassificationLoss (ρ : Measure E) (Ω : Set E)
    (N P : E → ℝ) (q : ℝ) (φ : E → ℝ) : ℝ :=
  ProbabilityTheory.randomizedBayesLoss ρ Ω N P q φ

/-- Definitional unfolding of `Papers.arxiv_2208_02127.randomizedClassificationLoss`. -/
lemma randomizedClassificationLoss_def (ρ : Measure E) (Ω : Set E) (N P : E → ℝ)
    (q : ℝ) (φ : E → ℝ) :
    randomizedClassificationLoss ρ Ω N P q φ =
      (1 - q) * (∫ r in Ω, φ r * N r ∂ρ) + q * (∫ r in Ω, (1 - φ r) * P r ∂ρ) := rfl

/-- For any measure-theoretic partition $(D_P, D_N)$ of $\Omega$ under $\mu_P$ and $\mu_N$,
$\mathcal{L}(D_P, D_N)$ coincides with the randomized classification risk
$\mathcal{L}_{\mathrm{rand}}(\mathds{1}_{D_P})$. -/
theorem classificationLoss_eq_randomizedClassificationLoss {ρ : Measure E} {Ω DP DN : Set E}
    {N P : E → ℝ} (hΩ : MeasurableSet Ω)
    (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r) (hP_int : IntegrableOn P Ω ρ)
    (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    (hpart : IsMeasurePartition (domainDensityMeasure ρ Ω P) (domainDensityMeasure ρ Ω N)
      Ω DP DN) (q : ℝ) :
    classificationLoss ρ N P q DP DN =
      randomizedClassificationLoss ρ Ω N P q (DP.indicator 1) :=
  ProbabilityTheory.bayesClassificationLoss_eq_randomizedBayesLoss hΩ hP_nonneg hP_int hP_one
    hpart q

/-- Pointwise Bayes optimality over all randomized classifiers $\varphi : E \to [0, 1]$:
$\mathcal{L}_{\mathrm{rand}}(\mathds{1}_{D_P^*(T)}) \le \mathcal{L}_{\mathrm{rand}}(\varphi)$. -/
theorem randomizedClassificationLoss_optimalPosDomain_le {ρ : Measure E} {Ω : Set E}
    (hΩ : MeasurableSet Ω) {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_int : IntegrableOn N Ω ρ) (hP_int : IntegrableOn P Ω ρ) (q : ℝ)
    {φ : E → ℝ} (hφ : ∀ r ∈ Ω, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hφN : IntegrableOn (fun r ↦ φ r * N r) Ω ρ)
    (hφP : IntegrableOn (fun r ↦ φ r * P r) Ω ρ) :
    randomizedClassificationLoss ρ Ω N P q ((optimalPosDomain Ω N P q).indicator 1) ≤
      randomizedClassificationLoss ρ Ω N P q φ :=
  ProbabilityTheory.randomizedBayesLoss_optimal_le hΩ hN_meas hP_meas hN_int hP_int q hφ hφN hφP

/-- Pointwise Bayes optimality of $(D_P^*(T), D_N^*(T))$ over all measure-theoretic partitions
$(D_P, D_N)$ of $\Omega$ when the boundary set $B(T)$ has $\rho$-measure zero:
$$\mathcal{L}(D_P^*(T), D_N^*(T)) \le \mathcal{L}(D_P, D_N).$$ -/
theorem classificationLoss_optimalDomains_le {ρ : Measure E} {Ω DP DN : Set E}
    (hΩ : MeasurableSet Ω) {N P : E → ℝ} (hN_meas : Measurable N) (hP_meas : Measurable P)
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hP_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r) (hP_int : IntegrableOn P Ω ρ)
    (hP_one : ∫ r in Ω, P r ∂ρ = 1)
    {q : ℝ} (hρB : ρ (decisionBoundary Ω N P q) = 0)
    (hpart : IsMeasurePartition (domainDensityMeasure ρ Ω P) (domainDensityMeasure ρ Ω N)
      Ω DP DN) :
    classificationLoss ρ N P q (optimalPosDomain Ω N P q) (optimalNegDomain Ω N P q) ≤
      classificationLoss ρ N P q DP DN :=
  ProbabilityTheory.bayesClassificationLoss_optimal_le hΩ hN_meas hP_meas hN_nonneg hN_int hN_one
    hP_nonneg hP_int hP_one hρB hpart

/-- Cumulative multi-day Bayes optimality of $(\mathbf{D}_P^*, \mathbf{D}_N^*)$ up to
day $\tau$:
$$\mathcal{L}_\tau(\mathbf{D}_P^*, \mathbf{D}_N^*) \le
  \mathcal{L}_\tau(\mathbf{D}_P, \mathbf{D}_N).$$ -/
theorem cumulativeClassificationLoss_optimalDomains_le {ρ : Measure E} {Ω : Set E}
    (hΩ : MeasurableSet Ω) {N : E → ℝ} {P : E → ℕ → ℝ}
    (hN_meas : Measurable N) (hP_meas : ∀ T, Measurable (fun r ↦ P r T))
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hP_nonneg : ∀ T, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ P r T)
    (hP_int : ∀ T, IntegrableOn (fun r ↦ P r T) Ω ρ)
    (hP_one : ∀ T, ∫ r in Ω, P r T ∂ρ = 1)
    (q : ℕ → ℝ) (τ : ℕ)
    (hρB : ∀ T ≤ τ, ρ (decisionBoundary Ω N (fun r ↦ P r T) (q T)) = 0)
    (DP DN : ℕ → Set E)
    (hpart : ∀ T ≤ τ, IsMeasurePartition (domainDensityMeasure ρ Ω (fun r ↦ P r T))
      (domainDensityMeasure ρ Ω N) Ω (DP T) (DN T)) :
    cumulativeClassificationLoss ρ N P q
        (fun T ↦ optimalPosDomain Ω N (fun r ↦ P r T) (q T))
        (fun T ↦ optimalNegDomain Ω N (fun r ↦ P r T) (q T)) τ ≤
      cumulativeClassificationLoss ρ N P q DP DN τ := by
  simp only [cumulativeClassificationLoss_def]
  refine sum_le_sum fun T hT ↦ ?_
  have hTτ : T ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hT)
  exact classificationLoss_optimalDomains_le hΩ hN_meas (hP_meas T) hN_nonneg hN_int hN_one
    (hP_nonneg T) (hP_int T) (hP_one T) (hρB T hTτ) (hpart T hTτ)

end PartitionAndLoss

section NonVacuityWitness

/-- Unconditional concrete non-vacuity witness on $\Omega = [0, 1] \subset \mathbb{R}$:
uniform negative density $N(r) = 1$, linear positive response $R(r, 0) = 1$ and $R(r, 1) = 2 r$,
and incidence $f(0) = f(1) = 1 / 4$ ($q(1) = 1 / 2$) yield genuine probability measures $\mu_N,
\mu_P(1)$, Lebesgue null boundary $B(1) = \{1/2\}$, Bayes-optimal partition
$D_P^*(1) = (1/2, 1]$, $D_N^*(1) = [0, 1/2)$, and strict loss improvement over
$(\Omega, \emptyset)$. -/
theorem exists_nondegenerate_optimalClassification_model :
    let Ω : Set ℝ := Set.Icc 0 1
    let N : ℝ → ℝ := fun _ ↦ 1
    let R : ℝ → ℕ → ℝ := fun r t ↦ if t = 0 then 1 else 2 * r
    let f : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 4
    let P : ℝ → ℝ := fun r ↦ posCondDensity R f r 1
    let q : ℝ := cumulativePrevalence f 1
    let DP : Set ℝ := optimalPosDomain Ω N P q
    let DN : Set ℝ := optimalNegDomain Ω N P q
    let μP : Measure ℝ := domainDensityMeasure volume Ω P
    let μN : Measure ℝ := domainDensityMeasure volume Ω N
    IsProbabilityMeasure μN ∧
      IsProbabilityMeasure μP ∧
      volume (decisionBoundary Ω N P q) = 0 ∧
      IsMeasurePartition μP μN Ω DP DN ∧
      classificationLoss volume N P q DP DN < classificationLoss volume N P q Ω ∅ := by
  dsimp only
  set Ω : Set ℝ := Set.Icc (0 : ℝ) 1
  let N : ℝ → ℝ := fun _ ↦ 1
  let R : ℝ → ℕ → ℝ := fun r t ↦ if t = 0 then 1 else 2 * r
  let f : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 4
  let P : ℝ → ℝ := fun r ↦ posCondDensity R f r 1
  let q : ℝ := cumulativePrevalence f 1
  have hΩ_meas : MeasurableSet Ω := measurableSet_Icc
  have hq_eq : q = 1 / 2 := by
    simp [q, cumulativePrevalence_def, f]
    norm_num
  have hP_eq : ∀ r, P r = r + 1 / 2 := by
    intro r
    simp only [P, posCondDensity_def, sum_range_succ, sum_range_zero, zero_add]
    have hq' : cumulativePrevalence f 1 = 1 / 2 := hq_eq
    rw [hq']
    simp [R, f]
    ring
  have hN_meas : Measurable N := measurable_const
  have hP_meas : Measurable P := by
    have heq : P = fun r : ℝ ↦ r + 1 / 2 := funext hP_eq
    rw [heq]
    exact measurable_id.add measurable_const
  have hN_nonneg : ∀ r ∈ Ω, 0 ≤ N r := fun _ _ ↦ zero_le_one
  have hP_nonneg : ∀ r ∈ Ω, 0 ≤ P r := fun r hr ↦ by
    rw [hP_eq r]
    linarith [hr.1]
  have hN_ae : ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ N r :=
    (ae_restrict_iff' hΩ_meas).mpr (ae_of_all _ hN_nonneg)
  have hP_ae : ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ P r :=
    (ae_restrict_iff' hΩ_meas).mpr (ae_of_all _ hP_nonneg)
  have hN_int : IntegrableOn N Ω volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hP_int : IntegrableOn P Ω volume := by
    have heq : P = fun r : ℝ ↦ r + 1 / 2 := funext hP_eq
    rw [heq]
    exact (continuous_id.add continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hN_one : ∫ r in Ω, N r ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have hP_one : ∫ r in Ω, P r ∂volume = 1 := by
    have hcongr : ∫ r in Ω, P r ∂volume = ∫ r in Ω, (r + 1 / 2 : ℝ) ∂volume :=
      setIntegral_congr_fun hΩ_meas fun r _ ↦ hP_eq r
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hB_sub : decisionBoundary Ω N P q ⊆ ({1 / 2} : Set ℝ) := by
    intro r hr
    rw [mem_decisionBoundary, hq_eq, hP_eq r] at hr
    simp only [N, Set.mem_singleton_iff] at hr ⊢
    linarith
  have hB_zero : volume (decisionBoundary Ω N P q) = 0 :=
    measure_mono_null hB_sub (measure_singleton (1 / 2 : ℝ))
  have hpart := isMeasurePartition_optimalDomains hΩ_meas hN_meas hP_meas hN_ae hN_int hN_one
    hP_ae hP_int hP_one hB_zero
  have hDP_eq : optimalPosDomain Ω N P q = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext r
    rw [mem_optimalPosDomain, hq_eq, hP_eq r]
    simp only [Ω, N, Set.mem_Icc, Set.mem_Ioc]
    refine ⟨fun h ↦ ⟨by linarith, h.1.2⟩, fun h ↦ ⟨⟨by linarith, h.2⟩, by linarith⟩⟩
  have hDN_eq : optimalNegDomain Ω N P q = Set.Ico (0 : ℝ) (1 / 2) := by
    ext r
    rw [mem_optimalNegDomain, hq_eq, hP_eq r]
    simp only [Ω, N, Set.mem_Icc, Set.mem_Ico]
    refine ⟨fun h ↦ ⟨h.1.1, by linarith⟩, fun h ↦ ⟨⟨h.1, by linarith⟩, by linarith⟩⟩
  have hloss_opt : classificationLoss volume N P q
      (optimalPosDomain Ω N P q) (optimalNegDomain Ω N P q) = 7 / 16 := by
    rw [classificationLoss_def, hDP_eq, hDN_eq, hq_eq]
    have hintN : ∫ r in Set.Ioc (1 / 2 : ℝ) 1, N r ∂volume = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    have hintP : ∫ r in Set.Ico (0 : ℝ) (1 / 2), P r ∂volume = 3 / 8 := by
      have hcongr : ∫ r in Set.Ico (0 : ℝ) (1 / 2), P r ∂volume =
          ∫ r in Set.Ico (0 : ℝ) (1 / 2), (r + 1 / 2 : ℝ) ∂volume :=
        setIntegral_congr_fun measurableSet_Ico fun r _ ↦ hP_eq r
      rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 (1 / 2))
          intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hintN, hintP]
    norm_num
  have hloss_triv : classificationLoss volume N P q Ω ∅ = 1 / 2 := by
    rw [classificationLoss_def, hq_eq]
    simp only [Measure.restrict_empty, integral_zero_measure, mul_zero, add_zero]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  refine ⟨isProbabilityMeasure_domainDensityMeasure hN_ae hN_int hN_one,
    isProbabilityMeasure_domainDensityMeasure hP_ae hP_int hP_one,
    hB_zero, hpart, by linarith⟩

end NonVacuityWitness

end Papers.arxiv_2208_02127
