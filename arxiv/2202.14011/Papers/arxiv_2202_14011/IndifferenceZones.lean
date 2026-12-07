module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011v1, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14011.MultiBlock
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normal Indifference Zones and Multi-Block Witness

Formalization of Section 4, Example 5 of Karlsson and Hössjer,
*Classification Under Partial Reject Options* (`arXiv:2202.14011v1`), together with a concrete
non-degenerate three-block four-category Bayesian witness.

## Main declarations

* `Papers.arxiv_2202_14011.indiffLikelihood`,
  `Papers.arxiv_2202_14011.integral_indiffLikelihood_eq_one`: normal product likelihood
  $f(z;\theta) = \prod_{i=1}^N \prod_{j=1}^{n_i} \phi(z_{ij} - \theta_i)$ and its unit integral
  over the sample space via product-measure Fubini.
* `Papers.arxiv_2202_14011.indiffRegion`, `Papers.arxiv_2202_14011.indiffZone`,
  `Papers.arxiv_2202_14011.indiffPartition`,
  `Papers.arxiv_2202_14011.mem_indiffZone_iff_orderedDesc`,
  `Papers.arxiv_2202_14011.iUnion_indiffPartition_eq_univ`: disjoint Borel partition
  $\mathbb{R}^N = \Theta_1 \cup \dots \cup \Theta_{N+1}$ into margin-winning hypotheses and the
  indifference zone.
* `Papers.arxiv_2202_14011.indiffPrior`, `Papers.arxiv_2202_14011.indiffClassDensity`,
  `Papers.arxiv_2202_14011.integral_indiffClassDensity_eq_one`: marginal class priors $\pi_i$,
  conditional class densities $f_i(z)$, and Fubini normalization $\int f_i(z)\,dz = 1$.
* `Papers.arxiv_2202_14011.indiffReward`, `Papers.arxiv_2202_14011.indiffBlockOf`,
  `Papers.arxiv_2202_14011.isBlockInvariantReward_indiffReward`,
  `Papers.arxiv_2202_14011.indiffReward_not_blockPenalizedReward`,
  `Papers.arxiv_2202_14011.indiffOptClassifier`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_indiffReward_indiffOptClassifier`,
  `Papers.arxiv_2202_14011.expectedReward_le_indiffReward_indiffOptClassifier`:
  block invariance of the indifference-zone reward, proof that it does not belong to
  `blockPenalizedReward` for $N \ge 2$, and pointwise/global Bayes optimality of the thresholded
  top-population rule.
* `Papers.arxiv_2202_14011.exists_nondegenerate_multiBlock_witness`: concrete three-block
  four-category Bayesian model with $0 < a < b$, non-uniform priors, non-constant
  observation-dependent likelihoods, and partial rejection.

## Source correspondence

From `Class_part_reject_6.tex`, Section 4, Example 5 (lines 532--588):

* Equations (47), (48): `indiffRegion`, `indiffZone`, `indiffPartition`,
  `mem_indiffRegion_iff_orderedDesc`, `mem_indiffZone_iff_orderedDesc`,
  `pairwise_disjoint_indiffPartition`, `iUnion_indiffPartition_eq_univ`.
* Equation (49): `indiffLikelihood`, `integral_indiffLikelihood_eq_one`, `indiffPrior`,
  `indiffClassDensity`, `sum_indiffPrior_eq`, `integral_indiffClassDensity_eq_one`.
* Equations (50), (51): `indiffReward`, `indiffBlockOf`,
  `isBlockInvariantReward_indiffReward`, `indiffReward_not_blockPenalizedReward`,
  `indiffOptClassifier`, `isBayesOptimalAt_indiffReward_indiffOptClassifier`,
  `expectedReward_le_indiffReward_indiffOptClassifier`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2202_14011

/-! ### Example 5: Normal indifference-zone model -/

section IndifferenceZones

/-- Likelihood $f(z;\theta) = \prod_{i=1}^N \prod_{j=1}^{n_i} \phi(z_{ij} - \theta_i)$ of
independent unit-variance normal samples $Z_{ij} \sim \mathcal{N}(\theta_i, 1)$. -/
noncomputable def indiffLikelihood {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ)
    (z : (i : Fin N) → Fin (n i) → ℝ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (θ i) 1 (z i j)

lemma indiffLikelihood_def {N : ℕ} (n : Fin N → ℕ) :
    indiffLikelihood n = fun θ z ↦
      ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (θ i) 1 (z i j) := by rfl

@[simp, grind =]
lemma indiffLikelihood_apply {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ)
    (z : (i : Fin N) → Fin (n i) → ℝ) :
    indiffLikelihood n θ z =
      ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (θ i) 1 (z i j) := by rfl

lemma indiffLikelihood_eq_prod_gaussianPDFReal_zero {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ)
    (z : (i : Fin N) → Fin (n i) → ℝ) :
    indiffLikelihood n θ z =
      ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal 0 1 (z i j - θ i) := by
  simp_rw [indiffLikelihood_apply, ProbabilityTheory.gaussianPDFReal_sub, zero_add]

lemma indiffLikelihood_nonneg {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ)
    (z : (i : Fin N) → Fin (n i) → ℝ) :
    0 ≤ indiffLikelihood n θ z :=
  Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    ProbabilityTheory.gaussianPDFReal_nonneg (θ i) 1 (z i j)

lemma indiffLikelihood_pos {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ)
    (z : (i : Fin N) → Fin (n i) → ℝ) :
    0 < indiffLikelihood n θ z :=
  Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦
    ProbabilityTheory.gaussianPDFReal_pos (θ i) 1 (z i j) one_ne_zero

lemma measurable_indiffLikelihood_uncurry {N : ℕ} (n : Fin N → ℕ) :
    Measurable (Function.uncurry (indiffLikelihood n)) := by
  have hpiece : ∀ (i : Fin N) (j : Fin (n i)),
      Measurable (fun p : (Fin N → ℝ) × ((k : Fin N) → Fin (n k) → ℝ) ↦
        ProbabilityTheory.gaussianPDFReal (p.1 i) 1 (p.2 i j)) := fun i j ↦ by
    have hmap : Measurable (fun p : (Fin N → ℝ) × ((k : Fin N) → Fin (n k) → ℝ) ↦
        (p.1 i, ((1 : ℝ≥0), p.2 i j))) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_const.prodMk ((measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp measurable_snd)))
    exact ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp hmap
  change Measurable (fun p : (Fin N → ℝ) × ((k : Fin N) → Fin (n k) → ℝ) ↦
    ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (p.1 i) 1 (p.2 i j))
  exact Finset.measurable_prod (Finset.univ : Finset (Fin N)) fun i _ ↦
    Finset.measurable_prod (Finset.univ : Finset (Fin (n i))) fun j _ ↦ hpiece i j

lemma integrable_indiffLikelihood {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ) :
    Integrable (indiffLikelihood n θ) := by
  change Integrable (fun z : (i : Fin N) → Fin (n i) → ℝ ↦
    ∏ i : Fin N, ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (θ i) 1 (z i j)) volume
  exact Integrable.fintype_prod_dep (fun i ↦
    Integrable.fintype_prod (fun j ↦ ProbabilityTheory.integrable_gaussianPDFReal (θ i) 1))

/-- Unit integral $\int f(z;\theta)\,dz = 1$ over the product observation space. -/
theorem integral_indiffLikelihood_eq_one {N : ℕ} (n : Fin N → ℕ) (θ : Fin N → ℝ) :
    ∫ z : (i : Fin N) → Fin (n i) → ℝ, indiffLikelihood n θ z = 1 := by
  simp only [indiffLikelihood_apply]
  rw [integral_fintype_prod_volume_eq_prod (fun i (zi : Fin (n i) → ℝ) ↦
    ∏ j : Fin (n i), ProbabilityTheory.gaussianPDFReal (θ i) 1 (zi j))]
  simp_rw [integral_fintype_prod_volume_eq_pow,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero, one_pow,
    Finset.prod_const_one]

/-- Hypothesis region $\Theta_i = \{\theta \in \mathbb{R}^N;\; \forall j \ne i,\,
\theta_j + \varepsilon \le \theta_i\}$ where population `i` leads by at least `ε`. -/
def indiffRegion (N : ℕ) (ε : ℝ) (i : Fin N) : Set (Fin N → ℝ) :=
  {θ | ∀ j ≠ i, θ j + ε ≤ θ i}

lemma indiffRegion_def (N : ℕ) (ε : ℝ) (i : Fin N) :
    indiffRegion N ε i = {θ | ∀ j ≠ i, θ j + ε ≤ θ i} := by rfl

@[grind =]
lemma mem_indiffRegion_iff (N : ℕ) (ε : ℝ) (i : Fin N) (θ : Fin N → ℝ) :
    θ ∈ indiffRegion N ε i ↔ ∀ j ≠ i, θ j + ε ≤ θ i := by rfl

/-- Indifference zone $\Theta_{N+1} = \mathbb{R}^N \setminus \bigcup_{i=1}^N \Theta_i$. -/
def indiffZone (N : ℕ) (ε : ℝ) : Set (Fin N → ℝ) :=
  (⋃ i : Fin N, indiffRegion N ε i)ᶜ

lemma indiffZone_def (N : ℕ) (ε : ℝ) :
    indiffZone N ε = (⋃ i : Fin N, indiffRegion N ε i)ᶜ := by rfl

@[grind =]
lemma mem_indiffZone_iff (N : ℕ) (ε : ℝ) (θ : Fin N → ℝ) :
    θ ∈ indiffZone N ε ↔ ∀ i : Fin N, θ ∉ indiffRegion N ε i := by
  simp [indiffZone]

/-- Disjoint partition of $\mathbb{R}^N$ into `indiffRegion N ε i` for `i : Fin N` and
`indiffZone N ε` at `Fin.last N`. -/
def indiffPartition (N : ℕ) (ε : ℝ) : Fin (N + 1) → Set (Fin N → ℝ) :=
  Fin.lastCases (indiffZone N ε) (indiffRegion N ε)

lemma indiffPartition_def (N : ℕ) (ε : ℝ) :
    indiffPartition N ε = Fin.lastCases (indiffZone N ε) (indiffRegion N ε) := by rfl

@[simp]
lemma indiffPartition_castSucc (N : ℕ) (ε : ℝ) (i : Fin N) :
    indiffPartition N ε i.castSucc = indiffRegion N ε i := by
  simp [indiffPartition]

@[simp]
lemma indiffPartition_last (N : ℕ) (ε : ℝ) :
    indiffPartition N ε (Fin.last N) = indiffZone N ε := by
  simp [indiffPartition]

private lemma indiff_le_orderedDesc_zero {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) (i : Fin N) :
    θ i ≤ orderedDesc θ ⟨0, hN⟩ := by
  have hi : θ i = orderedDesc θ ((Tuple.sortDesc θ).symm i) := by simp [orderedDesc_apply]
  rw [hi]
  exact antitone_orderedDesc θ (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma le_orderedDesc_one_of_ne_top {N : ℕ} (hN : 1 < N) (θ : Fin N → ℝ) {i j : Fin N}
    (htop : (Tuple.sortDesc θ).symm i = ⟨0, Nat.zero_lt_of_lt hN⟩) (hji : j ≠ i) :
    θ j ≤ orderedDesc θ ⟨1, hN⟩ := by
  have hne : (Tuple.sortDesc θ).symm j ≠ ⟨0, Nat.zero_lt_of_lt hN⟩ := fun h0 ↦
    hji ((Tuple.sortDesc θ).symm.injective (h0.trans htop.symm))
  have h1 : 1 ≤ ((Tuple.sortDesc θ).symm j : ℕ) := by
    have : ((Tuple.sortDesc θ).symm j : ℕ) ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    omega
  have hj : θ j = orderedDesc θ ((Tuple.sortDesc θ).symm j) := by simp [orderedDesc_apply]
  rw [hj]
  exact antitone_orderedDesc θ (Fin.mk_le_mk.mpr h1)

/-- Order-statistic characterization of $\Theta_i$ for $N \ge 2$ and $\varepsilon \ge 0$:
$\theta \in \Theta_i \iff \theta_i = \theta_{(N)}$ and
$\theta_i \ge \theta_{(N-1)} + \varepsilon$. -/
theorem mem_indiffRegion_iff_orderedDesc {N : ℕ} (hN : 1 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (i : Fin N) (θ : Fin N → ℝ) :
    θ ∈ indiffRegion N ε i ↔
      θ i = orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ ∧
        orderedDesc θ ⟨1, hN⟩ + ε ≤ orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ := by
  constructor
  · intro hi
    have hmax : ∀ j : Fin N, θ j ≤ θ i := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · exact le_rfl
      · linarith [hi j hji]
    have hi_eq : θ i = orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ :=
      le_antisymm (indiff_le_orderedDesc_zero (Nat.zero_lt_of_lt hN) θ i)
        (by simpa [orderedDesc_apply] using hmax (Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩))
    refine ⟨hi_eq, ?_⟩
    by_cases h1 : Tuple.sortDesc θ ⟨1, hN⟩ = i
    · have h01 : (⟨0, Nat.zero_lt_of_lt hN⟩ : Fin N) ≠ ⟨1, hN⟩ :=
        Fin.ne_of_val_ne Nat.zero_ne_one
      have h0_ne : Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ ≠ i := by
        rw [← h1]
        exact (Tuple.sortDesc θ).injective.ne h01
      have hsep := hi (Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩) h0_ne
      have h0_val : θ (Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩) =
          orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ := by simp [orderedDesc_apply]
      have h1_val : θ i = orderedDesc θ ⟨1, hN⟩ := by
        rw [← h1]; simp [orderedDesc_apply]
      linarith
    · have hsep := hi (Tuple.sortDesc θ ⟨1, hN⟩) h1
      have h1_val : θ (Tuple.sortDesc θ ⟨1, hN⟩) = orderedDesc θ ⟨1, hN⟩ := by
        simp [orderedDesc_apply]
      linarith
  · rintro ⟨hi_eq, hgap⟩ j hji
    rcases eq_or_ne (Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩) i with htop | hne
    · have hsym : (Tuple.sortDesc θ).symm i = ⟨0, Nat.zero_lt_of_lt hN⟩ := by
        rw [← htop, Equiv.symm_apply_apply]
      have hj_le := le_orderedDesc_one_of_ne_top hN θ hsym hji
      linarith
    · have h0_le_i : orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ ≤ orderedDesc θ ⟨1, hN⟩ := by
        have hsym_ne : (Tuple.sortDesc θ).symm i ≠ ⟨0, Nat.zero_lt_of_lt hN⟩ := fun h0 ↦
          hne (by rw [← h0, Equiv.apply_symm_apply])
        have h1 : 1 ≤ ((Tuple.sortDesc θ).symm i : ℕ) := by
          have : ((Tuple.sortDesc θ).symm i : ℕ) ≠ 0 := fun h0 ↦ hsym_ne (Fin.ext h0)
          omega
        have hle1 : (⟨1, hN⟩ : Fin N) ≤ (Tuple.sortDesc θ).symm i :=
          Fin.le_iff_val_le_val.mpr h1
        have hi1 : θ i ≤ orderedDesc θ ⟨1, hN⟩ := by
          have h := antitone_orderedDesc θ hle1
          rwa [orderedDesc_apply, Equiv.apply_symm_apply] at h
        linarith
      have h0_eq_1 : orderedDesc θ ⟨1, hN⟩ = orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ :=
        le_antisymm (antitone_orderedDesc θ (Fin.mk_le_mk.mpr (Nat.zero_le 1))) h0_le_i
      have hj_le := indiff_le_orderedDesc_zero (Nat.zero_lt_of_lt hN) θ j
      linarith

/-- Order-statistic characterization of the indifference zone for $N \ge 2$ and $\varepsilon \ge 0$:
$\theta \in \Theta_{N+1} \iff \theta_{(N)} - \theta_{(N-1)} < \varepsilon$. -/
theorem mem_indiffZone_iff_orderedDesc {N : ℕ} (hN : 1 < N) {ε : ℝ} (hε : 0 ≤ ε)
    (θ : Fin N → ℝ) :
    θ ∈ indiffZone N ε ↔
      orderedDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩ < orderedDesc θ ⟨1, hN⟩ + ε := by
  rw [mem_indiffZone_iff]
  simp only [mem_indiffRegion_iff_orderedDesc hN hε]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact h (Tuple.sortDesc θ ⟨0, Nat.zero_lt_of_lt hN⟩) ⟨by simp [orderedDesc_apply], hge⟩
  · intro hlt i ⟨_, hge⟩
    linarith

lemma pairwise_disjoint_indiffRegion (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Pairwise fun i j ↦ Disjoint (indiffRegion N ε i) (indiffRegion N ε j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro θ hi hj
  have h1 := hi j hij.symm
  have h2 := hj i hij
  linarith

lemma pairwise_disjoint_indiffPartition (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Pairwise fun a b ↦ Disjoint (indiffPartition N ε a) (indiffPartition N ε b) := by
  intro a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;> intro hab
  · exact absurd rfl hab
  · rw [indiffPartition_last, indiffPartition_castSucc, Set.disjoint_left]
    exact fun θ hz hr ↦ (mem_indiffZone_iff N ε θ).mp hz j hr
  · rw [indiffPartition_castSucc, indiffPartition_last, Set.disjoint_left]
    exact fun θ hr hz ↦ (mem_indiffZone_iff N ε θ).mp hz i hr
  · rw [indiffPartition_castSucc, indiffPartition_castSucc]
    exact pairwise_disjoint_indiffRegion N hε fun h ↦ hab (congrArg Fin.castSucc h)

lemma measurableSet_indiffRegion (N : ℕ) (ε : ℝ) (i : Fin N) :
    MeasurableSet (indiffRegion N ε i) := by
  have heq : indiffRegion N ε i =
      ⋂ j : {j : Fin N // j ≠ i}, {θ : Fin N → ℝ | θ j.1 + ε ≤ θ i} := by
    ext θ; simp [indiffRegion]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  exact measurableSet_le ((measurable_pi_apply j.1).add measurable_const) (measurable_pi_apply i)

lemma measurableSet_indiffZone (N : ℕ) (ε : ℝ) : MeasurableSet (indiffZone N ε) :=
  (MeasurableSet.iUnion fun i ↦ measurableSet_indiffRegion N ε i).compl

lemma measurableSet_indiffPartition (N : ℕ) (ε : ℝ) (i : Fin (N + 1)) :
    MeasurableSet (indiffPartition N ε i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using measurableSet_indiffZone N ε
  · simpa using measurableSet_indiffRegion N ε j

theorem iUnion_indiffPartition_eq_univ (N : ℕ) (ε : ℝ) :
    (⋃ i : Fin (N + 1), indiffPartition N ε i) = Set.univ := by
  ext θ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases h : ∃ i : Fin N, θ ∈ indiffRegion N ε i
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.castSucc, by simpa using hi⟩
  · push Not at h
    exact ⟨Fin.last N, by simpa [mem_indiffZone_iff] using h⟩

/-- Marginal prior probability $\pi_i = \int_{\Theta_i} P(\theta)\,d\theta$ for category
`i : Fin (N + 1)`. -/
noncomputable def indiffPrior {N : ℕ} (ε : ℝ) (prior : (Fin N → ℝ) → ℝ)
    (i : Fin (N + 1)) : ℝ :=
  ∫ θ in indiffPartition N ε i, prior θ

lemma indiffPrior_def {N : ℕ} (ε : ℝ) (prior : (Fin N → ℝ) → ℝ) :
    indiffPrior ε prior = fun i ↦ ∫ θ in indiffPartition N ε i, prior θ := by rfl

@[simp, grind =]
lemma indiffPrior_apply {N : ℕ} (ε : ℝ) (prior : (Fin N → ℝ) → ℝ) (i : Fin (N + 1)) :
    indiffPrior ε prior i = ∫ θ in indiffPartition N ε i, prior θ := by rfl

/-- Marginal observation density $f_i(z) = \int_{\Theta_i} f(z;\theta)P(\theta)\,d\theta / \pi_i$
for category `i : Fin (N + 1)`. -/
noncomputable def indiffClassDensity {N : ℕ} (ε : ℝ) (n : Fin N → ℕ)
    (prior : (Fin N → ℝ) → ℝ) (i : Fin (N + 1)) (z : (j : Fin N) → Fin (n j) → ℝ) : ℝ :=
  (∫ θ in indiffPartition N ε i, indiffLikelihood n θ z * prior θ) / indiffPrior ε prior i

lemma indiffClassDensity_def {N : ℕ} (ε : ℝ) (n : Fin N → ℕ) (prior : (Fin N → ℝ) → ℝ)
    (i : Fin (N + 1)) :
    indiffClassDensity ε n prior i = fun z ↦
      (∫ θ in indiffPartition N ε i, indiffLikelihood n θ z * prior θ) /
        indiffPrior ε prior i := by rfl

@[simp, grind =]
lemma indiffClassDensity_apply {N : ℕ} (ε : ℝ) (n : Fin N → ℕ) (prior : (Fin N → ℝ) → ℝ)
    (i : Fin (N + 1)) (z : (j : Fin N) → Fin (n j) → ℝ) :
    indiffClassDensity ε n prior i z =
      (∫ θ in indiffPartition N ε i, indiffLikelihood n θ z * prior θ) /
        indiffPrior ε prior i := by rfl

lemma indiffPrior_nonneg {N : ℕ} {ε : ℝ} {prior : (Fin N → ℝ) → ℝ}
    (hprior_nn : ∀ θ, 0 ≤ prior θ) (i : Fin (N + 1)) :
    0 ≤ indiffPrior ε prior i :=
  integral_nonneg hprior_nn

lemma indiffClassDensity_nonneg {N : ℕ} {ε : ℝ} {n : Fin N → ℕ} {prior : (Fin N → ℝ) → ℝ}
    (hprior_nn : ∀ θ, 0 ≤ prior θ) (i : Fin (N + 1)) (z : (j : Fin N) → Fin (n j) → ℝ) :
    0 ≤ indiffClassDensity ε n prior i z :=
  div_nonneg (integral_nonneg fun θ ↦ mul_nonneg (indiffLikelihood_nonneg n θ z) (hprior_nn θ))
    (indiffPrior_nonneg hprior_nn i)

lemma sum_indiffPrior_eq {N : ℕ} {ε : ℝ} (hε : 0 < ε) {prior : (Fin N → ℝ) → ℝ}
    (hprior : Integrable prior) :
    ∑ i : Fin (N + 1), indiffPrior ε prior i = ∫ θ : Fin N → ℝ, prior θ := by
  simp_rw [indiffPrior_apply]
  rw [← integral_iUnion_fintype (fun i ↦ measurableSet_indiffPartition N ε i)
    (pairwise_disjoint_indiffPartition N hε) (fun _ ↦ hprior.integrableOn),
    iUnion_indiffPartition_eq_univ, Measure.restrict_univ]

lemma indiffPrior_mul_indiffClassDensity {N : ℕ} {ε : ℝ} {n : Fin N → ℕ}
    {prior : (Fin N → ℝ) → ℝ} {i : Fin (N + 1)} (hpi : indiffPrior ε prior i ≠ 0)
    (z : (j : Fin N) → Fin (n j) → ℝ) :
    indiffPrior ε prior i * indiffClassDensity ε n prior i z =
      ∫ θ in indiffPartition N ε i, indiffLikelihood n θ z * prior θ := by
  rw [indiffClassDensity_apply, mul_div_cancel₀ _ hpi]

private lemma gaussianPDFReal_one_le_one (μ x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ 1 x ≤ 1 := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have hexp : Real.exp (-(x - μ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  calc (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
      ≤ (√(2 * Real.pi))⁻¹ * 1 := by
        rw [NNReal.coe_one, mul_one]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 1 := by
        rw [mul_one]
        exact inv_le_one_of_one_le₀ (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1 hs0
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hs1 zero_le_one
      _ = 1 := mul_one 1

/-- Marginal mixture density $\sum_{i=1}^{N+1} \pi_i f_i(z) = \int f(z;\theta)P(\theta)\,d\theta$
over $\mathbb{R}^N$. -/
theorem bayesMarginalDensity_indiffClassDensity {N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : Fin N → ℕ)
    {prior : (Fin N → ℝ) → ℝ} (hprior : Integrable prior)
    (hpi : ∀ i : Fin (N + 1), indiffPrior ε prior i ≠ 0)
    (z : (j : Fin N) → Fin (n j) → ℝ) :
    ProbabilityTheory.bayesMarginalDensity (indiffPrior ε prior)
        (indiffClassDensity ε n prior) z =
      ∫ θ : Fin N → ℝ, indiffLikelihood n θ z * prior θ := by
  simp_rw [ProbabilityTheory.bayesMarginalDensity_apply, ProbabilityTheory.bayesDiscriminant_apply,
    indiffPrior_mul_indiffClassDensity (hpi _)]
  have hint : ∀ i, IntegrableOn (fun θ ↦ indiffLikelihood n θ z * prior θ)
      (indiffPartition N ε i) := fun i ↦ by
    refine Integrable.integrableOn ?_
    have hbd : ∀ θ, ‖indiffLikelihood n θ z * prior θ‖ ≤ 1 * ‖prior θ‖ := fun θ ↦ by
      have hle_one : indiffLikelihood n θ z ≤ 1 := by
        rw [indiffLikelihood_apply]
        refine finset_prod_le_one Finset.univ
          (fun j _ ↦ Finset.prod_nonneg fun m _ ↦
            ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
          fun j _ ↦ finset_prod_le_one Finset.univ
            (fun m _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
            (fun m _ ↦ gaussianPDFReal_one_le_one (θ j) (z j m))
      rw [norm_mul, Real.norm_of_nonneg (indiffLikelihood_nonneg n θ z), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hle_one
    have hmeas : AEStronglyMeasurable (fun θ ↦ indiffLikelihood n θ z * prior θ) volume :=
      ((measurable_indiffLikelihood_uncurry n).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
        hprior.aestronglyMeasurable
    exact hprior.norm.const_mul 1 |>.mono' hmeas (ae_of_all _ hbd)
  rw [← integral_iUnion_fintype (fun i ↦ measurableSet_indiffPartition N ε i)
    (pairwise_disjoint_indiffPartition N hε) hint, iUnion_indiffPartition_eq_univ,
    Measure.restrict_univ]

/-- Unit-integral normalization $\int f_i(z)\,dz = 1$ via Tonelli/Fubini on the product space
$\Theta_i \times \mathbb{R}^{\sum n_j}$. -/
theorem integral_indiffClassDensity_eq_one {N : ℕ} (ε : ℝ) (n : Fin N → ℕ)
    {prior : (Fin N → ℝ) → ℝ} (hprior : Integrable prior) {i : Fin (N + 1)}
    (hpi : indiffPrior ε prior i ≠ 0) :
    ∫ z : (j : Fin N) → Fin (n j) → ℝ, indiffClassDensity ε n prior i z = 1 := by
  have hint_prod : Integrable
      (Function.uncurry fun (θ : Fin N → ℝ) (z : (j : Fin N) → Fin (n j) → ℝ) ↦
        indiffLikelihood n θ z * prior θ)
      ((volume.restrict (indiffPartition N ε i)).prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (θ : Fin N → ℝ) (z : (j : Fin N) → Fin (n j) → ℝ) ↦
          indiffLikelihood n θ z * prior θ)
        ((volume.restrict (indiffPartition N ε i)).prod volume) :=
      (measurable_indiffLikelihood_uncurry n).aestronglyMeasurable.mul
        hprior.restrict.aestronglyMeasurable.comp_fst
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ fun θ ↦
      (integrable_indiffLikelihood n θ).mul_const (prior θ), ?_⟩
    have hnorm : (fun θ : Fin N → ℝ ↦ ∫ z : (j : Fin N) → Fin (n j) → ℝ,
        ‖Function.uncurry (fun θ z ↦ indiffLikelihood n θ z * prior θ) (θ, z)‖) =
        fun θ ↦ ‖prior θ‖ := by
      ext θ
      simp_rw [Function.uncurry_apply_pair, norm_mul,
        Real.norm_of_nonneg (indiffLikelihood_nonneg n θ _), integral_mul_const,
        integral_indiffLikelihood_eq_one, one_mul]
    simp only [Function.uncurry_apply_pair]
    have hnorm' : (fun x : Fin N → ℝ ↦ ∫ y : (j : Fin N) → Fin (n j) → ℝ,
        ‖indiffLikelihood n x y * prior x‖) = fun θ ↦ ‖prior θ‖ := by
      simpa only [Function.uncurry_apply_pair] using hnorm
    rw [hnorm']
    exact hprior.restrict.norm
  simp_rw [indiffClassDensity_apply, integral_div]
  rw [← integral_integral_swap hint_prod]
  have hinner : ∀ θ : Fin N → ℝ,
      (∫ z : (j : Fin N) → Fin (n j) → ℝ, indiffLikelihood n θ z * prior θ) = prior θ :=
    fun θ ↦ by rw [integral_mul_const, integral_indiffLikelihood_eq_one, one_mul]
  simp_rw [hinner]
  rw [← indiffPrior_apply, div_self hpi]

/-- Indifference-zone reward function: `1(I = {i})` for hypothesis categories `i < N`, and
`r * 1(I = ∅)` for the indifference-zone category `Fin.last N`. -/
def indiffReward (N : ℕ) (r : ℝ) (I : Finset (Fin (N + 1))) (i : Fin (N + 1)) : ℝ :=
  if i = Fin.last N then (if I = ∅ then r else 0) else (if I = {i} then 1 else 0)

lemma indiffReward_def (N : ℕ) (r : ℝ) (I : Finset (Fin (N + 1))) :
    indiffReward N r I = fun i ↦
      if i = Fin.last N then (if I = ∅ then r else 0) else (if I = {i} then 1 else 0) := by rfl

@[simp, grind =]
lemma indiffReward_apply (N : ℕ) (r : ℝ) (I : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    indiffReward N r I i =
      if i = Fin.last N then (if I = ∅ then r else 0) else (if I = {i} then 1 else 0) := by rfl

/-- Canonical two-block assignment on `Fin (N + 1)`: $\mathcal{N}_1 = \{0,\dots,N-1\}$ (block `0`)
and $\mathcal{N}_2 = \{N\}$ (block `1`). -/
def indiffBlockOf (N : ℕ) (i : Fin (N + 1)) : Fin 2 :=
  if i = Fin.last N then 1 else 0

lemma indiffBlockOf_def (N : ℕ) :
    indiffBlockOf N = fun i ↦ if i = Fin.last N then 1 else 0 := by rfl

@[simp, grind =]
lemma indiffBlockOf_apply (N : ℕ) (i : Fin (N + 1)) :
    indiffBlockOf N i = if i = Fin.last N then 1 else 0 := by rfl

lemma indiffBlockOf_castSucc (N : ℕ) (i : Fin N) : indiffBlockOf N i.castSucc = 0 := by
  simp [indiffBlockOf, Fin.castSucc_ne_last]

lemma indiffBlockOf_last (N : ℕ) : indiffBlockOf N (Fin.last N) = 1 := by
  simp [indiffBlockOf]

theorem isBlockInvariantReward_indiffReward (N : ℕ) (r : ℝ) :
    IsBlockInvariantReward (indiffBlockOf N) (indiffReward N r) := by
  rw [isBlockInvariantReward_iff]
  intro τ hτ I i
  have hlast : τ (Fin.last N) = Fin.last N := by
    have h := hτ (Fin.last N)
    simp only [indiffBlockOf_apply, ↓reduceIte] at h
    by_contra hne
    rw [ite_eq_right hne] at h
    exact Fin.zero_ne_one h
  have hiff_last : τ i = Fin.last N ↔ i = Fin.last N := by
    conv_lhs => rw [← hlast]
    exact τ.injective.eq_iff
  have hmap_empty : I.map τ.toEmbedding = ∅ ↔ I = ∅ := Finset.map_eq_empty
  have hmap_sing : I.map τ.toEmbedding = {τ i} ↔ I = {i} := by
    rw [Finset.map_eq_image, ← Finset.image_singleton]
    exact (Finset.image_injective τ.injective).eq_iff
  simp only [indiffReward_apply, hiff_last, hmap_empty, hmap_sing]

/-- Non-membership in the block-penalized family: for $N \ge 2$ and every $r : \mathbb{R}$,
`indiffReward N r` is NOT of the form `blockPenalizedReward (indiffBlockOf N) g`. -/
theorem indiffReward_not_blockPenalizedReward {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    ¬ ∃ g : Fin 2 → ℕ → ℕ → ℝ,
      indiffReward N r = blockPenalizedReward (indiffBlockOf N) g := by
  rintro ⟨g, hg⟩
  let i₀ : Fin (N + 1) := (⟨0, by omega⟩ : Fin N).castSucc
  let i₁ : Fin (N + 1) := (⟨1, by omega⟩ : Fin N).castSucc
  let I : Finset (Fin (N + 1)) := {i₀, Fin.last N}
  have h01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁, Fin.ext_iff] at h
  have h0_last : i₀ ≠ Fin.last N := Fin.castSucc_ne_last _
  have h1_last : i₁ ≠ Fin.last N := Fin.castSucc_ne_last _
  have hb0 : indiffBlockOf N i₀ = 0 := indiffBlockOf_castSucc N _
  have hb1 : indiffBlockOf N i₁ = 0 := indiffBlockOf_castSucc N _
  have hI_slice : blockSlice (indiffBlockOf N) I 0 = {i₀} := by
    ext j
    simp only [mem_blockSlice_iff, I, Finset.mem_insert, Finset.mem_singleton,
      indiffBlockOf_apply]
    constructor
    · rintro ⟨(rfl | rfl), hblk⟩
      · rfl
      · simp at hblk
    · rintro rfl
      exact ⟨Or.inl rfl, ite_eq_right h0_last⟩
  have hI_card : I.card = 2 := Finset.card_pair h0_last
  have h0_eval := congrFun (congrFun hg I) i₀
  have h1_eval := congrFun (congrFun hg I) i₁
  have hI_ne0 : I ≠ {i₀} := fun h ↦ by
    have hmem : Fin.last N ∈ ({i₀} : Finset (Fin (N + 1))) := by rw [← h]; simp [I]
    exact h0_last (Finset.mem_singleton.mp hmem).symm
  have hI_ne1 : I ≠ {i₁} := fun h ↦ by
    have hmem : i₀ ∈ ({i₁} : Finset (Fin (N + 1))) := by rw [← h]; simp [I]
    exact h01 (Finset.mem_singleton.mp hmem)
  have hi0_mem : i₀ ∈ I := by simp [I]
  have hi1_nmem : i₁ ∉ I := by simp [I, h01.symm, h1_last]
  simp only [indiffReward_apply, blockPenalizedReward_apply, h0_last, h1_last, ↓reduceIte,
    hI_ne0, hI_ne1, hb0, hb1, hI_slice, Finset.card_singleton, hI_card, hi0_mem,
    hi1_nmem] at h0_eval h1_eval
  linarith

/-- Optimal indifference-zone classifier: selects the unique highest-posterior hypothesis
$i \in \{1,\dots,N\}$ when $p_{(1N)} \ge r p_{N+1}$, and rejects completely ($\emptyset$)
otherwise. -/
noncomputable def indiffOptClassifier (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    Finset (Fin (N + 1)) :=
  if hN : 0 < N then
    if r * p (Fin.last N) ≤ orderedDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩ then
      {(Tuple.sortDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩).castSucc}
    else ∅
  else ∅

lemma indiffOptClassifier_def (N : ℕ) (r : ℝ) :
    indiffOptClassifier N r = fun p ↦ if hN : 0 < N then
      if r * p (Fin.last N) ≤ orderedDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩ then
        {(Tuple.sortDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩).castSucc}
      else ∅
    else ∅ := by rfl

@[simp, grind =]
lemma indiffOptClassifier_apply (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    indiffOptClassifier N r p = if hN : 0 < N then
      if r * p (Fin.last N) ≤ orderedDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩ then
        {(Tuple.sortDesc (fun j : Fin N ↦ p j.castSucc) ⟨0, hN⟩).castSucc}
      else ∅
    else ∅ := by rfl

lemma condValue_indiffReward_empty (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ) :
    condValue (indiffReward N r) p ∅ = r * p (Fin.last N) := by
  rw [condValue_apply, Finset.sum_eq_single (Fin.last N)]
  · simp [indiffReward_apply]
  · intro i _ hne
    have hne_sing : (∅ : Finset (Fin (N + 1))) ≠ {i} :=
      (Finset.singleton_nonempty i).ne_empty.symm
    simp [indiffReward_apply, hne, hne_sing]
  · simp

lemma condValue_indiffReward_singleton_castSucc (N : ℕ) (r : ℝ) (p : Fin (N + 1) → ℝ)
    (j : Fin N) :
    condValue (indiffReward N r) p {j.castSucc} = p j.castSucc := by
  rw [condValue_apply, Finset.sum_eq_single j.castSucc]
  · simp [indiffReward_apply, Fin.castSucc_ne_last]
  · intro i _ hne
    by_cases hlast : i = Fin.last N
    · subst hlast
      simp [indiffReward_apply, Finset.singleton_ne_empty]
    · have hne_sing : ({j.castSucc} : Finset (Fin (N + 1))) ≠ {i} := fun h ↦
        hne (Finset.singleton_injective h).symm
      simp [indiffReward_apply, hlast, hne_sing]
  · simp

lemma condValue_indiffReward_le {N : ℕ} {r : ℝ} (hr : 0 ≤ r) {p : Fin (N + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (I : Finset (Fin (N + 1))) :
    condValue (indiffReward N r) p I ≤
      condValue (indiffReward N r) p (indiffOptClassifier N r p) := by
  have hge_empty : r * p (Fin.last N) ≤
      condValue (indiffReward N r) p (indiffOptClassifier N r p) := by
    rw [indiffOptClassifier_apply]
    split_ifs with hN hle
    · rw [condValue_indiffReward_singleton_castSucc]
      simpa [orderedDesc_apply] using hle
    · rw [condValue_indiffReward_empty]
    · rw [condValue_indiffReward_empty]
  have hge_zero : 0 ≤ condValue (indiffReward N r) p (indiffOptClassifier N r p) :=
    (mul_nonneg hr (hp _)).trans hge_empty
  by_cases hI0 : I = ∅
  · rw [hI0, condValue_indiffReward_empty]
    exact hge_empty
  · by_cases hI1 : I.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI1
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hval0 : condValue (indiffReward N r) p {Fin.last N} = 0 := by
          rw [condValue_apply]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hlast : x = Fin.last N
          · simp [indiffReward_apply, hlast, Finset.singleton_ne_empty]
          · have hne : ({Fin.last N} : Finset (Fin (N + 1))) ≠ {x} := fun h ↦
              hlast (Finset.singleton_injective h).symm
            simp [indiffReward_apply, hlast, hne]
        rw [hval0]
        exact hge_zero
      · rw [condValue_indiffReward_singleton_castSucc]
        have hN : 0 < N := Fin.pos j
        rw [indiffOptClassifier_apply, dite_eq_left hN]
        split_ifs with hle
        · rw [condValue_indiffReward_singleton_castSucc]
          simpa [orderedDesc_apply] using
            indiff_le_orderedDesc_zero hN (fun m : Fin N ↦ p m.castSucc) j
        · have hj_le := indiff_le_orderedDesc_zero hN (fun m : Fin N ↦ p m.castSucc) j
          have hlt : orderedDesc (fun m : Fin N ↦ p m.castSucc) ⟨0, hN⟩ < r * p (Fin.last N) :=
            lt_of_not_ge hle
          rw [condValue_indiffReward_empty]
          linarith
    · have hcard2 : 2 ≤ I.card := by
        have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
        omega
      have hval0 : condValue (indiffReward N r) p I = 0 := by
        rw [condValue_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne_sing : I ≠ {x} := fun h ↦ by rw [h, Finset.card_singleton] at hcard2; omega
        simp [indiffReward_apply, hI0, hne_sing]
      rw [hval0]
      exact hge_zero

/-- Pointwise Bayes optimality of `indiffOptClassifier` for `indiffReward N r` whenever
`0 ≤ r` and `∀ i, 0 ≤ p i`. -/
theorem isBayesOptimalAt_indiffReward_indiffOptClassifier (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {p : Fin (N + 1) → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsBayesOptimalAt (indiffReward N r) p (indiffOptClassifier N r p) :=
  fun I ↦ condValue_indiffReward_le hr hp I

/-- Global Bayes optimality of `indiffOptClassifier` for the indifference-zone problem. -/
theorem expectedReward_le_indiffReward_indiffOptClassifier (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {Z : Type*} [MeasurableSpace Z] {π : Fin (N + 1) → ℝ} {f : Fin (N + 1) → Z → ℝ}
    (Ihat : Z → Finset (Fin (N + 1))) (ν : Measure Z) (hπ : ∀ i, 0 ≤ π i)
    (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ indiffReward N r (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable (fun z ↦
      indiffReward N r (indiffOptClassifier N r
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)) i * f i z) ν) :
    expectedReward (indiffReward N r) π f Ihat ν ≤
      expectedReward (indiffReward N r) π f
        (fun z ↦ indiffOptClassifier N r (fun j ↦ ProbabilityTheory.bayesPosterior π f j z))
        ν :=
  expectedReward_le_of_isBayesOptimalAt (indiffReward N r) Ihat _ ν hπ hf
    (fun z ↦ isBayesOptimalAt_indiffReward_indiffOptClassifier N hr fun j ↦
      bayesPosterior_nonneg (i := j) hπ (fun k ↦ hf k z))
    hint_hat hint_star

end IndifferenceZones

/-! ### Non-degenerate three-block four-category Bayesian witness -/

section MultiBlockWitness

private def wBlockSizes : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1

private lemma wBlockSizes_sum : ∑ k : Fin 3, wBlockSizes k = 4 := by
  rw [Fin.sum_univ_three]
  rfl

private lemma sum_fin_one_block {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    ∑ j : Fin n, f j = f ⟨0, hn ▸ Nat.one_pos⟩ := by
  subst hn
  exact Fin.sum_univ_one f

private lemma sum_fin_two_block {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    ∑ j : Fin n, f j = f ⟨0, hn ▸ by decide⟩ + f ⟨1, hn ▸ by decide⟩ := by
  subst hn
  exact Fin.sum_univ_two f

/-- Concrete three-block four-category Bayesian witness (`blockSizes = ![2, 1, 1]`,
`0 < a < b`, non-uniform priors, non-constant likelihoods on `Fin 2`) demonstrating partial
rejection (`1 < (I*(0)).card < 4`), observation dependence (`I*(0) ≠ I*(1)`), and both pointwise
and global Bayes optimality under `compositePropReward` and `blockPenalizedReward`. -/
theorem exists_nondegenerate_multiBlock_witness :
    ∃ (blockSizes : Fin 3 → ℕ) (a b : ℝ) (π : Fin (∑ k : Fin 3, blockSizes k) → ℝ)
      (f : Fin (∑ k : Fin 3, blockSizes k) → Fin 2 → ℝ)
      (Istar : Fin 2 → Finset (Fin (∑ k : Fin 3, blockSizes k))),
      0 < a ∧ a < b ∧
      (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      (∀ i z, 0 < f i z) ∧ (∀ i, ∫ z, f i z ∂Measure.count = 1) ∧
      1 < (Istar 0).card ∧ (Istar 0).card < 4 ∧ Istar 0 ≠ Istar 1 ∧
      (∀ z, IsBayesOptimalAt (compositePropReward (adjacentBlockOf blockSizes) a b)
        (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Istar z)) ∧
      (∀ z, IsBayesOptimalAt (blockPenalizedReward (adjacentBlockOf blockSizes)
        (fun _ m₁ m₂ ↦ a * max ((m₁ : ℝ) - 1) 0 + b * (m₂ : ℝ)))
        (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (Istar z)) ∧
      (∀ Ihat : Fin 2 → Finset (Fin (∑ k : Fin 3, blockSizes k)),
        expectedReward (compositePropReward (adjacentBlockOf blockSizes) a b)
          π f Ihat Measure.count ≤
        expectedReward (compositePropReward (adjacentBlockOf blockSizes) a b)
          π f Istar Measure.count) := by
  classical
  let a : ℝ := 1 / 20
  let b : ℝ := 7 / 20
  let π4 : Fin 4 → ℝ := ![1 / 4, 3 / 10, 3 / 10, 3 / 20]
  let f4 : Fin 4 → Fin 2 → ℝ :=
    ![![2 / 5, 3 / 5], ![3 / 5, 2 / 5], ![3 / 5, 2 / 5], ![2 / 5, 3 / 5]]
  let e : Fin (∑ k : Fin 3, wBlockSizes k) ≃ Fin 4 := finCongr wBlockSizes_sum
  let π : Fin (∑ k : Fin 3, wBlockSizes k) → ℝ := fun i ↦ π4 (e i)
  let f : Fin (∑ k : Fin 3, wBlockSizes k) → Fin 2 → ℝ := fun i z ↦ f4 (e i) z
  let Istar : Fin 2 → Finset (Fin (∑ k : Fin 3, wBlockSizes k)) := fun z ↦
    compositeClassifier wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)
      (compositePropOptCount wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) a b)
  have hπ4_pos : ∀ j : Fin 4, 0 < π4 j := fun j ↦ by fin_cases j <;> norm_num [π4]
  have hf4_pos : ∀ (j : Fin 4) (z : Fin 2), 0 < f4 j z := fun j z ↦ by
    fin_cases j <;> fin_cases z <;> norm_num [f4]
  have hf4_sum : ∀ j : Fin 4, ∑ z : Fin 2, f4 j z = 1 := fun j ↦ by
    rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [f4]
  have hπ_pos : ∀ i, 0 < π i := fun i ↦ hπ4_pos (e i)
  have hπ_nn : ∀ i, 0 ≤ π i := fun i ↦ (hπ_pos i).le
  have hπ_sum : ∑ i, π i = 1 := by
    change ∑ i, π4 (e i) = 1
    rw [Equiv.sum_comp e π4, Fin.sum_univ_four]
    norm_num [π4]
  have hf_pos : ∀ i z, 0 < f i z := fun i z ↦ hf4_pos (e i) z
  have hf_nn : ∀ i z, 0 ≤ f i z := fun i z ↦ (hf_pos i z).le
  have hf_int : ∀ i, ∫ z, f i z ∂Measure.count = 1 := fun i ↦ by
    rw [integral_fintype Integrable.of_finite]
    simpa [f, Measure.count_singleton] using hf4_sum (e i)
  have hmarg0 : ProbabilityTheory.bayesMarginalDensity π f 0 = 13 / 25 := by
    rw [ProbabilityTheory.bayesMarginalDensity_apply]
    simp_rw [ProbabilityTheory.bayesDiscriminant_apply]
    change ∑ i, π4 (e i) * f4 (e i) 0 = 13 / 25
    rw [Equiv.sum_comp e (fun j ↦ π4 j * f4 j 0), Fin.sum_univ_four]
    norm_num [π4, f4]
  have hmarg1 : ProbabilityTheory.bayesMarginalDensity π f 1 = 12 / 25 := by
    rw [ProbabilityTheory.bayesMarginalDensity_apply]
    simp_rw [ProbabilityTheory.bayesDiscriminant_apply]
    change ∑ i, π4 (e i) * f4 (e i) 1 = 12 / 25
    rw [Equiv.sum_comp e (fun j ↦ π4 j * f4 j 1), Fin.sum_univ_four]
    norm_num [π4, f4]
  have hmarg_ne : ∀ z : Fin 2, ProbabilityTheory.bayesMarginalDensity π f z ≠ 0 := fun z ↦ by
    fin_cases z
    · change ProbabilityTheory.bayesMarginalDensity π f 0 ≠ 0
      rw [hmarg0]; norm_num
    · change ProbabilityTheory.bayesMarginalDensity π f 1 ≠ 0
      rw [hmarg1]; norm_num
  have hp_val : ∀ (j : Fin 4) (z : Fin 2),
      ProbabilityTheory.bayesPosterior π f (e.symm j) z =
        π4 j * f4 j z / ProbabilityTheory.bayesMarginalDensity π f z := fun j z ↦ by
    rw [ProbabilityTheory.bayesPosterior_apply]
    simp [π, f]
  have he00 : e (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) = 0 := by decide
  have he01 : e (finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩) = 1 := by decide
  have he10 : e (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) = 2 := by decide
  have he20 : e (finSigmaFinEquiv ⟨2, ⟨0, by decide⟩⟩) = 3 := by decide
  have hp00 : ProbabilityTheory.bayesPosterior π f (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) 0 =
      5 / 26 := by
    have h := hp_val 0 0
    rw [← he00, Equiv.symm_apply_apply, he00, hmarg0] at h
    rw [h]; norm_num [π4, f4]
  have hp01 : ProbabilityTheory.bayesPosterior π f (finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩) 0 =
      9 / 26 := by
    have h := hp_val 1 0
    rw [← he01, Equiv.symm_apply_apply, he01, hmarg0] at h
    rw [h]; norm_num [π4, f4]
  have hp10_0 : ProbabilityTheory.bayesPosterior π f (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) 0 =
      9 / 26 := by
    have h := hp_val 2 0
    rw [← he10, Equiv.symm_apply_apply, he10, hmarg0] at h
    rw [h]; norm_num [π4, f4]
  have hp20_0 : ProbabilityTheory.bayesPosterior π f (finSigmaFinEquiv ⟨2, ⟨0, by decide⟩⟩) 0 =
      3 / 26 := by
    have h := hp_val 3 0
    rw [← he20, Equiv.symm_apply_apply, he20, hmarg0] at h
    rw [h]; norm_num [π4, f4]
  have hp10_1 : ProbabilityTheory.bayesPosterior π f (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) 1 =
      1 / 4 := by
    have h := hp_val 2 1
    rw [← he10, Equiv.symm_apply_apply, he10, hmarg1] at h
    rw [h]; norm_num [π4, f4]
  have hm0_0 : 2 ≤ compositePropOptCount wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 0 := by
    rw [compositePropOptCount_apply]
    refine le_max_of_le_right ?_
    let t1 : Fin (wBlockSizes 0) := ⟨1, by decide⟩
    have hmem : t1 ∈ (Finset.univ : Finset (Fin (wBlockSizes 0))).filter
        fun t : Fin (wBlockSizes 0) ↦ 1 ≤ (t : ℕ) ∧
          blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 0 * a +
            (1 - blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 0) * b ≤
            blockOrderedDesc wBlockSizes
              (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 0 t := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by decide, ?_⟩
      have hP0 : blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 0 =
          7 / 13 := by
        rw [blockProb_apply, sum_fin_two_block (rfl : wBlockSizes 0 = 2)]
        simp only [withinBlockPosterior_apply, hp00, hp01]
        norm_num
      rw [hP0, blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
      have hcost : (7 / 13 : ℝ) * a + (1 - 7 / 13) * b = 49 / 260 := by norm_num [a, b]
      rw [hcost]
      set j := Tuple.sortDesc (withinBlockPosterior wBlockSizes
        (fun m ↦ ProbabilityTheory.bayesPosterior π f m 0) 0) t1
      have hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
        rcases Nat.eq_zero_or_pos j.1 with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by
            have hlt : j.1 < 2 := j.2
            change j.1 = 1
            omega))
      rcases hj with hj | hj <;> rw [hj]
      · rw [hp00]; norm_num
      · rw [hp01]; norm_num
    exact le_trans (by decide : 2 ≤ t1.1 + 1)
      (Finset.le_sup (f := fun t : Fin (wBlockSizes 0) ↦ (t : ℕ) + 1) hmem)
  have hm0_1 : compositePropOptCount wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 1 = 1 := by
    have hle := compositePropOptCount_le wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 1
    have hge : 1 ≤ compositePropOptCount wBlockSizes
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 1 := by
      rw [compositePropOptCount_apply]
      refine le_max_of_le_left ?_
      rw [dite_eq_left (by decide : 0 < wBlockSizes 1)]
      have hP1 : blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 1 =
          9 / 26 := by
        rw [blockProb_apply, sum_fin_one_block (rfl : wBlockSizes 1 = 1),
          withinBlockPosterior_apply]
        exact hp10_0
      have hord : blockOrderedDesc wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 1 ⟨0, by decide⟩ = 9 / 26 := by
        rw [blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
        have h0 : Tuple.sortDesc (withinBlockPosterior wBlockSizes
            (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 1) ⟨0, by decide⟩ =
            ⟨0, by decide⟩ := by
          ext; have hlt : (Tuple.sortDesc (withinBlockPosterior wBlockSizes
            (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 1) ⟨0, by decide⟩).1 < 1 :=
            (Tuple.sortDesc _ ⟨0, by decide⟩).2
          change _ = 0; omega
        rw [h0]
        exact hp10_0
      rw [hP1, hord]
      split_ifs with hcond
      · exact le_rfl
      · exfalso; apply hcond; norm_num [b]
    change _ ≤ 1 at hle
    omega
  have hm0_2 : compositePropOptCount wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 2 = 0 := by
    have hP2 : blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 2 =
        3 / 26 := by
      rw [blockProb_apply, sum_fin_one_block (rfl : wBlockSizes 2 = 1),
        withinBlockPosterior_apply]
      exact hp20_0
    have hord : blockOrderedDesc wBlockSizes
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 2 ⟨0, by decide⟩ = 3 / 26 := by
      rw [blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
      have h0 : Tuple.sortDesc (withinBlockPosterior wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 2) ⟨0, by decide⟩ =
          ⟨0, by decide⟩ := by
        ext; have hlt : (Tuple.sortDesc (withinBlockPosterior wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 2) ⟨0, by decide⟩).1 < 1 :=
          (Tuple.sortDesc _ ⟨0, by decide⟩).2
        change _ = 0; omega
      rw [h0]
      exact hp20_0
    rw [compositePropOptCount_apply, dite_eq_left (by decide : 0 < wBlockSizes 2), hP2, hord]
    have hfilt : ((Finset.univ : Finset (Fin (wBlockSizes 2))).filter fun t : Fin (wBlockSizes 2) ↦
        1 ≤ (t : ℕ) ∧ (3 / 26 : ℝ) * a + (1 - 3 / 26) * b ≤
          blockOrderedDesc wBlockSizes
            (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) 2 t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _
      have ht : t.1 < 1 := t.2
      omega
    rw [hfilt, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (Nat.zero_le _)]
    split_ifs with hcond
    · exfalso; norm_num [b] at hcond
    · rfl
  have hm1_1 : compositePropOptCount wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) a b 1 = 0 := by
    have hP1 : blockProb wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) 1 =
        1 / 4 := by
      rw [blockProb_apply, sum_fin_one_block (rfl : wBlockSizes 1 = 1),
        withinBlockPosterior_apply]
      exact hp10_1
    have hord : blockOrderedDesc wBlockSizes
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) 1 ⟨0, by decide⟩ = 1 / 4 := by
      rw [blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
      have h0 : Tuple.sortDesc (withinBlockPosterior wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) 1) ⟨0, by decide⟩ =
          ⟨0, by decide⟩ := by
        ext; have hlt : (Tuple.sortDesc (withinBlockPosterior wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) 1) ⟨0, by decide⟩).1 < 1 :=
          (Tuple.sortDesc _ ⟨0, by decide⟩).2
        change _ = 0; omega
      rw [h0]
      exact hp10_1
    rw [compositePropOptCount_apply, dite_eq_left (by decide : 0 < wBlockSizes 1), hP1, hord]
    have hfilt : ((Finset.univ : Finset (Fin (wBlockSizes 1))).filter fun t : Fin (wBlockSizes 1) ↦
        1 ≤ (t : ℕ) ∧ (1 / 4 : ℝ) * a + (1 - 1 / 4) * b ≤
          blockOrderedDesc wBlockSizes
            (fun j ↦ ProbabilityTheory.bayesPosterior π f j 1) 1 t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _
      have ht : t.1 < 1 := t.2
      omega
    rw [hfilt, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (Nat.zero_le _)]
    split_ifs with hcond
    · exfalso; norm_num [b] at hcond
    · rfl
  have hcard0 : (Istar 0).card =
      compositePropOptCount wBlockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 0 +
        1 := by
    have hcard := card_compositeClassifier
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0)
      (compositePropOptCount_le wBlockSizes
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b)
    have hsum3 : (∑ k : Fin 3, compositePropOptCount wBlockSizes
        (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b k) =
        compositePropOptCount wBlockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 0 + 1 := by
      rw [Fin.sum_univ_three, hm0_1, hm0_2, add_zero]
    exact hcard.trans hsum3
  refine ⟨wBlockSizes, a, b, π, f, Istar, by norm_num [a], by norm_num [a, b], hπ_pos, hπ_sum,
    hf_pos, hf_int, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have hm0_0_le := compositePropOptCount_le wBlockSizes
      (fun j ↦ ProbabilityTheory.bayesPosterior π f j 0) a b 0
    change _ ≤ 2 at hm0_0_le
    omega
  · intro heq
    have hmem0 : finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩ ∈ Istar 0 := by
      change finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩ ∈ compositeClassifier wBlockSizes _ _
      rw [mem_compositeClassifier_iff, Equiv.symm_apply_apply, hm0_1]
      exact Fin.is_lt _
    have hmem1 : finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩ ∉ Istar 1 := by
      change finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩ ∉ compositeClassifier wBlockSizes _ _
      rw [mem_compositeClassifier_iff, Equiv.symm_apply_apply, hm1_1]
      exact Nat.not_lt_zero _
    exact hmem1 (heq ▸ hmem0)
  · intro z
    exact isBayesOptimalAt_compositePropReward_compositeClassifier
      (fun _ ↦ bayesPosterior_nonneg hπ_nn fun j ↦ hf_nn j z)
      (ProbabilityTheory.sum_bayesPosterior_eq_one (hmarg_ne z)) (by norm_num [a]) b
  · intro z
    rw [← compositePropReward_eq_blockPenalizedReward]
    exact isBayesOptimalAt_compositePropReward_compositeClassifier
      (fun _ ↦ bayesPosterior_nonneg hπ_nn fun j ↦ hf_nn j z)
      (ProbabilityTheory.sum_bayesPosterior_eq_one (hmarg_ne z)) (by norm_num [a]) b
  · intro Ihat
    exact expectedReward_le_compositePropReward_compositeClassifier Ihat Measure.count
      hπ_nn hf_nn (by norm_num [a]) b
      (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)

end MultiBlockWitness

end Papers.arxiv_2202_14011
