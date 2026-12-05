module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sait Cakmak, Siyang Gao, Enlu Zhou,
   "Contextual Ranking and Selection with Gaussian Processes", arXiv:2201.07782,
   https://arxiv.org/abs/2201.07782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Contextual Ranking and Selection: Statistical Model and GP Posterior Updates

This module formalizes the problem setup, canonical Gaussian observation probability space,
covariance kernels, and Gaussian process (GP) posterior update formulas from Sait Cakmak,
Siyang Gao, and Enlu Zhou, *Contextual Ranking and Selection with Gaussian Processes*
(`arXiv:2201.07782v1`, Sections 2 and 3, and Appendices A and B) in Lean with standard axioms.

## Main declarations

- **Problem formulation (Section 2)**: `IsUniqueBest`, `predictedBest`, `trueBest`,
  `pcsContext`, `pfsContext`, `pcsExpected`, `pfsExpected`, `pcsWorstCase`, `pfsWorstCase`,
  sandwich inequalities for probability of false selection, and contextual Jensen's inequality
  (`sup'_sum_mul_le_sum_mul_sup'`).
- **Canonical Gaussian observation space (Section 3)**: `ObsSpace`, `stepObsMeasure`,
  `obsMeasure`, `sampleSum`, `sampleMean`, `sllnEvent`, coordinate Gaussian laws, mutual
  independence across `(m, k, c)`, and the strong law of large numbers via
  `TauCeti.Probability.strong_law_ae_infinitePi`.
- **Gaussian linear combinations**: `hasLaw_const_add_sum_of_iIndepFun`.
- **Covariance kernels and GP posterior (Section 3, Appendix A)**: `scaledSqDist`, `scaledDist`,
  `sqExpKernel`, `maternFiveHalvesKernel`, `posteriorPrecision`, `posteriorCov`, `posteriorVar`,
  `posteriorMean`, Sherman--Morrison rank-1 and multi-sample updates, sequential context-group
  decomposition (`seqUpdate`), observation-space Woodbury equivalence (`obsPosteriorCov`,
  `obsPosteriorMean`), diagonal-prior closed forms, and uninformative-prior limits.

## Source correspondence

- Section 1 (, line 191): `sup'_sum_mul_le_sum_mul_sup'`.
- Section 2 (, lines 231--258): `IsUniqueBest`, `predictedBest`,
  `trueBest`, `pcsContext`, `pfsContext`, `pcsExpected`, `pfsExpected`, `pcsWorstCase`,
  `pfsWorstCase`.
- Section 3 (, lines 274--299): `ObsSpace`, `obsMeasure`,
  `scaledSqDist`, `scaledDist`, `sqExpKernel`, `maternFiveHalvesKernel`, `posteriorPrecision`,
  `posteriorCov`, `posteriorVar`, `posteriorMean`, `obsPosteriorCov`, `obsPosteriorMean`.
- Appendix A (, lines 764--785) & Appendix B (lines 897--900):
  `seqUpdateStep`, `seqUpdate`, `obsPosteriorCov_eq_posteriorCov`,
  `obsPosteriorMean_eq_posteriorMean`, `posteriorCov_diagonal`, `posteriorVar_diagonal`,
  `posteriorMean_diagonal`, `uninformativeMean`, `uninformativeVar`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder NNReal Topology

namespace Papers.arxiv_2201_07782

/-! ### 1. Problem Formulation, Best Selectors, and Contextual Objectives -/

section ProblemFormulation

section Uniqueness

variable {K C : Type*}

/-- Strictly unique best alternative policy `πStar : C → K` for reward table `F`. -/
def IsUniqueBest (F : K → C → ℝ) (πStar : C → K) : Prop :=
  ∀ c k, k ≠ πStar c → F k c < F (πStar c) c

lemma isUniqueBest_def (F : K → C → ℝ) (πStar : C → K) :
    IsUniqueBest F πStar ↔ ∀ c k, k ≠ πStar c → F k c < F (πStar c) c := Iff.rfl

@[simp, grind =] lemma isUniqueBest_iff (F : K → C → ℝ) (πStar : C → K) :
    IsUniqueBest F πStar ↔ ∀ c k, k ≠ πStar c → F k c < F (πStar c) c := Iff.rfl

lemma IsUniqueBest.lt {F : K → C → ℝ} {πStar : C → K} (h : IsUniqueBest F πStar)
    {c : C} {k : K} (hk : k ≠ πStar c) : F k c < F (πStar c) c := h c k hk

lemma IsUniqueBest.le {F : K → C → ℝ} {πStar : C → K} (h : IsUniqueBest F πStar)
    (c : C) (k : K) : F k c ≤ F (πStar c) c := by
  by_cases hk : k = πStar c <;> [exact hk ▸ le_rfl; exact (h c k hk).le]

lemma IsUniqueBest.unique {F : K → C → ℝ} {π₁ π₂ : C → K}
    (h₁ : IsUniqueBest F π₁) (h₂ : IsUniqueBest F π₂) : π₁ = π₂ := by
  funext c; by_contra hne; exact (h₁.lt (Ne.symm hne)).not_gt (h₂.lt hne)

/-- Existence and uniqueness of a strictly unique best policy whenever each context has a
strict maximizer. -/
theorem existsUnique_isUniqueBest (F : K → C → ℝ)
    (h : ∀ c : C, ∃ k₀ : K, ∀ k : K, k ≠ k₀ → F k c < F k₀ c) :
    ∃! πStar : C → K, IsUniqueBest F πStar :=
  ⟨fun c ↦ Classical.choose (h c), fun c k hk ↦ Classical.choose_spec (h c) k hk,
    fun _ hπ ↦ IsUniqueBest.unique hπ (fun c k hk ↦ Classical.choose_spec (h c) k hk)⟩

end Uniqueness

section BestSelectors

variable {K C : Type*} [Fintype K] [Nonempty K] [LinearOrder K]

/-- Smallest maximizer `k : K` of `μ k c` at context `c`. -/
noncomputable def predictedBest (μ : K → C → ℝ) (c : C) : K :=
  (Finset.univ.filter fun k : K ↦ ∀ j : K, μ j c ≤ μ k c).min' <| by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ μ k c) Finset.univ_nonempty
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, fun j ↦ hk₀ j (Finset.mem_univ j)⟩⟩

lemma predictedBest_def (μ : K → C → ℝ) (c : C) :
    predictedBest μ c = (Finset.univ.filter fun k : K ↦ ∀ j : K, μ j c ≤ μ k c).min' (by
      obtain ⟨k₀, -, hk₀⟩ :=
        Finset.exists_max_image Finset.univ (fun k ↦ μ k c) Finset.univ_nonempty
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, fun j ↦ hk₀ j (Finset.mem_univ j)⟩⟩) :=
  rfl

lemma le_predictedBest (μ : K → C → ℝ) (c : C) (k : K) : μ k c ≤ μ (predictedBest μ c) c := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun k : K ↦ ∀ j : K, μ j c ≤ μ k c) (by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ μ k c) Finset.univ_nonempty
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, fun j ↦ hk₀ j (Finset.mem_univ j)⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 k

lemma predictedBest_lt_of_lt (μ : K → C → ℝ) (c : C) {j : K}
    (hj : j < predictedBest μ c) : μ j c < μ (predictedBest μ c) c := by
  by_contra hnot
  exact hj.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    fun i ↦ (le_predictedBest μ c i).trans (not_lt.mp hnot)⟩))

@[simp] lemma predictedBest_eq_iff (μ : K → C → ℝ) (c : C) (k₀ : K) :
    predictedBest μ c = k₀ ↔
      (∀ j : K, μ j c ≤ μ k₀ c) ∧ (∀ j : K, j < k₀ → μ j c < μ k₀ c) := by
  refine ⟨fun h ↦ h ▸ ⟨le_predictedBest μ c, fun _ ↦ predictedBest_lt_of_lt μ c⟩, ?_⟩
  rintro ⟨hmax, hlt⟩
  refine le_antisymm
    (Finset.min'_le _ k₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hmax⟩)) ?_
  by_contra hnot; exact (hlt _ (not_le.mp hnot)).not_ge (le_predictedBest μ c k₀)

lemma predictedBest_eq_of_strict {μ : K → C → ℝ} {c : C} {k₀ : K}
    (h : ∀ k : K, k ≠ k₀ → μ k c < μ k₀ c) : predictedBest μ c = k₀ := by
  rw [predictedBest_eq_iff]
  exact ⟨fun j ↦ by by_cases hj : j = k₀ <;> [exact hj ▸ le_rfl; exact (h j hj).le],
    fun j hj ↦ h j hj.ne⟩

lemma measurableSet_predictedBest_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → K → C → ℝ} (c : C) (k₀ : K) (hμ : ∀ k : K, Measurable (fun ω ↦ μ ω k c)) :
    MeasurableSet {ω | predictedBest (μ ω) c = k₀} := by
  have heq : {ω | predictedBest (μ ω) c = k₀} =
      (⋂ j : K, {ω | μ ω j c ≤ μ ω k₀ c}) ∩
        (⋂ j : {j : K // j < k₀}, {ω | μ ω j.1 c < μ ω k₀ c}) := by
    ext ω; simp [predictedBest_eq_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hμ j) (hμ k₀)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_lt (hμ j.1) (hμ k₀))

/-- Deterministic true-best alternative selector on `K` for reward table `F`. -/
noncomputable def trueBest (F : K → C → ℝ) (c : C) : K := predictedBest F c

lemma trueBest_def (F : K → C → ℝ) (c : C) : trueBest F c = predictedBest F c := rfl

lemma trueBest_eq_of_isUniqueBest {F : K → C → ℝ} {πStar : C → K}
    (h : IsUniqueBest F πStar) : trueBest F = πStar :=
  funext fun _ ↦ predictedBest_eq_of_strict (fun _ hk ↦ h.lt hk)

end BestSelectors

section ContextualObjectives

variable {Ω K C : Type*} [MeasurableSpace Ω]

/-- Context-specific probability of correct selection `P(πHat ω c = πStar c)`. -/
def pcsContext (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) : ℝ :=
  P.real {ω | πHat ω c = πStar c}

/-- Context-specific probability of false selection `1 - pcsContext P πStar πHat c`. -/
def pfsContext (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) : ℝ :=
  1 - pcsContext P πStar πHat c

lemma pcsContext_def (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) :
    pcsContext P πStar πHat c = P.real {ω | πHat ω c = πStar c} := rfl

lemma pfsContext_def (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) :
    pfsContext P πStar πHat c = 1 - pcsContext P πStar πHat c := rfl

lemma pcsContext_nonneg (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) :
    0 ≤ pcsContext P πStar πHat c := measureReal_nonneg

lemma pcsContext_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (πStar : C → K) (πHat : Ω → C → K) (c : C) : pcsContext P πStar πHat c ≤ 1 := by
  rw [pcsContext_def, ← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)

lemma pfsContext_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    (πStar : C → K) (πHat : Ω → C → K) (c : C) : 0 ≤ pfsContext P πStar πHat c :=
  sub_nonneg.mpr (pcsContext_le_one P πStar πHat c)

lemma pfsContext_le_one (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) (c : C) :
    pfsContext P πStar πHat c ≤ 1 := sub_le_self 1 (pcsContext_nonneg P πStar πHat c)

lemma pfsContext_eq_measureReal_compl (P : Measure Ω) [IsProbabilityMeasure P] {πStar : C → K}
    {πHat : Ω → C → K} {c : C} (hm : MeasurableSet {ω | πHat ω c = πStar c}) :
    pfsContext P πStar πHat c = P.real {ω | πHat ω c ≠ πStar c} := by
  have hcomp : {ω | πHat ω c ≠ πStar c} = {ω | πHat ω c = πStar c}ᶜ := by ext; simp
  rw [pfsContext_def, pcsContext_def, hcomp, measureReal_compl hm, probReal_univ]

section AggregatedObjectives

variable [Fintype C]

/-- Expected contextual probability of correct selection `∑ c, w c * pcsContext P πStar πHat c`. -/
def pcsExpected (P : Measure Ω) (w : C → ℝ) (πStar : C → K) (πHat : Ω → C → K) : ℝ :=
  ∑ c : C, w c * pcsContext P πStar πHat c

/-- Expected contextual probability of false selection `1 - pcsExpected P w πStar πHat`. -/
def pfsExpected (P : Measure Ω) (w : C → ℝ) (πStar : C → K) (πHat : Ω → C → K) : ℝ :=
  1 - pcsExpected P w πStar πHat

lemma pcsExpected_def (P : Measure Ω) (w : C → ℝ) (πStar : C → K) (πHat : Ω → C → K) :
    pcsExpected P w πStar πHat = ∑ c : C, w c * pcsContext P πStar πHat c := rfl

lemma pfsExpected_def (P : Measure Ω) (w : C → ℝ) (πStar : C → K) (πHat : Ω → C → K) :
    pfsExpected P w πStar πHat = 1 - pcsExpected P w πStar πHat := rfl

lemma pfsExpected_eq_sum (P : Measure Ω) {w : C → ℝ} (hw : ∑ c : C, w c = 1)
    (πStar : C → K) (πHat : Ω → C → K) :
    pfsExpected P w πStar πHat = ∑ c : C, w c * pfsContext P πStar πHat c := by
  rw [pfsExpected_def, pcsExpected_def]
  simp_rw [pfsContext_def, mul_sub, mul_one, Finset.sum_sub_distrib, hw]

variable [Nonempty C]

/-- Worst-case contextual probability of correct selection
`min_{c ∈ C} pcsContext P πStar πHat c`. -/
def pcsWorstCase (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (pcsContext P πStar πHat)

/-- Worst-case contextual probability of false selection `1 - pcsWorstCase P πStar πHat`. -/
def pfsWorstCase (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) : ℝ :=
  1 - pcsWorstCase P πStar πHat

lemma pcsWorstCase_def (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) :
    pcsWorstCase P πStar πHat = Finset.univ.inf' Finset.univ_nonempty (pcsContext P πStar πHat) :=
  rfl

lemma pfsWorstCase_def (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) :
    pfsWorstCase P πStar πHat = 1 - pcsWorstCase P πStar πHat := rfl

lemma pfsWorstCase_eq_sup' (P : Measure Ω) (πStar : C → K) (πHat : Ω → C → K) :
    pfsWorstCase P πStar πHat =
      Finset.univ.sup' Finset.univ_nonempty (pfsContext P πStar πHat) := by
  apply le_antisymm
  · rw [pfsWorstCase_def, pcsWorstCase_def, sub_le_iff_le_add]
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pcsContext P πStar πHat)
    have hge := Finset.le_sup' (pfsContext P πStar πHat) (Finset.mem_univ c₀)
    rw [pfsContext_def, ← hc₀] at hge; linarith
  · refine Finset.sup'_le _ _ fun c _ ↦ ?_
    rw [pfsContext_def, pfsWorstCase_def, pcsWorstCase_def]
    linarith [Finset.inf'_le (pcsContext P πStar πHat) (Finset.mem_univ c)]

lemma pfsExpected_le_pfsWorstCase (P : Measure Ω) {w : C → ℝ} (hw0 : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c : C, w c = 1) (πStar : C → K) (πHat : Ω → C → K) :
    pfsExpected P w πStar πHat ≤ pfsWorstCase P πStar πHat := by
  rw [pfsExpected_eq_sum P hw1, pfsWorstCase_eq_sup']
  calc ∑ c : C, w c * pfsContext P πStar πHat c
      ≤ ∑ c : C, w c * Finset.univ.sup' Finset.univ_nonempty (pfsContext P πStar πHat) :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ c)) (hw0 c)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

lemma inf'_mul_pfsWorstCase_le_pfsExpected (P : Measure Ω) [IsProbabilityMeasure P]
    {w : C → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c : C, w c = 1)
    (πStar : C → K) (πHat : Ω → C → K) :
    Finset.univ.inf' Finset.univ_nonempty w * pfsWorstCase P πStar πHat ≤
      pfsExpected P w πStar πHat := by
  rw [pfsExpected_eq_sum P hw1, pfsWorstCase_eq_sup']
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (pfsContext P πStar πHat)
  rw [hc₀]
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ c₀))
      (pfsContext_nonneg P πStar πHat c₀)).trans
    (Finset.single_le_sum (fun c _ ↦ mul_nonneg (hw0 c) (pfsContext_nonneg P πStar πHat c))
      (Finset.mem_univ c₀))

end AggregatedObjectives

section SandwichBounds

variable [Fintype K] [Nonempty K] [LinearOrder K]

lemma measureReal_lt_le_pfsContext (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → K → C → ℝ}
    {πStar : C → K} {c : C} {k : K}
    (hm : MeasurableSet {ω | predictedBest (μ ω) c = πStar c}) :
    P.real {ω | μ ω (πStar c) c < μ ω k c} ≤
      pfsContext P πStar (fun ω ↦ predictedBest (μ ω)) c := by
  rw [pfsContext_eq_measureReal_compl P hm]
  exact measureReal_mono fun ω hω heq ↦ hω.not_ge (heq ▸ le_predictedBest (μ ω) c k)

lemma pfsContext_le_sum_erase (P : Measure Ω) [IsProbabilityMeasure P] {μ : Ω → K → C → ℝ}
    {πStar : C → K} {c : C} (hm : MeasurableSet {ω | predictedBest (μ ω) c = πStar c}) :
    pfsContext P πStar (fun ω ↦ predictedBest (μ ω)) c ≤
      ∑ k ∈ Finset.univ.erase (πStar c), P.real {ω | μ ω (πStar c) c ≤ μ ω k c} := by
  rw [pfsContext_eq_measureReal_compl P hm]
  have hsub : {ω | predictedBest (μ ω) c ≠ πStar c} ⊆
      ⋃ k ∈ Finset.univ.erase (πStar c), {ω | μ ω (πStar c) c ≤ μ ω k c} := fun ω hne ↦
    Set.mem_iUnion₂.mpr ⟨predictedBest (μ ω) c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      le_predictedBest (μ ω) c (πStar c)⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)

end SandwichBounds

section NontrivialSandwichBounds

variable [Fintype K] [LinearOrder K] [Nontrivial K]

lemma pfsContext_le_card_sub_one_mul_sup' (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Ω → K → C → ℝ} {πStar : C → K} {c : C}
    (hm : MeasurableSet {ω | predictedBest (μ ω) c = πStar c}) :
    pfsContext P πStar (fun ω ↦ predictedBest (μ ω)) c ≤
      ((Fintype.card K : ℝ) - 1) *
        (Finset.univ.erase (πStar c)).sup'
          ⟨(exists_ne (πStar c)).choose,
            Finset.mem_erase.mpr ⟨(exists_ne (πStar c)).choose_spec, Finset.mem_univ _⟩⟩
          (fun k ↦ P.real {ω | μ ω (πStar c) c ≤ μ ω k c}) := by
  have hne : (Finset.univ.erase (πStar c)).Nonempty :=
    ⟨(exists_ne (πStar c)).choose,
      Finset.mem_erase.mpr ⟨(exists_ne (πStar c)).choose_spec, Finset.mem_univ _⟩⟩
  refine (pfsContext_le_sum_erase P hm).trans ?_
  calc ∑ k ∈ Finset.univ.erase (πStar c), P.real {ω | μ ω (πStar c) c ≤ μ ω k c}
      ≤ ∑ _k ∈ Finset.univ.erase (πStar c),
          (Finset.univ.erase (πStar c)).sup' hne
            (fun k ↦ P.real {ω | μ ω (πStar c) c ≤ μ ω k c}) :=
        Finset.sum_le_sum fun k hk ↦
          Finset.le_sup' (fun k' ↦ P.real {ω | μ ω (πStar c) c ≤ μ ω k' c}) hk
    _ = ((Fintype.card K : ℝ) - 1) * _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end NontrivialSandwichBounds

/-- Contextual Jensen inequality: `max_k ∑ c, w c * F k c ≤ ∑ c, w c * max_k F k c`. -/
theorem sup'_sum_mul_le_sum_mul_sup' {K C : Type*} [Fintype K] [Nonempty K] [Fintype C]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (F : K → C → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ ∑ c : C, w c * F k c) ≤
      ∑ c : C, w c * Finset.univ.sup' Finset.univ_nonempty (fun k : K ↦ F k c) :=
  Finset.sup'_le _ _ fun k _ ↦ Finset.sum_le_sum fun c _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k' ↦ F k' c) (Finset.mem_univ k)) (hw c)

end ContextualObjectives

end ProblemFormulation

/-! ### 2. Canonical Gaussian Observation Space and Strong Law -/

section CanonicalObsSpace

/-- Canonical countable reward-table observation space `ℕ → (K × C → ℝ)`. -/
abbrev ObsSpace (K C : Type*) := ℕ → (K × C → ℝ)

section SampleStats

variable {K C : Type*}

/-- Sum of the first `N k c` observations drawn from pair `(k, c)` along sample path `ω`. -/
def sampleSum (ω : ObsSpace K C) (N : K → C → ℕ) (k : K) (c : C) : ℝ :=
  ∑ m ∈ Finset.range (N k c), ω m (k, c)

/-- Empirical average of the first `N k c` observations drawn from pair `(k, c)` (`0` at `0`). -/
def sampleMean (ω : ObsSpace K C) (N : K → C → ℕ) (k : K) (c : C) : ℝ :=
  sampleSum ω N k c / (N k c : ℝ)

lemma sampleSum_def (ω : ObsSpace K C) (N : K → C → ℕ) (k : K) (c : C) :
    sampleSum ω N k c = ∑ m ∈ Finset.range (N k c), ω m (k, c) := rfl

lemma sampleMean_def (ω : ObsSpace K C) (N : K → C → ℕ) (k : K) (c : C) :
    sampleMean ω N k c = sampleSum ω N k c / (N k c : ℝ) := rfl

@[simp, grind =] lemma sampleSum_zero (ω : ObsSpace K C) (k : K) (c : C) :
    sampleSum ω 0 k c = 0 := by simp [sampleSum_def]

@[simp, grind =] lemma sampleMean_zero (ω : ObsSpace K C) (k : K) (c : C) :
    sampleMean ω 0 k c = 0 := by simp [sampleMean_def]

/-- Full-measure strong-law event on `ObsSpace K C` along which every arm-context sample mean
converges to `F k c`. -/
def sllnEvent (F : K → C → ℝ) : Set (ObsSpace K C) :=
  {ω | ∀ k c, Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ))
    atTop (𝓝 (F k c))}

lemma sllnEvent_def (F : K → C → ℝ) :
    sllnEvent F = {ω | ∀ k c, Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ))
      atTop (𝓝 (F k c))} := rfl

lemma measurableSet_sllnEvent [Finite K] [Finite C] (F : K → C → ℝ) :
    MeasurableSet (sllnEvent F) := by
  have heq : sllnEvent F = ⋂ p : K × C,
      {ω : ObsSpace K C | Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, ω j (p.1, p.2)) / (m : ℝ))
        atTop (𝓝 (F p.1 p.2))} := by ext ω; simp [sllnEvent_def]
  rw [heq]
  exact MeasurableSet.iInter fun p ↦ MeasureTheory.measurableSet_tendsto_fun
    (fun m ↦ by fun_prop) measurable_const

lemma tendsto_sampleMean_of_mem_sllnEvent {F : K → C → ℝ} {ω : ObsSpace K C}
    (hω : ω ∈ sllnEvent F) {N : ℕ → K → C → ℕ} {k : K} {c : C}
    (hN : Tendsto (fun n ↦ N n k c) atTop atTop) :
    Tendsto (fun n ↦ sampleMean ω (N n) k c) atTop (𝓝 (F k c)) := (hω k c).comp hN

lemma exists_bound_sampleMean_of_mem_sllnEvent {F : K → C → ℝ} {ω : ObsSpace K C}
    (hω : ω ∈ sllnEvent F) (k : K) (c : C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
      |if m = 0 then F k c else (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ)| ≤ B := by
  let g : ℕ → ℝ := fun m ↦ if m = 0 then F k c else (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ)
  have hlim : Tendsto g atTop (𝓝 (F k c)) :=
    (hω k c).congr' (by filter_upwards [eventually_ne_atTop 0] with m hm; simp [g, hm])
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let B₀ := ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun m ↦ |g m|)
  refine ⟨max B₀ (|F k c| + 1), le_trans (by positivity) (le_max_right _ _), fun m ↦ ?_⟩
  by_cases hm : m ≤ M
  · exact (Finset.le_sup' (fun m' ↦ |g m'|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_left _ _)
  · have hdist : |g m - F k c| < 1 := by simpa [Real.dist_eq] using hM m (Nat.le_of_not_ge hm)
    calc |g m| = |(g m - F k c) + F k c| := by ring_nf
      _ ≤ |g m - F k c| + |F k c| := abs_add_le _ _
      _ ≤ 1 + |F k c| := add_le_add hdist.le le_rfl
      _ ≤ max B₀ (|F k c| + 1) := by rw [add_comm]; exact le_max_right _ _

end SampleStats

section ObsMeasure

variable {K C : Type*} [Fintype K] [Fintype C]

/-- Single-step independent Gaussian product law across `(k, c) : K × C`. -/
def stepObsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    Measure (K × C → ℝ) :=
  Measure.pi fun p : K × C ↦ gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩

lemma stepObsMeasure_def (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    stepObsMeasure F σSq hσ =
      Measure.pi fun p : K × C ↦ gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩ := rfl

/-- Probability measure instance for single-step observation measure `stepObsMeasure`. -/
instance instIsProbabilityMeasureStepObsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ)
    (hσ : ∀ k c, 0 < σSq k c) : IsProbabilityMeasure (stepObsMeasure F σSq hσ) := by
  let _ : ∀ p : K × C,
      IsProbabilityMeasure (gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩) :=
    fun p ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  rw [stepObsMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _

/-- Canonical probability measure on `ObsSpace K C` with independent Gaussian coordinates. -/
def obsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    Measure (ObsSpace K C) :=
  Measure.infinitePi fun _ : ℕ ↦ stepObsMeasure F σSq hσ

lemma obsMeasure_def (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    obsMeasure F σSq hσ = Measure.infinitePi fun _ : ℕ ↦ stepObsMeasure F σSq hσ := rfl

/-- Probability measure instance for product observation measure `obsMeasure`. -/
instance instIsProbabilityMeasureObsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ)
    (hσ : ∀ k c, 0 < σSq k c) : IsProbabilityMeasure (obsMeasure F σSq hσ) := by
  rw [obsMeasure_def]; infer_instance

/-- Marginal Gaussian law of each coordinate `ω m (k, c)` under `obsMeasure`. -/
theorem hasLaw_coord_obsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c)
    (m : ℕ) (k : K) (c : C) :
    HasLaw (fun ω : ObsSpace K C ↦ ω m (k, c))
      (gaussianReal (F k c) ⟨σSq k c, (hσ k c).le⟩) (obsMeasure F σSq hσ) := by
  let _ : ∀ p : K × C,
      IsProbabilityMeasure (gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩) :=
    fun p ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  exact ((measurePreserving_eval
    (fun p : K × C ↦ gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩)
    (k, c)).hasLaw).comp
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepObsMeasure F σSq hσ) m).hasLaw)

/-- Mutual independence of all coordinate observations `ω m (k, c)` under `obsMeasure`. -/
theorem iIndepFun_obsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ) (hσ : ∀ k c, 0 < σSq k c) :
    iIndepFun (fun (p : ℕ × K × C) (ω : ObsSpace K C) ↦ ω p.1 (p.2.1, p.2.2))
      (obsMeasure F σSq hσ) := by
  classical
  let _ : ∀ p : K × C,
      IsProbabilityMeasure (gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩) :=
    fun p ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  let P := obsMeasure F σSq hσ
  let μstep := stepObsMeasure F σSq hσ
  have hm_ind : iIndepFun (fun (m : ℕ) (ω : ObsSpace K C) ↦ ω m) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μstep
  have h_kc_ind : iIndepFun (fun (kc : K × C) (x : K × C → ℝ) ↦ x kc) μstep :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  let ms := s.image Prod.fst
  let slice (m : ℕ) : Finset (K × C) := (s.filter (fun p ↦ p.1 = m)).image Prod.snd
  let Bm (m : ℕ) : Set (K × C → ℝ) :=
    ⋂ kc ∈ slice m, (fun x : K × C → ℝ ↦ x kc) ⁻¹' (A (m, kc))
  have hslice_mem (m : ℕ) (kc : K × C) (hkc : kc ∈ slice m) : (m, kc) ∈ s := by
    rcases Finset.mem_image.mp hkc with ⟨⟨m', kc'⟩, hm', rfl⟩
    rw [Finset.mem_filter] at hm'; exact hm'.2 ▸ hm'.1
  have hBm_meas (m : ℕ) : MeasurableSet (Bm m) :=
    MeasurableSet.biInter (Finset.countable_toSet _) fun kc hkc ↦
      (hA (m, kc) (hslice_mem m kc hkc)).preimage (measurable_pi_apply kc)
  have hinter_eq : (⋂ p ∈ s, (fun ω : ObsSpace K C ↦ ω p.1 (p.2.1, p.2.2)) ⁻¹' A p) =
      ⋂ m ∈ ms, (fun ω : ObsSpace K C ↦ ω m) ⁻¹' Bm m := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Bm]
    exact ⟨fun h m _ kc hkc ↦ h (m, kc) (hslice_mem m kc hkc),
      fun h ⟨m, k, c⟩ hmem ↦ h m (Finset.mem_image.mpr ⟨(m, k, c), hmem, rfl⟩) (k, c)
        (Finset.mem_image.mpr ⟨(m, k, c), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)⟩
  have hcoord (m : ℕ) (kc : K × C) (hs : (m, kc) ∈ s) :
      P ((fun ω : ObsSpace K C ↦ ω m) ⁻¹' ((fun x : K × C → ℝ ↦ x kc) ⁻¹' A (m, kc))) =
        μstep ((fun x : K × C → ℝ ↦ x kc) ⁻¹' A (m, kc)) := by
    change (Measure.infinitePi fun _ : ℕ ↦ μstep)
        ((Function.eval m) ⁻¹' ((fun x : K × C → ℝ ↦ x kc) ⁻¹' A (m, kc))) = _
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μstep) m).measure_preimage
      ((hA (m, kc) hs).preimage (measurable_pi_apply kc)).nullMeasurableSet]
  rw [hinter_eq, hm_ind.measure_inter_preimage_eq_mul ms (fun m _ ↦ hBm_meas m)]
  have hstep_eq (m : ℕ) : P ((fun ω : ObsSpace K C ↦ ω m) ⁻¹' Bm m) =
      ∏ kc ∈ slice m, P ((fun ω : ObsSpace K C ↦ ω m (kc.1, kc.2)) ⁻¹' A (m, kc)) := by
    change (Measure.infinitePi fun _ : ℕ ↦ μstep) ((Function.eval m) ⁻¹' Bm m) = _
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μstep) m).measure_preimage
        (hBm_meas m).nullMeasurableSet,
      h_kc_ind.measure_inter_preimage_eq_mul (slice m)
        (fun kc hkc ↦ hA (m, kc) (hslice_mem m kc hkc))]
    exact Finset.prod_congr rfl fun kc hkc ↦ (hcoord m kc (hslice_mem m kc hkc)).symm
  simp_rw [hstep_eq]
  trans ∏ p ∈ ms.sigma slice, P ((fun ω : ObsSpace K C ↦ ω p.1 (p.2.1, p.2.2)) ⁻¹' A (p.1, p.2))
  · exact (Finset.prod_sigma ms slice
      (fun p ↦ P ((fun ω : ObsSpace K C ↦ ω p.1 (p.2.1, p.2.2)) ⁻¹' A (p.1, p.2)))).symm
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; exact hslice_mem p.1 p.2 (Finset.mem_sigma.mp hp).2
  · intro p₁ _ p₂ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Sigma.ext h1 (heq_of_eq h2)
  · intro p hmem
    exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨p, hmem, rfl⟩,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩⟩, rfl⟩
  · intro p _; rfl

/-- Strong law of large numbers for empirical sample means across `(k, c)` under `obsMeasure`. -/
theorem ae_tendsto_sampleMean_obsMeasure (F : K → C → ℝ) (σSq : K → C → ℝ)
    (hσ : ∀ k c, 0 < σSq k c) :
    ∀ᵐ ω ∂obsMeasure F σSq hσ, ∀ k c,
      Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, ω j (k, c)) / (m : ℝ))
        atTop (𝓝 (F k c)) := by
  have hsingle : ∀ p : K × C, ∀ᵐ ω ∂obsMeasure F σSq hσ,
      Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range m, ω j p) / (m : ℝ)) atTop (𝓝 (F p.1 p.2)) := by
    intro ⟨k, c⟩
    let _ : ∀ q : K × C,
        IsProbabilityMeasure (gaussianReal (F q.1 q.2) ⟨σSq q.1 q.2, (hσ q.1 q.2).le⟩) :=
      fun q ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    let _ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal (F k c) ⟨σSq k c, (hσ k c).le⟩
    let f : (K × C → ℝ) → ℝ := fun x ↦ x (k, c)
    have hmp : MeasurePreserving f (stepObsMeasure F σSq hσ)
        (gaussianReal (F k c) ⟨σSq k c, (hσ k c).le⟩) :=
      measurePreserving_eval
        (fun p : K × C ↦ gaussianReal (F p.1 p.2) ⟨σSq p.1 p.2, (hσ p.1 p.2).le⟩) (k, c)
    have hint : Integrable f (stepObsMeasure F σSq hσ) :=
      (hmp.integrable_comp stronglyMeasurable_id.aestronglyMeasurable).2
        ((memLp_id_gaussianReal 1).integrable le_rfl)
    have hmean : ∫ x, f x ∂stepObsMeasure F σSq hσ = F k c := by
      have him : ∫ y : ℝ, y ∂Measure.map f (stepObsMeasure F σSq hσ) =
          ∫ x, f x ∂stepObsMeasure F σSq hσ :=
        integral_map (measurable_pi_apply (k, c)).aemeasurable aestronglyMeasurable_id
      have h_id : ∫ y : ℝ, y ∂gaussianReal (F k c) ⟨σSq k c, (hσ k c).le⟩ = F k c :=
        integral_id_gaussianReal
      rw [← him, hmp.map_eq, h_id]
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi (stepObsMeasure F σSq hσ) hint
    rw [hmean] at hsl
    exact hsl.mono fun ω hω ↦ hω.congr fun m ↦ by simp [f, smul_eq_mul, div_eq_inv_mul]
  rw [← ae_all_iff] at hsingle
  exact hsingle.mono fun ω hω k c ↦ hω (k, c)

/-- Complement of the simultaneous strong-law event `sllnEvent F` has `obsMeasure` zero. -/
theorem obsMeasure_compl_sllnEvent_eq_zero (F : K → C → ℝ) (σSq : K → C → ℝ)
    (hσ : ∀ k c, 0 < σSq k c) : obsMeasure F σSq hσ (sllnEvent F)ᶜ = 0 :=
  ae_iff.mp (ae_tendsto_sampleMean_obsMeasure F σSq hσ)

end ObsMeasure

end CanonicalObsSpace

/-! ### 3. Gaussian Linear Combinations -/

section GaussianLinearComb

/-- An affine linear combination of mutually independent real Gaussian random variables is
Gaussian with exact mean and variance. -/
theorem hasLaw_const_add_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (a : ℝ) (w : ι → ℝ) :
    HasLaw (fun ω ↦ a + ∑ i : ι, w i * X i ω)
      (gaussianReal (a + ∑ i : ι, w i * m i)
        ⟨∑ i : ι, w i ^ 2 * (v i : ℝ),
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (v i).2⟩) P := by
  classical
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ w i * X i ω
  have hYlaw (i : ι) : HasLaw (Y i)
      (gaussianReal (w i * m i) (⟨w i ^ 2, sq_nonneg (w i)⟩ * v i)) P :=
    gaussianReal_const_mul (hlaw i) (w i)
  have hYind : iIndepFun Y P := hind.comp (fun i x ↦ w i * x) (fun i ↦ measurable_const_mul (w i))
  have hsum : ∀ s : Finset ι,
      HasLaw (fun ω ↦ ∑ i ∈ s, Y i ω)
        (gaussianReal (∑ i ∈ s, w i * m i)
          ⟨∑ i ∈ s, w i ^ 2 * (v i : ℝ),
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (v i).2⟩) P := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨aemeasurable_const, ?_⟩
      rw [Measure.map_const, measure_univ, one_smul]
      exact (gaussianReal_zero_var (μ := (0 : ℝ))).symm.trans (by congr 1)
    | @insert i s hi ih =>
      have hind_rev : IndepFun (Y i) (fun ω ↦ ∑ j ∈ s, Y j ω) P := by
        convert (hYind.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hYlaw j).aemeasurable) hi).symm
          using 1
        ext ω; simp
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_rev (hYlaw i) ih
      have hfun : (fun ω ↦ ∑ j ∈ insert i s, Y j ω) = Y i + fun ω ↦ ∑ j ∈ s, Y j ω := by
        ext ω; simp [Finset.sum_insert hi]
      refine ⟨hfun ▸ (hYlaw i).aemeasurable.add ih.aemeasurable, ?_⟩
      rw [hfun, hmap]; congr 1
      · rw [Finset.sum_insert hi]
      · exact Subtype.ext (Finset.sum_insert (f := fun j ↦ w j ^ 2 * (v j : ℝ)) hi).symm
  simpa [Y, add_comm a] using gaussianReal_const_add (hsum Finset.univ) a

end GaussianLinearComb

/-! ### 4. Covariance Kernels and Precision-Form GP Posterior -/

section KernelsAndGP

section Kernels

/-- Coordinate-wise length-scale weighted squared Euclidean distance between context vectors. -/
def scaledSqDist {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) : ℝ :=
  ∑ i : Fin d, θScale i * (ctxVec c i - ctxVec c' i) ^ 2

/-- Coordinate-wise length-scale weighted Euclidean distance between context vectors. -/
def scaledDist {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) : ℝ :=
  Real.sqrt (scaledSqDist θScale ctxVec c c')

/-- Squared-exponential covariance kernel matrix `θ₀ * exp(-scaledSqDist / 2)` on `C`. -/
def sqExpKernel {d : ℕ} {C : Type*} (θ₀ : ℝ) (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) : Matrix C C ℝ :=
  Matrix.of fun c c' ↦ θ₀ * Real.exp (-(1 / 2 : ℝ) * scaledSqDist θScale ctxVec c c')

/-- Matérn `5/2` covariance kernel matrix `θ₀ * (1 + √5 r + (5/3) r^2) * exp(-√5 r)` on `C`. -/
def maternFiveHalvesKernel {d : ℕ} {C : Type*} (θ₀ : ℝ) (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) : Matrix C C ℝ :=
  Matrix.of fun c c' ↦
    let r := scaledDist θScale ctxVec c c'
    θ₀ * (1 + Real.sqrt 5 * r + (5 / 3 : ℝ) * r ^ 2) * Real.exp (-Real.sqrt 5 * r)

@[simp, grind =] lemma sqExpKernel_apply {d : ℕ} {C : Type*} (θ₀ : ℝ) (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) :
    sqExpKernel θ₀ θScale ctxVec c c' =
      θ₀ * Real.exp (-(1 / 2 : ℝ) * scaledSqDist θScale ctxVec c c') := rfl

@[simp, grind =] lemma maternFiveHalvesKernel_apply {d : ℕ} {C : Type*} (θ₀ : ℝ)
    (θScale : Fin d → ℝ) (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) :
    maternFiveHalvesKernel θ₀ θScale ctxVec c c' =
      let r := scaledDist θScale ctxVec c c'
      θ₀ * (1 + Real.sqrt 5 * r + (5 / 3 : ℝ) * r ^ 2) * Real.exp (-Real.sqrt 5 * r) := rfl

@[simp] lemma scaledSqDist_self {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c : C) :
    scaledSqDist θScale ctxVec c c = 0 := by simp [scaledSqDist]

@[simp] lemma scaledDist_self {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c : C) :
    scaledDist θScale ctxVec c c = 0 := by simp [scaledDist]

lemma scaledSqDist_comm {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) :
    scaledSqDist θScale ctxVec c c' = scaledSqDist θScale ctxVec c' c :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

lemma scaledDist_comm {d : ℕ} {C : Type*} (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) (c c' : C) :
    scaledDist θScale ctxVec c c' = scaledDist θScale ctxVec c' c := by
  simp [scaledDist, scaledSqDist_comm]

lemma scaledSqDist_pos {d : ℕ} {C : Type*} {θScale : Fin d → ℝ}
    (hθ : ∀ i, 0 < θScale i) {ctxVec : C → EuclideanSpace ℝ (Fin d)}
    {c c' : C} (hne : ctxVec c ≠ ctxVec c') : 0 < scaledSqDist θScale ctxVec c c' := by
  have hne' : ∃ i : Fin d, ctxVec c i ≠ ctxVec c' i := by
    by_contra h; push Not at h; exact hne (PiLp.ext h)
  obtain ⟨i₀, hi₀⟩ := hne'
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hθ i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hθ i₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))⟩

lemma isSymm_sqExpKernel {d : ℕ} {C : Type*} (θ₀ : ℝ) (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) : (sqExpKernel θ₀ θScale ctxVec).IsSymm := by
  ext c c'; simp [sqExpKernel_apply, scaledSqDist_comm]

lemma isSymm_maternFiveHalvesKernel {d : ℕ} {C : Type*} (θ₀ : ℝ) (θScale : Fin d → ℝ)
    (ctxVec : C → EuclideanSpace ℝ (Fin d)) :
    (maternFiveHalvesKernel θ₀ θScale ctxVec).IsSymm := by
  ext c c'; simp [maternFiveHalvesKernel_apply, scaledDist_comm]

private lemma posDef_fin_two_of_offdiag {M : Matrix (Fin 2) (Fin 2) ℝ} {θ₀ ρ : ℝ}
    (hθ₀ : 0 < θ₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h00 : M 0 0 = θ₀) (h11 : M 1 1 = θ₀) (h01 : M 0 1 = θ₀ * ρ) (h10 : M 1 0 = θ₀ * ρ) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, h10]) fun x hx ↦ ?_
  have hxne : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
    by_contra hle
    have hle' : (x 0) ^ 2 + (x 1) ^ 2 ≤ 0 := not_lt.mp hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    exact hx (funext fun i ↦ by fin_cases i <;> [exact hx0; exact hx1])
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      θ₀ * ((1 - ρ) * ((x 0) ^ 2 + (x 1) ^ 2) + ρ * (x 0 + x 1) ^ 2) := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h00, h11, h01, h10]; ring
  rw [hquad]
  have h1 : 0 < (1 - ρ) * ((x 0) ^ 2 + (x 1) ^ 2) := mul_pos (sub_pos.mpr hρ1) hxne
  have h2 : 0 ≤ ρ * (x 0 + x 1) ^ 2 := mul_nonneg hρ0.le (sq_nonneg _)
  nlinarith

/-- Strict positive definiteness of the two-context squared-exponential covariance matrix. -/
theorem posDef_sqExpKernel_fin_two {d : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {θScale : Fin d → ℝ}
    (hθ : ∀ i, 0 < θScale i) {ctxVec : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hne : ctxVec 0 ≠ ctxVec 1) : (sqExpKernel θ₀ θScale ctxVec).PosDef := by
  have hd : 0 < scaledSqDist θScale ctxVec 0 1 := scaledSqDist_pos hθ hne
  exact posDef_fin_two_of_offdiag hθ₀ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))
    (by simp [sqExpKernel_apply]) (by simp [sqExpKernel_apply])
    rfl (by simp [sqExpKernel_apply, scaledSqDist_comm])

/-- Strict positive definiteness of the two-context Matérn `5/2` covariance matrix. -/
theorem posDef_maternFiveHalvesKernel_fin_two {d : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {θScale : Fin d → ℝ} (hθ : ∀ i, 0 < θScale i) {ctxVec : Fin 2 → EuclideanSpace ℝ (Fin d)}
    (hne : ctxVec 0 ≠ ctxVec 1) : (maternFiveHalvesKernel θ₀ θScale ctxVec).PosDef := by
  let r := scaledDist θScale ctxVec 0 1
  have hr : 0 < r := Real.sqrt_pos.mpr (scaledSqDist_pos hθ hne)
  let u := Real.sqrt 5 * r
  have hu : 0 < u := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr
  have hexp_gt : 1 + u + u ^ 2 / 3 < Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith [sq_pos_of_pos hu]
  have hu2 : u ^ 2 / 3 = (5 / 3 : ℝ) * r ^ 2 := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  let ρ := (1 + Real.sqrt 5 * r + (5 / 3 : ℝ) * r ^ 2) * Real.exp (-Real.sqrt 5 * r)
  have hρ1 : ρ < 1 := by
    dsimp [ρ]; rw [show -Real.sqrt 5 * r = -u by dsimp [u]; ring, Real.exp_neg,
      mul_inv_lt_iff₀ (Real.exp_pos u), one_mul]
    simpa [u, hu2] using hexp_gt
  exact posDef_fin_two_of_offdiag hθ₀ (by dsimp [ρ]; positivity) hρ1
    (by simp [maternFiveHalvesKernel_apply]) (by simp [maternFiveHalvesKernel_apply])
    (by simp only [maternFiveHalvesKernel_apply, ρ, r]; ring)
    (by simp only [maternFiveHalvesKernel_apply, scaledDist_comm, ρ, r]; ring)

end Kernels

section PrecisionPosterior

variable {K C : Type*} [Fintype C] [DecidableEq C]

/-- Precision-form GP posterior precision matrix `(cov₀ k)⁻¹ + diag(N / σSq k)`. -/
def posteriorPrecision (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) :
    Matrix C C ℝ := (cov₀ k)⁻¹ + Matrix.diagonal fun c ↦ (N c : ℝ) / σSq k c

/-- Precision-form GP posterior covariance matrix `(posteriorPrecision cov₀ σSq k N)⁻¹`. -/
def posteriorCov (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) :
    Matrix C C ℝ := (posteriorPrecision cov₀ σSq k N)⁻¹

/-- Posterior predictive variance `posteriorCov cov₀ σSq k N c c` at `(k, c)`. -/
def posteriorVar (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) : ℝ :=
  posteriorCov cov₀ σSq k N c c

/-- Precision-form GP posterior mean vector. -/
def posteriorMean (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ)
    (k : K) (N : C → ℕ) (S : C → ℝ) : C → ℝ :=
  fun c ↦ μ₀ k c +
    (posteriorCov cov₀ σSq k N *ᵥ fun c' ↦ (S c' - (N c' : ℝ) * μ₀ k c') / σSq k c') c

lemma posteriorPrecision_def (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) :
    posteriorPrecision cov₀ σSq k N =
      (cov₀ k)⁻¹ + Matrix.diagonal fun c ↦ (N c : ℝ) / σSq k c := rfl

lemma posteriorCov_def (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) :
    posteriorCov cov₀ σSq k N = (posteriorPrecision cov₀ σSq k N)⁻¹ := rfl

lemma posteriorVar_def (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) :
    posteriorVar cov₀ σSq k N c = posteriorCov cov₀ σSq k N c c := rfl

lemma posteriorMean_def (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ)
    (k : K) (N : C → ℕ) (S : C → ℝ) :
    posteriorMean μ₀ cov₀ σSq k N S = fun c ↦ μ₀ k c +
      (posteriorCov cov₀ σSq k N *ᵥ fun c' ↦ (S c' - (N c' : ℝ) * μ₀ k c') / σSq k c') c := rfl

@[simp, grind =] lemma posteriorCov_zero {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) : posteriorCov cov₀ σSq k 0 = cov₀ k := by
  let _ := hcov.isUnit.invertible; simp [posteriorCov_def, posteriorPrecision_def]

@[simp, grind =] lemma posteriorVar_zero {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (c : C) : posteriorVar cov₀ σSq k 0 c = cov₀ k c c := by
  simp [posteriorVar_def, posteriorCov_zero hcov]

@[simp, grind =] lemma posteriorMean_zero (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ)
    (σSq : K → C → ℝ) (k : K) : posteriorMean μ₀ cov₀ σSq k 0 0 = μ₀ k := by
  ext c; simp only [posteriorMean_def, Pi.zero_apply, Nat.cast_zero, zero_mul, sub_zero, zero_div]
  rw [show (fun _ : C ↦ (0 : ℝ)) = 0 from rfl, mulVec_zero, Pi.zero_apply, add_zero]

lemma posDef_posteriorPrecision {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    (posteriorPrecision cov₀ σSq k N).PosDef :=
  hcov.inv.add_posSemidef (PosSemidef.diagonal fun c ↦ div_nonneg (Nat.cast_nonneg _) (hσ c).le)

lemma posDef_posteriorCov {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    (posteriorCov cov₀ σSq k N).PosDef := (posDef_posteriorPrecision hcov hσ N).inv

lemma isSymm_posteriorCov {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    (posteriorCov cov₀ σSq k N).IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_posteriorCov hcov hσ N).isHermitian

lemma posteriorVar_pos {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c : C) :
    0 < posteriorVar cov₀ σSq k N c := (posDef_posteriorCov hcov hσ N).diag_pos

lemma posteriorCov_mul_posteriorPrecision {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    posteriorCov cov₀ σSq k N * posteriorPrecision cov₀ σSq k N = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_posteriorPrecision hcov hσ N).det_pos.ne')

lemma posteriorPrecision_mul_posteriorCov {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    posteriorPrecision cov₀ σSq k N * posteriorCov cov₀ σSq k N = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_posteriorPrecision hcov hσ N).det_pos.ne')

/-- Precision-inverse normal-equations representation of the GP posterior mean `posteriorMean`. -/
theorem posteriorMean_eq_inv_mulVec {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S : C → ℝ) :
    posteriorMean μ₀ cov₀ σSq k N S =
      posteriorCov cov₀ σSq k N *ᵥ ((cov₀ k)⁻¹ *ᵥ μ₀ k + fun c ↦ S c / σSq k c) := by
  have h1 : μ₀ k = posteriorCov cov₀ σSq k N *ᵥ (posteriorPrecision cov₀ σSq k N *ᵥ μ₀ k) := by
    rw [mulVec_mulVec, posteriorCov_mul_posteriorPrecision hcov hσ N, one_mulVec]
  rw [posteriorMean_def]
  change μ₀ k + posteriorCov cov₀ σSq k N *ᵥ (fun c' ↦ (S c' - (N c' : ℝ) * μ₀ k c') / σSq k c') =
    _
  conv_lhs => arg 1; rw [h1]
  rw [← mulVec_add]; congr 1; ext c'
  simp only [Pi.add_apply, posteriorPrecision_def, add_mulVec, mulVec_diagonal]; ring

/-- Residual form `yBar + posteriorCov *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - yBar))` for `posteriorMean`. -/
theorem posteriorMean_eq_add_residual {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S yBar : C → ℝ)
    (hy : ∀ c, (N c : ℝ) * yBar c = S c) :
    posteriorMean μ₀ cov₀ σSq k N S =
      yBar + posteriorCov cov₀ σSq k N *ᵥ ((cov₀ k)⁻¹ *ᵥ (μ₀ k - yBar)) := by
  rw [posteriorMean_eq_inv_mulVec hcov hσ N S]
  have hy_eq : yBar = posteriorCov cov₀ σSq k N *ᵥ (posteriorPrecision cov₀ σSq k N *ᵥ yBar) := by
    rw [mulVec_mulVec, posteriorCov_mul_posteriorPrecision hcov hσ N, one_mulVec]
  have hprec_y : posteriorPrecision cov₀ σSq k N *ᵥ yBar =
      (cov₀ k)⁻¹ *ᵥ yBar + fun c ↦ S c / σSq k c := by
    ext c; simp only [posteriorPrecision_def, add_mulVec, mulVec_diagonal, Pi.add_apply]
    rw [div_mul_eq_mul_div, hy c]
  rw [hprec_y] at hy_eq
  conv_rhs => arg 1; rw [hy_eq]
  rw [← mulVec_add]; congr 1; ext c; simp only [Pi.add_apply, mulVec_sub, Pi.sub_apply]; ring

end PrecisionPosterior

section ShermanMorrison

variable {K C : Type*} [Fintype C] [DecidableEq C]

/-- Sherman–Morrison rank-1 update of `posteriorCov` after adding `m` samples at `c₀`. -/
theorem posteriorCov_update {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c₀ : C) (m : ℕ) (c c' : C) :
    posteriorCov cov₀ σSq k (Function.update N c₀ (N c₀ + m)) c c' =
      posteriorCov cov₀ σSq k N c c' -
        (m : ℝ) * posteriorCov cov₀ σSq k N c c₀ * posteriorCov cov₀ σSq k N c₀ c' /
          (σSq k c₀ + (m : ℝ) * posteriorVar cov₀ σSq k N c₀) := by
  let P := posteriorPrecision cov₀ σSq k N
  let covN := posteriorCov cov₀ σSq k N
  let u := (m : ℝ) / σSq k c₀
  have hPunit : IsUnit P.det :=
    isUnit_iff_ne_zero.mpr (posDef_posteriorPrecision hcov hσ N).det_pos.ne'
  have hσ0 : 0 < σSq k c₀ := hσ c₀
  have hcov0 : 0 < covN c₀ c₀ := posteriorVar_pos hcov hσ N c₀
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg m) hσ0.le
  have hden0 : 0 < σSq k c₀ + (m : ℝ) * covN c₀ c₀ := by positivity
  have hden1 : 1 + u * P⁻¹ c₀ c₀ ≠ 0 :=
    ne_of_gt (by change 0 < 1 + u * covN c₀ c₀; positivity)
  have hprec : posteriorPrecision cov₀ σSq k (Function.update N c₀ (N c₀ + m)) =
      P + Matrix.single c₀ c₀ u := by
    ext a b
    simp only [posteriorPrecision_def, P, Matrix.add_apply, diagonal_apply, single_apply,
      Function.update_apply, u]
    by_cases ha : a = c₀ <;> by_cases hb : b = c₀
    · subst ha hb; simp [Nat.cast_add, add_div]; ring
    · subst ha; simp [Ne.symm hb]
    · subst hb; simp [ha, Ne.symm ha]
    · by_cases hab : a = b
      · subst hab; simp [ha, Ne.symm ha]
      · simp [hab, Ne.symm ha, Ne.symm hb]
  change (posteriorPrecision cov₀ σSq k (Function.update N c₀ (N c₀ + m)))⁻¹ c c' = _
  rw [hprec, ProbabilityTheory.inv_add_single_eq hPunit c₀ hden1]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, col_apply, row_apply,
    smul_eq_mul]
  change covN c c' - u / (1 + u * covN c₀ c₀) * (covN c c₀ * covN c₀ c') =
    covN c c' - (m : ℝ) * covN c c₀ * covN c₀ c' / (σSq k c₀ + (m : ℝ) * covN c₀ c₀)
  rw [show u / (1 + u * covN c₀ c₀) * (covN c c₀ * covN c₀ c') =
      (m : ℝ) * covN c c₀ * covN c₀ c' / (σSq k c₀ + (m : ℝ) * covN c₀ c₀) by
    dsimp [u]; field_simp [hσ0.ne', hden0.ne']]

/-- Single-sample Sherman–Morrison rank-1 update of `posteriorCov` at context `c₀`. -/
theorem posteriorCov_update_one {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c₀ c c' : C) :
    posteriorCov cov₀ σSq k (Function.update N c₀ (N c₀ + 1)) c c' =
      posteriorCov cov₀ σSq k N c c' -
        posteriorCov cov₀ σSq k N c c₀ * posteriorCov cov₀ σSq k N c₀ c' /
          (σSq k c₀ + posteriorVar cov₀ σSq k N c₀) := by
  simpa using posteriorCov_update hcov hσ N c₀ 1 c c'

/-- Sherman–Morrison update of `posteriorMean` after `m` samples with sum `ΔS` at `c₀`. -/
theorem posteriorMean_update {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S : C → ℝ)
    (c₀ : C) (m : ℕ) (ΔS : ℝ) (c : C) :
    posteriorMean μ₀ cov₀ σSq k (Function.update N c₀ (N c₀ + m))
        (Function.update S c₀ (S c₀ + ΔS)) c =
      posteriorMean μ₀ cov₀ σSq k N S c +
        (ΔS - (m : ℝ) * posteriorMean μ₀ cov₀ σSq k N S c₀) *
          posteriorCov cov₀ σSq k N c c₀ / (σSq k c₀ + (m : ℝ) * posteriorVar cov₀ σSq k N c₀) := by
  let N' := Function.update N c₀ (N c₀ + m)
  let S' := Function.update S c₀ (S c₀ + ΔS)
  let μ := posteriorMean μ₀ cov₀ σSq k N S
  let μ' := posteriorMean μ₀ cov₀ σSq k N' S'
  let covN := posteriorCov cov₀ σSq k N
  let covN' := posteriorCov cov₀ σSq k N'
  have hσ0 : 0 < σSq k c₀ := hσ c₀
  have hcov0 : 0 < covN c₀ c₀ := posteriorVar_pos hcov hσ N c₀
  have hden0 : 0 < σSq k c₀ + (m : ℝ) * covN c₀ c₀ := by positivity
  have hP'μ' : posteriorPrecision cov₀ σSq k N' *ᵥ μ' =
      (cov₀ k)⁻¹ *ᵥ μ₀ k + fun a ↦ S' a / σSq k a := by
    dsimp [μ']; rw [posteriorMean_eq_inv_mulVec hcov hσ N' S', mulVec_mulVec,
      posteriorPrecision_mul_posteriorCov hcov hσ N', one_mulVec]
  have hPμ : posteriorPrecision cov₀ σSq k N *ᵥ μ =
      (cov₀ k)⁻¹ *ᵥ μ₀ k + fun a ↦ S a / σSq k a := by
    dsimp [μ]; rw [posteriorMean_eq_inv_mulVec hcov hσ N S, mulVec_mulVec,
      posteriorPrecision_mul_posteriorCov hcov hσ N, one_mulVec]
  have hdiff : posteriorPrecision cov₀ σSq k N' *ᵥ (μ' - μ) =
      Pi.single c₀ ((ΔS - (m : ℝ) * μ c₀) / σSq k c₀) := by
    rw [mulVec_sub, hP'μ']; ext a
    have hP'_eq : (posteriorPrecision cov₀ σSq k N' *ᵥ μ) a =
        (posteriorPrecision cov₀ σSq k N *ᵥ μ) a +
          (if a = c₀ then ((m : ℝ) / σSq k c₀) * μ c₀ else 0) := by
      simp only [posteriorPrecision_def, add_mulVec, mulVec_diagonal, Pi.add_apply,
        Function.update_apply, N']
      by_cases ha : a = c₀ <;> [subst ha; simp [ha]]
      simp [Nat.cast_add, add_div]; ring
    rw [Pi.sub_apply, hP'_eq, hPμ]; simp only [Pi.add_apply, Function.update_apply, S',
      Pi.single_apply]
    by_cases ha : a = c₀ <;> [subst ha; simp [ha]]
    simp [add_div]; ring
  have hμ_diff : μ' - μ = covN' *ᵥ Pi.single c₀ ((ΔS - (m : ℝ) * μ c₀) / σSq k c₀) := by
    rw [← hdiff, mulVec_mulVec, posteriorCov_mul_posteriorPrecision hcov hσ N', one_mulVec]
  have hcov'_col : covN' c c₀ = covN c c₀ * σSq k c₀ / (σSq k c₀ + (m : ℝ) * covN c₀ c₀) := by
    change posteriorCov cov₀ σSq k (Function.update N c₀ (N c₀ + m)) c c₀ = _
    rw [posteriorCov_update hcov hσ N c₀ m c c₀]
    change covN c c₀ - (m : ℝ) * covN c c₀ * covN c₀ c₀ / (σSq k c₀ + (m : ℝ) * covN c₀ c₀) = _
    field_simp [hden0.ne']; ring
  have hcoord := congrFun hμ_diff c
  rw [Pi.sub_apply, sub_eq_iff_eq_add'] at hcoord
  change μ' c = _
  rw [hcoord, mulVec_single, Pi.smul_apply, op_smul_eq_mul]
  dsimp only [Matrix.col]
  change μ c + covN' c c₀ * ((ΔS - (m : ℝ) * μ c₀) / σSq k c₀) = _
  rw [hcov'_col, posteriorVar_def]
  dsimp only [μ, covN]
  field_simp [hσ0.ne', hden0.ne']

/-- Sherman–Morrison update of `posteriorMean` written in terms of the batch mean `yBar`. -/
theorem posteriorMean_update_avg {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S : C → ℝ)
    (c₀ : C) (m : ℕ) {ΔS yBar : ℝ} (hy : (m : ℝ) * yBar = ΔS) (c : C) :
    posteriorMean μ₀ cov₀ σSq k (Function.update N c₀ (N c₀ + m))
        (Function.update S c₀ (S c₀ + ΔS)) c =
      posteriorMean μ₀ cov₀ σSq k N S c +
        (m : ℝ) * (yBar - posteriorMean μ₀ cov₀ σSq k N S c₀) *
          posteriorCov cov₀ σSq k N c c₀ / (σSq k c₀ + (m : ℝ) * posteriorVar cov₀ σSq k N c₀) := by
  rw [posteriorMean_update hcov hσ N S c₀ m ΔS c, ← hy]; ring_nf

/-- Single-sample Sherman–Morrison update of `posteriorMean` for observation `y` at `c₀`. -/
theorem posteriorMean_update_one {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S : C → ℝ)
    (c₀ : C) (y : ℝ) (c : C) :
    posteriorMean μ₀ cov₀ σSq k (Function.update N c₀ (N c₀ + 1))
        (Function.update S c₀ (S c₀ + y)) c =
      posteriorMean μ₀ cov₀ σSq k N S c +
        (y - posteriorMean μ₀ cov₀ σSq k N S c₀) *
          posteriorCov cov₀ σSq k N c c₀ / (σSq k c₀ + posteriorVar cov₀ σSq k N c₀) := by
  simpa using posteriorMean_update hcov hσ N S c₀ 1 y c

end ShermanMorrison

section SequentialAndWoodbury

section SeqDefs

variable {K C : Type*}

/-- Single-context Bayesian GP posterior update step incorporating `N c₀` observations with sum
`S c₀` at context `c₀`. -/
def seqUpdateStep (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (S : C → ℝ)
    (state : (C → ℝ) × Matrix C C ℝ) (c₀ : C) : (C → ℝ) × Matrix C C ℝ :=
  let μ := state.1
  let covN := state.2
  let denom := σSq k c₀ + (N c₀ : ℝ) * covN c₀ c₀
  (fun c ↦ μ c + (S c₀ - (N c₀ : ℝ) * μ c₀) * covN c c₀ / denom,
    Matrix.of fun c c' ↦ covN c c' - (N c₀ : ℝ) * covN c c₀ * covN c₀ c' / denom)

/-- Folded context-by-context GP posterior update along an ordered list `l` of contexts. -/
def seqUpdate (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (S : C → ℝ)
    (l : List C) (init : (C → ℝ) × Matrix C C ℝ) : (C → ℝ) × Matrix C C ℝ :=
  l.foldl (seqUpdateStep σSq k N S) init

lemma seqUpdateStep_def (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (S : C → ℝ)
    (state : (C → ℝ) × Matrix C C ℝ) (c₀ : C) :
    seqUpdateStep σSq k N S state c₀ =
      (fun c ↦ state.1 c + (S c₀ - (N c₀ : ℝ) * state.1 c₀) * state.2 c c₀ /
          (σSq k c₀ + (N c₀ : ℝ) * state.2 c₀ c₀),
        Matrix.of fun c c' ↦ state.2 c c' - (N c₀ : ℝ) * state.2 c c₀ * state.2 c₀ c' /
            (σSq k c₀ + (N c₀ : ℝ) * state.2 c₀ c₀)) := rfl

lemma seqUpdate_def (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (S : C → ℝ)
    (l : List C) (init : (C → ℝ) × Matrix C C ℝ) :
    seqUpdate σSq k N S l init = l.foldl (seqUpdateStep σSq k N S) init := rfl

end SeqDefs

variable {K C : Type*} [Fintype C] [DecidableEq C]

private lemma foldl_seqUpdateStep_aux {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c)
    (N : C → ℕ) (S : C → ℝ) (l : List C) (hl : l.Nodup) (N_acc : C → ℕ) (S_acc : C → ℝ)
    (hN_disj : ∀ c ∈ l, N_acc c = 0) (hS_disj : ∀ c ∈ l, S_acc c = 0) :
    l.foldl (seqUpdateStep σSq k N S)
        (posteriorMean μ₀ cov₀ σSq k N_acc S_acc, posteriorCov cov₀ σSq k N_acc) =
      (posteriorMean μ₀ cov₀ σSq k (fun c ↦ if c ∈ l then N c else N_acc c)
          (fun c ↦ if c ∈ l then S c else S_acc c),
        posteriorCov cov₀ σSq k (fun c ↦ if c ∈ l then N c else N_acc c)) := by
  induction l generalizing N_acc S_acc with
  | nil => simp
  | cons c₀ t ih =>
    rw [List.nodup_cons] at hl
    have hc₀N : N_acc c₀ = 0 := hN_disj c₀ List.mem_cons_self
    have hc₀S : S_acc c₀ = 0 := hS_disj c₀ List.mem_cons_self
    let N₁ := Function.update N_acc c₀ (N_acc c₀ + N c₀)
    let S₁ := Function.update S_acc c₀ (S_acc c₀ + S c₀)
    have hstep : seqUpdateStep σSq k N S
        (posteriorMean μ₀ cov₀ σSq k N_acc S_acc, posteriorCov cov₀ σSq k N_acc) c₀ =
        (posteriorMean μ₀ cov₀ σSq k N₁ S₁, posteriorCov cov₀ σSq k N₁) := by
      ext c c'
      · exact (posteriorMean_update hcov hσ N_acc S_acc c₀ (N c₀) (S c₀) c).symm
      · exact (posteriorCov_update hcov hσ N_acc c₀ (N c₀) c c').symm
    rw [List.foldl_cons, hstep, ih hl.2 N₁ S₁
      (fun c hc ↦ by
        dsimp [N₁]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hl.1),
          hN_disj c (List.mem_cons_of_mem c₀ hc)])
      (fun c hc ↦ by
        dsimp [S₁]
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hc hl.1),
          hS_disj c (List.mem_cons_of_mem c₀ hc)])]
    have hN_eq : (fun c ↦ if c ∈ t then N c else N₁ c) =
        fun c ↦ if c ∈ c₀ :: t then N c else N_acc c := by
      ext c; dsimp [N₁]; by_cases hc : c = c₀ <;> by_cases hct : c ∈ t <;>
        simp [hc, hct, hc₀N]
    have hS_eq : (fun c ↦ if c ∈ t then S c else S₁ c) =
        fun c ↦ if c ∈ c₀ :: t then S c else S_acc c := by
      ext c; dsimp [S₁]; by_cases hc : c = c₀ <;> by_cases hct : c ∈ t <;>
        simp [hc, hct, hc₀S]
    rw [hN_eq, hS_eq]

/-- Sequential context-by-context GP fold `seqUpdate` equals `(posteriorMean, posteriorCov)`. -/
theorem seqUpdate_eq_posterior {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S : C → ℝ)
    (l : List C) (hl : l.Nodup) (hmem : ∀ c : C, c ∈ l) :
    seqUpdate σSq k N S l (μ₀ k, cov₀ k) =
      (posteriorMean μ₀ cov₀ σSq k N S, posteriorCov cov₀ σSq k N) := by
  have h0 : (μ₀ k, cov₀ k) = (posteriorMean μ₀ cov₀ σSq k 0 0, posteriorCov cov₀ σSq k 0) := by
    simp [posteriorMean_zero, posteriorCov_zero hcov]
  rw [seqUpdate_def, h0, foldl_seqUpdateStep_aux hcov hσ N S l hl 0 0
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  have hN : (fun c ↦ if c ∈ l then N c else (0 : C → ℕ) c) = N := by ext c; simp [hmem c]
  have hS : (fun c ↦ if c ∈ l then S c else (0 : C → ℝ) c) = S := by ext c; simp [hmem c]
  rw [hN, hS]

private lemma list_take_succ {α : Type*} :
    ∀ (l : List α) {m : ℕ} (hm : m < l.length), l.take (m + 1) = l.take m ++ [l[m]'hm]
  | [], _, hm => (Nat.not_lt_zero _ hm).elim
  | _ :: _, 0, _ => by simp
  | a :: t, m + 1, hm => by
    rw [List.take_succ_cons, list_take_succ t (Nat.lt_of_succ_lt_succ hm), List.take_succ_cons]
    rfl

/-- Context-sum breakdown of `posteriorMean` along any duplicate-free enumeration of `C`. -/
theorem seqUpdate_mean_eq_sum {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ}
    {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (S yBar : C → ℝ)
    (hy : ∀ c, (N c : ℝ) * yBar c = S c) (l : List C) (hl : l.Nodup) (hmem : ∀ c : C, c ∈ l)
    (c : C) :
    posteriorMean μ₀ cov₀ σSq k N S c = μ₀ k c +
      ∑ i : Fin l.length,
        let st := seqUpdate σSq k N S (l.take i.1) (μ₀ k, cov₀ k)
        let ci := l[i.1]
        (N ci : ℝ) * (yBar ci - st.1 ci) * st.2 c ci /
          (σSq k ci + (N ci : ℝ) * st.2 ci ci) := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ l.length),
      (seqUpdate σSq k N S (l.take m) (μ₀ k, cov₀ k)).1 c = μ₀ k c +
        ∑ i : Fin m,
          let st := seqUpdate σSq k N S (l.take i.1) (μ₀ k, cov₀ k)
          let ci := l[i.1]'(lt_of_lt_of_le i.isLt hm)
          (N ci : ℝ) * (yBar ci - st.1 ci) * st.2 c ci /
            (σSq k ci + (N ci : ℝ) * st.2 ci ci) := by
    intro m; induction m with
    | zero => intro _; simp [seqUpdate_def]
    | succ m ihm =>
      intro hm
      rw [seqUpdate_def, list_take_succ l hm, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (seqUpdateStep σSq k N S (seqUpdate σSq k N S (l.take m) (μ₀ k, cov₀ k)) l[m]).1 c = _
      rw [seqUpdateStep_def]; dsimp only
      rw [ihm (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, add_assoc]
      congr 1
      have hterm : S l[m] - (N l[m] : ℝ) * (seqUpdate σSq k N S (l.take m) (μ₀ k, cov₀ k)).1 l[m] =
          (N l[m] : ℝ) * (yBar l[m] - (seqUpdate σSq k N S (l.take m) (μ₀ k, cov₀ k)).1 l[m]) := by
        rw [← hy l[m]]; ring
      rw [hterm]; rfl
  have hfull := hrec l.length le_rfl
  rwa [List.take_length, seqUpdate_eq_posterior hcov hσ N S l hl hmem] at hfull

/-- Prior covariance submatrix `(cov₀ k).submatrix D D` over an `m`-sample design history `D`. -/
def obsPriorCov (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    Matrix (Fin m) (Fin m) ℝ := (cov₀ k).submatrix D D

/-- Observation-space Gram matrix `obsPriorCov cov₀ k D + diag(σSq k ∘ D)`. -/
def obsGramMatrix (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    Matrix (Fin m) (Fin m) ℝ := obsPriorCov cov₀ k D + Matrix.diagonal fun i ↦ σSq k (D i)

/-- Cross-covariance matrix `(cov₀ k).submatrix id D` between all contexts and history `D`. -/
def obsCrossCov (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    Matrix C (Fin m) ℝ := (cov₀ k).submatrix id D

/-- Observation-space Woodbury GP posterior covariance matrix given design history `D`. -/
def obsPosteriorCov (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    Matrix C C ℝ :=
  cov₀ k - obsCrossCov cov₀ k D * (obsGramMatrix cov₀ σSq k D)⁻¹ * (obsCrossCov cov₀ k D)ᵀ

/-- Observation-space Woodbury GP posterior mean vector given design history `D` and outcomes
`Y`. -/
def obsPosteriorMean (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K)
    {m : ℕ} (D : Fin m → C) (Y : Fin m → ℝ) : C → ℝ :=
  fun c ↦ μ₀ k c +
    (obsCrossCov cov₀ k D *ᵥ ((obsGramMatrix cov₀ σSq k D)⁻¹ *ᵥ fun i ↦ Y i - μ₀ k (D i))) c

/-- Per-context observation counts induced by design history `D : Fin m → C`. -/
def histCounts {m : ℕ} (D : Fin m → C) (c : C) : ℕ :=
  (Finset.univ.filter fun i ↦ D i = c).card

/-- Per-context observation sums induced by design history `D : Fin m → C` and outcomes `Y`. -/
def histSums {m : ℕ} (D : Fin m → C) (Y : Fin m → ℝ) (c : C) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i ↦ D i = c, Y i

omit [Fintype C] [DecidableEq C] in
/-- Strict positive definiteness of the observation-space Gram matrix `obsGramMatrix`. -/
theorem posDef_obsGramMatrix {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosSemidef) (hσ : ∀ c, 0 < σSq k c) {m : ℕ} (D : Fin m → C) :
    (obsGramMatrix cov₀ σSq k D).PosDef :=
  (PosDef.diagonal fun i ↦ hσ (D i)).posSemidef_add (hcov.submatrix D)

private lemma woodbury_obs_rel {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hσ : ∀ c, 0 < σSq k c) {m : ℕ} (D : Fin m → C) :
    let E : Matrix (Fin m) C ℝ := Matrix.of fun i c ↦ if D i = c then 1 else 0
    let R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ σSq k (D i)
    obsCrossCov cov₀ k D = cov₀ k * Eᵀ ∧ obsPriorCov cov₀ k D = E * cov₀ k * Eᵀ ∧
      R⁻¹ = Matrix.diagonal (fun i ↦ (σSq k (D i))⁻¹) ∧
      Eᵀ * R⁻¹ * E = Matrix.diagonal (fun c ↦ (histCounts D c : ℝ) / σSq k c) := by
  intro E R
  have hRinv : R⁻¹ = Matrix.diagonal fun i ↦ (σSq k (D i))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hσ (D i)).ne'
  refine ⟨by ext c i; simp [obsCrossCov, E, Matrix.mul_apply],
    by ext i j; simp [obsPriorCov, E, Matrix.mul_apply], hRinv, ?_⟩
  ext a b; rw [hRinv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, E, histCounts,
    Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, one_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, div_eq_mul_inv]
    have hcongr : ∀ i ∈ Finset.univ,
        (if D i = a then if D i = a then (σSq k (D i))⁻¹ else 0 else 0) =
          if D i = a then (σSq k a)⁻¹ else 0 := fun i _ ↦ by
      by_cases hia : D i = a <;> simp [hia]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : D i = a <;> by_cases hib : D i = b <;> simp [hia, hib, hab, Ne.symm hab]

/-- Woodbury equivalence between `obsPosteriorCov` and precision-form `posteriorCov`. -/
theorem obsPosteriorCov_eq_posteriorCov {cov₀ : K → Matrix C C ℝ} {σSq : K → C → ℝ} {k : K}
    (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c) {m : ℕ} (D : Fin m → C) :
    obsPosteriorCov cov₀ σSq k D = posteriorCov cov₀ σSq k (histCounts D) := by
  let E : Matrix (Fin m) C ℝ := Matrix.of fun i c ↦ if D i = c then 1 else 0
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ σSq k (D i)
  let A := obsGramMatrix cov₀ σSq k D
  let PN := posteriorPrecision cov₀ σSq k (histCounts D)
  obtain ⟨hcross, hprior, -, hER⟩ := woodbury_obs_rel hσ D
  have hA : A.PosDef := posDef_obsGramMatrix hcov.posSemidef hσ D
  have hR : R.PosDef := PosDef.diagonal fun i ↦ hσ (D i)
  have hcovInv : cov₀ k * (cov₀ k)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hcov.det_pos.ne')
  have hAAinv : A⁻¹ * A = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hRRinv : R * R⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne')
  have hA_eq : E * cov₀ k * Eᵀ = A - R := by
    have : A = E * cov₀ k * Eᵀ + R := by dsimp [A, obsGramMatrix]; rw [hprior]
    rw [this, add_sub_cancel_right]
  have hmul : obsPosteriorCov cov₀ σSq k D * PN = 1 := by
    rw [obsPosteriorCov, hcross, show PN = (cov₀ k)⁻¹ + Eᵀ * R⁻¹ * E by rw [hER]; rfl]
    have hsym : (cov₀ k).IsSymm := isHermitian_iff_isSymm.mp hcov.isHermitian
    rw [show (cov₀ k * Eᵀ)ᵀ = E * cov₀ k by rw [transpose_mul, transpose_transpose, hsym.eq]]
    have hsub : A⁻¹ * (A - R) * R⁻¹ = R⁻¹ - A⁻¹ := by
      calc A⁻¹ * (A - R) * R⁻¹ = (A⁻¹ * A) * R⁻¹ - A⁻¹ * (R * R⁻¹) := by
            simp only [mul_sub, sub_mul, Matrix.mul_assoc]
        _ = R⁻¹ - A⁻¹ := by rw [hAAinv, hRRinv, Matrix.one_mul, Matrix.mul_one]
    calc (cov₀ k - cov₀ k * Eᵀ * A⁻¹ * (E * cov₀ k)) * ((cov₀ k)⁻¹ + Eᵀ * R⁻¹ * E)
        = (cov₀ k * (cov₀ k)⁻¹ + cov₀ k * Eᵀ * R⁻¹ * E) -
            (cov₀ k * Eᵀ * A⁻¹ * E * (cov₀ k * (cov₀ k)⁻¹) +
              cov₀ k * Eᵀ * A⁻¹ * (E * cov₀ k * Eᵀ) * R⁻¹ * E) := by
          simp only [sub_mul, mul_add, Matrix.mul_assoc]; abel
      _ = (1 + cov₀ k * Eᵀ * R⁻¹ * E) -
            (cov₀ k * Eᵀ * A⁻¹ * E + cov₀ k * Eᵀ * (A⁻¹ * (A - R) * R⁻¹) * E) := by
          rw [hcovInv, Matrix.mul_one, hA_eq]; simp only [Matrix.mul_assoc]
      _ = (1 + cov₀ k * Eᵀ * R⁻¹ * E) -
            (cov₀ k * Eᵀ * A⁻¹ * E + cov₀ k * Eᵀ * (R⁻¹ - A⁻¹) * E) := by rw [hsub]
      _ = (1 + cov₀ k * Eᵀ * R⁻¹ * E) -
            (cov₀ k * Eᵀ * A⁻¹ * E + (cov₀ k * Eᵀ * R⁻¹ * E - cov₀ k * Eᵀ * A⁻¹ * E)) := by
          rw [Matrix.mul_sub (cov₀ k * Eᵀ), Matrix.sub_mul]
      _ = 1 := by abel
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Woodbury equivalence between `obsPosteriorMean` and precision-form `posteriorMean`. -/
theorem obsPosteriorMean_eq_posteriorMean {μ₀ : K → C → ℝ} {cov₀ : K → Matrix C C ℝ}
    {σSq : K → C → ℝ} {k : K} (hcov : (cov₀ k).PosDef) (hσ : ∀ c, 0 < σSq k c)
    {m : ℕ} (D : Fin m → C) (Y : Fin m → ℝ) :
    obsPosteriorMean μ₀ cov₀ σSq k D Y =
      posteriorMean μ₀ cov₀ σSq k (histCounts D) (histSums D Y) := by
  let E : Matrix (Fin m) C ℝ := Matrix.of fun i c ↦ if D i = c then 1 else 0
  let R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ σSq k (D i)
  let A := obsGramMatrix cov₀ σSq k D
  let PN := posteriorPrecision cov₀ σSq k (histCounts D)
  obtain ⟨hcross, hprior, hRinv, hER⟩ := woodbury_obs_rel hσ D
  have hA : A.PosDef := posDef_obsGramMatrix hcov.posSemidef hσ D
  have hPN : PN.PosDef := posDef_posteriorPrecision hcov hσ (histCounts D)
  have hR : R.PosDef := PosDef.diagonal fun i ↦ hσ (D i)
  have hcovInv : (cov₀ k)⁻¹ * cov₀ k = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hcov.det_pos.ne')
  have hRinvR : R⁻¹ * R = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne')
  have hPNinv : PN⁻¹ * PN = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPN.det_pos.ne')
  have hAinv : A * A⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hmid : Eᵀ * R⁻¹ * A = PN * (cov₀ k * Eᵀ) := by
    rw [show A = E * cov₀ k * Eᵀ + R by dsimp [A, obsGramMatrix]; rw [hprior],
      show PN = (cov₀ k)⁻¹ + Eᵀ * R⁻¹ * E by rw [hER]; rfl]
    calc Eᵀ * R⁻¹ * (E * cov₀ k * Eᵀ + R)
        = Eᵀ * R⁻¹ * E * cov₀ k * Eᵀ + Eᵀ * (R⁻¹ * R) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = ((cov₀ k)⁻¹ * cov₀ k) * Eᵀ + Eᵀ * R⁻¹ * E * cov₀ k * Eᵀ := by
          rw [hRinvR, Matrix.mul_one, hcovInv, Matrix.one_mul, add_comm]
      _ = ((cov₀ k)⁻¹ + Eᵀ * R⁻¹ * E) * (cov₀ k * Eᵀ) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hgain : PN⁻¹ * (Eᵀ * R⁻¹) = cov₀ k * Eᵀ * A⁻¹ := by
    calc PN⁻¹ * (Eᵀ * R⁻¹) = PN⁻¹ * (Eᵀ * R⁻¹ * A) * A⁻¹ := by
          rw [← Matrix.mul_assoc PN⁻¹ (Eᵀ * R⁻¹) A]; simp [Matrix.mul_assoc, hAinv]
      _ = (PN⁻¹ * PN) * (cov₀ k * Eᵀ) * A⁻¹ := by rw [hmid]; simp only [Matrix.mul_assoc]
      _ = cov₀ k * Eᵀ * A⁻¹ := by rw [hPNinv, Matrix.one_mul]
  have hrhs : (Eᵀ * R⁻¹) *ᵥ (fun i ↦ Y i - μ₀ k (D i)) =
      fun c ↦ (histSums D Y c - (histCounts D c : ℝ) * μ₀ k c) / σSq k c := by
    ext c; rw [← mulVec_mulVec, hRinv]
    simp only [mulVec, dotProduct, transpose_apply, E, diagonal_apply, histSums, histCounts,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter]
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ D i = c), (σSq k (D i))⁻¹ * (Y i - μ₀ k (D i)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ D i = c), (σSq k c)⁻¹ * (Y i - μ₀ k c) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i ↦ D i = c), (σSq k (D i))⁻¹ * (Y i - μ₀ k (D i)) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ D i = c), Y i -
          ↑(Finset.univ.filter (fun i ↦ D i = c)).card * μ₀ k c) / σSq k c := by
      rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        div_eq_inv_mul]
    exact hsum
  have hvec : (cov₀ k * Eᵀ) *ᵥ (A⁻¹ *ᵥ fun i ↦ Y i - μ₀ k (D i)) =
      PN⁻¹ *ᵥ ((Eᵀ * R⁻¹) *ᵥ fun i ↦ Y i - μ₀ k (D i)) := by
    rw [mulVec_mulVec, ← hgain, ← mulVec_mulVec]
  ext c; rw [obsPosteriorMean, posteriorMean, hcross, hvec, hrhs]; rfl

end SequentialAndWoodbury

section ObsApi

variable {K C : Type*}

lemma obsPriorCov_def (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    obsPriorCov cov₀ k D = (cov₀ k).submatrix D D := rfl

@[simp, grind =] lemma obsPriorCov_apply (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ}
    (D : Fin m → C) (i j : Fin m) : obsPriorCov cov₀ k D i j = cov₀ k (D i) (D j) := rfl

lemma obsGramMatrix_def (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) {m : ℕ}
    (D : Fin m → C) :
    obsGramMatrix cov₀ σSq k D = obsPriorCov cov₀ k D + Matrix.diagonal fun i ↦ σSq k (D i) :=
  rfl

@[simp, grind =] lemma obsGramMatrix_apply (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K)
    {m : ℕ} (D : Fin m → C) (i j : Fin m) :
    obsGramMatrix cov₀ σSq k D i j =
      cov₀ k (D i) (D j) + if i = j then σSq k (D i) else 0 := rfl

lemma obsCrossCov_def (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ} (D : Fin m → C) :
    obsCrossCov cov₀ k D = (cov₀ k).submatrix id D := rfl

@[simp, grind =] lemma obsCrossCov_apply (cov₀ : K → Matrix C C ℝ) (k : K) {m : ℕ}
    (D : Fin m → C) (c : C) (i : Fin m) : obsCrossCov cov₀ k D c i = cov₀ k c (D i) := rfl

lemma obsPosteriorCov_def (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K) {m : ℕ}
    (D : Fin m → C) :
    obsPosteriorCov cov₀ σSq k D =
      cov₀ k - obsCrossCov cov₀ k D * (obsGramMatrix cov₀ σSq k D)⁻¹ * (obsCrossCov cov₀ k D)ᵀ :=
  rfl

lemma obsPosteriorMean_def (μ₀ : K → C → ℝ) (cov₀ : K → Matrix C C ℝ) (σSq : K → C → ℝ) (k : K)
    {m : ℕ} (D : Fin m → C) (Y : Fin m → ℝ) (c : C) :
    obsPosteriorMean μ₀ cov₀ σSq k D Y c = μ₀ k c +
      (obsCrossCov cov₀ k D *ᵥ ((obsGramMatrix cov₀ σSq k D)⁻¹ *ᵥ
        fun i ↦ Y i - μ₀ k (D i))) c := rfl

end ObsApi

section DiagonalAndUninformative

section DiagonalPart

variable {K C : Type*} [Fintype C] [DecidableEq C]

/-- Closed-form diagonal posterior covariance matrix under a diagonal prior `v₀`. -/
theorem posteriorCov_diagonal {v₀ : K → C → ℝ} {k : K} (hv : ∀ c, 0 < v₀ k c)
    {σSq : K → C → ℝ} (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) :
    posteriorCov (fun _ ↦ Matrix.diagonal (v₀ k)) σSq k N =
      Matrix.diagonal fun c ↦ 1 / (1 / v₀ k c + (N c : ℝ) / σSq k c) := by
  have hdiag : (Matrix.diagonal (v₀ k))⁻¹ = Matrix.diagonal fun c ↦ (v₀ k c)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext c; exact mul_inv_cancel₀ (hv c).ne'
  rw [posteriorCov_def, posteriorPrecision_def, hdiag, diagonal_add]
  refine Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext c
  have hpos : 0 < (v₀ k c)⁻¹ + (N c : ℝ) / σSq k c := by
    have := hv c; have := hσ c; positivity
  simpa only [one_div, Pi.add_apply] using mul_inv_cancel₀ hpos.ne'

/-- Closed-form posterior variance under a diagonal prior `v₀`. -/
theorem posteriorVar_diagonal {v₀ : K → C → ℝ} {k : K} (hv : ∀ c, 0 < v₀ k c)
    {σSq : K → C → ℝ} (hσ : ∀ c, 0 < σSq k c) (N : C → ℕ) (c : C) :
    posteriorVar (fun _ ↦ Matrix.diagonal (v₀ k)) σSq k N c =
      1 / (1 / v₀ k c + (N c : ℝ) / σSq k c) := by
  rw [posteriorVar_def, posteriorCov_diagonal hv hσ N, diagonal_apply_eq]

/-- Closed-form precision-weighted posterior mean under a diagonal prior `v₀`. -/
theorem posteriorMean_diagonal (μ₀ : K → C → ℝ) {v₀ : K → C → ℝ} {k : K}
    (hv : ∀ c, 0 < v₀ k c) {σSq : K → C → ℝ} (hσ : ∀ c, 0 < σSq k c)
    (N : C → ℕ) (S : C → ℝ) (c : C) :
    posteriorMean μ₀ (fun _ ↦ Matrix.diagonal (v₀ k)) σSq k N S c =
      (μ₀ k c / v₀ k c + S c / σSq k c) / (1 / v₀ k c + (N c : ℝ) / σSq k c) := by
  rw [posteriorMean_def, posteriorCov_diagonal hv hσ N]; dsimp only; rw [mulVec_diagonal]
  have h1 : σSq k c + v₀ k c * (N c : ℝ) ≠ 0 := by have := hv c; have := hσ c; positivity
  rw [div_add_div _ _ (hv c).ne' (hσ c).ne', one_mul, one_div_div]
  field_simp [h1, (hv c).ne', (hσ c).ne']; ring

end DiagonalPart

section UninformativeDefs

variable {K C : Type*}

/-- Uninformative-prior (`Σ₀ → ∞`) posterior mean `S c / N c` (sample average). -/
def uninformativeMean (S : C → ℝ) (N : C → ℕ) (c : C) : ℝ := S c / (N c : ℝ)

/-- Uninformative-prior (`Σ₀ → ∞`) posterior variance `σSq k c / N c`. -/
def uninformativeVar (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) : ℝ := σSq k c / (N c : ℝ)

lemma uninformativeMean_def (S : C → ℝ) (N : C → ℕ) (c : C) :
    uninformativeMean S N c = S c / (N c : ℝ) := rfl

lemma uninformativeVar_def (σSq : K → C → ℝ) (k : K) (N : C → ℕ) (c : C) :
    uninformativeVar σSq k N c = σSq k c / (N c : ℝ) := rfl

end UninformativeDefs

variable {K C : Type*} [Fintype C] [DecidableEq C]

/-- Uninformative-prior limit `v₀ t c → ∞` of diagonal posterior variance `posteriorVar`. -/
theorem tendsto_posteriorVar_diagonal_atTop {v₀ : ℕ → C → ℝ} {σSq : K → C → ℝ} {k : K}
    (hσ : ∀ c, 0 < σSq k c) {N : C → ℕ} {c : C} (hNc : 0 < N c)
    (hv_pos : ∀ t c', 0 < v₀ t c') (hv_top : Tendsto (fun t ↦ v₀ t c) atTop atTop) :
    Tendsto (fun t ↦ posteriorVar (fun _ ↦ Matrix.diagonal (v₀ t)) σSq k N c)
      atTop (𝓝 (uninformativeVar σSq k N c)) := by
  simp_rw [fun t ↦ posteriorVar_diagonal (v₀ := fun _ ↦ v₀ t) (hv_pos t) hσ N c]
  have hNcR : (0 : ℝ) < (N c : ℝ) := Nat.cast_pos.mpr hNc
  have hlim : Tendsto (fun t ↦ 1 / v₀ t c + (N c : ℝ) / σSq k c) atTop
      (𝓝 (0 + (N c : ℝ) / σSq k c)) := (tendsto_const_nhds.div_atTop hv_top).add tendsto_const_nhds
  convert tendsto_const_nhds.div hlim
    (ne_of_gt (by have := hσ c; positivity : 0 < (0 : ℝ) + (N c : ℝ) / σSq k c)) using 2
  rw [uninformativeVar, zero_add, one_div_div]

/-- Uninformative-prior limit `v₀ t c → ∞` of diagonal posterior mean `posteriorMean`. -/
theorem tendsto_posteriorMean_diagonal_atTop (μ₀ : K → C → ℝ) {v₀ : ℕ → C → ℝ}
    {σSq : K → C → ℝ} {k : K} (hσ : ∀ c, 0 < σSq k c) {N : C → ℕ} (S : C → ℝ)
    {c : C} (hNc : 0 < N c) (hv_pos : ∀ t c', 0 < v₀ t c')
    (hv_top : Tendsto (fun t ↦ v₀ t c) atTop atTop) :
    Tendsto (fun t ↦ posteriorMean μ₀ (fun _ ↦ Matrix.diagonal (v₀ t)) σSq k N S c)
      atTop (𝓝 (uninformativeMean S N c)) := by
  simp_rw [fun t ↦ posteriorMean_diagonal μ₀ (v₀ := fun _ ↦ v₀ t) (hv_pos t) hσ N S c]
  have hNcR : (0 : ℝ) < (N c : ℝ) := Nat.cast_pos.mpr hNc
  have hnum : Tendsto (fun t ↦ μ₀ k c / v₀ t c + S c / σSq k c) atTop (𝓝 (0 + S c / σSq k c)) :=
    (tendsto_const_nhds.div_atTop hv_top).add tendsto_const_nhds
  have hden : Tendsto (fun t ↦ 1 / v₀ t c + (N c : ℝ) / σSq k c) atTop
      (𝓝 (0 + (N c : ℝ) / σSq k c)) := (tendsto_const_nhds.div_atTop hv_top).add tendsto_const_nhds
  convert hnum.div hden
    (ne_of_gt (by have := hσ c; positivity : 0 < (0 : ℝ) + (N c : ℝ) / σSq k c)) using 2
  rw [uninformativeMean, zero_add, zero_add]; field_simp [(hσ c).ne']

end DiagonalAndUninformative

end KernelsAndGP

end Papers.arxiv_2201_07782
