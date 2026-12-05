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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2210_01000.CrossEntropyLearning

import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classifier Inference Rule, Naive Empirical Mutual Information, and Joint Entropy Estimation

Formalization of the remaining equations from Sections 3 and 4 of Yi, Zhang, Chen, Liu, and Shao
(2022), *Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems* (`arXiv:2210.01000v1`), proved under standard Lean axioms.

## Main declarations

- Classifier inference rule (`\label{Eq:DecideLabelFromConditionalProbability}`,
  Figure `\ref{Fig:MIML_InferencePipeline}`):
  `argmaxClass`, `argmaxClass_eq_iff`, `le_argmaxClass`, `lt_of_lt_argmaxClass`,
  `argmaxClass_eq_of_strict_max`, `argmaxClass_mem_isMaxOn`, `argmaxClassifier`,
  `argmaxClassifier_def`, `argmaxClassifier_apply`, `le_argmaxClassifier`,
  `argmaxClassifier_eq_of_strict_max`, `measurable_argmaxClassifier`.
- Naive plug-in empirical mutual information (`\label{Eq:MutualInfoNaive}`):
  `empiricalCondReal`, `empiricalCondReal_def`, `empiricalCondReal_eq_toReal`,
  `empiricalCondReal_nonneg`, `sum_empiricalCondReal_eq_one`, `empiricalCondReal_of_distinct`,
  `naiveEmpiricalCondEntropy`, `naiveEmpiricalCondEntropy_eq_sum`,
  `naiveEmpiricalCondEntropy_eq_avg`, `naiveEmpiricalCondEntropy_eq_sum_distinct`,
  `naiveEmpiricalCondEntropy_nonneg`, `naiveEmpiricalCondEntropy_of_distinct`, `naiveEmpiricalMI`,
  `naiveEmpiricalMI_def`, `naiveEmpiricalMI_eq_sum`, `naiveEmpiricalMI_eq_sum_distinct`,
  `naiveEmpiricalMI_nonneg`, `naiveEmpiricalMI_of_distinct`.
- Empirical joint entropy estimation (`\label{Eq:JointEntropyEstimation}`):
  `empiricalJointPMF`, `empiricalJointPMF_def`, `empiricalJointPMF_apply`,
  `empiricalJointPMF_toReal`, `empiricalJointPMF_apply_of_distinct`, `empiricalJointCrossEnt`,
  `empiricalJointCrossEnt_def`, `empiricalJointCrossEnt_eq_sum_empiricalJointPMF`,
  `empiricalJointEntropyEst`, `empiricalJointEntropyEst_def`, `empiricalJointCrossEnt_mul_eq`,
  `sum_empiricalJointPMF_entropy_le_empiricalJointCrossEnt`.

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- Section 3 (`\label{Eq:DecideLabelFromConditionalProbability}`, lines 730–733;
  Figure `\ref{Fig:MIML_InferencePipeline}`): `argmaxClass`, `argmaxClassifier`,
  `measurable_argmaxClassifier`.
- Section 4 (`\label{Eq:MutualInfoNaive}`, lines 878–889): `empiricalCondReal`,
  `naiveEmpiricalCondEntropy`, `naiveEmpiricalMI`.
- Section 4 (`\label{Eq:JointEntropyEstimation}`, lines 907–909): `empiricalJointPMF`,
  `empiricalJointCrossEnt`, `empiricalJointEntropyEst`, `empiricalJointCrossEnt_mul_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_01000

/-! ### 1. Maximum-Probability Classifier Inference Rule -/

section ClassifierInference

/-- Smallest class index in `Fin C` maximizing a finite vector of class scores `q : Fin C → ℝ`.
This provides a deterministic, Borel-measurable choice for
$\arg\max_{c \in [C]} [Q_{Y|X}(x; \theta)]_c$. -/
def argmaxClass {C : ℕ} [NeZero C] (q : Fin C → ℝ) : Fin C :=
  by
    classical
    exact Fin.find (fun c : Fin C ↦ ∀ c' : Fin C, q c' ≤ q c) (by
      obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
      exact ⟨c, fun c' ↦ hc c' (Finset.mem_univ c')⟩)

/-- Exact characterization of `argmaxClass q = c`: `c` achieves the global maximum over `Fin C`
and strictly exceeds all smaller class indices `c' < c`. -/
@[simp]
theorem argmaxClass_eq_iff {C : ℕ} [NeZero C] (q : Fin C → ℝ) (c : Fin C) :
    argmaxClass q = c ↔ (∀ c' : Fin C, q c' ≤ q c) ∧ ∀ c' : Fin C, c' < c → q c' < q c := by
  classical
  have hiff := Fin.find_eq_iff (p := fun c : Fin C ↦ ∀ c' : Fin C, q c' ≤ q c)
    (by
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
      exact ⟨c₀, fun c' ↦ hc₀ c' (Finset.mem_univ c')⟩) (i := c)
  change argmaxClass q = c ↔ _
  rw [argmaxClass]
  erw [hiff]
  constructor
  · rintro ⟨hmax, hmin⟩
    refine ⟨hmax, fun c' hc' ↦ ?_⟩
    obtain ⟨c'', hc''⟩ := not_forall.1 (hmin c' hc')
    exact (not_le.1 hc'').trans_le (hmax c'')
  · rintro ⟨hmax, hlt⟩
    exact ⟨hmax, fun c' hc' hle ↦ (hlt c' hc').not_ge (hle c)⟩

/-- Every class score `q c` is bounded above by the score at `argmaxClass q`. -/
theorem le_argmaxClass {C : ℕ} [NeZero C] (q : Fin C → ℝ) (c : Fin C) :
    q c ≤ q (argmaxClass q) :=
  ((argmaxClass_eq_iff q (argmaxClass q)).1 rfl).1 c

/-- Any class index strictly preceding `argmaxClass q` has strictly smaller score. -/
theorem lt_of_lt_argmaxClass {C : ℕ} [NeZero C] (q : Fin C → ℝ) {c : Fin C}
    (hc : c < argmaxClass q) : q c < q (argmaxClass q) :=
  ((argmaxClass_eq_iff q (argmaxClass q)).1 rfl).2 c hc

/-- When `c` achieves the strict maximum over `Fin C`, `argmaxClass q = c`. -/
theorem argmaxClass_eq_of_strict_max {C : ℕ} [NeZero C] (q : Fin C → ℝ) {c : Fin C}
    (hc : ∀ c' : Fin C, c' ≠ c → q c' < q c) : argmaxClass q = c :=
  (argmaxClass_eq_iff q c).2
    ⟨fun c' ↦ by
      by_cases h : c' = c
      · simp [h]
      · exact (hc c' h).le,
    fun c' hc' ↦ hc c' hc'.ne⟩

/-- `argmaxClass q` witnesses `IsMaxOn q Set.univ`. -/
theorem argmaxClass_mem_isMaxOn {C : ℕ} [NeZero C] (q : Fin C → ℝ) :
    IsMaxOn q Set.univ (argmaxClass q) :=
  isMaxOn_iff.2 fun c _ ↦ le_argmaxClass q c

/-- Composite maximum-probability classifier
$M(x) = \arg\max_{c \in [C]} [Q_{Y|X}(x)]_c$. -/
def argmaxClassifier {n C : ℕ} [NeZero C] (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin C :=
  argmaxClass (Q_YX x)

/-- Definitional unfolding of `argmaxClassifier`. -/
theorem argmaxClassifier_def {n C : ℕ} [NeZero C]
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    argmaxClassifier Q_YX = fun x ↦ argmaxClass (Q_YX x) := by
  unfold argmaxClassifier; rfl

/-- Pointwise evaluation of `argmaxClassifier`. -/
@[simp, grind =]
theorem argmaxClassifier_apply {n C : ℕ} [NeZero C]
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    argmaxClassifier Q_YX x = argmaxClass (Q_YX x) := by
  unfold argmaxClassifier; rfl

/-- Optimality of the class chosen by `argmaxClassifier`. -/
theorem le_argmaxClassifier {n C : ℕ} [NeZero C]
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (x : EuclideanSpace ℝ (Fin n)) (c : Fin C) :
    Q_YX x c ≤ Q_YX x (argmaxClassifier Q_YX x) :=
  le_argmaxClass (Q_YX x) c

/-- Strict maximizer characterization for `argmaxClassifier`. -/
theorem argmaxClassifier_eq_of_strict_max {n C : ℕ} [NeZero C]
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (x : EuclideanSpace ℝ (Fin n)) {c : Fin C}
    (hc : ∀ c' : Fin C, c' ≠ c → Q_YX x c' < Q_YX x c) :
    argmaxClassifier Q_YX x = c :=
  argmaxClass_eq_of_strict_max (Q_YX x) hc

/-- Borel measurability of the composite classifier `argmaxClassifier Q_YX` whenever each class
coordinate score `x ↦ Q_YX x c` is measurable. -/
theorem measurable_argmaxClassifier {n C : ℕ} [NeZero C]
    {Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hQ : ∀ c : Fin C, Measurable (fun x ↦ Q_YX x c)) :
    Measurable (argmaxClassifier Q_YX) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun c _ ↦ ?_
  have hpre : argmaxClassifier Q_YX ⁻¹' ({c} : Set (Fin C)) =
      (⋂ c' : Fin C, {x | Q_YX x c' ≤ Q_YX x c}) ∩
        (⋂ c' : Fin C, ⋂ (_ : c' < c), {x | Q_YX x c' < Q_YX x c}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, argmaxClassifier_apply, argmaxClass_eq_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hpre]
  exact (MeasurableSet.iInter fun c' ↦ measurableSet_le (hQ c') (hQ c)).inter
    (MeasurableSet.iInter fun c' ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hQ c') (hQ c))

end ClassifierInference

/-! ### 2. Naive Plug-In Empirical Mutual Information -/

section NaiveEmpiricalMI

private lemma card_filter_eq' {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Real-valued empirical conditional probability
$\hat{P}_{Y|X}(c \mid x) = \frac{|\{(x_i, y_i) \in S : x_i = x, y_i = c\}|}
{|\{(x_i, y_i) \in S : x_i = x\}|}$ (`0` if `x` does not occur in `S`). -/
def empiricalCondReal {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin C) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ) /
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ)

/-- Definitional unfolding of `empiricalCondReal` given `[DecidableEq]`. -/
theorem empiricalCondReal_def {N n C : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin C) :
    empiricalCondReal S x c =
      ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ) /
        ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ) := by
  unfold empiricalCondReal
  exact congrArg₂ (· / ·) (congrArg Nat.cast (card_filter_eq' _ _ _ _))
    (congrArg Nat.cast (card_filter_eq' _ _ _ _))

/-- Compatibility of `empiricalCondReal` with `(empiricalCondY S x hx c).toReal` on observed
inputs `x`. -/
theorem empiricalCondReal_eq_toReal {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∃ i : Fin N, (S i).1 = x) (c : Fin C) :
    empiricalCondReal S x c = (empiricalCondY S x hx c).toReal := by
  classical
  rw [empiricalCondReal_def, empiricalCondY_toReal]

/-- Nonnegativity of `empiricalCondReal`. -/
theorem empiricalCondReal_nonneg {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (c : Fin C) :
    0 ≤ empiricalCondReal S x c := by
  classical
  rw [empiricalCondReal_def]
  positivity

/-- When `x` appears in `S`, `empiricalCondReal S x` sums to `1` over `Fin C`. -/
theorem sum_empiricalCondReal_eq_one {N n C : ℕ} (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∃ i : Fin N, (S i).1 = x) :
    ∑ c : Fin C, empiricalCondReal S x c = 1 := by
  simp_rw [empiricalCondReal_eq_toReal S x hx]
  exact PMF.sum_toReal_eq_one (empiricalCondY S x hx)

/-- When all sample inputs in `S` are pairwise distinct, `empiricalCondReal S (S i).1` coincides
with the one-hot target distribution of `(S i).2`. -/
theorem empiricalCondReal_of_distinct {N n C : ℕ} {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) (i : Fin N) (c : Fin C) :
    empiricalCondReal S (S i).1 c = (oneHotCondPMF (S i).2 c).toReal := by
  rw [empiricalCondReal_eq_toReal S (S i).1 ⟨i, rfl⟩ c, empiricalCondY_of_distinct hDistinct i]

/-- Naive plug-in empirical conditional entropy
$\sum_{x \in S|_x} \hat{P}_X(x) \sum_{c \in [C]} \hat{P}_{Y|X}(c \mid x)
\log(1 / \hat{P}_{Y|X}(c \mid x))$. -/
def naiveEmpiricalCondEntropy {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) : ℝ :=
  by
    classical
    exact ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
      (empiricalMarginalX S x).toReal *
        ∑ c : Fin C, empiricalCondReal S x c * Real.log (1 / empiricalCondReal S x c)

/-- Unfolding of `naiveEmpiricalCondEntropy` as a sum over distinct sample inputs `S|_x`. -/
theorem naiveEmpiricalCondEntropy_eq_sum {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    naiveEmpiricalCondEntropy S =
      ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        (empiricalMarginalX S x).toReal *
          ∑ c : Fin C, empiricalCondReal S x c * Real.log (1 / empiricalCondReal S x c) := by
  unfold naiveEmpiricalCondEntropy
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Equivalent sample-average form of `naiveEmpiricalCondEntropy` valid for arbitrary (possibly
repeated) inputs `S`:
$\frac{1}{N} \sum_{i=1}^N \sum_{c \in [C]} \hat{P}_{Y|X}(c \mid x_i)
\log(1 / \hat{P}_{Y|X}(c \mid x_i))$. -/
theorem naiveEmpiricalCondEntropy_eq_avg {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    naiveEmpiricalCondEntropy S =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∑ c : Fin C,
          empiricalCondReal S (S i).1 c * Real.log (1 / empiricalCondReal S (S i).1 c) := by
  classical
  rw [naiveEmpiricalCondEntropy_eq_sum]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ c : Fin C, empiricalCondReal S x c * Real.log (1 / empiricalCondReal S x c)
  have hfib : ∑ i : Fin N, f (S i).1 =
      ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), f (S i).1 :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image (fun i : Fin N ↦ (S i).1))
      (g := fun i : Fin N ↦ (S i).1)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (fun i ↦ f (S i).1)).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), f (S i).1 =
      ∑ _i ∈ Finset.univ.filter (fun j : Fin N ↦ (S j).1 = x), f x :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, empiricalMarginalX_toReal]
  have hcard : ∀ d₁ d₂ : DecidablePred (fun j : Fin N ↦ (S j).1 = x),
      ((@Finset.filter (Fin N) (fun j ↦ (S j).1 = x) d₁ Finset.univ).card : ℝ) / N * f x =
        (N : ℝ)⁻¹ * ((@Finset.filter (Fin N) (fun j ↦ (S j).1 = x) d₂
          Finset.univ).card * f x) := by
    intro d₁ d₂
    rw [card_filter_eq' Finset.univ _ d₁ d₂]
    ring
  exact hcard _ _

/-- When sample inputs are pairwise distinct, `naiveEmpiricalCondEntropy` agrees verbatim with
$\sum_{i \in [N]} \hat{P}_X(x_i) \sum_{c \in [C]} \hat{P}_{Y|X}(c \mid x_i)
\log(1 / \hat{P}_{Y|X}(c \mid x_i))$ (`\label{Eq:MutualInfoNaive}`). -/
theorem naiveEmpiricalCondEntropy_eq_sum_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) :
    naiveEmpiricalCondEntropy S =
      ∑ i : Fin N, (empiricalMarginalX S (S i).1).toReal *
        ∑ c : Fin C,
          empiricalCondReal S (S i).1 c * Real.log (1 / empiricalCondReal S (S i).1 c) := by
  rw [naiveEmpiricalCondEntropy_eq_avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [empiricalMarginalX_toReal_of_distinct hDistinct i]

/-- Nonnegativity of `naiveEmpiricalCondEntropy` for any dataset `S`. -/
theorem naiveEmpiricalCondEntropy_nonneg {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    0 ≤ naiveEmpiricalCondEntropy S := by
  rw [naiveEmpiricalCondEntropy_eq_avg]
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
  refine Finset.sum_nonneg fun c _ ↦ ?_
  rw [empiricalCondReal_eq_toReal S (S i).1 ⟨i, rfl⟩ c]
  have hp_nn : 0 ≤ (empiricalCondY S (S i).1 ⟨i, rfl⟩ c).toReal := ENNReal.toReal_nonneg
  have hp_le : (empiricalCondY S (S i).1 ⟨i, rfl⟩ c).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalCondY S (S i).1 ⟨i, rfl⟩).coe_le_one c)
  rcases eq_or_lt_of_le hp_nn with h0 | hpos
  · rw [← h0]; simp
  · refine mul_nonneg hp_nn ?_
    rw [one_div, Real.log_inv, neg_nonneg]
    exact Real.log_nonpos hpos.le hp_le

/-- When sample inputs are pairwise distinct, `naiveEmpiricalCondEntropy S` vanishes identically. -/
theorem naiveEmpiricalCondEntropy_of_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) :
    naiveEmpiricalCondEntropy S = 0 := by
  rw [naiveEmpiricalCondEntropy_eq_avg]
  have hsum : (∑ i : Fin N, ∑ c : Fin C,
      empiricalCondReal S (S i).1 c * Real.log (1 / empiricalCondReal S (S i).1 c)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [empiricalCondReal_of_distinct hDistinct i c, oneHotCondPMF_toReal]
    split_ifs <;> simp
  rw [hsum, mul_zero]

/-- Naive plug-in empirical mutual information estimate (`\label{Eq:MutualInfoNaive}`):
$H(\hat{P}_Y) - \sum_{x \in S|_x} \hat{P}_X(x) H(\hat{P}_{Y|X}(\cdot \mid x))$. -/
def naiveEmpiricalMI {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (empiricalMarginalY S) - naiveEmpiricalCondEntropy S

/-- Definitional unfolding of `naiveEmpiricalMI`. -/
theorem naiveEmpiricalMI_def {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    naiveEmpiricalMI S =
      InformationTheory.pmfShannonEntropyReal (empiricalMarginalY S) -
        naiveEmpiricalCondEntropy S := by
  unfold naiveEmpiricalMI; rfl

/-- Explicit two-sum formula for `naiveEmpiricalMI` matching `\label{Eq:MutualInfoNaive}`. -/
theorem naiveEmpiricalMI_eq_sum {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    naiveEmpiricalMI S =
      (∑ c : Fin C,
          (empiricalMarginalY S c).toReal * Real.log (1 / (empiricalMarginalY S c).toReal)) -
        naiveEmpiricalCondEntropy S := by
  rw [naiveEmpiricalMI_def, ← crossEntropyReal_self (empiricalMarginalY S), crossEntropyReal_def]

/-- Under pairwise distinct sample inputs, `naiveEmpiricalMI` equals the exact two-term plug-in
difference in `\label{Eq:MutualInfoNaive}`. -/
theorem naiveEmpiricalMI_eq_sum_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) :
    naiveEmpiricalMI S =
      (∑ c : Fin C,
          (empiricalMarginalY S c).toReal * Real.log (1 / (empiricalMarginalY S c).toReal)) -
        ∑ i : Fin N, (empiricalMarginalX S (S i).1).toReal *
          ∑ c : Fin C,
            empiricalCondReal S (S i).1 c * Real.log (1 / empiricalCondReal S (S i).1 c) := by
  rw [naiveEmpiricalMI_eq_sum, naiveEmpiricalCondEntropy_eq_sum_distinct hDistinct]

private lemma sum_empiricalMarginalX_mul_empiricalCondReal {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) (c : Fin C) :
    ∑ x ∈ Finset.univ.image (fun i : Fin N ↦ (S i).1),
        (empiricalMarginalX S x).toReal * empiricalCondReal S x c =
      (empiricalMarginalY S c).toReal := by
  let sC : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (S i).2 = c
  let xs : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image fun i : Fin N ↦ (S i).1
  have hfib : ∑ x ∈ xs, (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card =
      sC.card := by
    have hcard := Finset.sum_card_fiberwise_eq_card_filter sC xs (fun i : Fin N ↦ (S i).1)
    have h1 : ∑ x ∈ xs,
        (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card =
        ∑ x ∈ xs, {i ∈ sC | (S i).1 = x}.card := by
      refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
      ext i
      simp only [sC, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    have h2 : {i ∈ sC | (S i).1 ∈ xs}.card = sC.card := by
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact h1.trans (hcard.trans h2)
  have hterm : ∑ x ∈ xs, (empiricalMarginalX S x).toReal * empiricalCondReal S x c =
      (∑ x ∈ xs,
        ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x ∧ (S i).2 = c).card : ℝ)) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.1 hx
    have hpos : ((Finset.univ.filter fun i : Fin N ↦ (S i).1 = x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2
        ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩).ne'
    rw [empiricalMarginalX_toReal, empiricalCondReal_def]
    field_simp [hpos]
  rw [hterm, ← Nat.cast_sum, hfib, empiricalMarginalY_toReal]

/-- Nonnegativity of `naiveEmpiricalMI` for arbitrary datasets `S` (expressing it as a nonnegative
average of conditional-to-marginal KL divergences). -/
theorem naiveEmpiricalMI_nonneg {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    0 ≤ naiveEmpiricalMI S := by
  classical
  let xs : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image fun i : Fin N ↦ (S i).1
  have hsupp : ∀ (x : xs), (empiricalCondY S x.1
      (by obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2; exact ⟨i, hi⟩)).support ⊆
      (empiricalMarginalY S).support := by
    intro x c hc
    rw [PMF.mem_support_iff, empiricalCondY_apply] at hc
    have hfilt_ne : (Finset.univ.filter fun i : Fin N ↦ (S i).1 = x.1 ∧ (S i).2 = c).card ≠ 0 := by
      intro h0
      simp [h0] at hc
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hfilt_ne)
    rw [Finset.mem_filter] at hi
    rw [PMF.mem_support_iff, empiricalMarginalY_apply]
    have hc_pos : 0 < (Finset.univ.filter fun j : Fin N ↦ (S j).2 = c).card :=
      Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.2.2⟩⟩
    exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 hc_pos.ne', ENNReal.natCast_ne_top N⟩
  have hH_eq : InformationTheory.pmfShannonEntropyReal (empiricalMarginalY S) =
      ∑ x ∈ xs.attach, (empiricalMarginalX S x.1).toReal *
        crossEntropyReal (empiricalCondY S x.1
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2; exact ⟨i, hi⟩))
          (empiricalMarginalY S) := by
    rw [← crossEntropyReal_self (empiricalMarginalY S), crossEntropyReal_def]
    have h1 : ∑ c : Fin C, (empiricalMarginalY S c).toReal *
        Real.log (1 / (empiricalMarginalY S c).toReal) =
        ∑ c : Fin C, (∑ x ∈ xs.attach,
          (empiricalMarginalX S x.1).toReal * empiricalCondReal S x.1 c) *
            Real.log (1 / (empiricalMarginalY S c).toReal) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hs := sum_empiricalMarginalX_mul_empiricalCondReal S c
      rw [← Finset.sum_attach (s := xs)
        (f := fun x ↦ (empiricalMarginalX S x).toReal * empiricalCondReal S x c)] at hs
      rw [hs]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ∃ i : Fin N, (S i).1 = x.1 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2
      exact ⟨i, hi⟩
    rw [crossEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [empiricalCondReal_eq_toReal S x.1 hx c]
    ring
  have hcond_eq : naiveEmpiricalCondEntropy S =
      ∑ x ∈ xs.attach, (empiricalMarginalX S x.1).toReal *
        InformationTheory.pmfShannonEntropyReal (empiricalCondY S x.1
          (by obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2; exact ⟨i, hi⟩)) := by
    rw [naiveEmpiricalCondEntropy_eq_sum, ← Finset.sum_attach (s := xs)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : ∃ i : Fin N, (S i).1 = x.1 := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2
      exact ⟨i, hi⟩
    congr 1
    rw [← crossEntropyReal_self (empiricalCondY S x.1 hx), crossEntropyReal_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [empiricalCondReal_eq_toReal S x.1 hx c]
  rw [naiveEmpiricalMI_def, hH_eq, hcond_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hx : ∃ i : Fin N, (S i).1 = x.1 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.2
    exact ⟨i, hi⟩
  rw [crossEntropyReal_eq_pmfShannonEntropyReal_add_klDivReal (hsupp x)]
  have hdiff : (empiricalMarginalX S x.1).toReal *
      (InformationTheory.pmfShannonEntropyReal (empiricalCondY S x.1 hx) +
        klDivReal (empiricalCondY S x.1 hx) (empiricalMarginalY S)) -
      (empiricalMarginalX S x.1).toReal *
        InformationTheory.pmfShannonEntropyReal (empiricalCondY S x.1 hx) =
      (empiricalMarginalX S x.1).toReal *
        klDivReal (empiricalCondY S x.1 hx) (empiricalMarginalY S) := by ring
  rw [hdiff]
  exact mul_nonneg ENNReal.toReal_nonneg (klDivReal_nonneg (hsupp x))

/-- Under pairwise distinct sample inputs, `naiveEmpiricalMI S` collapses to `H(\hat{P}_Y)`. -/
theorem naiveEmpiricalMI_of_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → (S i).1 ≠ (S j).1) :
    naiveEmpiricalMI S = InformationTheory.pmfShannonEntropyReal (empiricalMarginalY S) := by
  rw [naiveEmpiricalMI_def, naiveEmpiricalCondEntropy_of_distinct hDistinct, sub_zero]

end NaiveEmpiricalMI

/-! ### 3. Empirical Joint Entropy Estimation -/

section JointEntropyEstimation

/-- Empirical joint distribution $\hat{P}_{X,Y}$ on $\mathbb{R}^n \times [C]$ induced by
a sample dataset `S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C`. -/
def empiricalJointPMF {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    PMF (EuclideanSpace ℝ (Fin n) × Fin C) :=
  (PMF.uniformFintype (Fin N)).map S

/-- Definitional unfolding of `empiricalJointPMF`. -/
theorem empiricalJointPMF_def {N n C : ℕ} [NeZero N]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalJointPMF S = (PMF.uniformFintype (Fin N)).map S := by
  unfold empiricalJointPMF; rfl

/-- Pointwise evaluation of `empiricalJointPMF S z` as empirical joint frequency `count(z) / N`. -/
@[simp, grind =]
theorem empiricalJointPMF_apply {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (z : EuclideanSpace ℝ (Fin n) × Fin C) :
    empiricalJointPMF S z =
      ((Finset.univ.filter fun i : Fin N ↦ S i = z).card : ℝ≥0∞) / N := by
  rw [empiricalJointPMF_def, PMF.map_apply, tsum_fintype, Finset.card_filter, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : S i = z
  · simp [hi, PMF.uniformFintype_apply]
  · simp [hi, Ne.symm hi]

/-- Real-valued pointwise evaluation of `empiricalJointPMF S z`. -/
@[grind =]
theorem empiricalJointPMF_toReal {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (z : EuclideanSpace ℝ (Fin n) × Fin C) :
    (empiricalJointPMF S z).toReal =
      ((Finset.univ.filter fun i : Fin N ↦ S i = z).card : ℝ) / N := by
  rw [empiricalJointPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- When all pairs `S i` are distinct, `empiricalJointPMF S (S i) = N⁻¹`. -/
theorem empiricalJointPMF_apply_of_distinct {N n C : ℕ} [NeZero N]
    {S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C}
    (hDistinct : ∀ i j : Fin N, i ≠ j → S i ≠ S j) (i : Fin N) :
    empiricalJointPMF S (S i) = (N : ℝ≥0∞)⁻¹ := by
  classical
  rw [empiricalJointPMF_apply]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ S j = S i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by by_contra hne; exact hDistinct j i hne h, fun h ↦ h ▸ rfl⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_div]

/-- Empirical joint cross-entropy
$H(\hat{P}_{X,Y}, Q_{X,Y}) = \frac{1}{N} \sum_{i=1}^N \log(1 / Q_{X,Y}(x_i, y_i))$. -/
def empiricalJointCrossEnt {N n C : ℕ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / Q_XY (S i).1 (S i).2)

/-- Definitional unfolding of `empiricalJointCrossEnt`. -/
theorem empiricalJointCrossEnt_def {N n C : ℕ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalJointCrossEnt S Q_XY =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / Q_XY (S i).1 (S i).2) := by
  unfold empiricalJointCrossEnt; rfl

/-- Grouping `empiricalJointCrossEnt` over distinct pairs in `S` expresses it as the cross-entropy
against `empiricalJointPMF S` (`\label{Eq:JointEntropyEstimation}`). -/
theorem empiricalJointCrossEnt_eq_sum_empiricalJointPMF {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalJointCrossEnt S Q_XY =
      ∑ z ∈ Finset.univ.image S,
        (empiricalJointPMF S z).toReal * Real.log (1 / Q_XY z.1 z.2) := by
  rw [empiricalJointCrossEnt_def]
  have hfib : ∑ i : Fin N, Real.log (1 / Q_XY (S i).1 (S i).2) =
      ∑ z ∈ Finset.univ.image S,
        ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ S j = z),
          Real.log (1 / Q_XY (S i).1 (S i).2) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image S)
      (g := S) (fun i _ ↦ Finset.mem_image_of_mem S (Finset.mem_univ i))
      (fun i ↦ Real.log (1 / Q_XY (S i).1 (S i).2))).symm
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun j : Fin N ↦ S j = z),
        Real.log (1 / Q_XY (S i).1 (S i).2) =
      ∑ _i ∈ Finset.univ.filter (fun j : Fin N ↦ S j = z), Real.log (1 / Q_XY z.1 z.2) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, empiricalJointPMF_toReal]
  ring

/-- Parameterized joint entropy estimation objective (`\label{Eq:JointEntropyEstimation}`):
$\inf_{\theta_{X,Y} \in \Theta} H(\hat{P}_{X,Y}, Q_{X,Y}(X, Y; \theta_{X,Y}))$. -/
def empiricalJointEntropyEst {N n C : ℕ} {Θ : Type*}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : Θ → EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ⨅ θ : Θ, empiricalJointCrossEnt S (Q_XY θ)

/-- Definitional unfolding of `empiricalJointEntropyEst`. -/
theorem empiricalJointEntropyEst_def {N n C : ℕ} {Θ : Type*}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : Θ → EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    empiricalJointEntropyEst S Q_XY = ⨅ θ : Θ, empiricalJointCrossEnt S (Q_XY θ) := by
  unfold empiricalJointEntropyEst; rfl

/-- When the joint model factors as $Q_{X,Y}(x, y) = Q_X(x) Q_{Y|X}(y \mid x)$ with strictly
positive factors on the dataset `S`, `empiricalJointCrossEnt` splits into the marginal input
cross-entropy objective plus the one-hot conditional cross-entropy loss `empiricalCelLoss`. -/
theorem empiricalJointCrossEnt_mul_eq {N n C : ℕ}
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_X : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q_YX : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hX : ∀ i : Fin N, 0 < Q_X (S i).1)
    (hYX : ∀ i : Fin N, 0 < Q_YX (S i).1 (S i).2) :
    empiricalJointCrossEnt S (fun x y ↦ Q_X x * Q_YX x y) =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (1 / Q_X (S i).1)) +
        empiricalCelLoss S (fun i c ↦ (oneHotCondPMF (S i).2 c).toReal) Q_YX := by
  rw [empiricalJointCrossEnt_def, empiricalCelLoss_oneHot, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Q_X (S i).1)⁻¹ ≠ 0 := inv_ne_zero (hX i).ne'
  have h2 : (Q_YX (S i).1 (S i).2)⁻¹ ≠ 0 := inv_ne_zero (hYX i).ne'
  rw [one_div, one_div, one_div, mul_inv, Real.log_mul h1 h2]

/-- Discrete Gibbs lower bound on the finite dataset support: whenever `Q_XY` is strictly
positive on `Finset.univ.image S` and has total mass at most `1` there, the Shannon entropy of
`empiricalJointPMF S` lower-bounds `empiricalJointCrossEnt S Q_XY`. -/
theorem sum_empiricalJointPMF_entropy_le_empiricalJointCrossEnt {N n C : ℕ} [NeZero N]
    [DecidableEq (EuclideanSpace ℝ (Fin n))]
    (S : Fin N → EuclideanSpace ℝ (Fin n) × Fin C)
    (Q_XY : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hQ_pos : ∀ z ∈ Finset.univ.image S, 0 < Q_XY z.1 z.2)
    (hQ_sum : ∑ z ∈ Finset.univ.image S, Q_XY z.1 z.2 ≤ 1) :
    ∑ z ∈ Finset.univ.image S,
        (empiricalJointPMF S z).toReal * Real.log (1 / (empiricalJointPMF S z).toReal) ≤
      empiricalJointCrossEnt S Q_XY := by
  let T : Finset (EuclideanSpace ℝ (Fin n) × Fin C) := Finset.univ.image S
  let pT : T → ℝ := fun z ↦ (empiricalJointPMF S z.1).toReal
  let qT : T → ℝ := fun z ↦ Q_XY z.1.1 z.1.2
  have hp_sum : ∑ z : T, pT z = 1 := by
    have hsum_img : ∑ z ∈ T, (empiricalJointPMF S z).toReal = 1 := by
      have hcongr : ∑ z ∈ T, (empiricalJointPMF S z).toReal =
          ∑ z ∈ T, ((Finset.univ.filter fun i : Fin N ↦ S i = z).card : ℝ) / N :=
        Finset.sum_congr rfl fun z _ ↦ empiricalJointPMF_toReal S z
      rw [hcongr, ← Finset.sum_div, ← Nat.cast_sum]
      have hpart : ∑ z ∈ T, (Finset.univ.filter fun i : Fin N ↦ S i = z).card = N := by
        have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N)) T S
        have h' : {i ∈ (Finset.univ : Finset (Fin N)) | S i ∈ T}.card = N := by
          have : {i ∈ (Finset.univ : Finset (Fin N)) | S i ∈ T} = Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Finset.mem_image_of_mem S (Finset.mem_univ i)
          rw [this, Finset.card_univ, Fintype.card_fin]
        simpa [Finset.filter_univ_mem] using h.trans h'
      rw [hpart, div_self (Nat.cast_ne_zero.2 (NeZero.ne N))]
    have h_att := Finset.sum_attach (s := T) (f := fun z ↦ (empiricalJointPMF S z).toReal)
    have h_univ : ∑ z : T, pT z = ∑ z ∈ T.attach, pT z := by rw [Finset.univ_eq_attach]
    exact h_univ.trans (h_att.trans hsum_img)
  have hsum_le : ∑ z : T, qT z ≤ ∑ z : T, pT z := by
    rw [hp_sum]
    have h_att := Finset.sum_attach (s := T) (f := fun z ↦ Q_XY z.1 z.2)
    have h_univ : ∑ z : T, qT z = ∑ z ∈ T.attach, qT z := by rw [Finset.univ_eq_attach]
    exact (h_univ.trans h_att).le.trans hQ_sum
  have hkl := InformationTheory.discreteKLDiv_nonneg_of_sum_le
    (p := pT) (q := qT) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun z ↦ (hQ_pos z.1 z.2).le) hsum_le (fun z hz ↦ absurd hz (hQ_pos z.1 z.2).ne')
  rw [InformationTheory.discreteKLDiv_eq_sum] at hkl
  have hsplit : ∑ z : T, pT z * Real.log (pT z / qT z) =
      (∑ z : T, pT z * Real.log (1 / qT z)) - ∑ z : T, pT z * Real.log (1 / pT z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_lt_of_le (show 0 ≤ pT z from ENNReal.toReal_nonneg) with h0 | hp_pos
    · rw [← h0]; simp
    · have hq_pos : 0 < qT z := hQ_pos z.1 z.2
      rw [Real.log_div hp_pos.ne' hq_pos.ne', one_div, one_div, Real.log_inv, Real.log_inv]
      ring
  rw [hsplit, sub_nonneg] at hkl
  have hL : ∑ z : T, pT z * Real.log (1 / pT z) =
      ∑ z ∈ T, (empiricalJointPMF S z).toReal *
        Real.log (1 / (empiricalJointPMF S z).toReal) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (s := T)
      (f := fun z ↦ (empiricalJointPMF S z).toReal *
        Real.log (1 / (empiricalJointPMF S z).toReal))
  have hR : ∑ z : T, pT z * Real.log (1 / qT z) =
      ∑ z ∈ T, (empiricalJointPMF S z).toReal * Real.log (1 / Q_XY z.1 z.2) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (s := T)
      (f := fun z ↦ (empiricalJointPMF S z).toReal * Real.log (1 / Q_XY z.1 z.2))
  rw [hL, hR] at hkl
  rw [empiricalJointCrossEnt_eq_sum_empiricalJointPMF]
  exact hkl

end JointEntropyEstimation

end Papers.arxiv_2210_01000

end
