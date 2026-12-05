module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Hybrid Continuous-Discrete Information-Theoretic Quantities and Decomposition Identities

This module formalizes the foundational information-theoretic definitions and identities for hybrid
continuous-discrete joint distributions $p_{X,Y}$ on $\mathbb{R}^n \times Y$ (with feature space
`EuclideanSpace ℝ (Fin n)` and finite label alphabet `Y`) from Section 2, Appendix A, and
Appendix C of Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, and Wei Shao,
*"Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep
Learning Classification Systems"* (`arXiv:2209.10058v1`).

## Main declarations

- `Papers.«arxiv-2209.10058».hybridMarginalX`, `Papers.«arxiv-2209.10058».hybridMarginalY`,
  `Papers.«arxiv-2209.10058».hybridCondY`, `Papers.«arxiv-2209.10058».hybridCondX`: marginal
  feature density $p_X(x) = \sum_{y \in Y} p(x, y)$, marginal label distribution
  $P_Y(y) = \int_{\mathbb{R}^n} p(x, y)\,dx$, conditional label distribution
  $P_{Y|X}(y|x) = p(x, y) / p_X(x)$, and class-conditional feature density
  $p_{X|Y}(x|y) = p(x, y) / P_Y(y)$, with Bayes factorization identities.
- `Papers.«arxiv-2209.10058».IsHybridJointPDF`: predicate characterizing a valid hybrid joint
  probability density on `EuclideanSpace ℝ (Fin n) × Y`.
- `Papers.«arxiv-2209.10058».hybridMutualInfo`, `Papers.«arxiv-2209.10058».hybridDiffEntropy`,
  `Papers.«arxiv-2209.10058».discreteEntropy`, `Papers.«arxiv-2209.10058».instCondDiffEntropy`,
  `Papers.«arxiv-2209.10058».condDiffEntropy`, `Papers.«arxiv-2209.10058».instCondEntropy`,
  `Papers.«arxiv-2209.10058».hybridCondEntropy`, `Papers.«arxiv-2209.10058».contCrossEntropyOn`,
  `Papers.«arxiv-2209.10058».contCrossEntropy`, `Papers.«arxiv-2209.10058».discreteCrossEntropy`,
  `Papers.«arxiv-2209.10058».condCrossEntropyY`, `Papers.«arxiv-2209.10058».condCrossEntropyX`.
- `Papers.«arxiv-2209.10058».hybridMutualInfo_eq_discreteEntropy_sub_hybridCondEntropy`,
  `Papers.«arxiv-2209.10058».hybridMutualInfo_eq_hybridDiffEntropy_sub_condDiffEntropy`,
  `Papers.«arxiv-2209.10058».hybridMutualInfo_eq_sub_condEntropy_and_sub_condDiffEntropy`:
  Theorem 1 ($I(X; Y) = H(Y) - H(Y|X)$ and $I(X; Y) = h(X) - h(X|Y)$).
- `Papers.«arxiv-2209.10058».gaussianMixtureHybridPDF`,
  `Papers.«arxiv-2209.10058».exists_multiClass_gaussianMixture_hybridMutualInfo_decomp`: concrete
  multi-class isotropic Gaussian-mixture hybrid joint densities instantiating `IsHybridJointPDF`
  and both Theorem 1 decomposition identities.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- Section 2 (`\label{Sec:Preliminaries}`, `\eqref{Eq:MutualInfoDefn}`) and Appendix A
  (`\label{Definition:MI}`): `hybridMarginalX`, `hybridMarginalY`, `hybridCondY`, `hybridCondX`,
  `IsHybridJointPDF`, `hybridMutualInfo`.
- Appendix A (`\label{Definition:Ent}`, `\eqref{Defn:DifferentialEntropy}`, `\eqref{Defn:Entropy}`):
  `hybridDiffEntropy`, `discreteEntropy`.
- Section 2 & Appendix A (`\label{Definition:ConditionalEnt}`,
  `\eqref{Defn:ConditionalDifferentialEnt}`, `\eqref{Defn:InstcConditionalDifferentialEnt}`,
  `\eqref{Defn:InstcConditionalEnt}`): `instCondDiffEntropy`, `condDiffEntropy`, `instCondEntropy`,
  `hybridCondEntropy`.
- Appendix A (`\label{Definition:CrossEntropy}`): `contCrossEntropyOn`, `contCrossEntropy`,
  `discreteCrossEntropy`, `pmfCrossEntropy_eq_ofReal_discreteCrossEntropy`.
- Section 2 & Appendix A (`\label{Definition:ConditionalCrossEntropy}`): `condCrossEntropyY`,
  `condCrossEntropyX`.
- Section 2 (`\label{Thm:ITQuantitiesConnections}`) & Appendix C (`\label{Sec:ITQttRlt}`,
  `\eqref{Eq:MI&ConditionalDifferentialEntrp}`):
  `hybridMutualInfo_eq_discreteEntropy_sub_hybridCondEntropy`,
  `hybridMutualInfo_eq_hybridDiffEntropy_sub_condDiffEntropy`,
  `hybridMutualInfo_eq_sub_condEntropy_and_sub_condDiffEntropy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hybrid Joint Distributions, Marginals, Conditionals, and Bayes Factorizations -/

section HybridDistributions

variable {n : ℕ} {Y : Type*}

/-- Marginal feature density $p_X(x) = \sum_{y \in Y} p(x, y)$ of a hybrid continuous-discrete
joint density $p : \mathbb{R}^n \to Y \to \mathbb{R}$. -/
def hybridMarginalX [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ y : Y, p x y

/-- Definitional unfolding of `hybridMarginalX`. -/
theorem hybridMarginalX_def [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : hybridMarginalX p x = ∑ y : Y, p x y := by rfl

/-- Pointwise evaluation of `hybridMarginalX`. -/
@[simp] theorem hybridMarginalX_apply [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : hybridMarginalX p x = ∑ y : Y, p x y := by rfl

/-- Nonnegativity of `hybridMarginalX p x` when `p x y ≥ 0` for all `y`. -/
theorem hybridMarginalX_nonneg [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y : Y, 0 ≤ p x y) : 0 ≤ hybridMarginalX p x :=
  Finset.sum_nonneg fun y _ ↦ hnn y

/-- Each joint component `p x y` is bounded above by `hybridMarginalX p x` when `p x · ≥ 0`. -/
theorem le_hybridMarginalX [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y' : Y, 0 ≤ p x y') (y : Y) :
    p x y ≤ hybridMarginalX p x :=
  Finset.single_le_sum (fun y' _ ↦ hnn y') (Finset.mem_univ y)

/-- Strict positivity of `hybridMarginalX p x` whenever some component `p x y` is positive and
all components at `x` are nonnegative. -/
theorem hybridMarginalX_pos_of_pos [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : Y} (hnn : ∀ y' : Y, 0 ≤ p x y') (hpos : 0 < p x y) :
    0 < hybridMarginalX p x :=
  lt_of_lt_of_le hpos (le_hybridMarginalX hnn y)

/-- If `p x · ≥ 0` and `hybridMarginalX p x = 0`, then `p x y = 0` for every `y : Y`. -/
theorem eq_zero_of_hybridMarginalX_eq_zero [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y' : Y, 0 ≤ p x y') (hx : hybridMarginalX p x = 0)
    (y : Y) : p x y = 0 :=
  le_antisymm ((le_hybridMarginalX hnn y).trans_eq hx) (hnn y)

/-- Integrability of `hybridMarginalX p` from classwise integrability of `p`. -/
theorem integrable_hybridMarginalX [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hint : ∀ y : Y, Integrable (fun x ↦ p x y) volume) : Integrable (hybridMarginalX p) volume :=
  integrable_finsetSum Finset.univ fun y _ ↦ hint y

/-- Integral of `hybridMarginalX p` equals the sum of the class integrals. -/
theorem integral_hybridMarginalX [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hint : ∀ y : Y, Integrable (fun x ↦ p x y) volume) :
    ∫ x, hybridMarginalX p x = ∑ y : Y, ∫ x, p x y :=
  integral_finsetSum Finset.univ fun y _ ↦ hint y

/-- Marginal label probability $P_Y(y) = \int_{\mathbb{R}^n} p(x, y)\,dx$ of a hybrid
continuous-discrete joint density $p : \mathbb{R}^n \to Y \to \mathbb{R}$. -/
def hybridMarginalY (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) : ℝ := ∫ x, p x y

/-- Definitional unfolding of `hybridMarginalY`. -/
theorem hybridMarginalY_def (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) :
    hybridMarginalY p y = ∫ x, p x y := by rfl

/-- Pointwise evaluation of `hybridMarginalY`. -/
@[simp] theorem hybridMarginalY_apply (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) :
    hybridMarginalY p y = ∫ x, p x y := by rfl

/-- Nonnegativity of `hybridMarginalY p y` when `p x y ≥ 0` for all `x`. -/
theorem hybridMarginalY_nonneg {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hnn : ∀ x, 0 ≤ p x y) : 0 ≤ hybridMarginalY p y := integral_nonneg hnn

/-- If `p · y ≥ 0` is integrable and `hybridMarginalY p y = 0`, then `p x y = 0` almost
everywhere. -/
theorem ae_eq_zero_of_hybridMarginalY_eq_zero {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hnn : ∀ x, 0 ≤ p x y) (hint : Integrable (fun x ↦ p x y) volume)
    (hy : hybridMarginalY p y = 0) : ∀ᵐ x ∂volume, p x y = 0 :=
  (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hint).mp hy

/-- Conditional label distribution $P_{Y|X}(y|x) = p(x, y) / p_X(x)$ given feature realization
$x$. -/
def hybridCondY [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := p x y / hybridMarginalX p x

/-- Definitional unfolding of `hybridCondY`. -/
theorem hybridCondY_def [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y)
    (x : EuclideanSpace ℝ (Fin n)) : hybridCondY p y x = p x y / hybridMarginalX p x := by rfl

/-- Pointwise evaluation of `hybridCondY`. -/
@[simp] theorem hybridCondY_apply [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (y : Y) (x : EuclideanSpace ℝ (Fin n)) :
    hybridCondY p y x = p x y / hybridMarginalX p x := by rfl

/-- Nonnegativity of `hybridCondY p y x` when `p x · ≥ 0`. -/
theorem hybridCondY_nonneg [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y' : Y, 0 ≤ p x y') (y : Y) :
    0 ≤ hybridCondY p y x := div_nonneg (hnn y) (hybridMarginalX_nonneg hnn)

/-- Upper bound `hybridCondY p y x ≤ 1` when `p x · ≥ 0`. -/
theorem hybridCondY_le_one [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y' : Y, 0 ≤ p x y') (y : Y) :
    hybridCondY p y x ≤ 1 :=
  div_le_one_of_le₀ (le_hybridMarginalX hnn y) (hybridMarginalX_nonneg hnn)

/-- Whenever `hybridMarginalX p x ≠ 0`, the conditional label probabilities sum to `1`. -/
theorem sum_hybridCondY [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : hybridMarginalX p x ≠ 0) :
    ∑ y : Y, hybridCondY p y x = 1 := by
  simp_rw [hybridCondY_def]; rw [← Finset.sum_div, ← hybridMarginalX_def, div_self hx]

/-- Bayes factorization $p_X(x) P_{Y|X}(y|x) = p(x, y)$ when $p_X(x) \ne 0$. -/
theorem hybridMarginalX_mul_hybridCondY_of_ne_zero [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : hybridMarginalX p x ≠ 0) (y : Y) :
    hybridMarginalX p x * hybridCondY p y x = p x y := mul_div_cancel₀ (p x y) hx

/-- Unconditional Bayes factorization $p_X(x) P_{Y|X}(y|x) = p(x, y)$ for nonnegative joint
densities $p(x, \cdot) \ge 0$. -/
theorem hybridMarginalX_mul_hybridCondY [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnn : ∀ y' : Y, 0 ≤ p x y') (y : Y) :
    hybridMarginalX p x * hybridCondY p y x = p x y := by
  by_cases hx : hybridMarginalX p x = 0
  · rw [hx, eq_zero_of_hybridMarginalX_eq_zero hnn hx y, zero_mul]
  · exact hybridMarginalX_mul_hybridCondY_of_ne_zero hx y

/-- Class-conditional feature density $p_{X|Y}(x|y) = p(x, y) / P_Y(y)$ given label $y$. -/
def hybridCondX (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ := p x y / hybridMarginalY p y

/-- Definitional unfolding of `hybridCondX`. -/
theorem hybridCondX_def (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    hybridCondX p x y = p x y / hybridMarginalY p y := by rfl

/-- Pointwise evaluation of `hybridCondX`. -/
@[simp] theorem hybridCondX_apply (p : EuclideanSpace ℝ (Fin n) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    hybridCondX p x y = p x y / hybridMarginalY p y := by rfl

/-- Nonnegativity of `hybridCondX p x y` when `p · y ≥ 0`. -/
theorem hybridCondX_nonneg {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hnn : ∀ x', 0 ≤ p x' y) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hybridCondX p x y :=
  div_nonneg (hnn x) (hybridMarginalY_nonneg hnn)

/-- Integrability of `fun x ↦ hybridCondX p x y` from integrability of `fun x ↦ p x y`. -/
theorem integrable_hybridCondX {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hint : Integrable (fun x ↦ p x y) volume) : Integrable (fun x ↦ hybridCondX p x y) volume :=
  hint.div_const (hybridMarginalY p y)

/-- Whenever `hybridMarginalY p y ≠ 0`, the class-conditional feature density integrates to `1`. -/
theorem integral_hybridCondX {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hy : hybridMarginalY p y ≠ 0) : ∫ x, hybridCondX p x y = 1 := by
  simp_rw [hybridCondX_def]; rw [integral_div, ← hybridMarginalY_def, div_self hy]

/-- Bayes factorization $P_Y(y) p_{X|Y}(x|y) = p(x, y)$ when $P_Y(y) \ne 0$. -/
theorem hybridMarginalY_mul_hybridCondX {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) {y : Y} (hy : hybridMarginalY p y ≠ 0) :
    hybridMarginalY p y * hybridCondX p x y = p x y := mul_div_cancel₀ (p x y) hy

/-- Almost-everywhere Bayes factorization $P_Y(y) p_{X|Y}(x|y) = p(x, y)$ for nonnegative
integrable $p(\cdot, y)$. -/
theorem ae_hybridMarginalY_mul_hybridCondX {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} {y : Y}
    (hnn : ∀ x, 0 ≤ p x y) (hint : Integrable (fun x ↦ p x y) volume) :
    ∀ᵐ x ∂volume, hybridMarginalY p y * hybridCondX p x y = p x y := by
  by_cases hy : hybridMarginalY p y = 0
  · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero hnn hint hy] with x hx
    rw [hy, hx, zero_mul]
  · exact ae_of_all _ fun x ↦ hybridMarginalY_mul_hybridCondX x hy

/-- `p : EuclideanSpace ℝ (Fin n) → Y → ℝ` is a hybrid continuous-discrete joint probability
density: pointwise nonnegative, integrable in `x` for each class `y : Y`, and of unit total mass
`∑ y : Y, ∫ x, p x y = 1`. -/
def IsHybridJointPDF [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ y, Integrable (fun x ↦ p x y) volume) ∧ ∑ y : Y, ∫ x, p x y = 1

/-- Definitional unfolding of `IsHybridJointPDF`. -/
theorem isHybridJointPDF_def [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    IsHybridJointPDF p ↔
      (∀ x y, 0 ≤ p x y) ∧ (∀ y, Integrable (fun x ↦ p x y) volume) ∧
        ∑ y : Y, ∫ x, p x y = 1 := Iff.rfl

/-- Simp characterization of `IsHybridJointPDF`. -/
@[simp] theorem isHybridJointPDF_iff [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} :
    IsHybridJointPDF p ↔
      (∀ x y, 0 ≤ p x y) ∧ (∀ y, Integrable (fun x ↦ p x y) volume) ∧
        ∑ y : Y, ∫ x, p x y = 1 := Iff.rfl

/-- Pointwise nonnegativity of a hybrid joint probability density. -/
theorem IsHybridJointPDF.nonneg [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (x : EuclideanSpace ℝ (Fin n)) (y : Y) : 0 ≤ p x y := hp.1 x y

/-- Classwise integrability of a hybrid joint probability density. -/
theorem IsHybridJointPDF.integrable [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) (y : Y) : Integrable (fun x ↦ p x y) volume := hp.2.1 y

/-- Unit total mass of a hybrid joint probability density. -/
theorem IsHybridJointPDF.sum_integral_eq_one [Fintype Y] {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hp : IsHybridJointPDF p) : ∑ y : Y, ∫ x, p x y = 1 := hp.2.2

/-- The marginal label probabilities of a hybrid joint probability density sum to `1`. -/
theorem IsHybridJointPDF.sum_hybridMarginalY_eq_one [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) :
    ∑ y : Y, hybridMarginalY p y = 1 := hp.2.2

/-- Pointwise nonnegativity of the marginal feature density `hybridMarginalX p`. -/
theorem IsHybridJointPDF.hybridMarginalX_nonneg [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hybridMarginalX p x :=
  Papers.arxiv_2209_10058.hybridMarginalX_nonneg (hp.nonneg x)

/-- Integrability of the marginal feature density `hybridMarginalX p`. -/
theorem IsHybridJointPDF.integrable_hybridMarginalX [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) :
    Integrable (hybridMarginalX p) volume :=
  Papers.arxiv_2209_10058.integrable_hybridMarginalX hp.integrable

/-- The marginal feature density `hybridMarginalX p` integrates to `1`. -/
theorem IsHybridJointPDF.integral_hybridMarginalX_eq_one [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) :
    ∫ x, hybridMarginalX p x = 1 :=
  (Papers.arxiv_2209_10058.integral_hybridMarginalX hp.integrable).trans hp.sum_integral_eq_one

/-- The marginal feature density `hybridMarginalX p` of a hybrid joint probability density is a
Lebesgue probability density on `EuclideanSpace ℝ (Fin n)`. -/
theorem IsHybridJointPDF.isProbabilityDensity_hybridMarginalX [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) :
    IsProbabilityDensity (hybridMarginalX p) :=
  ⟨hp.hybridMarginalX_nonneg, hp.integrable_hybridMarginalX, hp.integral_hybridMarginalX_eq_one⟩

/-- Nonnegativity of the marginal label probability `hybridMarginalY p y`. -/
theorem IsHybridJointPDF.hybridMarginalY_nonneg [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) (y : Y) :
    0 ≤ hybridMarginalY p y :=
  Papers.arxiv_2209_10058.hybridMarginalY_nonneg fun x ↦ hp.nonneg x y

/-- Every marginal label probability `hybridMarginalY p y` is at most `1`. -/
theorem IsHybridJointPDF.hybridMarginalY_le_one [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) (y : Y) :
    hybridMarginalY p y ≤ 1 := by
  rw [← hp.sum_hybridMarginalY_eq_one]
  exact Finset.single_le_sum (fun y' _ ↦ hp.hybridMarginalY_nonneg y') (Finset.mem_univ y)

/-- For any class `y` with positive marginal probability `hybridMarginalY p y ≠ 0`, the
class-conditional feature density `fun x ↦ hybridCondX p x y` is a Lebesgue probability density. -/
theorem IsHybridJointPDF.isProbabilityDensity_hybridCondX [Fintype Y]
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p) {y : Y}
    (hy : hybridMarginalY p y ≠ 0) : IsProbabilityDensity (fun x ↦ hybridCondX p x y) :=
  ⟨hybridCondX_nonneg (fun x ↦ hp.nonneg x y), integrable_hybridCondX (hp.integrable y),
    integral_hybridCondX hy⟩

/-- Non-tautology witness: the zero function is not a hybrid joint probability density. -/
theorem not_isHybridJointPDF_zero [Fintype Y] :
    ¬ IsHybridJointPDF (0 : EuclideanSpace ℝ (Fin n) → Y → ℝ) := fun h ↦ by
  have h1 := h.sum_integral_eq_one; simp at h1

end HybridDistributions

/-! ### 2. Information-Theoretic Quantities for Hybrid Distributions -/

section InformationQuantities

variable {n : ℕ} {Y : Type*}

/-- Hybrid mutual information
$$I(X; Y) = \int_{\mathbb{R}^n} \sum_{y \in Y} p(x, y) \log\left(\frac{p(x, y)}{p_X(x) P_Y(y)}
\right)\,dx$$
between a continuous feature vector $X \in \mathbb{R}^n$ and a discrete label $Y$ under joint
density $p$ (`\eqref{Eq:MutualInfoDefn}`, `\label{Definition:MI}`). -/
def hybridMutualInfo [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) : ℝ :=
  ∫ x, ∑ y : Y, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y))

/-- Definitional unfolding of `hybridMutualInfo`. -/
theorem hybridMutualInfo_def [Fintype Y] (p : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    hybridMutualInfo p =
      ∫ x, ∑ y : Y, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) := by rfl

/-- Differential entropy $h(X) = -\int_{\mathbb{R}^n} p_X(x) \log(p_X(x))\,dx$ of a continuous
density $p_X : \mathbb{R}^n \to \mathbb{R}$ (`\eqref{Defn:DifferentialEntropy}`). -/
def hybridDiffEntropy (pX : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := -∫ x, pX x * Real.log (pX x)

/-- Definitional unfolding of `hybridDiffEntropy`. -/
theorem hybridDiffEntropy_def (pX : EuclideanSpace ℝ (Fin n) → ℝ) :
    hybridDiffEntropy pX = -∫ x, pX x * Real.log (pX x) := by rfl

/-- Reciprocal-logarithm representation $h(X) = \int_{\mathbb{R}^n} p_X(x) \log(1 / p_X(x))\,dx$
of differential entropy. -/
theorem hybridDiffEntropy_eq_integral_mul_log_one_div (pX : EuclideanSpace ℝ (Fin n) → ℝ) :
    hybridDiffEntropy pX = ∫ x, pX x * Real.log (1 / pX x) := by
  rw [hybridDiffEntropy_def, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [one_div, Real.log_inv, mul_neg])

/-- `hybridDiffEntropy` coincides with `shannonDiffEntropy` on `EuclideanSpace ℝ (Fin n)`. -/
@[simp] theorem hybridDiffEntropy_eq_shannonDiffEntropy
    (pX : EuclideanSpace ℝ (Fin n) → ℝ) : hybridDiffEntropy pX = shannonDiffEntropy pX := by rfl

/-- Discrete Shannon entropy $H(Y) = -\sum_{y \in Y} P_Y(y) \log(P_Y(y))$ of a discrete
distribution $P_Y : Y \to \mathbb{R}$ (`\eqref{Defn:Entropy}`). -/
def discreteEntropy [Fintype Y] (PY : Y → ℝ) : ℝ := -∑ y : Y, PY y * Real.log (PY y)

/-- Definitional unfolding of `discreteEntropy`. -/
theorem discreteEntropy_def [Fintype Y] (PY : Y → ℝ) :
    discreteEntropy PY = -∑ y : Y, PY y * Real.log (PY y) := by rfl

/-- Reciprocal-logarithm representation $H(Y) = \sum_{y \in Y} P_Y(y) \log(1 / P_Y(y))$ of
discrete entropy. -/
theorem discreteEntropy_eq_sum_mul_log_one_div [Fintype Y] (PY : Y → ℝ) :
    discreteEntropy PY = ∑ y : Y, PY y * Real.log (1 / PY y) := by
  rw [discreteEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [one_div, Real.log_inv, mul_neg]

/-- Representation of `discreteEntropy` in terms of `Real.negMulLog`. -/
theorem discreteEntropy_eq_sum_negMulLog [Fintype Y] (PY : Y → ℝ) :
    discreteEntropy PY = ∑ y : Y, Real.negMulLog (PY y) := by
  rw [discreteEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [Real.negMulLog, neg_mul]

/-- For a probability mass function `p : PMF Y`, `discreteEntropy (fun y ↦ (p y).toReal)` equals
`pmfShannonEntropyReal p`. -/
@[simp] theorem discreteEntropy_pmf_toReal [Fintype Y] (p : PMF Y) :
    discreteEntropy (fun y ↦ (p y).toReal) = pmfShannonEntropyReal p :=
  discreteEntropy_eq_sum_negMulLog _

/-- Nonnegativity of `discreteEntropy PY` when `0 ≤ PY y ≤ 1` for all `y : Y`. -/
theorem discreteEntropy_nonneg [Fintype Y] {PY : Y → ℝ}
    (hnn : ∀ y, 0 ≤ PY y) (hle : ∀ y, PY y ≤ 1) : 0 ≤ discreteEntropy PY := by
  rw [discreteEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun y _ ↦ Real.negMulLog_nonneg (hnn y) (hle y)

/-- Instance conditional differential entropy
$h(X|y) = \int_{\mathbb{R}^n} p(x|y) \log(1 / p(x|y))\,dx$ at label realization $y \in Y$
(`\eqref{Defn:InstcConditionalDifferentialEnt}`). -/
def instCondDiffEntropy (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) : ℝ :=
  ∫ x, pXcY x y * Real.log (1 / pXcY x y)

/-- Definitional unfolding of `instCondDiffEntropy`. -/
theorem instCondDiffEntropy_def (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) :
    instCondDiffEntropy pXcY y = ∫ x, pXcY x y * Real.log (1 / pXcY x y) := by rfl

/-- `instCondDiffEntropy pXcY y` equals `hybridDiffEntropy (fun x ↦ pXcY x y)`. -/
theorem instCondDiffEntropy_eq_hybridDiffEntropy
    (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) (y : Y) :
    instCondDiffEntropy pXcY y = hybridDiffEntropy (fun x ↦ pXcY x y) :=
  (hybridDiffEntropy_eq_integral_mul_log_one_div _).symm

/-- Conditional differential entropy
$h(X|Y) = \sum_{y \in Y} P_Y(y) \int_{\mathbb{R}^n} p(x|y) \log(1 / p(x|y))\,dx$
(`\eqref{Defn:ConditionalDifferentialEnt}`). -/
def condDiffEntropy [Fintype Y] (PY : Y → ℝ)
    (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) : ℝ := ∑ y : Y, PY y * instCondDiffEntropy pXcY y

/-- Definitional unfolding of `condDiffEntropy`. -/
theorem condDiffEntropy_def [Fintype Y] (PY : Y → ℝ)
    (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    condDiffEntropy PY pXcY = ∑ y : Y, PY y * instCondDiffEntropy pXcY y := by rfl

/-- Explicit sum-of-integrals formula for `condDiffEntropy`. -/
theorem condDiffEntropy_eq_sum_integral [Fintype Y] (PY : Y → ℝ)
    (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    condDiffEntropy PY pXcY =
      ∑ y : Y, PY y * ∫ x, pXcY x y * Real.log (1 / pXcY x y) := by rfl

/-- Instance conditional discrete entropy
$H(Y|x) = \sum_{y \in Y} P(y|x) \log(1 / P(y|x))$ at feature realization $x \in \mathbb{R}^n$
(`\eqref{Defn:InstcConditionalEnt}`). -/
def instCondEntropy [Fintype Y] (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ y : Y, PYcX y x * Real.log (1 / PYcX y x)

/-- Definitional unfolding of `instCondEntropy`. -/
theorem instCondEntropy_def [Fintype Y] (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    instCondEntropy PYcX x = ∑ y : Y, PYcX y x * Real.log (1 / PYcX y x) := by rfl

/-- `instCondEntropy PYcX x` equals `discreteEntropy (fun y ↦ PYcX y x)`. -/
theorem instCondEntropy_eq_discreteEntropy [Fintype Y]
    (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    instCondEntropy PYcX x = discreteEntropy (fun y ↦ PYcX y x) :=
  (discreteEntropy_eq_sum_mul_log_one_div _).symm

/-- Conditional discrete entropy
$H(Y|X) = \int_{\mathbb{R}^n} p_X(x) \sum_{y \in Y} P(y|x) \log(1 / P(y|x))\,dx$
(`\label{Definition:ConditionalEnt}`). -/
def hybridCondEntropy [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := ∫ x, pX x * instCondEntropy PYcX x

/-- Definitional unfolding of `hybridCondEntropy`. -/
theorem hybridCondEntropy_def [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    hybridCondEntropy pX PYcX = ∫ x, pX x * instCondEntropy PYcX x := by rfl

/-- Explicit integral-of-sums formula for `hybridCondEntropy`. -/
theorem hybridCondEntropy_eq_integral_sum [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    hybridCondEntropy pX PYcX =
      ∫ x, pX x * ∑ y : Y, PYcX y x * Real.log (1 / PYcX y x) := by rfl

/-- Continuous cross-entropy $h(p_X, q_X) = \int_\Omega p_X(x) \log(1 / q_X(x))\,dx$ over a
support domain $\Omega \subseteq \mathbb{R}^n$ (`\label{Definition:CrossEntropy}`). -/
def contCrossEntropyOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Ω, pX x * Real.log (1 / qX x)

/-- Definitional unfolding of `contCrossEntropyOn`. -/
theorem contCrossEntropyOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropyOn Ω pX qX = ∫ x in Ω, pX x * Real.log (1 / qX x) := by rfl

/-- Continuous cross-entropy $h(p_X, q_X) = \int_{\mathbb{R}^n} p_X(x) \log(1 / q_X(x))\,dx$
over the full feature space $\mathbb{R}^n$. -/
def contCrossEntropy (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  contCrossEntropyOn Set.univ pX qX

/-- Definitional unfolding of `contCrossEntropy`. -/
theorem contCrossEntropy_def (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropy pX qX = ∫ x, pX x * Real.log (1 / qX x) := by
  simp [contCrossEntropy, contCrossEntropyOn]

/-- On `Set.univ`, `contCrossEntropyOn` equals `contCrossEntropy`. -/
@[simp] theorem contCrossEntropyOn_univ (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropyOn Set.univ pX qX = contCrossEntropy pX qX := by rfl

/-- At `qX = pX`, continuous cross-entropy coincides with `hybridDiffEntropy pX`. -/
@[simp] theorem contCrossEntropy_self (pX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropy pX pX = hybridDiffEntropy pX := by
  rw [contCrossEntropy_def, hybridDiffEntropy_eq_integral_mul_log_one_div]

/-- Discrete cross-entropy $H(P_Y, Q_Y) = \sum_{y \in Y} P_Y(y) \log(1 / Q_Y(y))$ between two
discrete distributions $P_Y, Q_Y : Y \to \mathbb{R}$ (`\label{Definition:CrossEntropy}`). -/
def discreteCrossEntropy [Fintype Y] (PY QY : Y → ℝ) : ℝ := ∑ y : Y, PY y * Real.log (1 / QY y)

/-- Definitional unfolding of `discreteCrossEntropy`. -/
theorem discreteCrossEntropy_def [Fintype Y] (PY QY : Y → ℝ) :
    discreteCrossEntropy PY QY = ∑ y : Y, PY y * Real.log (1 / QY y) := by rfl

/-- Negative-log form $H(P_Y, Q_Y) = -\sum_{y \in Y} P_Y(y) \log(Q_Y(y))$. -/
theorem discreteCrossEntropy_eq_neg_sum [Fintype Y] (PY QY : Y → ℝ) :
    discreteCrossEntropy PY QY = -∑ y : Y, PY y * Real.log (QY y) := by
  rw [discreteCrossEntropy_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [one_div, Real.log_inv, mul_neg]

/-- At `QY = PY`, discrete cross-entropy coincides with `discreteEntropy PY`. -/
@[simp] theorem discreteCrossEntropy_self [Fintype Y] (PY : Y → ℝ) :
    discreteCrossEntropy PY PY = discreteEntropy PY :=
  (discreteEntropy_eq_sum_mul_log_one_div PY).symm

/-- Bridge between `pmfCrossEntropy p q` and `discreteCrossEntropy` for probability mass functions
`p, q : PMF Y` with `p.support ⊆ q.support`. -/
theorem pmfCrossEntropy_eq_ofReal_discreteCrossEntropy [Fintype Y] {p q : PMF Y}
    (hsub : p.support ⊆ q.support) :
    pmfCrossEntropy p q =
      ENNReal.ofReal (discreteCrossEntropy (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)) := by
  rw [pmfCrossEntropy_fintype hsub, discreteCrossEntropy_def]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [one_div, Real.log_inv]; ring

/-- Conditional discrete cross-entropy
$H(P_{Y|X}, Q_{Y|X}) = \int_{\mathbb{R}^n} p_X(x) \sum_{y \in Y} P_{Y|X}(y|x)
\log(1 / Q_{Y|X}(y|x))\,dx$ (`\label{Definition:ConditionalCrossEntropy}`). -/
def condCrossEntropyY [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX QYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, pX x * ∑ y : Y, PYcX y x * Real.log (1 / QYcX y x)

/-- Definitional unfolding of `condCrossEntropyY`. -/
theorem condCrossEntropyY_def [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX QYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    condCrossEntropyY pX PYcX QYcX =
      ∫ x, pX x * ∑ y : Y, PYcX y x * Real.log (1 / QYcX y x) := by rfl

/-- Representation of `condCrossEntropyY` as the expected value of `discreteCrossEntropy`. -/
theorem condCrossEntropyY_eq_integral_discreteCrossEntropy [Fintype Y]
    (pX : EuclideanSpace ℝ (Fin n) → ℝ) (PYcX QYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    condCrossEntropyY pX PYcX QYcX =
      ∫ x, pX x * discreteCrossEntropy (fun y ↦ PYcX y x) (fun y ↦ QYcX y x) := by rfl

/-- At `QYcX = PYcX`, conditional discrete cross-entropy coincides with `hybridCondEntropy`. -/
@[simp] theorem condCrossEntropyY_self [Fintype Y] (pX : EuclideanSpace ℝ (Fin n) → ℝ)
    (PYcX : Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    condCrossEntropyY pX PYcX PYcX = hybridCondEntropy pX PYcX := by rfl

/-- Conditional differential cross-entropy
$h(p_{X|Y}, q_{X|Y}) = \sum_{y \in Y} P_Y(y) \int_{\mathbb{R}^n} p_{X|Y}(x|y)
\log(1 / q_{X|Y}(x|y))\,dx$ (`\label{Definition:ConditionalCrossEntropy}`). -/
def condCrossEntropyX [Fintype Y] (PY : Y → ℝ)
    (pXcY qXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) : ℝ :=
  ∑ y : Y, PY y * ∫ x, pXcY x y * Real.log (1 / qXcY x y)

/-- Definitional unfolding of `condCrossEntropyX`. -/
theorem condCrossEntropyX_def [Fintype Y] (PY : Y → ℝ)
    (pXcY qXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    condCrossEntropyX PY pXcY qXcY =
      ∑ y : Y, PY y * ∫ x, pXcY x y * Real.log (1 / qXcY x y) := by rfl

/-- Representation of `condCrossEntropyX` as the `PY`-weighted sum of `contCrossEntropy`. -/
theorem condCrossEntropyX_eq_sum_contCrossEntropy [Fintype Y] (PY : Y → ℝ)
    (pXcY qXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    condCrossEntropyX PY pXcY qXcY =
      ∑ y : Y, PY y * contCrossEntropy (fun x ↦ pXcY x y) (fun x ↦ qXcY x y) := by
  simp [condCrossEntropyX_def, contCrossEntropy_def]

/-- At `qXcY = pXcY`, conditional differential cross-entropy coincides with `condDiffEntropy`. -/
@[simp] theorem condCrossEntropyX_self [Fintype Y] (PY : Y → ℝ)
    (pXcY : EuclideanSpace ℝ (Fin n) → Y → ℝ) :
    condCrossEntropyX PY pXcY pXcY = condDiffEntropy PY pXcY := by rfl

end InformationQuantities

/-! ### 3. Theorem 1: Connections Among Information-Theoretic Quantities -/

section MutualInformationDecomposition

variable {n : ℕ} {Y : Type*} [Fintype Y]

private lemma mul_log_one_div_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ u * Real.log (1 / u) ∧ u * Real.log (1 / u) ≤ 1 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · refine ⟨mul_nonneg hu_pos.le (Real.log_nonneg (one_le_div hu_pos |>.mpr hu1)), ?_⟩
    have hlog : Real.log (1 / u) ≤ 1 / u - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos)
    have hmul : u * Real.log (1 / u) ≤ u * (1 / u - 1) :=
      mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hid : u * (1 / u - 1) = 1 - u := by field_simp [hu_pos.ne']
    linarith

private lemma integrable_marginalX_mul_condY_log {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume) (y : Y) :
    Integrable
      (fun x ↦ hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)))
      volume := by
  have hpX : Integrable (hybridMarginalX p) volume := integrable_hybridMarginalX hint
  have hmeas_fun : Measurable fun q : ℝ × ℝ ↦ q.1 * (q.2 / q.1 * Real.log (1 / (q.2 / q.1))) := by
    fun_prop
  have haesm :
      AEStronglyMeasurable
        (fun x ↦ hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)))
        volume :=
    (hmeas_fun.comp_aemeasurable
      (hpX.aemeasurable.prodMk (hint y).aemeasurable)).aestronglyMeasurable
  refine hpX.mono' haesm (ae_of_all _ fun x ↦ ?_)
  have hb := mul_log_one_div_bounds (hybridCondY_nonneg (hnn x) y) (hybridCondY_le_one (hnn x) y)
  have hpX_nn : 0 ≤ hybridMarginalX p x := hybridMarginalX_nonneg (hnn x)
  rw [Real.norm_of_nonneg (mul_nonneg hpX_nn hb.1)]
  exact mul_le_of_le_one_right hpX_nn hb.2

/-- Integrability of `fun x ↦ hybridMarginalX p x * instCondEntropy (hybridCondY p) x` for any
nonnegative classwise-integrable hybrid density `p`. -/
theorem integrable_hybridMarginalX_mul_instCondEntropy {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume) :
    Integrable (fun x ↦ hybridMarginalX p x * instCondEntropy (hybridCondY p) x) volume := by
  rw [show (fun x ↦ hybridMarginalX p x * instCondEntropy (hybridCondY p) x) =
      fun x ↦ ∑ y : Y,
        hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)) from
    funext fun x ↦ by rw [instCondEntropy_def, Finset.mul_sum]]
  exact integrable_finsetSum Finset.univ fun y _ ↦ integrable_marginalX_mul_condY_log hnn hint y

private lemma ae_mutualInfo_term_eq_sub_condY {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume) (y : Y) :
    ∀ᵐ x ∂volume,
      p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) =
        -(p x y * Real.log (hybridMarginalY p y)) -
          hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)) := by
  by_cases hy : hybridMarginalY p y = 0
  · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero (fun x ↦ hnn x y) (hint y) hy] with x hx
    simp [hx]
  · refine ae_of_all _ fun x ↦ ?_
    rcases (hnn x y).eq_or_lt with hpx0 | hpx_pos
    · simp [← hpx0]
    · have hpX_pos : 0 < hybridMarginalX p x := hybridMarginalX_pos_of_pos (hnn x) hpx_pos
      have hcond_pos : 0 < hybridCondY p y x := div_pos hpx_pos hpX_pos
      have hbayes : hybridMarginalX p x * hybridCondY p y x = p x y :=
        hybridMarginalX_mul_hybridCondY (hnn x) y
      have hquot : p x y / (hybridMarginalX p x * hybridMarginalY p y) =
          hybridCondY p y x / hybridMarginalY p y := by rw [hybridCondY_def, div_div]
      rw [hquot, Real.log_div hcond_pos.ne' hy, one_div, Real.log_inv, ← mul_assoc, hbayes]
      ring

/-- **Theorem 1, Part 1 (`\label{Thm:ITQuantitiesConnections}`)**: for any nonnegative
classwise-integrable hybrid density $p : \mathbb{R}^n \to Y \to \mathbb{R}$,
$$I(X; Y) = H(Y) - H(Y|X).$$ -/
theorem hybridMutualInfo_eq_discreteEntropy_sub_hybridCondEntropy
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hnn : ∀ x y, 0 ≤ p x y)
    (hint : ∀ y, Integrable (fun x ↦ p x y) volume) :
    hybridMutualInfo p =
      discreteEntropy (hybridMarginalY p) -
        hybridCondEntropy (hybridMarginalX p) (hybridCondY p) := by
  have hae_all : ∀ᵐ x ∂volume, ∀ y : Y,
      p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) =
        -(p x y * Real.log (hybridMarginalY p y)) -
          hybridMarginalX p x * (hybridCondY p y x * Real.log (1 / hybridCondY p y x)) :=
    Filter.eventually_all.mpr fun y ↦ ae_mutualInfo_term_eq_sub_condY hnn hint y
  have hae_sum :
      (fun x ↦ ∑ y : Y, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)))
        =ᵐ[volume]
      fun x ↦ (∑ y : Y, -(p x y * Real.log (hybridMarginalY p y))) -
        hybridMarginalX p x * instCondEntropy (hybridCondY p) x := by
    filter_upwards [hae_all] with x hx
    rw [Finset.sum_congr rfl fun y _ ↦ hx y, Finset.sum_sub_distrib, instCondEntropy_def,
      Finset.mul_sum]
  have hint_left :
      Integrable (fun x ↦ ∑ y : Y, -(p x y * Real.log (hybridMarginalY p y))) volume :=
    integrable_finsetSum Finset.univ fun y _ ↦ ((hint y).mul_const _).neg
  have hint_right :
      Integrable (fun x ↦ hybridMarginalX p x * instCondEntropy (hybridCondY p) x) volume :=
    integrable_hybridMarginalX_mul_instCondEntropy hnn hint
  rw [hybridMutualInfo_def, integral_congr_ae hae_sum, integral_sub hint_left hint_right,
    ← hybridCondEntropy_def,
    integral_finsetSum (f := fun y x ↦ -(p x y * Real.log (hybridMarginalY p y)))
      Finset.univ (fun y _ ↦ ((hint y).mul_const _).neg),
    discreteEntropy_def, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [integral_neg, integral_mul_const, ← hybridMarginalY_def]

private lemma marginalX_mul_log_eq_sum_add_instCondEntropy {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) :
    hybridMarginalX p x * Real.log (hybridMarginalX p x) =
      (∑ y : Y, p x y * Real.log (p x y)) +
        hybridMarginalX p x * instCondEntropy (hybridCondY p) x := by
  nth_rw 1 [hybridMarginalX_def]
  rw [Finset.sum_mul, instCondEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases (hnn x y).eq_or_lt with hpx0 | hpx_pos
  · simp [← hpx0]
  · have hpX_pos : 0 < hybridMarginalX p x := hybridMarginalX_pos_of_pos (hnn x) hpx_pos
    have hbayes : hybridMarginalX p x * hybridCondY p y x = p x y :=
      hybridMarginalX_mul_hybridCondY (hnn x) y
    rw [← mul_assoc, hbayes, one_div, Real.log_inv, hybridCondY_def,
      Real.log_div hpx_pos.ne' hpX_pos.ne']
    ring

/-- Integrability of `fun x ↦ hybridMarginalX p x * Real.log (hybridMarginalX p x)` from classwise
integrability of `p` and `p * log p`. -/
theorem integrable_hybridMarginalX_mul_log {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume)
    (hlog : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume) :
    Integrable (fun x ↦ hybridMarginalX p x * Real.log (hybridMarginalX p x)) volume := by
  rw [funext (marginalX_mul_log_eq_sum_add_instCondEntropy hnn)]
  exact (integrable_finsetSum Finset.univ fun y _ ↦ hlog y).add
    (integrable_hybridMarginalX_mul_instCondEntropy hnn hint)

omit [Fintype Y] in
private lemma mul_condX_mul_log_eq {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y)) =
      if hybridMarginalY p y = 0 then 0
      else p x y * Real.log (hybridMarginalY p y) - p x y * Real.log (p x y) := by
  split_ifs with hy
  · rw [hy, zero_mul]
  · rcases (hnn x y).eq_or_lt with hpx0 | hpx_pos
    · simp [← hpx0]
    · have hbayes : hybridMarginalY p y * hybridCondX p x y = p x y :=
        hybridMarginalY_mul_hybridCondX x hy
      rw [← mul_assoc, hbayes, one_div, Real.log_inv, hybridCondX_def,
        Real.log_div hpx_pos.ne' hy]
      ring

omit [Fintype Y] in
private lemma integrable_mul_condX_mul_log {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume)
    (hlog : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume) (y : Y) :
    Integrable
      (fun x ↦ hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y)))
      volume := by
  rw [funext fun x ↦ mul_condX_mul_log_eq hnn x y]
  split_ifs
  · exact integrable_zero _ _ _
  · exact ((hint y).mul_const _).sub (hlog y)

private lemma ae_mutualInfo_term_eq_sub_condX {p : EuclideanSpace ℝ (Fin n) → Y → ℝ}
    (hnn : ∀ x y, 0 ≤ p x y) (hint : ∀ y, Integrable (fun x ↦ p x y) volume) (y : Y) :
    ∀ᵐ x ∂volume,
      p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) =
        -(p x y * Real.log (hybridMarginalX p x)) -
          hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y)) := by
  by_cases hy : hybridMarginalY p y = 0
  · filter_upwards [ae_eq_zero_of_hybridMarginalY_eq_zero (fun x ↦ hnn x y) (hint y) hy] with x hx
    simp [hx]
  · refine ae_of_all _ fun x ↦ ?_
    rcases (hnn x y).eq_or_lt with hpx0 | hpx_pos
    · simp [← hpx0]
    · have hpX_pos : 0 < hybridMarginalX p x := hybridMarginalX_pos_of_pos (hnn x) hpx_pos
      have hbayes : hybridMarginalY p y * hybridCondX p x y = p x y :=
        hybridMarginalY_mul_hybridCondX x hy
      have hcondX_ne : hybridCondX p x y ≠ 0 := div_ne_zero hpx_pos.ne' hy
      have hquot : p x y / (hybridMarginalX p x * hybridMarginalY p y) =
          hybridCondX p x y / hybridMarginalX p x := by
        rw [hybridCondX_def, mul_comm (hybridMarginalX p x), div_div]
      rw [hquot, Real.log_div hcondX_ne hpX_pos.ne', one_div, Real.log_inv, ← mul_assoc, hbayes]
      ring

/-- **Theorem 1, Part 2 (`\label{Thm:ITQuantitiesConnections}`)**: for any nonnegative
classwise-integrable hybrid density $p : \mathbb{R}^n \to Y \to \mathbb{R}$ with integrable
$x \mapsto p(x, y) \log p(x, y)$ for each $y \in Y$,
$$I(X; Y) = h(X) - h(X|Y).$$ -/
theorem hybridMutualInfo_eq_hybridDiffEntropy_sub_condDiffEntropy
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hnn : ∀ x y, 0 ≤ p x y)
    (hint : ∀ y, Integrable (fun x ↦ p x y) volume)
    (hlog : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume) :
    hybridMutualInfo p =
      hybridDiffEntropy (hybridMarginalX p) -
        condDiffEntropy (hybridMarginalY p) (hybridCondX p) := by
  have hae_all : ∀ᵐ x ∂volume, ∀ y : Y,
      p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)) =
        -(p x y * Real.log (hybridMarginalX p x)) -
          hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y)) :=
    Filter.eventually_all.mpr fun y ↦ ae_mutualInfo_term_eq_sub_condX hnn hint y
  have hae_sum :
      (fun x ↦ ∑ y : Y, p x y * Real.log (p x y / (hybridMarginalX p x * hybridMarginalY p y)))
        =ᵐ[volume]
      fun x ↦ -(hybridMarginalX p x * Real.log (hybridMarginalX p x)) -
        ∑ y : Y, hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y)) := by
    filter_upwards [hae_all] with x hx
    rw [Finset.sum_congr rfl fun y _ ↦ hx y, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← hybridMarginalX_def]
  have hint_left :
      Integrable (fun x ↦ -(hybridMarginalX p x * Real.log (hybridMarginalX p x))) volume :=
    (integrable_hybridMarginalX_mul_log hnn hint hlog).neg
  have hint_right :
      Integrable (fun x ↦ ∑ y : Y,
        hybridMarginalY p y * (hybridCondX p x y * Real.log (1 / hybridCondX p x y))) volume :=
    integrable_finsetSum Finset.univ fun y _ ↦ integrable_mul_condX_mul_log hnn hint hlog y
  rw [hybridMutualInfo_def, integral_congr_ae hae_sum, integral_sub hint_left hint_right,
    integral_neg, ← hybridDiffEntropy_def,
    integral_finsetSum Finset.univ fun y _ ↦ integrable_mul_condX_mul_log hnn hint hlog y,
    condDiffEntropy_def]
  congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_const_mul, ← instCondDiffEntropy_def]

/-- **Theorem 1 (`\label{Thm:ITQuantitiesConnections}`)**: for any hybrid joint probability
density $p$ on $\mathbb{R}^n \times Y$ with integrable $x \mapsto p(x, y) \log p(x, y)$ for each
$y \in Y$,
$$I(X; Y) = H(Y) - H(Y|X) \quad\text{and}\quad I(X; Y) = h(X) - h(X|Y).$$ -/
theorem hybridMutualInfo_eq_sub_condEntropy_and_sub_condDiffEntropy
    {p : EuclideanSpace ℝ (Fin n) → Y → ℝ} (hp : IsHybridJointPDF p)
    (hlog : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume) :
    hybridMutualInfo p =
        discreteEntropy (hybridMarginalY p) -
          hybridCondEntropy (hybridMarginalX p) (hybridCondY p) ∧
      hybridMutualInfo p =
        hybridDiffEntropy (hybridMarginalX p) -
          condDiffEntropy (hybridMarginalY p) (hybridCondX p) :=
  ⟨hybridMutualInfo_eq_discreteEntropy_sub_hybridCondEntropy hp.nonneg hp.integrable,
    hybridMutualInfo_eq_hybridDiffEntropy_sub_condDiffEntropy hp.nonneg hp.integrable hlog⟩

end MutualInformationDecomposition

/-! ### 4. Concrete Multi-Class Gaussian-Mixture Hybrid Densities -/

section GaussianMixtureWitnesses

variable {n : ℕ} {Y : Type*}

/-- Hybrid joint density of a multi-class isotropic Gaussian mixture on
`EuclideanSpace ℝ (Fin n) × Y` with class weights `w : Y → ℝ`, class centers
`μ : Y → EuclideanSpace ℝ (Fin n)`, and variance parameter `σ : ℝ`:
$$p(x, y) = w(y)\,M_\sigma(x - \mu(y)).$$ -/
def gaussianMixtureHybridPDF (w : Y → ℝ) (μ : Y → EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Y) : ℝ := w y * isotropicGaussianPDF σ (x - μ y)

/-- Definitional unfolding of `gaussianMixtureHybridPDF`. -/
theorem gaussianMixtureHybridPDF_def (w : Y → ℝ) (μ : Y → EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    gaussianMixtureHybridPDF w μ σ x y = w y * isotropicGaussianPDF σ (x - μ y) := by rfl

/-- Pointwise evaluation of `gaussianMixtureHybridPDF`. -/
@[simp] theorem gaussianMixtureHybridPDF_apply (w : Y → ℝ)
    (μ : Y → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    gaussianMixtureHybridPDF w μ σ x y = w y * isotropicGaussianPDF σ (x - μ y) := by rfl

/-- Pointwise nonnegativity of `gaussianMixtureHybridPDF w μ σ` when `w ≥ 0`. -/
theorem gaussianMixtureHybridPDF_nonneg {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (μ : Y → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : Y) :
    0 ≤ gaussianMixtureHybridPDF w μ σ x y :=
  mul_nonneg (hw y) (isotropicGaussianPDF_nonneg σ (x - μ y))

/-- Classwise integrability of `gaussianMixtureHybridPDF w μ σ` for every `w`, `μ`, and `σ`. -/
theorem integrable_gaussianMixtureHybridPDF (w : Y → ℝ) (μ : Y → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (y : Y) : Integrable (fun x ↦ gaussianMixtureHybridPDF w μ σ x y) volume :=
  ((integrable_isotropicGaussianPDF σ).comp_sub_right (μ y)).const_mul (w y)

/-- For `σ > 0`, the marginal label distribution of `gaussianMixtureHybridPDF w μ σ` is `w`. -/
theorem hybridMarginalY_gaussianMixtureHybridPDF (w : Y → ℝ)
    (μ : Y → EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (y : Y) :
    hybridMarginalY (gaussianMixtureHybridPDF w μ σ) y = w y := by
  rw [hybridMarginalY_def]; simp_rw [gaussianMixtureHybridPDF_def]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF σ z),
    integral_isotropicGaussianPDF hσ, mul_one]

/-- For `σ > 0` and `w y ≠ 0`, the class-conditional feature density of
`gaussianMixtureHybridPDF w μ σ` is `x ↦ isotropicGaussianPDF σ (x - μ y)`. -/
theorem hybridCondX_gaussianMixtureHybridPDF {w : Y → ℝ}
    (μ : Y → EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n))
    {y : Y} (hwy : w y ≠ 0) :
    hybridCondX (gaussianMixtureHybridPDF w μ σ) x y = isotropicGaussianPDF σ (x - μ y) := by
  rw [hybridCondX_def, hybridMarginalY_gaussianMixtureHybridPDF w μ hσ y,
    gaussianMixtureHybridPDF_def, mul_div_cancel_left₀ _ hwy]

/-- For any finite label type `Y`, nonnegative weights `w : Y → ℝ` with `∑ y, w y = 1`, class
centers `μ : Y → EuclideanSpace ℝ (Fin n)`, and `σ > 0`, `gaussianMixtureHybridPDF w μ σ` is a
valid hybrid joint probability density. -/
theorem isHybridJointPDF_gaussianMixtureHybridPDF [Fintype Y] {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hsum : ∑ y : Y, w y = 1) (μ : Y → EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    IsHybridJointPDF (gaussianMixtureHybridPDF w μ σ) := by
  refine ⟨gaussianMixtureHybridPDF_nonneg hw μ σ, integrable_gaussianMixtureHybridPDF w μ σ, ?_⟩
  simp_rw [← hybridMarginalY_def, hybridMarginalY_gaussianMixtureHybridPDF w μ hσ, hsum]

/-- Integrability of `x ↦ p(x, y) * log p(x, y)` for `p = gaussianMixtureHybridPDF w μ σ` whenever
`w y ≥ 0` and `σ > 0`. -/
theorem integrable_mul_log_gaussianMixtureHybridPDF {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (μ : Y → EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (y : Y) :
    Integrable
      (fun x ↦ gaussianMixtureHybridPDF w μ σ x y *
        Real.log (gaussianMixtureHybridPDF w μ σ x y))
      volume := by
  rcases (hw y).eq_or_lt with hwy0 | hwy_pos
  · have hzero :
        (fun x ↦ gaussianMixtureHybridPDF w μ σ x y *
          Real.log (gaussianMixtureHybridPDF w μ σ x y)) = fun _ ↦ 0 :=
      funext fun x ↦ by simp [← hwy0]
    rw [hzero]; exact integrable_zero _ _ _
  · set c : ℝ :=
      Real.log (w y) -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 * Real.log (2 * π * σ)
    have hfun :
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          (w y * isotropicGaussianPDF σ z) * Real.log (w y * isotropicGaussianPDF σ z)) =
        fun z ↦ (w y * c) * isotropicGaussianPDF σ z -
          (w y / (2 * σ)) * (‖z‖ ^ 2 * isotropicGaussianPDF σ z) := by
      funext z
      have hpos : 0 < isotropicGaussianPDF σ z := isotropicGaussianPDF_pos hσ z
      rw [Real.log_mul hwy_pos.ne' hpos.ne', isotropicGaussianPDF_apply hσ z,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by positivity),
        Real.log_exp, ← isotropicGaussianPDF_apply hσ z]
      dsimp only [c]; ring
    have hint_z :
        Integrable
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            (w y * isotropicGaussianPDF σ z) * Real.log (w y * isotropicGaussianPDF σ z))
          volume := by
      rw [hfun]
      exact ((integrable_isotropicGaussianPDF σ).const_mul (w y * c)).sub
        ((integrable_norm_sq_mul_isotropicGaussianPDF σ).const_mul (w y / (2 * σ)))
    exact hint_z.comp_sub_right (μ y)

/-- Concrete non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin n) × Fin C`
(`0 < n`, `2 ≤ C`): there exist distinct class centers `μ : Fin C → EuclideanSpace ℝ (Fin n)` such
that the uniform isotropic Gaussian mixture `p = gaussianMixtureHybridPDF (fun _ ↦ C⁻¹) μ 1` is a
strictly positive hybrid joint probability density with integrable `x ↦ p(x, y) * log p(x, y)`
satisfying both Theorem 1 mutual information decomposition identities. -/
theorem exists_multiClass_gaussianMixture_hybridMutualInfo_decomp {C : ℕ} (hn : 0 < n)
    (hC : 2 ≤ C) :
    ∃ (μ : Fin C → EuclideanSpace ℝ (Fin n)),
      Function.Injective μ ∧
      let p := gaussianMixtureHybridPDF (fun _ : Fin C ↦ (C : ℝ)⁻¹) μ 1
      IsHybridJointPDF p ∧
      (∀ x y, 0 < p x y) ∧
      (∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume) ∧
      hybridMutualInfo p =
        discreteEntropy (hybridMarginalY p) -
          hybridCondEntropy (hybridMarginalX p) (hybridCondY p) ∧
      hybridMutualInfo p =
        hybridDiffEntropy (hybridMarginalX p) -
          condDiffEntropy (hybridMarginalY p) (hybridCondX p) := by
  have hC_pos : 0 < C := lt_of_lt_of_le (by decide : 0 < 2) hC
  let i₀ : Fin n := ⟨0, hn⟩
  let μ : Fin C → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ WithLp.toLp 2 (fun _ : Fin n ↦ (y.val : ℝ))
  have hμ_inj : Function.Injective μ := fun y₁ y₂ h ↦ by
    have hval : (y₁.val : ℝ) = (y₂.val : ℝ) := congrArg (fun v ↦ v.ofLp i₀) h
    exact Fin.ext (Nat.cast_injective hval)
  have hsum : ∑ _ : Fin C, (C : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hC_pos.ne')]
  let p := gaussianMixtureHybridPDF (fun _ : Fin C ↦ (C : ℝ)⁻¹) μ 1
  have hp : IsHybridJointPDF p :=
    isHybridJointPDF_gaussianMixtureHybridPDF (fun _ ↦ by positivity) hsum μ zero_lt_one
  have hpos : ∀ x y, 0 < p x y := fun x y ↦
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hC_pos))
      (isotropicGaussianPDF_pos zero_lt_one (x - μ y))
  have hlog : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)) volume :=
    integrable_mul_log_gaussianMixtureHybridPDF (fun _ ↦ by positivity) μ zero_lt_one
  exact ⟨μ, hμ_inj, hp, hpos, hlog,
    hybridMutualInfo_eq_sub_condEntropy_and_sub_condDiffEntropy hp hlog⟩

end GaussianMixtureWitnesses

end Papers.arxiv_2209_10058

end
