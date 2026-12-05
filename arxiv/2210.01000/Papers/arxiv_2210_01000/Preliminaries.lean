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

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Preliminaries: Hybrid Continuous-Discrete Information Quantities

Hybrid continuous-discrete classification setup on `EuclideanSpace ℝ (Fin n) × Fin C` with
Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin n)` and counting measure `Measure.count` on
`Fin C`.

## Main declarations

- `marginalDensity`, `marginalProb`, `marginalProbPMF`, `condProb`, `condProbPMF`, `condDensity`,
  `jointMeasure`, `isProbabilityMeasure_jointMeasure`, `fst_jointMeasure`, `snd_jointMeasure`.
- `hybridMutualInfo`, `discEntropy`, `instCondDiffEntropy`, `condDiffEntropy`,
  `instCondDiscEntropy`, `condDiscEntropy`, `contCrossEntropy`, `discCrossEntropy`,
  `condDiscCrossEntropy`, `condContCrossEntropy`.
- `shannonEntropyReal_snd_jointMeasure`, `multivariateDiffEntropy_fst_jointMeasure`,
  `mutualInfo_jointMeasure_ne_top`, `toReal_mutualInfo_jointMeasure`.
- `hybridMutualInfo_eq_sub_condDiscEntropy`, `hybridMutualInfo_eq_sub_condDiffEntropy`.
- `witnessMean`, `witnessDensity`, `hybridMutualInfo_witnessDensity_eq_sub`,
  `hybridMutualInfo_witnessDensity_pos`.

## Source correspondence

In `00_MIC.tex` (`arXiv:2210.01000v1`):
- Section `\label{Sec:Preliminaries}` (`\label{Eq:MutualInfoDefn}`): `hybridMutualInfo`.
- `\label{Definition:Ent}` (`\label{Defn:DifferentialEntropy}`, `\label{Defn:Entropy}`):
  `InformationTheory.shannonDiffEntropy`, `discEntropy`, `discEntropy_eq_pmfShannonEntropyReal`.
- `\label{Definition:ConditionalEnt}` (`\label{Defn:ConditionalDifferentialEnt}`,
  `\label{Defn:InstcConditionalDifferentialEnt}`, `\label{Defn:ConditionalEnt}`,
  `\label{Defn:InstcConditionalEnt}`): `condDiffEntropy`, `instCondDiffEntropy`,
  `condDiscEntropy`, `instCondDiscEntropy`.
- `\label{Definition:CrossEntropy}`: `contCrossEntropy`, `discCrossEntropy`,
  `discCrossEntropy_eq_pmfCrossEntropy`.
- `\label{Definition:ConditionalCrossEntropy}` (`\label{Defn:ConditionalCrossEnt}`,
  `\label{Defn:ConditionalCrossEnt2}`): `condDiscCrossEntropy`, `condContCrossEntropy`.
- `\label{Thm:ITQuantitiesConnections}` and Appendix A1 (`\label{AppSec:Proof1}`,
  `\label{Thm:ITQuantitiesConnectionsApp}`): `hybridMutualInfo_eq_sub_condDiscEntropy`,
  `hybridMutualInfo_eq_sub_condDiffEntropy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01000

/-! ### 1. Marginal and Conditional Densities and Joint Measure -/

section DensitiesAndMeasure

variable {n C : ℕ}

/-- Marginal probability density $p_X(x) = \sum_{y} p(x, y)$ of the continuous feature vector. -/
def marginalDensity (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ y : Fin C, p x y

/-- Definitional unfolding of `marginalDensity`. -/
theorem marginalDensity_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    marginalDensity p = fun x ↦ ∑ y : Fin C, p x y := rfl

/-- Pointwise evaluation of `marginalDensity`. -/
@[simp, grind =]
theorem marginalDensity_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    marginalDensity p x = ∑ y : Fin C, p x y := rfl

/-- Nonnegativity of `marginalDensity` when the joint density is nonnegative. -/
theorem marginalDensity_nonneg {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ marginalDensity p x :=
  Finset.sum_nonneg fun y _ ↦ hp_nn x y

/-- Each joint density value `p x y` is at most the marginal density `marginalDensity p x`. -/
theorem single_le_marginalDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) (y : Fin C) :
    p x y ≤ marginalDensity p x :=
  Finset.single_le_sum (fun y' _ ↦ hp_nn x y') (Finset.mem_univ y)

/-- Vanishing of `marginalDensity p x` forces `p x y = 0` for every label `y`. -/
theorem eq_zero_of_marginalDensity_eq_zero {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) {x : EuclideanSpace ℝ (Fin n)}
    (hx : marginalDensity p x = 0) (y : Fin C) : p x y = 0 :=
  le_antisymm ((single_le_marginalDensity hp_nn x y).trans_eq hx) (hp_nn x y)

/-- Lebesgue integrability of `marginalDensity p` from integrability of each class slice. -/
theorem integrable_marginalDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_int : ∀ y, Integrable (fun x ↦ p x y)) :
    Integrable (marginalDensity p) :=
  integrable_finsetSum Finset.univ fun y _ ↦ hp_int y

/-- The Lebesgue integral of `marginalDensity p` equals the sum of class marginals. -/
theorem integral_marginalDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_int : ∀ y, Integrable (fun x ↦ p x y)) :
    ∫ x, marginalDensity p x = ∑ y : Fin C, ∫ x, p x y :=
  integral_finsetSum Finset.univ fun y _ ↦ hp_int y

/-- The marginal density `marginalDensity p` integrates to `1` for a normalized joint density. -/
theorem integral_marginalDensity_eq_one {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_int : ∀ y, Integrable (fun x ↦ p x y)) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    ∫ x, marginalDensity p x = 1 :=
  (integral_marginalDensity hp_int).trans hp_sum

/-- Marginal probability mass $P_Y(y) = \int p(x, y)\,dx$ of label `y`. -/
def marginalProb (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C) : ℝ :=
  ∫ x, p x y

/-- Definitional unfolding of `marginalProb`. -/
theorem marginalProb_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    marginalProb p = fun y ↦ ∫ x, p x y := rfl

/-- Pointwise evaluation of `marginalProb`. -/
@[simp, grind =]
theorem marginalProb_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C) :
    marginalProb p y = ∫ x, p x y := rfl

/-- Nonnegativity of `marginalProb` when the joint density is nonnegative. -/
theorem marginalProb_nonneg {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (y : Fin C) : 0 ≤ marginalProb p y :=
  integral_nonneg fun x ↦ hp_nn x y

/-- Upper bound `marginalProb p y ≤ 1` for a normalized nonnegative joint density. -/
theorem marginalProb_le_one {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) (y : Fin C) :
    marginalProb p y ≤ 1 :=
  (Finset.single_le_sum (fun y' _ ↦ marginalProb_nonneg hp_nn y') (Finset.mem_univ y)).trans_eq
    hp_sum

/-- Sum of `marginalProb p y` over all labels equals `1`. -/
theorem sum_marginalProb {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    ∑ y : Fin C, marginalProb p y = 1 :=
  hp_sum

/-- If `marginalProb p y = 0` for a nonnegative integrable slice, then `p x y = 0` almost
everywhere with respect to `volume`. -/
theorem ae_eq_zero_of_marginalProb_eq_zero {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) {y : Fin C}
    (hy : marginalProb p y = 0) : ∀ᵐ x ∂volume, p x y = 0 :=
  (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ hp_nn x y) (hp_int y)).1 hy

/-- Marginal label probability mass function $P_Y$ on `Fin C`. -/
def marginalProbPMF (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) : PMF (Fin C) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (marginalProb p y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ marginalProb_nonneg hp_nn y,
      sum_marginalProb hp_sum, ENNReal.ofReal_one])

/-- Definitional unfolding of `marginalProbPMF`. -/
theorem marginalProbPMF_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    (marginalProbPMF p hp_nn hp_sum : Fin C → ℝ≥0∞) =
      fun y ↦ ENNReal.ofReal (marginalProb p y) := rfl

/-- Pointwise evaluation of `marginalProbPMF`. -/
@[simp, grind =]
theorem marginalProbPMF_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) (y : Fin C) :
    marginalProbPMF p hp_nn hp_sum y = ENNReal.ofReal (marginalProb p y) := rfl

/-- Real value of `marginalProbPMF` at label `y`. -/
theorem toReal_marginalProbPMF (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) (y : Fin C) :
    (marginalProbPMF p hp_nn hp_sum y).toReal = marginalProb p y :=
  ENNReal.toReal_ofReal (marginalProb_nonneg hp_nn y)

/-- Conditional label probability $P_{Y|X}(y \mid x) = p(x, y) / p_X(x)$. -/
def condProb (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p x y / marginalDensity p x

/-- Definitional unfolding of `condProb`. -/
theorem condProb_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condProb p = fun y x ↦ p x y / marginalDensity p x := rfl

/-- Pointwise evaluation of `condProb`. -/
@[simp, grind =]
theorem condProb_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C)
    (x : EuclideanSpace ℝ (Fin n)) :
    condProb p y x = p x y / marginalDensity p x := rfl

/-- Nonnegativity of `condProb` when the joint density is nonnegative. -/
theorem condProb_nonneg {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (y : Fin C) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ condProb p y x :=
  div_nonneg (hp_nn x y) (marginalDensity_nonneg hp_nn x)

/-- Upper bound `condProb p y x ≤ 1` when the joint density is nonnegative. -/
theorem condProb_le_one {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (y : Fin C) (x : EuclideanSpace ℝ (Fin n)) :
    condProb p y x ≤ 1 := by
  rcases eq_or_lt_of_le (marginalDensity_nonneg hp_nn x) with hx | hx
  · rw [condProb_apply, ← hx, div_zero]
    exact zero_le_one
  · exact (div_le_one hx).2 (single_le_marginalDensity hp_nn x y)

/-- Normalization of `condProb p · x` whenever `0 < marginalDensity p x`. -/
theorem sum_condProb {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < marginalDensity p x) :
    ∑ y : Fin C, condProb p y x = 1 := by
  simp_rw [condProb_apply, ← Finset.sum_div, ← marginalDensity_apply]
  exact div_self hx.ne'

/-- Product identity $p_X(x) P_{Y|X}(y \mid x) = p(x, y)$ holding everywhere for nonnegative
joint densities. -/
theorem marginalDensity_mul_condProb {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) (y : Fin C) :
    marginalDensity p x * condProb p y x = p x y := by
  rcases eq_or_ne (marginalDensity p x) 0 with hx | hx
  · rw [hx, zero_mul, eq_zero_of_marginalDensity_eq_zero hp_nn hx y]
  · exact mul_div_cancel₀ _ hx

/-- Conditional label probability mass function $P_{Y|X}(\cdot \mid x)$ at `x` with
`0 < marginalDensity p x`. -/
def condProbPMF (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 < marginalDensity p x) : PMF (Fin C) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (condProb p y x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ condProb_nonneg hp_nn y x,
      sum_condProb hx, ENNReal.ofReal_one])

/-- Definitional unfolding of `condProbPMF`. -/
theorem condProbPMF_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 < marginalDensity p x) :
    (condProbPMF p hp_nn x hx : Fin C → ℝ≥0∞) =
      fun y ↦ ENNReal.ofReal (condProb p y x) := rfl

/-- Pointwise evaluation of `condProbPMF`. -/
@[simp, grind =]
theorem condProbPMF_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 < marginalDensity p x) (y : Fin C) :
    condProbPMF p hp_nn x hx y = ENNReal.ofReal (condProb p y x) := rfl

/-- Real value of `condProbPMF` at label `y`. -/
theorem toReal_condProbPMF (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n))
    (hx : 0 < marginalDensity p x) (y : Fin C) :
    (condProbPMF p hp_nn x hx y).toReal = condProb p y x :=
  ENNReal.toReal_ofReal (condProb_nonneg hp_nn y x)

/-- Conditional feature density $p_{X|Y}(x \mid y) = p(x, y) / P_Y(y)$. -/
def condDensity (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin C) : ℝ :=
  p x y / marginalProb p y

/-- Definitional unfolding of `condDensity`. -/
theorem condDensity_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condDensity p = fun x y ↦ p x y / marginalProb p y := rfl

/-- Pointwise evaluation of `condDensity`. -/
@[simp, grind =]
theorem condDensity_apply (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin C) :
    condDensity p x y = p x y / marginalProb p y := rfl

/-- Nonnegativity of `condDensity` when the joint density is nonnegative. -/
theorem condDensity_nonneg {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) (y : Fin C) :
    0 ≤ condDensity p x y :=
  div_nonneg (hp_nn x y) (marginalProb_nonneg hp_nn y)

/-- Lebesgue integrability of `condDensity p · y` for each label `y`. -/
theorem integrable_condDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_int : ∀ y, Integrable (fun x ↦ p x y)) (y : Fin C) :
    Integrable (fun x ↦ condDensity p x y) :=
  (hp_int y).div_const (marginalProb p y)

/-- Normalization $\int p_{X|Y}(x \mid y)\,dx = 1$ whenever `marginalProb p y ≠ 0`. -/
theorem integral_condDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    {y : Fin C} (hy : marginalProb p y ≠ 0) :
    ∫ x, condDensity p x y = 1 := by
  simp_rw [condDensity_apply, integral_div, ← marginalProb_apply]
  exact div_self hy

/-- Almost-everywhere factorization $P_Y(y) p_{X|Y}(x \mid y) = p(x, y)$. -/
theorem marginalProb_mul_condDensity_ae {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) (y : Fin C) :
    ∀ᵐ x ∂volume, marginalProb p y * condDensity p x y = p x y := by
  rcases eq_or_ne (marginalProb p y) 0 with hy | hy
  · filter_upwards [ae_eq_zero_of_marginalProb_eq_zero hp_nn hp_int hy] with x hx
    simp [hx]
  · exact ae_of_all _ fun x ↦ mul_div_cancel₀ _ hy

private lemma aemeasurable_uncurry_of_slices {f : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hf : ∀ y, AEMeasurable (fun x ↦ f x y) volume) :
    AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ f z.1 z.2)
      (volume.prod Measure.count) := by
  classical
  let g : Fin C → EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (hf y).mk (fun x ↦ f x y)
  let G : EuclideanSpace ℝ (Fin n) × Fin C → ℝ :=
    fun z ↦ ∑ y : Fin C, if z.2 = y then g y z.1 else 0
  have hG_meas : Measurable G := by
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × Fin C | z.2 = y} :=
      measurable_snd (measurableSet_singleton y)
    exact Measurable.ite hset ((hf y).measurable_mk.comp measurable_fst) measurable_const
  refine ⟨G, hG_meas, ?_⟩
  have hN_meas : ∀ y : Fin C, ∃ N : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet N ∧ {x | f x y ≠ g y x} ⊆ N ∧ volume N = 0 := fun y ↦ by
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hf y).ae_eq_mk)
    exact ⟨N, hNm, hsub, hN0⟩
  choose N hN_meas hN_sub hN_zero using hN_meas
  have hsub : {z : EuclideanSpace ℝ (Fin n) × Fin C | f z.1 z.2 ≠ G z} ⊆
      ⋃ y : Fin C, (N y) ×ˢ ({y} : Set (Fin C)) := by
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_ofPred_eq] at hxy
    dsimp only [G] at hxy
    rw [Finset.sum_eq_single y
      (fun y' _ hy' ↦ by split_ifs with h <;> [exact absurd h hy'.symm; rfl])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)] at hxy
    split_ifs at hxy with h
    · exact Set.mem_iUnion.2 ⟨y, hN_sub y hxy, Set.mem_singleton y⟩
    · exact absurd rfl h
  have hnull : (volume.prod Measure.count) (⋃ y : Fin C, (N y) ×ˢ ({y} : Set (Fin C))) = 0 := by
    refine measure_iUnion_null fun y ↦ ?_
    rw [Measure.prod_prod, hN_zero y, zero_mul]
  exact ae_iff.2 (measure_mono_null hsub hnull)

private lemma integrable_prod_count_of_slices {F : EuclideanSpace ℝ (Fin n) × Fin C → ℝ}
    (hF : ∀ y : Fin C, Integrable (fun x ↦ F (x, y)) volume) :
    Integrable F (volume.prod Measure.count) := by
  classical
  let Fy : Fin C → EuclideanSpace ℝ (Fin n) × Fin C → ℝ :=
    fun y z ↦ (Set.univ ×ˢ ({y} : Set (Fin C))).indicator (fun z ↦ F (z.1, y)) z
  have hFy_int : ∀ y : Fin C, Integrable (Fy y) (volume.prod Measure.count) := fun y ↦ by
    have hset : MeasurableSet
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({y} : Set (Fin C))) :=
      MeasurableSet.univ.prod (measurableSet_singleton y)
    have haesm : AEStronglyMeasurable (Fy y) (volume.prod Measure.count) :=
      (hF y).aestronglyMeasurable.comp_fst.indicator hset
    refine ⟨haesm, ?_⟩
    have hfin : HasFiniteIntegral (Fy y) (volume.prod Measure.count) := by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
      have hlin : (fun x ↦ ∫⁻ y', ‖Fy y (x, y')‖ₑ ∂Measure.count) =
          fun x ↦ ‖F (x, y)‖ₑ := funext fun x ↦ by
        rw [lintegral_count, tsum_eq_single y]
        · simp [Fy]
        · intro y' hy'
          simp [Fy, hy']
      rw [hlin]
      exact (hF y).2
    exact hfin
  have hsum_eq : (fun z ↦ ∑ y : Fin C, Fy y z) = F := funext fun ⟨x, y⟩ ↦ by
    rw [Finset.sum_eq_single y]
    · simp [Fy]
    · intro y' _ hy'
      simp [Fy, hy'.symm]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [← hsum_eq]
  exact integrable_finsetSum Finset.univ fun y _ ↦ hFy_int y

private lemma integral_prod_count {F : EuclideanSpace ℝ (Fin n) × Fin C → ℝ}
    (hF : ∀ y : Fin C, Integrable (fun x ↦ F (x, y)) volume) :
    ∫ z, F z ∂(volume.prod Measure.count) = ∫ x, ∑ y : Fin C, F (x, y) ∂volume := by
  rw [integral_prod _ (integrable_prod_count_of_slices hF)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_fintype Integrable.of_finite]
  simp

/-- Joint hybrid measure
`(volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2))`
on `EuclideanSpace ℝ (Fin n) × Fin C`. -/
def jointMeasure (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × Fin C) :=
  (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2))

/-- Definitional unfolding of `jointMeasure`. -/
theorem jointMeasure_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    jointMeasure p =
      (volume.prod Measure.count).withDensity (fun z ↦ ENNReal.ofReal (p z.1 z.2)) := rfl

private lemma aemeasurable_jointDensity {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_int : ∀ y, Integrable (fun x ↦ p x y)) :
    AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ ENNReal.ofReal (p z.1 z.2))
      (volume.prod Measure.count) :=
  (aemeasurable_uncurry_of_slices fun y ↦ (hp_int y).aemeasurable).ennreal_ofReal

/-- The joint hybrid measure `jointMeasure p` is a probability measure whenever `p` is nonnegative,
slice-integrable, and integrates/sums to `1`. -/
theorem isProbabilityMeasure_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    IsProbabilityMeasure (jointMeasure p) := by
  refine ⟨?_⟩
  rw [jointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (aemeasurable_jointDensity hp_int)]
  have hinner : (fun x ↦ ∫⁻ y : Fin C, ENNReal.ofReal (p x y) ∂Measure.count) =
      fun x ↦ ENNReal.ofReal (marginalDensity p x) := funext fun x ↦ by
    rw [lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp_nn x y, marginalDensity_apply]
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal (integrable_marginalDensity hp_int)
    (ae_of_all _ (marginalDensity_nonneg hp_nn)),
    integral_marginalDensity_eq_one hp_int hp_sum, ENNReal.ofReal_one]

/-- Identification of the first marginal `(jointMeasure p).fst` with Lebesgue measure weighted by
`marginalDensity p`. -/
theorem fst_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) :
    (jointMeasure p).fst = volume.withDensity (fun x ↦ ENNReal.ofReal (marginalDensity p x)) := by
  ext s hs
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Fin C)) := by ext ⟨a, b⟩; simp
  rw [Measure.fst_apply hs, hpre, jointMeasure_def,
    withDensity_apply _ (hs.prod MeasurableSet.univ), withDensity_apply _ hs,
    ← lintegral_indicator (hs.prod MeasurableSet.univ), ← lintegral_indicator hs,
    lintegral_prod _ ((aemeasurable_jointDensity hp_int).indicator (hs.prod MeasurableSet.univ))]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ s
  · have hsum : (∑ y : Fin C, (s ×ˢ (Set.univ : Set (Fin C))).indicator
        (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) =
        ∑ y : Fin C, ENNReal.ofReal (p x y) :=
      Finset.sum_congr rfl fun y _ ↦
        Set.indicator_of_mem (Set.mk_mem_prod hx (Set.mem_univ y)) _
    rw [Set.indicator_of_mem hx, lintegral_count, tsum_fintype, hsum,
      ← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp_nn x y, marginalDensity_apply]
  · rw [Set.indicator_of_notMem hx, lintegral_count, tsum_fintype]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Set.indicator_of_notMem
      (fun (h : (x, y) ∈ s ×ˢ (Set.univ : Set (Fin C))) ↦ hx h.1)]

/-- Identification of the second marginal `(jointMeasure p).snd` with
`(marginalProbPMF p ...).toMeasure`. -/
theorem snd_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    (jointMeasure p).snd = (marginalProbPMF p hp_nn hp_sum).toMeasure := by
  refine Measure.ext_iff_singleton.2 fun y ↦ ?_
  have hpre : Prod.snd ⁻¹' ({y} : Set (Fin C)) =
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ {y} := by
    ext ⟨a, b⟩; simp
  rw [Measure.snd_apply (measurableSet_singleton y), hpre, jointMeasure_def,
    withDensity_apply _ (MeasurableSet.univ.prod (measurableSet_singleton y)),
    ← lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton y)),
    lintegral_prod_symm _ ((aemeasurable_jointDensity hp_int).indicator
      (MeasurableSet.univ.prod (measurableSet_singleton y))),
    lintegral_count, tsum_eq_single y]
  · have hind : (fun x ↦
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({y} : Set (Fin C))).indicator
          (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ ENNReal.ofReal (p z.1 z.2)) (x, y)) =
        fun x ↦ ENNReal.ofReal (p x y) := funext fun x ↦ by simp
    rw [hind, ← ofReal_integral_eq_lintegral_ofReal (hp_int y)
      (ae_of_all _ fun x ↦ hp_nn x y), ← marginalProb_apply,
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), marginalProbPMF_apply]
  · intro y' hy'
    have hind : (fun x ↦
        ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({y} : Set (Fin C))).indicator
          (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ ENNReal.ofReal (p z.1 z.2)) (x, y')) =
        0 := funext fun x ↦ by simp [hy']
    rw [hind]
    exact lintegral_zero

end DensitiesAndMeasure

/-! ### 2. Hybrid Information-Theoretic Quantities -/

section InfoQuantities

variable {n C : ℕ}

/-- Hybrid mutual information
$I(X; Y) = \int \sum_y p(x, y) \log\bigl(p(x, y) / (p_X(x) P_Y(y))\bigr)\,dx$. -/
def hybridMutualInfo (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∫ x, ∑ y : Fin C, p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))

/-- Definitional unfolding of `hybridMutualInfo`. -/
theorem hybridMutualInfo_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    hybridMutualInfo p =
      ∫ x, ∑ y : Fin C,
        p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y)) := rfl

/-- Discrete Shannon entropy $H(Y) = \sum_y P_Y(y) \log(1 / P_Y(y))$ of `PY : Fin C → ℝ`. -/
def discEntropy (PY : Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, PY y * Real.log (1 / PY y)

/-- Definitional unfolding of `discEntropy`. -/
theorem discEntropy_def (PY : Fin C → ℝ) :
    discEntropy PY = ∑ y : Fin C, PY y * Real.log (1 / PY y) := rfl

/-- Equivalent negated-log form $H(Y) = -\sum_y P_Y(y) \log P_Y(y)$ of `discEntropy`. -/
theorem discEntropy_eq_neg_sum (PY : Fin C → ℝ) :
    discEntropy PY = - ∑ y : Fin C, PY y * Real.log (PY y) := by
  rw [discEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [one_div, Real.log_inv, mul_neg]

/-- Compatibility of `discEntropy` with `InformationTheory.pmfShannonEntropyReal`. -/
theorem discEntropy_eq_pmfShannonEntropyReal (q : PMF (Fin C)) :
    discEntropy (fun y ↦ (q y).toReal) = InformationTheory.pmfShannonEntropyReal q := by
  rw [discEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [one_div, Real.log_inv, Real.negMulLog]
  ring

/-- Instance conditional differential entropy
$h(X \mid y) = \int p_{X|Y}(x \mid y) \log(1 / p_{X|Y}(x \mid y))\,dx$ at label `y`. -/
def instCondDiffEntropy (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C) : ℝ :=
  ∫ x, condDensity p x y * Real.log (1 / condDensity p x y)

/-- Definitional unfolding of `instCondDiffEntropy`. -/
theorem instCondDiffEntropy_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) (y : Fin C) :
    instCondDiffEntropy p y = ∫ x, condDensity p x y * Real.log (1 / condDensity p x y) := rfl

/-- Conditional differential entropy $h(X \mid Y) = \sum_y P_Y(y) h(X \mid y)$. -/
def condDiffEntropy (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, marginalProb p y * instCondDiffEntropy p y

/-- Definitional unfolding of `condDiffEntropy`. -/
theorem condDiffEntropy_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condDiffEntropy p = ∑ y : Fin C, marginalProb p y * instCondDiffEntropy p y := rfl

/-- Instance conditional discrete entropy
$H(Y \mid x) = \sum_y P_{Y|X}(y \mid x) \log(1 / P_{Y|X}(y \mid x))$ at input `x`. -/
def instCondDiscEntropy (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ y : Fin C, condProb p y x * Real.log (1 / condProb p y x)

/-- Definitional unfolding of `instCondDiscEntropy`. -/
theorem instCondDiscEntropy_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    instCondDiscEntropy p x = ∑ y : Fin C, condProb p y x * Real.log (1 / condProb p y x) := rfl

/-- Conditional discrete entropy $H(Y \mid X) = \int p_X(x) H(Y \mid x)\,dx$. -/
def condDiscEntropy (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∫ x, marginalDensity p x * instCondDiscEntropy p x

/-- Definitional unfolding of `condDiscEntropy`. -/
theorem condDiscEntropy_def (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condDiscEntropy p = ∫ x, marginalDensity p x * instCondDiscEntropy p x := rfl

/-- Continuous cross-entropy $h(p_X, q_X) = \int p_X(x) \log(1 / q_X(x))\,dx$. -/
def contCrossEntropy (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, pX x * Real.log (1 / qX x)

/-- Definitional unfolding of `contCrossEntropy`. -/
theorem contCrossEntropy_def (pX qX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropy pX qX = ∫ x, pX x * Real.log (1 / qX x) := rfl

/-- Continuous self-cross-entropy equals `InformationTheory.shannonDiffEntropy pX`. -/
@[simp]
theorem contCrossEntropy_self (pX : EuclideanSpace ℝ (Fin n) → ℝ) :
    contCrossEntropy pX pX = InformationTheory.shannonDiffEntropy pX := by
  rw [contCrossEntropy_def, InformationTheory.shannonDiffEntropy_def, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [one_div, Real.log_inv, mul_neg]

/-- Discrete cross-entropy $H(P_Y, Q_Y) = \sum_y P_Y(y) \log(1 / Q_Y(y))$. -/
def discCrossEntropy (PY QY : Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, PY y * Real.log (1 / QY y)

/-- Definitional unfolding of `discCrossEntropy`. -/
theorem discCrossEntropy_def (PY QY : Fin C → ℝ) :
    discCrossEntropy PY QY = ∑ y : Fin C, PY y * Real.log (1 / QY y) := rfl

/-- Discrete self-cross-entropy equals discrete entropy `discEntropy PY`. -/
@[simp]
theorem discCrossEntropy_self (PY : Fin C → ℝ) :
    discCrossEntropy PY PY = discEntropy PY := rfl

/-- Compatibility of `discCrossEntropy` with `InformationTheory.pmfCrossEntropy` when supports
match. -/
theorem discCrossEntropy_eq_pmfCrossEntropy {p q : PMF (Fin C)} (hsub : p.support ⊆ q.support) :
    discCrossEntropy (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal) =
      (InformationTheory.pmfCrossEntropy p q).toReal := by
  rw [discCrossEntropy_def, InformationTheory.pmfCrossEntropy_fintype hsub]
  have hnn : 0 ≤ ∑ y : Fin C, -(p y).toReal * Real.log (q y).toReal := by
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hpy : p y = 0
    · simp [hpy]
    · have hqy : q y ≠ 0 := hsub ((p.mem_support_iff y).2 hpy)
      nlinarith [ENNReal.toReal_nonneg (a := p y),
        Real.log_nonpos (ENNReal.toReal_pos hqy (q.apply_ne_top y)).le
          (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one y))]
  rw [ENNReal.toReal_ofReal hnn]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- Conditional discrete cross-entropy
$H(P_{Y|X}, Q_{Y|X}) = \int p_X(x) \sum_y P_{Y|X}(y \mid x) \log(1 / Q_{Y|X}(y \mid x))\,dx$. -/
def condDiscCrossEntropy (p q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∫ x, marginalDensity p x * ∑ y : Fin C, condProb p y x * Real.log (1 / condProb q y x)

/-- Definitional unfolding of `condDiscCrossEntropy`. -/
theorem condDiscCrossEntropy_def (p q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condDiscCrossEntropy p q =
      ∫ x, marginalDensity p x *
        ∑ y : Fin C, condProb p y x * Real.log (1 / condProb q y x) := rfl

/-- Conditional discrete self-cross-entropy equals `condDiscEntropy p`. -/
@[simp]
theorem condDiscCrossEntropy_self (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condDiscCrossEntropy p p = condDiscEntropy p := rfl

/-- Conditional continuous cross-entropy
$h(p_{X|Y}, q_{X|Y}) = \sum_y P_Y(y) \int p_{X|Y}(x \mid y) \log(1 / q_{X|Y}(x \mid y))\,dx$. -/
def condContCrossEntropy (p q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) : ℝ :=
  ∑ y : Fin C, marginalProb p y * ∫ x, condDensity p x y * Real.log (1 / condDensity q x y)

/-- Definitional unfolding of `condContCrossEntropy`. -/
theorem condContCrossEntropy_def (p q : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condContCrossEntropy p q =
      ∑ y : Fin C, marginalProb p y *
        ∫ x, condDensity p x y * Real.log (1 / condDensity q x y) := rfl

/-- Conditional continuous self-cross-entropy equals `condDiffEntropy p`. -/
@[simp]
theorem condContCrossEntropy_self (p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ) :
    condContCrossEntropy p p = condDiffEntropy p := rfl

end InfoQuantities

/-! ### 3. Measure-Theoretic Bridges to Information-Theoretic Entropy and Mutual Information -/

section Bridges

variable {n C : ℕ}

private lemma ae_marginalProb_eq_zero_imp {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) :
    ∀ᵐ x ∂volume, ∀ y : Fin C, marginalProb p y = 0 → p x y = 0 := by
  rw [ae_all_iff]
  intro y
  by_cases hy : marginalProb p y = 0
  · filter_upwards [ae_eq_zero_of_marginalProb_eq_zero hp_nn hp_int hy] with x hx _
    exact hx
  · exact ae_of_all _ fun _ h ↦ absurd h hy

private lemma integrable_slice_mul_log_marginalDensity
    {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ} (hp_nn : ∀ x y, 0 ≤ p x y)
    (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x)))
    (y : Fin C) :
    Integrable (fun x ↦ p x y * Real.log (marginalDensity p x)) := by
  have haesm : AEStronglyMeasurable (fun x ↦ p x y * Real.log (marginalDensity p x)) volume :=
    (hp_int y).aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        (integrable_marginalDensity hp_int).aemeasurable).aestronglyMeasurable
  refine hpX_log.norm.mono' haesm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn x y),
    abs_of_nonneg (marginalDensity_nonneg hp_nn x)]
  exact mul_le_mul_of_nonneg_right (single_le_marginalDensity hp_nn x y) (abs_nonneg _)

private lemma log_ratio_prod_ae_eq {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) (y : Fin C) :
    (fun x ↦ p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))) =ᵐ[volume]
      fun x ↦ p x y * Real.log (p x y) - p x y * Real.log (marginalDensity p x) -
        p x y * Real.log (marginalProb p y) := by
  filter_upwards [ae_marginalProb_eq_zero_imp hp_nn hp_int] with x hx
  rcases eq_or_lt_of_le (hp_nn x y) with h0 | hpos
  · simp [← h0]
  · have hx_pos : 0 < marginalDensity p x :=
      hpos.trans_le (single_le_marginalDensity hp_nn x y)
    have hy_ne : marginalProb p y ≠ 0 := fun hy ↦ hpos.ne' (hx y hy)
    rw [Real.log_div hpos.ne' (mul_ne_zero hx_pos.ne' hy_ne),
      Real.log_mul hx_pos.ne' hy_ne]
    ring

private lemma integrable_mutualInfo_slice {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x)))
    (y : Fin C) :
    Integrable
      (fun x ↦ p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))) := by
  refine ((hp_log y).sub (integrable_slice_mul_log_marginalDensity hp_nn hp_int hpX_log y)).sub
    ((hp_int y).mul_const (Real.log (marginalProb p y))) |>.congr ?_
  exact (log_ratio_prod_ae_eq hp_nn hp_int y).symm

/-- The discrete Shannon entropy of the label marginal `(jointMeasure p).snd` equals
`discEntropy (marginalProb p)`. -/
theorem shannonEntropyReal_snd_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1) :
    InformationTheory.shannonEntropyReal (jointMeasure p).snd = discEntropy (marginalProb p) := by
  rw [snd_jointMeasure hp_nn hp_int hp_sum, InformationTheory.shannonEntropyReal_toMeasure,
    ← discEntropy_eq_pmfShannonEntropyReal]
  congr 1
  ext y
  exact toReal_marginalProbPMF p hp_nn hp_sum y

/-- The multivariate differential entropy of the feature marginal `(jointMeasure p).fst` equals
`InformationTheory.shannonDiffEntropy (marginalDensity p)` in `EReal`. -/
theorem multivariateDiffEntropy_fst_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    InformationTheory.multivariateDiffEntropy (jointMeasure p).fst =
      ((InformationTheory.shannonDiffEntropy (marginalDensity p) : ℝ) : EReal) := by
  rw [InformationTheory.multivariateDiffEntropy_def, fst_jointMeasure hp_nn hp_int]
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (marginalDensity p x)
  have hf_aemeas : AEMeasurable f volume :=
    (integrable_marginalDensity hp_int).aemeasurable.ennreal_ofReal
  have hac : volume.withDensity f ≪ volume := withDensity_absolutelyContinuous volume f
  have hrn : (fun x ↦ ((volume.withDensity f).rnDeriv volume x).toReal *
      Real.log ((volume.withDensity f).rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ marginalDensity p x * Real.log (marginalDensity p x) := by
    filter_upwards [Measure.rnDeriv_withDensity₀ volume hf_aemeas] with x hx
    rw [hx, ENNReal.toReal_ofReal (marginalDensity_nonneg hp_nn x)]
  rw [InformationTheory.relDiffEntropy_of_integrable hac (hpX_log.congr hrn.symm),
    integral_congr_ae hrn, InformationTheory.shannonDiffEntropy_def]

private lemma jointMeasure_ac_and_llr_bridge {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1)
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    jointMeasure p ≪ (jointMeasure p).fst.prod (jointMeasure p).snd ∧
      Integrable (llr (jointMeasure p) ((jointMeasure p).fst.prod (jointMeasure p).snd))
        (jointMeasure p) ∧
      (InformationTheory.mutualInfo (jointMeasure p)).toReal = hybridMutualInfo p := by
  have hprob_rho : IsProbabilityMeasure (jointMeasure p) :=
    isProbabilityMeasure_jointMeasure hp_nn hp_int hp_sum
  have hprob_fst : IsProbabilityMeasure (jointMeasure p).fst := Measure.fst.instIsProbabilityMeasure
  have hprob_snd : IsProbabilityMeasure (jointMeasure p).snd := Measure.snd.instIsProbabilityMeasure
  set m : Measure (EuclideanSpace ℝ (Fin n) × Fin C) := volume.prod Measure.count
  set f : EuclideanSpace ℝ (Fin n) × Fin C → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (p z.1 z.2)
  set g : EuclideanSpace ℝ (Fin n) × Fin C → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (marginalDensity p z.1 * marginalProb p z.2)
  set h : EuclideanSpace ℝ (Fin n) × Fin C → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (p z.1 z.2 / (marginalDensity p z.1 * marginalProb p z.2))
  have hf_aemeas : AEMeasurable f m := aemeasurable_jointDensity hp_int
  have hg_aemeas : AEMeasurable g m :=
    ((integrable_marginalDensity hp_int).aemeasurable.comp_fst.mul
      Measurable.of_discrete.aemeasurable.comp_snd).ennreal_ofReal
  have hh_aemeas : AEMeasurable h m := by
    have h1 : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ p z.1 z.2) m :=
      aemeasurable_uncurry_of_slices fun y ↦ (hp_int y).aemeasurable
    have h2 : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × Fin C ↦ marginalDensity p z.1 * marginalProb p z.2) m :=
      (integrable_marginalDensity hp_int).aemeasurable.comp_fst.mul
        Measurable.of_discrete.aemeasurable.comp_snd
    exact (h1.div h2).ennreal_ofReal
  have hpi : (jointMeasure p).fst.prod (jointMeasure p).snd = m.withDensity g := by
    have hsnd_wd : (jointMeasure p).snd =
        Measure.count.withDensity (fun y ↦ ENNReal.ofReal (marginalProb p y)) := by
      rw [snd_jointMeasure hp_nn hp_int hp_sum]
      refine Measure.ext_iff_singleton.2 fun y ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), marginalProbPMF_apply,
        withDensity_apply _ (measurableSet_singleton y), lintegral_singleton,
        Measure.count_singleton, mul_one]
    rw [fst_jointMeasure hp_nn hp_int, hsnd_wd,
      prod_withDensity₀ (integrable_marginalDensity hp_int).aemeasurable.ennreal_ofReal
        Measurable.of_discrete.aemeasurable]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact (ENNReal.ofReal_mul (marginalDensity_nonneg hp_nn z.1)).symm
  have hgh_ae : g * h =ᵐ[m] f := by
    have hae_x : ∀ᵐ x ∂volume, ∀ y : Fin C,
        g (x, y) * h (x, y) = f (x, y) := by
      filter_upwards [ae_marginalProb_eq_zero_imp hp_nn hp_int] with x hx y
      rcases eq_or_lt_of_le (hp_nn x y) with h0 | hpos
      · simp [g, h, f, ← h0]
      · have hx_pos : 0 < marginalDensity p x :=
          hpos.trans_le (single_le_marginalDensity hp_nn x y)
        have hy_pos : 0 < marginalProb p y :=
          lt_of_le_of_ne (marginalProb_nonneg hp_nn y) (fun hy ↦ hpos.ne' (hx y hy.symm))
        have hden : 0 < marginalDensity p x * marginalProb p y := mul_pos hx_pos hy_pos
        rw [← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne']
    have hN : ∃ N : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet N ∧
        {x | ¬ ∀ y : Fin C, g (x, y) * h (x, y) = f (x, y)} ⊆ N ∧ volume N = 0 := by
      obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae_x)
      exact ⟨N, hNm, hsub, hN0⟩
    rcases hN with ⟨N, hNm, hNsub, hN0⟩
    have hsub : {z : EuclideanSpace ℝ (Fin n) × Fin C | (g * h) z ≠ f z} ⊆
        N ×ˢ (Set.univ : Set (Fin C)) := by
      rintro ⟨x, y⟩ hz
      refine ⟨hNsub ?_, Set.mem_univ y⟩
      intro hall
      exact hz (hall y)
    have hnull : m (N ×ˢ (Set.univ : Set (Fin C))) = 0 := by
      rw [Measure.prod_prod, hN0, zero_mul]
    exact ae_iff.2 (measure_mono_null hsub hnull)
  have hrho_pi : jointMeasure p =
      ((jointMeasure p).fst.prod (jointMeasure p).snd).withDensity h := by
    rw [hpi, ← withDensity_mul₀ hg_aemeas hh_aemeas,
      withDensity_congr_ae hgh_ae, jointMeasure_def]
  have hac : jointMeasure p ≪ (jointMeasure p).fst.prod (jointMeasure p).snd := by
    have hac' : ((jointMeasure p).fst.prod (jointMeasure p).snd).withDensity h ≪
        (jointMeasure p).fst.prod (jointMeasure p).snd :=
      withDensity_absolutelyContinuous _ h
    rwa [← hrho_pi] at hac'
  have hpi_ac : (jointMeasure p).fst.prod (jointMeasure p).snd ≪ m := by
    rw [hpi]
    exact withDensity_absolutelyContinuous m g
  have hrn_pi : (jointMeasure p).rnDeriv ((jointMeasure p).fst.prod (jointMeasure p).snd) =ᵐ[
      (jointMeasure p).fst.prod (jointMeasure p).snd] h := by
    have hrn_pi' : (((jointMeasure p).fst.prod (jointMeasure p).snd).withDensity h).rnDeriv
        ((jointMeasure p).fst.prod (jointMeasure p).snd) =ᵐ[
        (jointMeasure p).fst.prod (jointMeasure p).snd] h :=
      Measure.rnDeriv_withDensity₀ _ (hh_aemeas.mono_ac hpi_ac)
    rwa [← hrho_pi] at hrn_pi'
  set φ : EuclideanSpace ℝ (Fin n) × Fin C → ℝ :=
    fun z ↦ Real.log (p z.1 z.2 / (marginalDensity p z.1 * marginalProb p z.2))
  have hllr : llr (jointMeasure p) ((jointMeasure p).fst.prod (jointMeasure p).snd) =ᵐ[
      jointMeasure p] φ := by
    filter_upwards [hac.ae_le hrn_pi] with z hz
    rw [llr_def]
    dsimp only
    rw [hz, ENNReal.toReal_ofReal (div_nonneg (hp_nn z.1 z.2)
      (mul_nonneg (marginalDensity_nonneg hp_nn z.1) (marginalProb_nonneg hp_nn z.2)))]
  have hrho_m : jointMeasure p ≪ m := withDensity_absolutelyContinuous m f
  have hrn_m : (fun z ↦ ((jointMeasure p).rnDeriv m z).toReal) =ᵐ[m] fun z ↦ p z.1 z.2 := by
    have hrn_m' : (m.withDensity f).rnDeriv m =ᵐ[m] f :=
      Measure.rnDeriv_withDensity₀ m hf_aemeas
    rw [← jointMeasure_def] at hrn_m'
    filter_upwards [hrn_m'] with z hz
    rw [hz, ENNReal.toReal_ofReal (hp_nn z.1 z.2)]
  have hprod_int : Integrable (fun z ↦ p z.1 z.2 * φ z) m :=
    integrable_prod_count_of_slices fun y ↦
      integrable_mutualInfo_slice hp_nn hp_int hp_log hpX_log y
  have hphi_int : Integrable φ (jointMeasure p) := by
    rw [← integrable_toReal_rnDeriv_mul_iff hrho_m]
    refine hprod_int.congr ?_
    filter_upwards [hrn_m] with z hz
    rw [hz]
  have hllr_int : Integrable
      (llr (jointMeasure p) ((jointMeasure p).fst.prod (jointMeasure p).snd))
      (jointMeasure p) :=
    hphi_int.congr hllr.symm
  refine ⟨hac, hllr_int, ?_⟩
  rw [InformationTheory.mutualInfo_def,
    InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae hllr, ← integral_toReal_rnDeriv_mul hrho_m]
  have hint_eq : (∫ z, ((jointMeasure p).rnDeriv m z).toReal * φ z ∂m) =
      ∫ z, p z.1 z.2 * φ z ∂m := by
    refine integral_congr_ae ?_
    filter_upwards [hrn_m] with z hz
    rw [hz]
  rw [hint_eq, integral_prod_count fun y ↦
    integrable_mutualInfo_slice hp_nn hp_int hp_log hpX_log y, hybridMutualInfo_def]

/-- Finiteness of `InformationTheory.mutualInfo (jointMeasure p)` under log-integrability. -/
theorem mutualInfo_jointMeasure_ne_top {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1)
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    InformationTheory.mutualInfo (jointMeasure p) ≠ ⊤ := by
  obtain ⟨hac, hllr_int, -⟩ :=
    jointMeasure_ac_and_llr_bridge hp_nn hp_int hp_sum hp_log hpX_log
  rw [InformationTheory.mutualInfo_def]
  exact InformationTheory.klDiv_ne_top hac hllr_int

/-- The real value `(InformationTheory.mutualInfo (jointMeasure p)).toReal` of the measure-theoretic
mutual information equals `hybridMutualInfo p`. -/
theorem toReal_mutualInfo_jointMeasure {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_sum : (∑ y : Fin C, ∫ x, p x y) = 1)
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    (InformationTheory.mutualInfo (jointMeasure p)).toReal = hybridMutualInfo p :=
  (jointMeasure_ac_and_llr_bridge hp_nn hp_int hp_sum hp_log hpX_log).2.2

end Bridges

/-! ### 4. Chain-Rule Identities for Hybrid Mutual Information -/

section ChainRuleIdentities

variable {n C : ℕ}

private lemma condDiscEntropy_integrand_eq {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (x : EuclideanSpace ℝ (Fin n)) :
    marginalDensity p x * instCondDiscEntropy p x =
      ∑ y : Fin C, (p x y * Real.log (marginalDensity p x) - p x y * Real.log (p x y)) := by
  rw [instCondDiscEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc, marginalDensity_mul_condProb hp_nn x y]
  rcases eq_or_lt_of_le (hp_nn x y) with h0 | hpos
  · simp [← h0]
  · have hx_pos : 0 < marginalDensity p x :=
      hpos.trans_le (single_le_marginalDensity hp_nn x y)
    rw [condProb_apply, one_div, Real.log_inv, Real.log_div hpos.ne' hx_pos.ne']
    ring

private lemma condDiffEntropy_integrand_ae_eq {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y)) (y : Fin C) :
    (fun x ↦ marginalProb p y * (condDensity p x y * Real.log (1 / condDensity p x y))) =ᵐ[volume]
      fun x ↦ p x y * Real.log (marginalProb p y) - p x y * Real.log (p x y) := by
  rcases eq_or_ne (marginalProb p y) 0 with hy | hy
  · filter_upwards [ae_eq_zero_of_marginalProb_eq_zero hp_nn hp_int hy] with x hx
    simp [hx]
  · refine ae_of_all _ fun x ↦ ?_
    dsimp only
    rw [condDensity_apply, ← mul_assoc, mul_div_cancel₀ _ hy]
    rcases eq_or_lt_of_le (hp_nn x y) with h0 | hpos
    · simp [← h0]
    · rw [one_div, Real.log_inv, Real.log_div hpos.ne' hy]
      ring

private lemma hybridMutualInfo_sum_form {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    hybridMutualInfo p =
      ∑ y : Fin C, ((∫ x, p x y * Real.log (p x y)) -
        (∫ x, p x y * Real.log (marginalDensity p x)) -
        marginalProb p y * Real.log (marginalProb p y)) := by
  rw [hybridMutualInfo_def,
    integral_finsetSum Finset.univ
      (f := fun y x ↦ p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y)))
      (fun y _ ↦ integrable_mutualInfo_slice hp_nn hp_int hp_log hpX_log y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 := hp_log y
  have h2 := integrable_slice_mul_log_marginalDensity hp_nn hp_int hpX_log y
  have h3 := (hp_int y).mul_const (Real.log (marginalProb p y))
  have h12 : Integrable
      (fun x ↦ p x y * Real.log (p x y) - p x y * Real.log (marginalDensity p x)) volume :=
    h1.sub h2
  rw [integral_congr_ae (log_ratio_prod_ae_eq hp_nn hp_int y), integral_sub h12 h3,
    integral_sub h1 h2, integral_mul_const]
  rfl

/-- Chain-rule identity $I(X; Y) = H(Y) - H(Y \mid X)$ relating hybrid mutual information,
discrete label entropy, and conditional discrete entropy. -/
theorem hybridMutualInfo_eq_sub_condDiscEntropy {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    hybridMutualInfo p = discEntropy (marginalProb p) - condDiscEntropy p := by
  have hmi_eq := hybridMutualInfo_sum_form hp_nn hp_int hp_log hpX_log
  have hcd_eq : condDiscEntropy p =
      ∑ y : Fin C, ((∫ x, p x y * Real.log (marginalDensity p x)) -
        (∫ x, p x y * Real.log (p x y))) := by
    rw [condDiscEntropy_def]
    simp_rw [condDiscEntropy_integrand_eq hp_nn]
    rw [integral_finsetSum Finset.univ
      (f := fun y x ↦ p x y * Real.log (marginalDensity p x) - p x y * Real.log (p x y))
      (fun y _ ↦ (integrable_slice_mul_log_marginalDensity hp_nn hp_int hpX_log y).sub
        (hp_log y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact integral_sub (integrable_slice_mul_log_marginalDensity hp_nn hp_int hpX_log y) (hp_log y)
  have hdisc_eq : discEntropy (marginalProb p) =
      ∑ y : Fin C, -(marginalProb p y * Real.log (marginalProb p y)) := by
    rw [discEntropy_eq_neg_sum, Finset.sum_neg_distrib]
  rw [hmi_eq, hcd_eq, hdisc_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Chain-rule identity $I(X; Y) = h(X) - h(X \mid Y)$ relating hybrid mutual information,
continuous differential entropy, and conditional differential entropy. -/
theorem hybridMutualInfo_eq_sub_condDiffEntropy {p : EuclideanSpace ℝ (Fin n) → Fin C → ℝ}
    (hp_nn : ∀ x y, 0 ≤ p x y) (hp_int : ∀ y, Integrable (fun x ↦ p x y))
    (hp_log : ∀ y, Integrable (fun x ↦ p x y * Real.log (p x y)))
    (hpX_log : Integrable (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x))) :
    hybridMutualInfo p =
      InformationTheory.shannonDiffEntropy (marginalDensity p) - condDiffEntropy p := by
  have hmi_eq := hybridMutualInfo_sum_form hp_nn hp_int hp_log hpX_log
  have hdiff_eq : InformationTheory.shannonDiffEntropy (marginalDensity p) =
      ∑ y : Fin C, -(∫ x, p x y * Real.log (marginalDensity p x)) := by
    rw [InformationTheory.shannonDiffEntropy_def, ← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
    simp_rw [neg_neg]
    have hsum_fn : (fun x ↦ marginalDensity p x * Real.log (marginalDensity p x)) =
        fun x ↦ ∑ y : Fin C, p x y * Real.log (marginalDensity p x) := funext fun x ↦ by
      rw [marginalDensity_apply, Finset.sum_mul]
    rw [hsum_fn, integral_finsetSum Finset.univ
      (f := fun y x ↦ p x y * Real.log (marginalDensity p x))
      (fun y _ ↦ integrable_slice_mul_log_marginalDensity hp_nn hp_int hpX_log y)]
  have hcdiff_eq : condDiffEntropy p =
      ∑ y : Fin C, (marginalProb p y * Real.log (marginalProb p y) -
        (∫ x, p x y * Real.log (p x y))) := by
    rw [condDiffEntropy_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [instCondDiffEntropy_def, ← smul_eq_mul, ← integral_smul]
    simp_rw [smul_eq_mul]
    rw [integral_congr_ae (condDiffEntropy_integrand_ae_eq hp_nn hp_int y),
      integral_sub ((hp_int y).mul_const (Real.log (marginalProb p y))) (hp_log y),
      integral_mul_const]
    rfl
  rw [hmi_eq, hdiff_eq, hcdiff_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

end ChainRuleIdentities

/-! ### 5. Domain-Authentic Non-Vacuity Witness -/

section NonVacuityWitness

/-- Symmetric class-conditional mean vectors $\pm e_0$ in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessMean (y : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if y = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1

/-- Definitional unfolding of `witnessMean`. -/
theorem witnessMean_def (y : Fin 2) :
    witnessMean y = if y = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1 := rfl

/-- Uniform mixture of two isotropic two-dimensional unit-covariance Gaussians centered at
$\pm e_0$. -/
def witnessDensity (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal (witnessMean y) 1 x

/-- Definitional unfolding of `witnessDensity`. -/
theorem witnessDensity_def (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    witnessDensity x y =
      (1 / 2 : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal (witnessMean y) 1 x := rfl

private lemma posDef_two_smul_one :
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

private lemma integrable_gaussianPDFReal {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ (Fin 2)) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  refine (Measure.integrable_toReal_rnDeriv
    (μ := multivariateGaussian m S) (ν := volume)).congr ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma integral_gaussianPDFReal {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ (Fin 2)) :
    ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hac : multivariateGaussian m S ≪ volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
    exact withDensity_absolutelyContinuous _ _
  have h1 : ∫ x, ((multivariateGaussian m S).rnDeriv volume x).toReal =
      (multivariateGaussian m S).real Set.univ :=
    Measure.integral_toReal_rnDeriv hac
  rw [probReal_univ] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]

/-- Strict positivity of `witnessDensity` everywhere on `EuclideanSpace ℝ (Fin 2) × Fin 2`. -/
theorem witnessDensity_pos (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    0 < witnessDensity x y := by
  rw [witnessDensity_def]
  have hdet : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
  exact mul_pos (by norm_num)
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet (witnessMean y) x)

/-- Nonnegativity of `witnessDensity` everywhere on `EuclideanSpace ℝ (Fin 2) × Fin 2`. -/
theorem witnessDensity_nonneg (x : EuclideanSpace ℝ (Fin 2)) (y : Fin 2) :
    0 ≤ witnessDensity x y :=
  (witnessDensity_pos x y).le

/-- Slice-wise Lebesgue integrability of `witnessDensity`. -/
theorem integrable_witnessDensity (y : Fin 2) :
    Integrable (fun x ↦ witnessDensity x y) :=
  (integrable_gaussianPDFReal Matrix.PosDef.one (witnessMean y)).const_mul (1 / 2 : ℝ)

/-- Each label has marginal probability `1 / 2` under `witnessDensity`. -/
theorem marginalProb_witnessDensity (y : Fin 2) :
    marginalProb witnessDensity y = 1 / 2 := by
  rw [marginalProb_apply]
  simp_rw [witnessDensity_def]
  rw [integral_const_mul, integral_gaussianPDFReal Matrix.PosDef.one (witnessMean y), mul_one]

/-- Normalization of `witnessDensity` to total mass `1`. -/
theorem sum_integral_witnessDensity :
    (∑ y : Fin 2, ∫ x, witnessDensity x y) = 1 := by
  simp_rw [← marginalProb_apply, marginalProb_witnessDensity]
  norm_num

private lemma abs_mul_log_le_two_sqrt {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 2 * Real.sqrt u := by
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have habs : |u * Real.log u| = u * (-Real.log u) := by
    rw [abs_mul, abs_of_pos hu0, abs_of_nonpos hlog_nonpos]
  have hsqrt_pos : 0 < Real.sqrt u⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hu0)
  have hle : Real.log (Real.sqrt u⁻¹) ≤ Real.sqrt u⁻¹ :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (sub_le_self _ zero_le_one)
  have hlog_eq : -Real.log u = 2 * Real.log (Real.sqrt u⁻¹) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (inv_pos.mpr hu0), Real.log_inv]
    ring
  have hmul : u * Real.sqrt u⁻¹ = Real.sqrt u := by
    calc
      u * Real.sqrt u⁻¹ = Real.sqrt (u ^ 2) * Real.sqrt u⁻¹ := by rw [Real.sqrt_sq hu0.le]
      _ = Real.sqrt (u ^ 2 * u⁻¹) := (Real.sqrt_mul (sq_nonneg u) u⁻¹).symm
      _ = Real.sqrt u := by rw [sq, mul_assoc, mul_inv_cancel₀ hu0.ne', mul_one]
  calc
    |u * Real.log u| = u * (2 * Real.log (Real.sqrt u⁻¹)) := by rw [habs, hlog_eq]
    _ ≤ u * (2 * Real.sqrt u⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle zero_le_two) hu0.le
    _ = 2 * Real.sqrt u := by rw [← mul_assoc, mul_comm u 2, mul_assoc, hmul]

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by
  ext i
  simp

private lemma gaussianPDFReal_one_le_half (m x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal m 1 x ≤ 1 / 2 := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one, inv_one]
  rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  have hpow : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hpi : (2 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hinv : (2 * π)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpi
  have hexp : Real.exp (-‖x - m‖ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num))
  calc
    (2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2)
        = (2 * π)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / 2) := by rw [hpow]
    _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) (by norm_num)
    _ = 1 / 2 := mul_one _

private lemma sqrt_gaussianPDFReal_one_le (m x : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal m 1 x) ≤
      2 * Real.sqrt (2 * π) *
        TauCeti.Probability.multivariateGaussianPDFReal m ((2 : ℝ) • 1) x := by
  have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      mul_inv_cancel₀ (by norm_num), one_smul]
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hlin : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (x - m) =
      (1 / 2 : ℝ) • (x - m) := by
    rw [hinv]
    ext i
    simp
  have hquad : ⟪x - m, ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (x - m)⟫ =
      (1 / 2 : ℝ) * ‖x - m‖ ^ 2 := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hexp_sq : Real.sqrt (Real.exp (-‖x - m‖ ^ 2 / 2)) =
      Real.exp (-⟪x - m,
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
    rw [hquad, Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one, inv_one]
  rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_mul (Real.rpow_nonneg (by positivity) _), hexp_sq, hdet]
  have hpow1 : Real.sqrt ((2 * π) ^ (-(2 : ℝ) / 2)) = (Real.sqrt (2 * π))⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, Real.sqrt_inv]
  have hpow2 : (2 * π) ^ (-(2 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hdet_pow : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hpow1, hpow2, hdet_pow]
  have hpi_pos : 0 < 2 * π := by positivity
  have hconst : (Real.sqrt (2 * π))⁻¹ =
      2 * Real.sqrt (2 * π) * ((2 * π)⁻¹ * (1 / 2)) := by
    have hsq : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π :=
      Real.mul_self_sqrt hpi_pos.le
    field_simp
    linarith
  rw [hconst]
  ring_nf
  exact le_rfl

/-- Integrability of `witnessDensity x y * Real.log (witnessDensity x y)` for each label `y`. -/
theorem integrable_witnessDensity_mul_log (y : Fin 2) :
    Integrable (fun x ↦ witnessDensity x y * Real.log (witnessDensity x y)) := by
  have haesm : AEStronglyMeasurable
      (fun x ↦ witnessDensity x y * Real.log (witnessDensity x y)) volume :=
    (integrable_witnessDensity y).aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        (integrable_witnessDensity y).aemeasurable).aestronglyMeasurable
  let C : ℝ := 4 * Real.sqrt (2 * π)
  have hint_dom : Integrable
      (fun x ↦ C * TauCeti.Probability.multivariateGaussianPDFReal
        (witnessMean y) ((2 : ℝ) • 1) x) volume :=
    (integrable_gaussianPDFReal posDef_two_smul_one (witnessMean y)).const_mul C
  refine hint_dom.mono' haesm (ae_of_all _ fun x ↦ ?_)
  have hu_pos : 0 < witnessDensity x y := witnessDensity_pos x y
  have hu_le : witnessDensity x y ≤ 1 := by
    rw [witnessDensity_def]
    linarith [gaussianPDFReal_one_le_half (witnessMean y) x]
  have hsqrt_le : Real.sqrt (witnessDensity x y) ≤
      Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal (witnessMean y) 1 x) := by
    refine Real.sqrt_le_sqrt ?_
    rw [witnessDensity_def]
    linarith [TauCeti.Probability.multivariateGaussianPDFReal_nonneg (witnessMean y) 1 x]
  rw [Real.norm_eq_abs]
  calc
    |witnessDensity x y * Real.log (witnessDensity x y)|
        ≤ 2 * Real.sqrt (witnessDensity x y) := abs_mul_log_le_two_sqrt hu_pos hu_le
    _ ≤ 2 * Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal (witnessMean y) 1 x) :=
      mul_le_mul_of_nonneg_left hsqrt_le zero_le_two
    _ ≤ 2 * (2 * Real.sqrt (2 * π) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (witnessMean y) ((2 : ℝ) • 1) x) :=
      mul_le_mul_of_nonneg_left (sqrt_gaussianPDFReal_one_le (witnessMean y) x) zero_le_two
    _ = C * TauCeti.Probability.multivariateGaussianPDFReal
        (witnessMean y) ((2 : ℝ) • 1) x := by
      dsimp [C]
      ring

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Integrability of
`marginalDensity witnessDensity x * Real.log (marginalDensity witnessDensity x)`. -/
theorem integrable_marginalDensity_witnessDensity_mul_log :
    Integrable
      (fun x ↦ marginalDensity witnessDensity x * Real.log (marginalDensity witnessDensity x)) := by
  have haesm : AEStronglyMeasurable (fun x ↦
      marginalDensity witnessDensity x * Real.log (marginalDensity witnessDensity x)) volume :=
    (integrable_marginalDensity integrable_witnessDensity).aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        (integrable_marginalDensity integrable_witnessDensity).aemeasurable).aestronglyMeasurable
  let C : ℝ := 4 * Real.sqrt (2 * π)
  let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    C * TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 0) ((2 : ℝ) • 1) x +
      C * TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 1) ((2 : ℝ) • 1) x
  have hint_dom : Integrable dom volume :=
    ((integrable_gaussianPDFReal posDef_two_smul_one (witnessMean 0)).const_mul C).add
      ((integrable_gaussianPDFReal posDef_two_smul_one (witnessMean 1)).const_mul C)
  refine hint_dom.mono' haesm (ae_of_all _ fun x ↦ ?_)
  have hu_pos : 0 < marginalDensity witnessDensity x := by
    rw [marginalDensity_apply, Fin.sum_univ_two]
    exact add_pos (witnessDensity_pos x 0) (witnessDensity_pos x 1)
  have hu_le : marginalDensity witnessDensity x ≤ 1 := by
    rw [marginalDensity_apply, Fin.sum_univ_two, witnessDensity_def, witnessDensity_def]
    linarith [gaussianPDFReal_one_le_half (witnessMean 0) x,
      gaussianPDFReal_one_le_half (witnessMean 1) x]
  have hsqrt_le : ∀ y : Fin 2, Real.sqrt (witnessDensity x y) ≤
      Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal (witnessMean y) 1 x) := fun y ↦ by
    refine Real.sqrt_le_sqrt ?_
    rw [witnessDensity_def]
    linarith [TauCeti.Probability.multivariateGaussianPDFReal_nonneg (witnessMean y) 1 x]
  rw [Real.norm_eq_abs]
  calc
    |marginalDensity witnessDensity x * Real.log (marginalDensity witnessDensity x)|
        ≤ 2 * Real.sqrt (marginalDensity witnessDensity x) :=
      abs_mul_log_le_two_sqrt hu_pos hu_le
    _ = 2 * Real.sqrt (witnessDensity x 0 + witnessDensity x 1) := by
      rw [marginalDensity_apply, Fin.sum_univ_two]
    _ ≤ 2 * (Real.sqrt (witnessDensity x 0) + Real.sqrt (witnessDensity x 1)) :=
      mul_le_mul_of_nonneg_left
        (sqrt_add_le_add_sqrt (witnessDensity_nonneg x 0) (witnessDensity_nonneg x 1)) zero_le_two
    _ ≤ 2 * (Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 0) 1 x) +
        Real.sqrt (TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 1) 1 x)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsqrt_le 0) (hsqrt_le 1)) zero_le_two
    _ ≤ 2 * (2 * Real.sqrt (2 * π) *
        TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 0) ((2 : ℝ) • 1) x +
        2 * Real.sqrt (2 * π) *
        TauCeti.Probability.multivariateGaussianPDFReal (witnessMean 1) ((2 : ℝ) • 1) x) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (sqrt_gaussianPDFReal_one_le (witnessMean 0) x)
          (sqrt_gaussianPDFReal_one_le (witnessMean 1) x)) zero_le_two
    _ = dom x := by
      dsimp [dom, C]
      ring

/-- Both chain-rule identities hold simultaneously for `witnessDensity`. -/
theorem hybridMutualInfo_witnessDensity_eq_sub :
    hybridMutualInfo witnessDensity =
        discEntropy (marginalProb witnessDensity) - condDiscEntropy witnessDensity ∧
      hybridMutualInfo witnessDensity =
        InformationTheory.shannonDiffEntropy (marginalDensity witnessDensity) -
          condDiffEntropy witnessDensity :=
  ⟨hybridMutualInfo_eq_sub_condDiscEntropy witnessDensity_nonneg integrable_witnessDensity
      integrable_witnessDensity_mul_log integrable_marginalDensity_witnessDensity_mul_log,
    hybridMutualInfo_eq_sub_condDiffEntropy witnessDensity_nonneg integrable_witnessDensity
      integrable_witnessDensity_mul_log integrable_marginalDensity_witnessDensity_mul_log⟩

/-- Non-degeneracy of the witness: `witnessDensity` has strictly positive mutual information. -/
theorem hybridMutualInfo_witnessDensity_pos : 0 < hybridMutualInfo witnessDensity := by
  have hprob : IsProbabilityMeasure (jointMeasure witnessDensity) :=
    isProbabilityMeasure_jointMeasure witnessDensity_nonneg integrable_witnessDensity
      sum_integral_witnessDensity
  have hne_top : InformationTheory.mutualInfo (jointMeasure witnessDensity) ≠ ⊤ :=
    mutualInfo_jointMeasure_ne_top witnessDensity_nonneg integrable_witnessDensity
      sum_integral_witnessDensity integrable_witnessDensity_mul_log
      integrable_marginalDensity_witnessDensity_mul_log
  have hbridge := toReal_mutualInfo_jointMeasure witnessDensity_nonneg integrable_witnessDensity
    sum_integral_witnessDensity integrable_witnessDensity_mul_log
    integrable_marginalDensity_witnessDensity_mul_log
  rw [← hbridge]
  refine ENNReal.toReal_pos ?_ hne_top
  intro hzero
  rw [InformationTheory.mutualInfo_eq_zero_iff] at hzero
  have hslice : volume.withDensity (fun x ↦ ENNReal.ofReal (witnessDensity x 0)) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal (marginalDensity witnessDensity x * marginalProb witnessDensity 0)) := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    have hs0 : MeasurableSet (s ×ˢ ({0} : Set (Fin 2))) :=
      hs.prod (measurableSet_singleton 0)
    have hlhs : (jointMeasure witnessDensity) (s ×ˢ ({0} : Set (Fin 2))) =
        ∫⁻ x in s, ENNReal.ofReal (witnessDensity x 0) ∂volume := by
      rw [jointMeasure_def, withDensity_apply _ hs0, ← lintegral_indicator hs0,
        lintegral_prod_symm _ ((aemeasurable_jointDensity integrable_witnessDensity).indicator hs0),
        lintegral_count, tsum_eq_single (0 : Fin 2)]
      · rw [← lintegral_indicator hs]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ s <;> simp [hx]
      · intro y hy
        have h0 : (fun x ↦ (s ×ˢ ({0} : Set (Fin 2))).indicator
            (fun z : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦
              ENNReal.ofReal (witnessDensity z.1 z.2)) (x, y)) = 0 :=
          funext fun x ↦ by simp [hy]
        rw [h0]
        exact lintegral_zero
    have hrhs : ((jointMeasure witnessDensity).fst.prod (jointMeasure witnessDensity).snd)
        (s ×ˢ ({0} : Set (Fin 2))) =
        ∫⁻ x in s, ENNReal.ofReal
          (marginalDensity witnessDensity x * marginalProb witnessDensity 0) ∂volume := by
      rw [Measure.prod_prod, fst_jointMeasure witnessDensity_nonneg integrable_witnessDensity,
        snd_jointMeasure witnessDensity_nonneg integrable_witnessDensity
          sum_integral_witnessDensity,
        withDensity_apply _ hs, PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0),
        marginalProbPMF_apply, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hs fun x _ ↦ ?_
      exact (ENNReal.ofReal_mul (marginalDensity_nonneg witnessDensity_nonneg x)).symm
    have hmeas_eq : (jointMeasure witnessDensity) (s ×ˢ ({0} : Set (Fin 2))) =
        ((jointMeasure witnessDensity).fst.prod (jointMeasure witnessDensity).snd)
          (s ×ˢ ({0} : Set (Fin 2))) :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2) ↦
        μ (s ×ˢ ({0} : Set (Fin 2)))) hzero
    exact hlhs.symm.trans (hmeas_eq.trans hrhs)
  have hcont1 : Continuous (fun x ↦ witnessDensity x 0) := by
    simp_rw [witnessDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    fun_prop
  have hcont2 : Continuous
      (fun x ↦ marginalDensity witnessDensity x * marginalProb witnessDensity 0) := by
    simp_rw [marginalDensity_apply, Fin.sum_univ_two, witnessDensity_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    fun_prop
  have heq_fn : (fun x ↦ witnessDensity x 0) =
      fun x ↦ marginalDensity witnessDensity x * marginalProb witnessDensity 0 :=
    continuous_eq_of_withDensity_ofReal_eq hcont1 hcont2
      (fun x ↦ witnessDensity_nonneg x 0)
      (fun x ↦ mul_nonneg (marginalDensity_nonneg witnessDensity_nonneg x)
        (marginalProb_nonneg witnessDensity_nonneg 0))
      hslice
  have hat := congrFun heq_fn (witnessMean 0)
  rw [marginalDensity_apply, Fin.sum_univ_two, marginalProb_witnessDensity 0] at hat
  have h01 : witnessDensity (witnessMean 0) 0 = witnessDensity (witnessMean 0) 1 := by
    linarith
  rw [witnessDensity_def, witnessDensity_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def] at h01
  have hmean0 : witnessMean 0 = EuclideanSpace.single 0 1 := rfl
  have hmean1 : witnessMean 1 = -EuclideanSpace.single 0 1 := rfl
  rw [hmean0, hmean1] at h01
  simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.one_rpow, mul_one, inv_one,
    sub_self, map_zero, inner_zero_right, neg_zero, zero_div, Real.exp_zero] at h01
  rw [← mul_assoc] at h01
  have hpos_pref : 0 < (1 / 2 : ℝ) * (2 * π) ^ (-(2 : ℝ) / 2) := by positivity
  conv_lhs at h01 => rw [← mul_one ((1 / 2 : ℝ) * (2 * π) ^ (-(2 : ℝ) / 2))]
  have hexp_eq : Real.exp (-⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      -EuclideanSpace.single 0 1, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
        (EuclideanSpace.single 0 1 - -EuclideanSpace.single 0 1)⟫ / 2) = 1 :=
    (mul_left_cancel₀ hpos_pref.ne' h01).symm
  have hinner_eq : -⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      -EuclideanSpace.single 0 1, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
        (EuclideanSpace.single 0 1 - -EuclideanSpace.single 0 1)⟫ / 2 = 0 :=
    (Real.exp_eq_one_iff _).1 hexp_eq
  have hcalc : -⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      -EuclideanSpace.single 0 1, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
        (EuclideanSpace.single 0 1 - -EuclideanSpace.single 0 1)⟫ / 2 = -2 := by
    rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp
    norm_num
  linarith

end NonVacuityWitness

end Papers.arxiv_2210_01000
