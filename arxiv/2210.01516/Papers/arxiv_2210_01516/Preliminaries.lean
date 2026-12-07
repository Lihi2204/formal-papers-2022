module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Triple Distributions, Conditional Independence, and Shrinkage Mixtures

This module develops, under standard Lean axioms, the discrete triple probability mass function
API, marginals, conditional probabilities, conditional-independence projections, and linear
shrinkage mixtures for Section 2, Section 4, and Section 5 of `arXiv:2210.01516v2`.

## Main declarations

* `Papers.arxiv_2210_01516.jointProb`, `Papers.arxiv_2210_01516.marginalXZ`,
  `Papers.arxiv_2210_01516.marginalYZ`, `Papers.arxiv_2210_01516.marginalZ`,
  `Papers.arxiv_2210_01516.condProbXYGivenZ`, `Papers.arxiv_2210_01516.condProbXGivenZ`,
  `Papers.arxiv_2210_01516.condProbYGivenZ`, `Papers.arxiv_2210_01516.condPMFXGivenZ`,
  `Papers.arxiv_2210_01516.jointProbVec`: discrete triple probabilities, marginals, and
  conditional distributions.
* `Papers.arxiv_2210_01516.IsCondIndepPMF`, `Papers.arxiv_2210_01516.ciProjectionVec`,
  `Papers.arxiv_2210_01516.ciProjection`, `Papers.arxiv_2210_01516.ciFamily`,
  `Papers.arxiv_2210_01516.shrinkagePMF`: discrete conditional independence, conditional
  independence projection $p_{ci}$, conditional-independence family $\mathcal{P}_{ci}$, and linear
  shrinkage mixture $p_\lambda = \lambda p_{ci} + (1 - \lambda)p$.

## Source correspondence

In `arXiv.tex` (`arXiv:2210.01516v2`):
* Section 2 `\label{prelims}` (lines 146–168): `jointProb`, `marginalXZ`, `marginalYZ`,
  `marginalZ`, `condProbXYGivenZ`, `condProbXGivenZ`, `condProbYGivenZ`, `condPMFXGivenZ`,
  `jointProbVec`, `IsCondIndepPMF`.
* Sections 3.1.2, 4, and 5 (lines 219, 361, 451–454, 833–858): `ciProjectionVec`,
  `ciProjection`, `ciFamily`, `shrinkagePMF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Discrete Triple PMFs, Marginals, and Conditional Probabilities -/

section DiscreteTriplePMF

variable {𝒳 𝒴 𝒵 : Type*}

/-- Real joint probability mass $p(x, y, z)$ of a discrete triple distribution `p`. -/
def jointProb (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) : ℝ :=
  (p (x, y, z)).toReal

/-- Definitional unfolding of `jointProb`. -/
theorem jointProb_def (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb p x y z = (p (x, y, z)).toReal := by rfl

@[simp]
theorem jointProb_nonneg (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    0 ≤ jointProb p x y z := by
  rw [jointProb_def]
  exact ENNReal.toReal_nonneg

/-- Strict positivity of every PMF weight is equivalent to strict positivity of `jointProb`. -/
theorem forall_pos_iff_jointProb_pos (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    (∀ w, 0 < p w) ↔ ∀ x y z, 0 < jointProb p x y z := by
  refine ⟨fun hp x y z ↦ ?_, fun hp ⟨x, y, z⟩ ↦ ?_⟩
  · rw [jointProb_def]
    exact ENNReal.toReal_pos (hp (x, y, z)).ne' (p.apply_ne_top (x, y, z))
  · exact pos_iff_ne_zero.mpr fun h0 ↦ (hp x y z).ne' (by simp [jointProb_def, h0])

/-- Under full support `∀ w, 0 < p w`, every joint cell probability `jointProb p x y z` is
strictly positive. -/
theorem jointProb_pos {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    0 < jointProb p x y z :=
  (forall_pos_iff_jointProb_pos p).1 hp x y z

private lemma nonempty_fst_of_pmf (p : PMF (𝒳 × 𝒴 × 𝒵)) : Nonempty 𝒳 :=
  let ⟨w, _⟩ := p.support_nonempty; ⟨w.1⟩

private lemma nonempty_snd_of_pmf (p : PMF (𝒳 × 𝒴 × 𝒵)) : Nonempty 𝒴 :=
  let ⟨w, _⟩ := p.support_nonempty; ⟨w.2.1⟩

private lemma nonempty_trd_of_pmf (p : PMF (𝒳 × 𝒴 × 𝒵)) : Nonempty 𝒵 :=
  let ⟨w, _⟩ := p.support_nonempty; ⟨w.2.2⟩

/-- Marginal probability $p(x, z) = \sum_{y \in \mathcal{Y}} p(x, y, z)$. -/
def marginalXZ [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) : ℝ :=
  ∑ y : 𝒴, jointProb p x y z

/-- Definitional unfolding of `marginalXZ`. -/
theorem marginalXZ_def [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    marginalXZ p x z = ∑ y : 𝒴, jointProb p x y z := by rfl

/-- Marginal probability $p(y, z) = \sum_{x \in \mathcal{X}} p(x, y, z)$. -/
def marginalYZ [Fintype 𝒳] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) : ℝ :=
  ∑ x : 𝒳, jointProb p x y z

/-- Definitional unfolding of `marginalYZ`. -/
theorem marginalYZ_def [Fintype 𝒳] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    marginalYZ p y z = ∑ x : 𝒳, jointProb p x y z := by rfl

/-- Marginal probability $p(z) = \sum_{x \in \mathcal{X}} \sum_{y \in \mathcal{Y}} p(x, y, z)$. -/
def marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) : ℝ :=
  ∑ x : 𝒳, ∑ y : 𝒴, jointProb p x y z

/-- Definitional unfolding of `marginalZ`. -/
theorem marginalZ_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    marginalZ p z = ∑ x : 𝒳, ∑ y : 𝒴, jointProb p x y z := by rfl

@[simp]
theorem marginalXZ_nonneg [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    0 ≤ marginalXZ p x z := by
  rw [marginalXZ_def]
  exact Finset.sum_nonneg fun y _ ↦ jointProb_nonneg p x y z

@[simp]
theorem marginalYZ_nonneg [Fintype 𝒳] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    0 ≤ marginalYZ p y z := by
  rw [marginalYZ_def]
  exact Finset.sum_nonneg fun x _ ↦ jointProb_nonneg p x y z

@[simp]
theorem marginalZ_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    0 ≤ marginalZ p z := by
  rw [marginalZ_def]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ jointProb_nonneg p x y z

theorem jointProb_le_marginalXZ [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb p x y z ≤ marginalXZ p x z := by
  rw [marginalXZ_def]
  exact Finset.single_le_sum (fun y' _ ↦ jointProb_nonneg p x y' z) (Finset.mem_univ y)

theorem jointProb_le_marginalYZ [Fintype 𝒳] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb p x y z ≤ marginalYZ p y z := by
  rw [marginalYZ_def]
  exact Finset.single_le_sum (fun x' _ ↦ jointProb_nonneg p x' y z) (Finset.mem_univ x)

@[simp]
theorem sum_marginalXZ_eq_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    ∑ x : 𝒳, marginalXZ p x z = marginalZ p z := by rfl

@[simp]
theorem sum_marginalYZ_eq_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    ∑ y : 𝒴, marginalYZ p y z = marginalZ p z := by
  rw [marginalZ_def]
  simp_rw [marginalYZ_def]
  exact Finset.sum_comm

theorem marginalXZ_le_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    marginalXZ p x z ≤ marginalZ p z := by
  rw [← sum_marginalXZ_eq_marginalZ]
  exact Finset.single_le_sum (fun x' _ ↦ marginalXZ_nonneg p x' z) (Finset.mem_univ x)

theorem marginalYZ_le_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    marginalYZ p y z ≤ marginalZ p z := by
  rw [← sum_marginalYZ_eq_marginalZ]
  exact Finset.single_le_sum (fun y' _ ↦ marginalYZ_nonneg p y' z) (Finset.mem_univ y)

/-- Under `∀ w, 0 < p w`, every bivariate marginal `marginalXZ p x z` is strictly positive. -/
theorem marginalXZ_pos [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) (x : 𝒳) (z : 𝒵) :
    0 < marginalXZ p x z := by
  obtain ⟨y₀⟩ := nonempty_snd_of_pmf p
  exact (jointProb_pos hp x y₀ z).trans_le (jointProb_le_marginalXZ p x y₀ z)

/-- Under `∀ w, 0 < p w`, every bivariate marginal `marginalYZ p y z` is strictly positive. -/
theorem marginalYZ_pos [Fintype 𝒳] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) (y : 𝒴) (z : 𝒵) :
    0 < marginalYZ p y z := by
  obtain ⟨x₀⟩ := nonempty_fst_of_pmf p
  exact (jointProb_pos hp x₀ y z).trans_le (jointProb_le_marginalYZ p x₀ y z)

/-- Under `∀ w, 0 < p w`, every conditioning marginal `marginalZ p z` is strictly positive. -/
theorem marginalZ_pos [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (z : 𝒵) : 0 < marginalZ p z := by
  obtain ⟨x₀⟩ := nonempty_fst_of_pmf p
  exact (marginalXZ_pos hp x₀ z).trans_le (marginalXZ_le_marginalZ p x₀ z)

@[simp]
theorem sum_jointProb [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    ∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵, jointProb p x y z = 1 := by
  have h := PMF.sum_toReal_eq_one p
  simp_rw [Fintype.sum_prod_type] at h
  exact h

@[simp]
theorem sum_marginalZ [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    ∑ z : 𝒵, marginalZ p z = 1 := by
  simp only [marginalZ_def]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  exact sum_jointProb p

/-- Conditional probability $p(x, y \mid z) = p(x, y, z) / p(z)$. -/
def condProbXYGivenZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (y : 𝒴) (z : 𝒵) : ℝ :=
  jointProb p x y z / marginalZ p z

/-- Definitional unfolding of `condProbXYGivenZ`. -/
theorem condProbXYGivenZ_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    condProbXYGivenZ p x y z = jointProb p x y z / marginalZ p z := by rfl

/-- Conditional probability $p(x \mid z) = p(x, z) / p(z)$. -/
def condProbXGivenZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) : ℝ :=
  marginalXZ p x z / marginalZ p z

/-- Definitional unfolding of `condProbXGivenZ`. -/
theorem condProbXGivenZ_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    condProbXGivenZ p x z = marginalXZ p x z / marginalZ p z := by rfl

/-- Conditional probability $p(y \mid z) = p(y, z) / p(z)$. -/
def condProbYGivenZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) : ℝ :=
  marginalYZ p y z / marginalZ p z

/-- Definitional unfolding of `condProbYGivenZ`. -/
theorem condProbYGivenZ_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    condProbYGivenZ p y z = marginalYZ p y z / marginalZ p z := by rfl

@[simp]
theorem condProbXYGivenZ_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (y : 𝒴) (z : 𝒵) : 0 ≤ condProbXYGivenZ p x y z :=
  div_nonneg (jointProb_nonneg p x y z) (marginalZ_nonneg p z)

@[simp]
theorem condProbXGivenZ_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (z : 𝒵) : 0 ≤ condProbXGivenZ p x z :=
  div_nonneg (marginalXZ_nonneg p x z) (marginalZ_nonneg p z)

@[simp]
theorem condProbYGivenZ_nonneg [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (y : 𝒴) (z : 𝒵) : 0 ≤ condProbYGivenZ p y z :=
  div_nonneg (marginalYZ_nonneg p y z) (marginalZ_nonneg p z)

/-- Under `∀ w, 0 < p w`, every joint conditional probability `condProbXYGivenZ p x y z` is
strictly positive. -/
theorem condProbXYGivenZ_pos [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (x : 𝒳) (y : 𝒴) (z : 𝒵) : 0 < condProbXYGivenZ p x y z :=
  div_pos (jointProb_pos hp x y z) (marginalZ_pos hp z)

/-- Under `∀ w, 0 < p w`, every conditional probability `condProbXGivenZ p x z` is strictly
positive. -/
theorem condProbXGivenZ_pos [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (x : 𝒳) (z : 𝒵) : 0 < condProbXGivenZ p x z :=
  div_pos (marginalXZ_pos hp x z) (marginalZ_pos hp z)

/-- Under `∀ w, 0 < p w`, every conditional probability `condProbYGivenZ p y z` is strictly
positive. -/
theorem condProbYGivenZ_pos [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (y : 𝒴) (z : 𝒵) : 0 < condProbYGivenZ p y z :=
  div_pos (marginalYZ_pos hp y z) (marginalZ_pos hp z)

@[simp, grind =]
theorem condProbXYGivenZ_mul_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (y : 𝒴) (z : 𝒵) : condProbXYGivenZ p x y z * marginalZ p z = jointProb p x y z := by
  rw [condProbXYGivenZ_def]
  by_cases hz : marginalZ p z = 0
  · have h0 : jointProb p x y z = 0 :=
      le_antisymm ((jointProb_le_marginalXZ p x y z).trans
        ((marginalXZ_le_marginalZ p x z).trans_eq hz)) (jointProb_nonneg p x y z)
    simp [hz, h0]
  · exact div_mul_cancel₀ _ hz

@[simp, grind =]
theorem condProbXGivenZ_mul_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (z : 𝒵) : condProbXGivenZ p x z * marginalZ p z = marginalXZ p x z := by
  rw [condProbXGivenZ_def]
  by_cases hz : marginalZ p z = 0
  · have h0 : marginalXZ p x z = 0 :=
      le_antisymm ((marginalXZ_le_marginalZ p x z).trans_eq hz) (marginalXZ_nonneg p x z)
    simp [hz, h0]
  · exact div_mul_cancel₀ _ hz

@[simp, grind =]
theorem condProbYGivenZ_mul_marginalZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (y : 𝒴) (z : 𝒵) : condProbYGivenZ p y z * marginalZ p z = marginalYZ p y z := by
  rw [condProbYGivenZ_def]
  by_cases hz : marginalZ p z = 0
  · have h0 : marginalYZ p y z = 0 :=
      le_antisymm ((marginalYZ_le_marginalZ p y z).trans_eq hz) (marginalYZ_nonneg p y z)
    simp [hz, h0]
  · exact div_mul_cancel₀ _ hz

theorem sum_condProbXGivenZ_of_ne_zero [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} {z : 𝒵}
    (hz : marginalZ p z ≠ 0) : ∑ x : 𝒳, condProbXGivenZ p x z = 1 := by
  simp only [condProbXGivenZ_def, ← Finset.sum_div, sum_marginalXZ_eq_marginalZ, div_self hz]

theorem sum_condProbYGivenZ_of_ne_zero [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} {z : 𝒵}
    (hz : marginalZ p z ≠ 0) : ∑ y : 𝒴, condProbYGivenZ p y z = 1 := by
  simp only [condProbYGivenZ_def, ← Finset.sum_div, sum_marginalYZ_eq_marginalZ, div_self hz]

theorem sum_condProbXYGivenZ_of_ne_zero [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} {z : 𝒵}
    (hz : marginalZ p z ≠ 0) : ∑ x : 𝒳, ∑ y : 𝒴, condProbXYGivenZ p x y z = 1 := by
  simp only [condProbXYGivenZ_def, ← Finset.sum_div]
  rw [← marginalZ_def]
  exact div_self hz

/-- Under `∀ w, 0 < p w`, the conditional distribution $p(\cdot \mid z)$ on $\mathcal{X}$ sums to
$1$. -/
theorem sum_condProbXGivenZ [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (z : 𝒵) : ∑ x : 𝒳, condProbXGivenZ p x z = 1 :=
  sum_condProbXGivenZ_of_ne_zero (marginalZ_pos hp z).ne'

/-- Under `∀ w, 0 < p w`, the conditional distribution $p(\cdot \mid z)$ on $\mathcal{Y}$ sums to
$1$. -/
theorem sum_condProbYGivenZ [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (z : 𝒵) : ∑ y : 𝒴, condProbYGivenZ p y z = 1 :=
  sum_condProbYGivenZ_of_ne_zero (marginalZ_pos hp z).ne'

/-- Under `∀ w, 0 < p w`, the conditional distribution $p(\cdot, \cdot \mid z)$ on
$\mathcal{X} \times \mathcal{Y}$ sums to $1$. -/
theorem sum_condProbXYGivenZ [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (z : 𝒵) : ∑ x : 𝒳, ∑ y : 𝒴, condProbXYGivenZ p x y z = 1 :=
  sum_condProbXYGivenZ_of_ne_zero (marginalZ_pos hp z).ne'

/-- Conditional probability mass function $P_{X \mid Z = z}$ on $\mathcal{X}$ under full support
`∀ w, 0 < p w`. -/
def condPMFXGivenZ [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w) (z : 𝒵) :
    PMF 𝒳 :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (condProbXGivenZ p x z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ condProbXGivenZ_nonneg p x z,
      sum_condProbXGivenZ hp z, ENNReal.ofReal_one])

/-- Definitional evaluation of `condPMFXGivenZ`. -/
@[simp, grind =]
theorem condPMFXGivenZ_apply [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w)
    (z : 𝒵) (x : 𝒳) : condPMFXGivenZ p hp z x = ENNReal.ofReal (condProbXGivenZ p x z) := by
  simp [condPMFXGivenZ]

theorem toReal_condPMFXGivenZ_apply [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (hp : ∀ w, 0 < p w) (z : 𝒵) (x : 𝒳) :
    (condPMFXGivenZ p hp z x).toReal = condProbXGivenZ p x z := by
  rw [condPMFXGivenZ_apply, ENNReal.toReal_ofReal (condProbXGivenZ_nonneg p x z)]

theorem condPMFXGivenZ_pos [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (hp : ∀ w, 0 < p w)
    (z : 𝒵) (x : 𝒳) : 0 < condPMFXGivenZ p hp z x := by
  rw [condPMFXGivenZ_apply, ENNReal.ofReal_pos]
  exact condProbXGivenZ_pos hp x z

/-- Euclidean vector of joint cell probabilities $(p(x, y, z))_{(x, y, z)}$ in
$\mathbb{R}^{\mathcal{X} \times \mathcal{Y} \times \mathcal{Z}}$. -/
def jointProbVec (p : PMF (𝒳 × 𝒴 × 𝒵)) : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦ jointProb p w.1 w.2.1 w.2.2

/-- Definitional unfolding of `jointProbVec`. -/
theorem jointProbVec_def (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    jointProbVec p = WithLp.toLp 2 fun w ↦ jointProb p w.1 w.2.1 w.2.2 := by rfl

@[simp, grind =]
theorem jointProbVec_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) (w : 𝒳 × 𝒴 × 𝒵) :
    jointProbVec p w = jointProb p w.1 w.2.1 w.2.2 := by rfl

end DiscreteTriplePMF

/-! ### 2. Conditional-Independence Family, Projection, and Shrinkage Mixtures -/

section CondIndepAndProjection

variable {𝒳 𝒴 𝒵 : Type*}

/-- Conditional-independence projection vector $p_{ci}(x, y, z) = p(x \mid z)p(y \mid z)p(z)$ in
$\mathbb{R}^{\mathcal{X} \times \mathcal{Y} \times \mathcal{Z}}$. -/
def ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦
    condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 * marginalZ p w.2.2

/-- Definitional unfolding of `ciProjectionVec`. -/
theorem ciProjectionVec_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    ciProjectionVec p = WithLp.toLp 2 fun w ↦
      condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 * marginalZ p w.2.2 := by rfl

@[simp, grind =]
theorem ciProjectionVec_apply [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (w : 𝒳 × 𝒴 × 𝒵) :
    ciProjectionVec p w =
      condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 * marginalZ p w.2.2 := by rfl

/-- Discrete PMF conditional independence $X \perp\!\!\!\perp Y \mid Z$, expressed in cross-product
form $p(x, y, z)\,p_Z(z) = p_{X, Z}(x, z)\,p_{Y, Z}(y, z)$ for all $(x, y, z)$. -/
def IsCondIndepPMF [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) : Prop :=
  ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
    (p (x, y, z)).toReal * (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal) =
      (∑ y' : 𝒴, (p (x, y', z)).toReal) * (∑ x' : 𝒳, (p (x', y, z)).toReal)

/-- Definitional expansion of `IsCondIndepPMF`. -/
theorem isCondIndepPMF_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    IsCondIndepPMF p =
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        (p (x, y, z)).toReal * (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal) =
          (∑ y' : 𝒴, (p (x, y', z)).toReal) * (∑ x' : 𝒳, (p (x', y, z)).toReal) := by rfl

@[simp, grind =]
theorem isCondIndepPMF_iff [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} :
    IsCondIndepPMF p ↔
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        (p (x, y, z)).toReal * (∑ x' : 𝒳, ∑ y' : 𝒴, (p (x', y', z)).toReal) =
          (∑ y' : 𝒴, (p (x, y', z)).toReal) * (∑ x' : 𝒳, (p (x', y, z)).toReal) := by rfl

/-- Characterization of `IsCondIndepPMF` in `ℝ≥0∞`. -/
theorem isCondIndepPMF_iff_ennreal [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} :
    IsCondIndepPMF p ↔
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        p (x, y, z) * (∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z)) =
          (∑ y' : 𝒴, p (x, y', z)) * (∑ x' : 𝒳, p (x', y, z)) := by
  rw [isCondIndepPMF_iff]; refine forall₃_congr fun x y z ↦ ?_
  have h1 : p (x, y, z) ≠ ∞ := p.apply_ne_top _
  have h2 : (∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _
  have h3 : (∑ y' : 𝒴, p (x, y', z)) ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _
  have h4 : (∑ x' : 𝒳, p (x', y, z)) ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top h1 h2) (ENNReal.mul_ne_top h3 h4),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _,
    ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
  simp_rw [ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]

/-- The conditional-independence family
$\mathcal{P}_{ci} = \{q \mid \forall x\,y\,z,\; q(x, y, z) = q(x \mid z)q(y \mid z)q(z)\}$. -/
def ciFamily [Fintype 𝒳] [Fintype 𝒴] : Set (PMF (𝒳 × 𝒴 × 𝒵)) :=
  {q | ∀ x y z, jointProb q x y z =
    condProbXGivenZ q x z * condProbYGivenZ q y z * marginalZ q z}

/-- Definitional unfolding of `ciFamily`. -/
theorem ciFamily_def [Fintype 𝒳] [Fintype 𝒴] :
    (ciFamily : Set (PMF (𝒳 × 𝒴 × 𝒵))) =
      {q | ∀ x y z, jointProb q x y z =
        condProbXGivenZ q x z * condProbYGivenZ q y z * marginalZ q z} := by rfl

@[simp, grind =]
theorem mem_ciFamily_iff [Fintype 𝒳] [Fintype 𝒴] (q : PMF (𝒳 × 𝒴 × 𝒵)) :
    q ∈ ciFamily ↔ ∀ x y z, jointProb q x y z =
      condProbXGivenZ q x z * condProbYGivenZ q y z * marginalZ q z := by rfl

/-- Membership in `ciFamily` is equivalent to `IsCondIndepPMF`. -/
theorem mem_ciFamily_iff_isCondIndepPMF [Fintype 𝒳] [Fintype 𝒴] (q : PMF (𝒳 × 𝒴 × 𝒵)) :
    q ∈ ciFamily ↔ IsCondIndepPMF q := by
  rw [mem_ciFamily_iff, isCondIndepPMF_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [← jointProb_def, ← marginalXZ_def, ← marginalYZ_def, sum_marginalXZ_eq_marginalZ]
  by_cases hz : marginalZ q z = 0
  · have hxyz : jointProb q x y z = 0 :=
      le_antisymm ((jointProb_le_marginalXZ q x y z).trans
        ((marginalXZ_le_marginalZ q x z).trans_eq hz)) (jointProb_nonneg q x y z)
    have hxz : marginalXZ q x z = 0 :=
      le_antisymm ((marginalXZ_le_marginalZ q x z).trans_eq hz) (marginalXZ_nonneg q x z)
    simp [hz, hxyz, hxz]
  · rw [condProbXGivenZ_def, condProbYGivenZ_def]
    constructor <;> intro h
    · rw [h]; field_simp [hz]
    · field_simp [hz] at h ⊢; linarith

section FiniteZProjection

variable [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]

private lemma sum_ciProjection_weights_eq_one (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    ∑ w : 𝒳 × 𝒴 × 𝒵,
      ENNReal.ofReal (condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 *
        marginalZ p w.2.2) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
    mul_nonneg (mul_nonneg (condProbXGivenZ_nonneg p w.1 w.2.2)
      (condProbYGivenZ_nonneg p w.2.1 w.2.2)) (marginalZ_nonneg p w.2.2)]
  have hsum : (∑ w : 𝒳 × 𝒴 × 𝒵,
      condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 * marginalZ p w.2.2) = 1 := by
    simp_rw [Fintype.sum_prod_type]
    have hswap : (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
        condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z) =
        ∑ z : 𝒵, ∑ x : 𝒳, ∑ y : 𝒴,
          condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z := by
      calc (∑ x : 𝒳, ∑ y : 𝒴, ∑ z : 𝒵,
              condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z)
        _ = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴,
              condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ z : 𝒵, ∑ x : 𝒳, ∑ y : 𝒴,
              condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z :=
            Finset.sum_comm
    rw [hswap, ← sum_marginalZ p]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : marginalZ p z = 0
    · simp [hz]
    · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_condProbYGivenZ_of_ne_zero hz, sum_condProbXGivenZ_of_ne_zero hz, one_mul]
  rw [hsum, ENNReal.ofReal_one]

/-- Conditional-independence projection PMF $p_{ci}(x, y, z) = p(x \mid z)p(y \mid z)p(z)$. -/
def ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) : PMF (𝒳 × 𝒴 × 𝒵) :=
  PMF.ofFintype (fun w ↦
    ENNReal.ofReal (condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 *
      marginalZ p w.2.2)) (sum_ciProjection_weights_eq_one p)

/-- Definitional evaluation of `ciProjection`. -/
@[simp, grind =]
theorem ciProjection_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) (w : 𝒳 × 𝒴 × 𝒵) :
    ciProjection p w =
      ENNReal.ofReal (condProbXGivenZ p w.1 w.2.2 * condProbYGivenZ p w.2.1 w.2.2 *
        marginalZ p w.2.2) := by
  simp [ciProjection]

@[simp, grind =]
theorem jointProb_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb (ciProjection p) x y z =
      condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z := by
  rw [jointProb_def, ciProjection_apply, ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg (condProbXGivenZ_nonneg p x z) (condProbYGivenZ_nonneg p y z))
    (marginalZ_nonneg p z))]

@[simp, grind =]
theorem jointProbVec_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    jointProbVec (ciProjection p) = ciProjectionVec p := by
  ext ⟨x, y, z⟩
  simp

@[simp, grind =]
theorem marginalXZ_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    marginalXZ (ciProjection p) x z = marginalXZ p x z := by
  simp only [marginalXZ_def, jointProb_ciProjection]
  by_cases hz : marginalZ p z = 0
  · have h0 : marginalXZ p x z = 0 :=
      le_antisymm ((marginalXZ_le_marginalZ p x z).trans_eq hz) (marginalXZ_nonneg p x z)
    rw [marginalXZ_def] at h0
    simp [hz, h0]
  · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_condProbYGivenZ_of_ne_zero hz,
      one_mul, condProbXGivenZ_mul_marginalZ]
    rw [marginalXZ_def]

@[simp, grind =]
theorem marginalYZ_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    marginalYZ (ciProjection p) y z = marginalYZ p y z := by
  simp only [marginalYZ_def, jointProb_ciProjection]
  by_cases hz : marginalZ p z = 0
  · have h0 : marginalYZ p y z = 0 :=
      le_antisymm ((marginalYZ_le_marginalZ p y z).trans_eq hz) (marginalYZ_nonneg p y z)
    rw [marginalYZ_def] at h0
    simp [hz, h0]
  · simp_rw [← Finset.sum_mul, sum_condProbXGivenZ_of_ne_zero hz, one_mul,
      condProbYGivenZ_mul_marginalZ]
    rw [marginalYZ_def]

@[simp, grind =]
theorem marginalZ_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    marginalZ (ciProjection p) z = marginalZ p z := by
  rw [← sum_marginalXZ_eq_marginalZ, ← sum_marginalXZ_eq_marginalZ]
  simp

@[simp, grind =]
theorem condProbXGivenZ_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    condProbXGivenZ (ciProjection p) x z = condProbXGivenZ p x z := by
  simp [condProbXGivenZ_def]

@[simp, grind =]
theorem condProbYGivenZ_ciProjection (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    condProbYGivenZ (ciProjection p) y z = condProbYGivenZ p y z := by
  simp [condProbYGivenZ_def]

theorem ciProjection_pos {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) (w : 𝒳 × 𝒴 × 𝒵) :
    0 < ciProjection p w := by
  rcases w with ⟨x, y, z⟩
  rw [ciProjection_apply, ENNReal.ofReal_pos]
  exact mul_pos (mul_pos (condProbXGivenZ_pos hp x z) (condProbYGivenZ_pos hp y z))
    (marginalZ_pos hp z)

/-- Every conditional-independence projection `ciProjection p` belongs to `ciFamily`. -/
theorem ciProjection_mem_ciFamily (p : PMF (𝒳 × 𝒴 × 𝒵)) : ciProjection p ∈ ciFamily := by
  rw [mem_ciFamily_iff]
  intro x y z
  simp

theorem ciProjection_isCondIndepPMF (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    IsCondIndepPMF (ciProjection p) :=
  (mem_ciFamily_iff_isCondIndepPMF _).mp (ciProjection_mem_ciFamily p)

theorem ciProjection_eq_self_iff (q : PMF (𝒳 × 𝒴 × 𝒵)) :
    ciProjection q = q ↔ q ∈ ciFamily := by
  refine ⟨fun h ↦ h ▸ ciProjection_mem_ciFamily q, fun hq ↦ PMF.ext fun ⟨x, y, z⟩ ↦ ?_⟩
  rw [mem_ciFamily_iff] at hq
  rw [ciProjection_apply, ← hq x y z, jointProb_def, ENNReal.ofReal_toReal (q.apply_ne_top _)]

/-- Linear shrinkage mixture $p_\lambda = \lambda p_{ci} + (1 - \lambda) p$ for
$\lambda \in [0, 1]$. -/
def shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    PMF (𝒳 × 𝒴 × 𝒵) :=
  PMF.ofFintype (fun w ↦
    ENNReal.ofReal (lam * jointProb (ciProjection p) w.1 w.2.1 w.2.2 +
      (1 - lam) * jointProb p w.1 w.2.1 w.2.2)) (by
    have hnn : ∀ w : 𝒳 × 𝒴 × 𝒵,
        0 ≤ lam * jointProb (ciProjection p) w.1 w.2.1 w.2.2 +
          (1 - lam) * jointProb p w.1 w.2.1 w.2.2 := fun w ↦
      add_nonneg (mul_nonneg h0 (jointProb_nonneg _ _ _ _))
        (mul_nonneg (sub_nonneg.mpr h1) (jointProb_nonneg _ _ _ _))
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hnn w]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_jointProb, sum_jointProb]
    ring_nf
    exact ENNReal.ofReal_one)

/-- Definitional evaluation of `shrinkagePMF`. -/
@[simp, grind =]
theorem shrinkagePMF_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (w : 𝒳 × 𝒴 × 𝒵) :
    shrinkagePMF p lam h0 h1 w =
      ENNReal.ofReal (lam * jointProb (ciProjection p) w.1 w.2.1 w.2.2 +
        (1 - lam) * jointProb p w.1 w.2.1 w.2.2) := by
  simp [shrinkagePMF]

@[simp, grind =]
theorem jointProb_shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    jointProb (shrinkagePMF p lam h0 h1) x y z =
      lam * jointProb (ciProjection p) x y z + (1 - lam) * jointProb p x y z := by
  rw [jointProb_def, shrinkagePMF_apply, ENNReal.toReal_ofReal
    (add_nonneg (mul_nonneg h0 (jointProb_nonneg _ _ _ _))
      (mul_nonneg (sub_nonneg.mpr h1) (jointProb_nonneg _ _ _ _)))]

@[simp, grind =]
theorem marginalXZ_shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x : 𝒳) (z : 𝒵) : marginalXZ (shrinkagePMF p lam h0 h1) x z = marginalXZ p x z := by
  simp only [marginalXZ_def, jointProb_shrinkagePMF, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc := marginalXZ_ciProjection p x z
  simp_rw [marginalXZ_def] at hc
  rw [hc]; ring

@[simp, grind =]
theorem marginalYZ_shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (y : 𝒴) (z : 𝒵) : marginalYZ (shrinkagePMF p lam h0 h1) y z = marginalYZ p y z := by
  simp only [marginalYZ_def, jointProb_shrinkagePMF, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc := marginalYZ_ciProjection p y z
  simp_rw [marginalYZ_def] at hc
  rw [hc]; ring

@[simp, grind =]
theorem marginalZ_shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (z : 𝒵) : marginalZ (shrinkagePMF p lam h0 h1) z = marginalZ p z := by
  rw [← sum_marginalXZ_eq_marginalZ, ← sum_marginalXZ_eq_marginalZ]
  simp

/-- The conditional-independence projection of the shrinkage mixture $p_\lambda = \lambda p_{ci} +
(1 - \lambda)p$ coincides with $p_{ci}$. -/
@[simp, grind =]
theorem ciProjection_shrinkagePMF (p : PMF (𝒳 × 𝒴 × 𝒵)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ciProjection (shrinkagePMF p lam h0 h1) = ciProjection p := by
  ext ⟨x, y, z⟩
  simp [condProbXGivenZ_def, condProbYGivenZ_def]

@[simp]
theorem shrinkagePMF_zero (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    shrinkagePMF p 0 le_rfl zero_le_one = p := by
  ext ⟨x, y, z⟩
  simp [jointProb_def, ENNReal.ofReal_toReal (p.apply_ne_top _)]

@[simp]
theorem shrinkagePMF_one (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    shrinkagePMF p 1 zero_le_one le_rfl = ciProjection p := by
  ext ⟨x, y, z⟩
  simp [jointProb_def]

theorem shrinkagePMF_pos {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (w : 𝒳 × 𝒴 × 𝒵) : 0 < shrinkagePMF p lam h0 h1 w := by
  rcases w with ⟨x, y, z⟩
  rw [shrinkagePMF_apply, ENNReal.ofReal_pos]
  dsimp only
  have hp1 := jointProb_pos hp x y z
  have hp2 : 0 < jointProb (ciProjection p) x y z := by
    rw [jointProb_ciProjection]
    exact mul_pos (mul_pos (condProbXGivenZ_pos hp x z) (condProbYGivenZ_pos hp y z))
      (marginalZ_pos hp z)
  rcases eq_or_lt_of_le h0 with rfl | hlam_pos
  · simpa using hp1
  · exact add_pos_of_pos_of_nonneg (mul_pos hlam_pos hp2)
      (mul_nonneg (sub_nonneg.mpr h1) hp1.le)

end FiniteZProjection

end CondIndepAndProjection

end Papers.arxiv_2210_01516

end
