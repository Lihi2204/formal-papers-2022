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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_01516.Preliminaries

import Mathlib.Probability.StrongLaw

/-!
# Sample Contingency Counts, Empirical Vectors, and Strong Laws of Large Numbers

This module develops, under standard Lean axioms, finite-sample contingency-table counts,
unconstrained and conditional-independence empirical probability vectors, and almost-sure strong
laws of large numbers for empirical cell, marginal, conditional, $\hat p_{ci}$, and $\hat p_{tci}$
proportions along i.i.d. discrete triple sequences.

## Main declarations

* `Papers.arxiv_2210_01516.sampleCountXYZ`, `Papers.arxiv_2210_01516.sampleCountXZ`,
  `Papers.arxiv_2210_01516.sampleCountYZ`, `Papers.arxiv_2210_01516.sampleCountZ`:
  contingency-table cell, marginal, and stratum counts $n(x, y, z)$, $n(x, z)$, $n(y, z)$, $n(z)$.
* `Papers.arxiv_2210_01516.empiricalProb`, `Papers.arxiv_2210_01516.empiricalMarginalZ`,
  `Papers.arxiv_2210_01516.empiricalCondXGivenZ`,
  `Papers.arxiv_2210_01516.empiricalCondYGivenZ`, `Papers.arxiv_2210_01516.empiricalCIProb`,
  `Papers.arxiv_2210_01516.empiricalTrueCIProb`: empirical probability and plug-in conditional
  independence vectors $\hat p$, $\hat p_{ci}$, and $\hat p_{tci}$.
* `Papers.arxiv_2210_01516.IsGoodSamplePath`,
  `Papers.arxiv_2210_01516.ae_isGoodSamplePath_of_iid`: deterministic SLLN sample-path
  regularity predicate and its almost-sure realization under i.i.d. sampling from `p.toMeasure`.

## Source correspondence

In `arXiv.tex` (`arXiv:2210.01516v2`):
* Section 2 `\label{prelims}` (lines 164–168): `sampleCountXYZ`, `empiricalProb`,
  `IsGoodSamplePath`, `ae_isGoodSamplePath_of_iid`.
* Sections 3.1.2 and 3.2 (lines 205, 219, 315, 765–766): `sampleCountXZ`, `sampleCountYZ`,
  `sampleCountZ`, `empiricalCIProb`, `empiricalTrueCIProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Sample Contingency Counts and Empirical Probability Vectors -/

section SampleCountsAndEmpiricalProbs

variable {𝒳 𝒴 𝒵 : Type*}

/-- Empirical cell count $n(x, y, z) = \sum_{i=1}^n \mathbb{I}(X_i = x, Y_i = y, Z_i = z)$. -/
def sampleCountXYZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) : ℕ :=
  Nat.card {i : Fin n // sample i = (x, y, z)}

/-- Definitional unfolding of `sampleCountXYZ`. -/
theorem sampleCountXYZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    sampleCountXYZ sample x y z = Nat.card {i : Fin n // sample i = (x, y, z)} := by rfl

/-- Marginal sample count $n(x, z) = \sum_{i=1}^n \mathbb{I}(X_i = x, Z_i = z)$. -/
def sampleCountXZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) : ℕ :=
  Nat.card {i : Fin n // (sample i).1 = x ∧ (sample i).2.2 = z}

/-- Definitional unfolding of `sampleCountXZ`. -/
theorem sampleCountXZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) :
    sampleCountXZ sample x z =
      Nat.card {i : Fin n // (sample i).1 = x ∧ (sample i).2.2 = z} := by rfl

/-- Marginal sample count $n(y, z) = \sum_{i=1}^n \mathbb{I}(Y_i = y, Z_i = z)$. -/
def sampleCountYZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) : ℕ :=
  Nat.card {i : Fin n // (sample i).2.1 = y ∧ (sample i).2.2 = z}

/-- Definitional unfolding of `sampleCountYZ`. -/
theorem sampleCountYZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) :
    sampleCountYZ sample y z =
      Nat.card {i : Fin n // (sample i).2.1 = y ∧ (sample i).2.2 = z} := by rfl

/-- Stratum sample count $n(z) = \sum_{i=1}^n \mathbb{I}(Z_i = z)$. -/
def sampleCountZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) : ℕ :=
  Nat.card {i : Fin n // (sample i).2.2 = z}

/-- Definitional unfolding of `sampleCountZ`. -/
theorem sampleCountZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) :
    sampleCountZ sample z = Nat.card {i : Fin n // (sample i).2.2 = z} := by rfl

private lemma natCard_subtype_eq_card_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Nat.card {i : Fin n // P i} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sampleCountXYZ_eq_card_filter [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    sampleCountXYZ sample x y z =
      (Finset.univ.filter fun i : Fin n ↦ sample i = (x, y, z)).card := by
  rw [sampleCountXYZ_def]
  exact natCard_subtype_eq_card_filter _

theorem sampleCountXZ_eq_card_filter [DecidableEq 𝒳] [DecidableEq 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) :
    sampleCountXZ sample x z =
      (Finset.univ.filter fun i : Fin n ↦ (sample i).1 = x ∧ (sample i).2.2 = z).card := by
  rw [sampleCountXZ_def]
  exact natCard_subtype_eq_card_filter _

theorem sampleCountYZ_eq_card_filter [DecidableEq 𝒴] [DecidableEq 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) :
    sampleCountYZ sample y z =
      (Finset.univ.filter fun i : Fin n ↦ (sample i).2.1 = y ∧ (sample i).2.2 = z).card := by
  rw [sampleCountYZ_def]
  exact natCard_subtype_eq_card_filter _

theorem sampleCountZ_eq_card_filter [DecidableEq 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) :
    sampleCountZ sample z = (Finset.univ.filter fun i : Fin n ↦ (sample i).2.2 = z).card := by
  rw [sampleCountZ_def]
  exact natCard_subtype_eq_card_filter _

/-- Summing $n(x, y, z)$ over $x \in \mathcal{X}$ recovers $n(y, z)$. -/
@[simp]
theorem sum_sampleCountXYZ_left [Fintype 𝒳] {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴)
    (z : 𝒵) : ∑ x : 𝒳, sampleCountXYZ sample x y z = sampleCountYZ sample y z := by
  classical
  simp_rw [sampleCountXYZ_eq_card_filter, sampleCountYZ_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (sample i).2.1 = y ∧ (sample i).2.2 = z)
    (t := Finset.univ) (f := fun i : Fin n ↦ (sample i).1) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext i
  rcases hsi : sample i with ⟨xi, yi, zi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsi, Prod.mk.injEq]
  tauto

/-- Summing $n(x, y, z)$ over $y \in \mathcal{Y}$ recovers $n(x, z)$. -/
@[simp]
theorem sum_sampleCountXYZ_mid [Fintype 𝒴] {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳)
    (z : 𝒵) : ∑ y : 𝒴, sampleCountXYZ sample x y z = sampleCountXZ sample x z := by
  classical
  simp_rw [sampleCountXYZ_eq_card_filter, sampleCountXZ_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (sample i).1 = x ∧ (sample i).2.2 = z)
    (t := Finset.univ) (f := fun i : Fin n ↦ (sample i).2.1) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg Finset.card ?_
  ext i
  rcases hsi : sample i with ⟨xi, yi, zi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsi, Prod.mk.injEq]
  tauto

/-- Summing $n(x, z)$ over $x \in \mathcal{X}$ recovers $n(z)$. -/
@[simp]
theorem sum_sampleCountXZ [Fintype 𝒳] {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) :
    ∑ x : 𝒳, sampleCountXZ sample x z = sampleCountZ sample z := by
  classical
  simp_rw [sampleCountXZ_eq_card_filter, sampleCountZ_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (sample i).2.2 = z)
    (t := Finset.univ) (f := fun i : Fin n ↦ (sample i).1) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
  ext i
  simp [and_comm]

/-- Summing $n(y, z)$ over $y \in \mathcal{Y}$ recovers $n(z)$. -/
@[simp]
theorem sum_sampleCountYZ [Fintype 𝒴] {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) :
    ∑ y : 𝒴, sampleCountYZ sample y z = sampleCountZ sample z := by
  classical
  simp_rw [sampleCountYZ_eq_card_filter, sampleCountZ_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (sample i).2.2 = z)
    (t := Finset.univ) (f := fun i : Fin n ↦ (sample i).2.1) (fun _ _ ↦ Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg Finset.card ?_
  ext i
  simp [and_comm]

/-- Summing $n(z)$ over $z \in \mathcal{Z}$ recovers the total sample size $n$. -/
@[simp]
theorem sum_sampleCountZ [Fintype 𝒵] {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    ∑ z : 𝒵, sampleCountZ sample z = n := by
  classical
  simp_rw [sampleCountZ_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
    (f := fun i : Fin n ↦ (sample i).2.2) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

theorem sampleCountYZ_le_sampleCountZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) :
    sampleCountYZ sample y z ≤ sampleCountZ sample z := by
  classical
  rw [sampleCountYZ_eq_card_filter, sampleCountZ_eq_card_filter]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

theorem sampleCountXZ_le_sampleCountZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) :
    sampleCountXZ sample x z ≤ sampleCountZ sample z := by
  classical
  rw [sampleCountXZ_eq_card_filter, sampleCountZ_eq_card_filter]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2

/-- Unconstrained empirical probability vector $\hat{p}(x, y, z) = n(x, y, z) / n$. -/
def empiricalProb {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦ (sampleCountXYZ sample w.1 w.2.1 w.2.2 : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empiricalProb`. -/
theorem empiricalProb_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    empiricalProb sample =
      WithLp.toLp 2 fun w ↦ (sampleCountXYZ sample w.1 w.2.1 w.2.2 : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
theorem empiricalProb_apply {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    empiricalProb sample w = (sampleCountXYZ sample w.1 w.2.1 w.2.2 : ℝ) / (n : ℝ) := by rfl

/-- Empirical marginal $\hat{p}(z) = n(z) / n$. -/
def empiricalMarginalZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) : ℝ :=
  (sampleCountZ sample z : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empiricalMarginalZ`. -/
theorem empiricalMarginalZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) :
    empiricalMarginalZ sample z = (sampleCountZ sample z : ℝ) / (n : ℝ) := by rfl

/-- Empirical conditional probability $\hat{p}(x \mid z) = n(x, z) / n(z)$. -/
def empiricalCondXGivenZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) : ℝ :=
  (sampleCountXZ sample x z : ℝ) / (sampleCountZ sample z : ℝ)

/-- Definitional unfolding of `empiricalCondXGivenZ`. -/
theorem empiricalCondXGivenZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (z : 𝒵) :
    empiricalCondXGivenZ sample x z =
      (sampleCountXZ sample x z : ℝ) / (sampleCountZ sample z : ℝ) := by rfl

/-- Empirical conditional probability $\hat{p}(y \mid z) = n(y, z) / n(z)$. -/
def empiricalCondYGivenZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) : ℝ :=
  (sampleCountYZ sample y z : ℝ) / (sampleCountZ sample z : ℝ)

/-- Definitional unfolding of `empiricalCondYGivenZ`. -/
theorem empiricalCondYGivenZ_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (y : 𝒴) (z : 𝒵) :
    empiricalCondYGivenZ sample y z =
      (sampleCountYZ sample y z : ℝ) / (sampleCountZ sample z : ℝ) := by rfl

/-- Empirical conditional-independence plug-in vector
$\hat{p}_{ci}(x, y, z) = \hat{p}(x \mid z)\hat{p}(y \mid z)\hat{p}(z)$. -/
def empiricalCIProb {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦
    empiricalCondXGivenZ sample w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
      empiricalMarginalZ sample w.2.2

/-- Definitional unfolding of `empiricalCIProb`. -/
theorem empiricalCIProb_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    empiricalCIProb sample = WithLp.toLp 2 fun w ↦
      empiricalCondXGivenZ sample w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
        empiricalMarginalZ sample w.2.2 := by rfl

@[simp, grind =]
theorem empiricalCIProb_apply {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    empiricalCIProb sample w =
      empiricalCondXGivenZ sample w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
        empiricalMarginalZ sample w.2.2 := by rfl

/-- Exact contingency-count formula $\hat{p}_{ci}(x, y, z) = \frac{n(x, z) n(y, z)}{n(z) n}$,
valid unconditionally for every sample size $n$ and every sample, including empty strata
$n(z) = 0$. -/
theorem empiricalCIProb_eq_div {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    empiricalCIProb sample (x, y, z) =
      ((sampleCountXZ sample x z * sampleCountYZ sample y z : ℕ) : ℝ) /
        ((sampleCountZ sample z * n : ℕ) : ℝ) := by
  rw [empiricalCIProb_apply, empiricalCondXGivenZ_def, empiricalCondYGivenZ_def,
    empiricalMarginalZ_def]
  push_cast
  by_cases hz : (sampleCountZ sample z : ℝ) = 0
  · simp [hz]
  · field_simp [hz]

/-- Semi-empirical conditional-independence centering vector
$p(x \mid z)\hat{p}(y \mid z)\hat{p}(z)$ used in Conditional Randomisation. -/
def empiricalTrueCIProb [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦
    condProbXGivenZ p w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
      empiricalMarginalZ sample w.2.2

/-- Definitional unfolding of `empiricalTrueCIProb`. -/
theorem empiricalTrueCIProb_def [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    empiricalTrueCIProb p sample = WithLp.toLp 2 fun w ↦
      condProbXGivenZ p w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
        empiricalMarginalZ sample w.2.2 := by rfl

@[simp, grind =]
theorem empiricalTrueCIProb_apply [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    empiricalTrueCIProb p sample w =
      condProbXGivenZ p w.1 w.2.2 * empiricalCondYGivenZ sample w.2.1 w.2.2 *
        empiricalMarginalZ sample w.2.2 := by rfl

/-- When $n(z) = 0$, `empiricalTrueCIProb p sample (x, y, z)` vanishes. -/
theorem empiricalTrueCIProb_eq_zero_of_sampleCountZ_eq_zero [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ} {sample : Fin n → 𝒳 × 𝒴 × 𝒵} {z : 𝒵}
    (hz : sampleCountZ sample z = 0) (x : 𝒳) (y : 𝒴) :
    empiricalTrueCIProb p sample (x, y, z) = 0 := by
  simp [empiricalTrueCIProb_apply, empiricalMarginalZ_def, hz]

/-- When $0 < n(z)$, `empiricalTrueCIProb p sample (x, y, z)` equals $p(x \mid z) n(y, z) / n$. -/
theorem empiricalTrueCIProb_of_sampleCountZ_pos [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    {n : ℕ} {sample : Fin n → 𝒳 × 𝒴 × 𝒵} {z : 𝒵} (hz : 0 < sampleCountZ sample z)
    (x : 𝒳) (y : 𝒴) :
    empiricalTrueCIProb p sample (x, y, z) =
      condProbXGivenZ p x z * ((sampleCountYZ sample y z : ℝ) / (n : ℝ)) := by
  have hz' : (sampleCountZ sample z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  rw [empiricalTrueCIProb_apply, empiricalCondYGivenZ_def, empiricalMarginalZ_def]
  field_simp [hz']

/-- Unconditional identity $p(x \mid z)\hat{p}(y \mid z)\hat{p}(z) = p(x \mid z) n(y, z) / n$
holding for all $n$ and all samples, including when $n(z) = 0$. -/
theorem empiricalTrueCIProb_eq [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (w : 𝒳 × 𝒴 × 𝒵) :
    empiricalTrueCIProb p sample w =
      condProbXGivenZ p w.1 w.2.2 * ((sampleCountYZ sample w.2.1 w.2.2 : ℝ) / (n : ℝ)) := by
  rcases w with ⟨x, y, z⟩
  rcases Nat.eq_zero_or_pos (sampleCountZ sample z) with hz | hz
  · have hyz : sampleCountYZ sample y z = 0 :=
      Nat.eq_zero_of_le_zero ((sampleCountYZ_le_sampleCountZ sample y z).trans_eq hz)
    rw [empiricalTrueCIProb_eq_zero_of_sampleCountZ_eq_zero p hz]
    simp [hyz]
  · exact empiricalTrueCIProb_of_sampleCountZ_pos p hz x y

end SampleCountsAndEmpiricalProbs

/-! ### 2. Strong Law of Large Numbers for Empirical Sample Proportions -/

section EmpiricalStrongLaw

variable {Ω 𝒳 𝒴 𝒵 : Type*}

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Deterministic sample-path regularity predicate asserting that all empirical cell proportions of
`seq : ℕ → 𝒳 × 𝒴 × 𝒵` converge to `jointProb p`. -/
def IsGoodSamplePath (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) : Prop :=
  ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
    Tendsto (fun n : ℕ ↦ (sampleCountXYZ (fun i : Fin n ↦ seq i) x y z : ℝ) / (n : ℝ))
      atTop (𝓝 (jointProb p x y z))

/-- Definitional unfolding of `IsGoodSamplePath`. -/
theorem isGoodSamplePath_def (p : PMF (𝒳 × 𝒴 × 𝒵)) (seq : ℕ → 𝒳 × 𝒴 × 𝒵) :
    IsGoodSamplePath p seq =
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        Tendsto (fun n : ℕ ↦ (sampleCountXYZ (fun i : Fin n ↦ seq i) x y z : ℝ) / (n : ℝ))
          atTop (𝓝 (jointProb p x y z)) := by rfl

@[simp, grind =]
theorem isGoodSamplePath_iff {p : PMF (𝒳 × 𝒴 × 𝒵)} {seq : ℕ → 𝒳 × 𝒴 × 𝒵} :
    IsGoodSamplePath p seq ↔
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        Tendsto (fun n : ℕ ↦ (sampleCountXYZ (fun i : Fin n ↦ seq i) x y z : ℝ) / (n : ℝ))
          atTop (𝓝 (jointProb p x y z)) := by rfl

/-- Along `IsGoodSamplePath p seq`, `(sampleCountXZ ... x z : ℝ) / n → marginalXZ p x z`. -/
theorem IsGoodSamplePath.tendsto_sampleCountXZ_div [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) (x : 𝒳) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ (sampleCountXZ (fun i : Fin n ↦ seq i) x z : ℝ) / (n : ℝ))
      atTop (𝓝 (marginalXZ p x z)) := by
  rw [marginalXZ_def]
  have hsum := tendsto_finset_sum_real Finset.univ fun y _ ↦ h x y z
  refine hsum.congr fun n ↦ ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_sampleCountXYZ_mid]

/-- Along `IsGoodSamplePath p seq`, `(sampleCountYZ ... y z : ℝ) / n → marginalYZ p y z`. -/
theorem IsGoodSamplePath.tendsto_sampleCountYZ_div [Fintype 𝒳] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) (y : 𝒴) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ (sampleCountYZ (fun i : Fin n ↦ seq i) y z : ℝ) / (n : ℝ))
      atTop (𝓝 (marginalYZ p y z)) := by
  rw [marginalYZ_def]
  have hsum := tendsto_finset_sum_real Finset.univ fun x _ ↦ h x y z
  refine hsum.congr fun n ↦ ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_sampleCountXYZ_left]

/-- Along `IsGoodSamplePath p seq`, `empiricalMarginalZ ... z → marginalZ p z`. -/
theorem IsGoodSamplePath.tendsto_empiricalMarginalZ [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ empiricalMarginalZ (fun i : Fin n ↦ seq i) z)
      atTop (𝓝 (marginalZ p z)) := by
  rw [← sum_marginalXZ_eq_marginalZ]
  have hsum := tendsto_finset_sum_real Finset.univ fun x _ ↦ h.tendsto_sampleCountXZ_div x z
  refine hsum.congr fun n ↦ ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_sampleCountXZ, ← empiricalMarginalZ_def]

/-- Under `∀ w, 0 < p w`, along `IsGoodSamplePath p seq`, each stratum count `sampleCountZ` diverges
to `∞`. -/
theorem IsGoodSamplePath.tendsto_sampleCountZ_atTop [Finite 𝒳] [Finite 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵}
    (h : IsGoodSamplePath p seq) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ sampleCountZ (fun i : Fin n ↦ seq i) z) atTop atTop := by
  cases nonempty_fintype 𝒳
  cases nonempty_fintype 𝒴
  rw [Filter.tendsto_atTop]
  intro K
  have hz : 0 < marginalZ p z := marginalZ_pos hp z
  have hev := (h.tendsto_empiricalMarginalZ z).eventually
    (Ioi_mem_nhds (half_lt_self hz))
  have hn_big : ∀ᶠ n : ℕ in atTop, (2 * (K : ℝ)) / marginalZ p z ≤ (n : ℝ) := by
    have hnat : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    exact hnat.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hev, hn_big, Filter.eventually_gt_atTop 0] with n hn_half hn_K hn_pos
  rw [empiricalMarginalZ_def, lt_div_iff₀ (Nat.cast_pos.mpr hn_pos)] at hn_half
  have hle_real : (K : ℝ) ≤ (sampleCountZ (fun i : Fin n ↦ seq i) z : ℝ) := by
    have hmul := (div_le_iff₀ hz).mp hn_K
    linarith
  exact Nat.cast_le.mp hle_real

/-- Under `∀ w, 0 < p w`, along `IsGoodSamplePath p seq`, `empiricalCondXGivenZ` converges to
`condProbXGivenZ p x z`. -/
theorem IsGoodSamplePath.tendsto_empiricalCondXGivenZ [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵}
    (h : IsGoodSamplePath p seq) (x : 𝒳) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ empiricalCondXGivenZ (fun i : Fin n ↦ seq i) x z)
      atTop (𝓝 (condProbXGivenZ p x z)) := by
  rw [condProbXGivenZ_def]
  have hquot := (h.tendsto_sampleCountXZ_div x z).div (h.tendsto_empiricalMarginalZ z)
    (marginalZ_pos hp z).ne'
  have hz_pos := (h.tendsto_sampleCountZ_atTop hp z).eventually (Filter.eventually_gt_atTop 0)
  refine hquot.congr' ?_
  filter_upwards [hz_pos, Filter.eventually_gt_atTop 0] with n hzn hn
  dsimp only [Pi.div_apply]
  rw [empiricalMarginalZ_def, empiricalCondXGivenZ_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hzn' : (sampleCountZ (fun i : Fin n ↦ seq i) z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzn.ne'
  field_simp [hn', hzn']

/-- Under `∀ w, 0 < p w`, along `IsGoodSamplePath p seq`, `empiricalCondYGivenZ` converges to
`condProbYGivenZ p y z`. -/
theorem IsGoodSamplePath.tendsto_empiricalCondYGivenZ [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵}
    (h : IsGoodSamplePath p seq) (y : 𝒴) (z : 𝒵) :
    Tendsto (fun n : ℕ ↦ empiricalCondYGivenZ (fun i : Fin n ↦ seq i) y z)
      atTop (𝓝 (condProbYGivenZ p y z)) := by
  rw [condProbYGivenZ_def]
  have hquot := (h.tendsto_sampleCountYZ_div y z).div (h.tendsto_empiricalMarginalZ z)
    (marginalZ_pos hp z).ne'
  have hz_pos := (h.tendsto_sampleCountZ_atTop hp z).eventually (Filter.eventually_gt_atTop 0)
  refine hquot.congr' ?_
  filter_upwards [hz_pos, Filter.eventually_gt_atTop 0] with n hzn hn
  dsimp only [Pi.div_apply]
  rw [empiricalMarginalZ_def, empiricalCondYGivenZ_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hzn' : (sampleCountZ (fun i : Fin n ↦ seq i) z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hzn.ne'
  field_simp [hn', hzn']

/-- Along `IsGoodSamplePath p seq`, `empiricalProb` converges in `EuclideanSpace` to
`jointProbVec p`. -/
theorem IsGoodSamplePath.tendsto_empiricalProb {p : PMF (𝒳 × 𝒴 × 𝒵)}
    {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) :
    Tendsto (fun n : ℕ ↦ empiricalProb (fun i : Fin n ↦ seq i)) atTop (𝓝 (jointProbVec p)) := by
  simp_rw [empiricalProb_def, jointProbVec_def]
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ?_)
  rintro ⟨x, y, z⟩
  exact h x y z

/-- Under `∀ w, 0 < p w`, along `IsGoodSamplePath p seq`, `empiricalCIProb` converges in
`EuclideanSpace` to `ciProjectionVec p`. -/
theorem IsGoodSamplePath.tendsto_empiricalCIProb [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵}
    (h : IsGoodSamplePath p seq) :
    Tendsto (fun n : ℕ ↦ empiricalCIProb (fun i : Fin n ↦ seq i))
      atTop (𝓝 (ciProjectionVec p)) := by
  simp_rw [empiricalCIProb_def, ciProjectionVec_def]
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ?_)
  rintro ⟨x, y, z⟩
  exact ((h.tendsto_empiricalCondXGivenZ hp x z).mul
    (h.tendsto_empiricalCondYGivenZ hp y z)).mul (h.tendsto_empiricalMarginalZ z)

/-- Along `IsGoodSamplePath p seq`, `empiricalTrueCIProb p` converges in `EuclideanSpace` to
`ciProjectionVec p`. -/
theorem IsGoodSamplePath.tendsto_empiricalTrueCIProb [Fintype 𝒳] [Fintype 𝒴]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (h : IsGoodSamplePath p seq) :
    Tendsto (fun n : ℕ ↦ empiricalTrueCIProb p (fun i : Fin n ↦ seq i))
      atTop (𝓝 (ciProjectionVec p)) := by
  have heq : (fun n : ℕ ↦ empiricalTrueCIProb p (fun i : Fin n ↦ seq i)) =
      fun n : ℕ ↦ WithLp.toLp 2 fun w : 𝒳 × 𝒴 × 𝒵 ↦
        condProbXGivenZ p w.1 w.2.2 *
          ((sampleCountYZ (fun i : Fin n ↦ seq i) w.2.1 w.2.2 : ℝ) / (n : ℝ)) := by
    ext n w
    exact empiricalTrueCIProb_eq p _ w
  rw [heq, ciProjectionVec_def]
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ?_)
  rintro ⟨x, y, z⟩
  have hlim : condProbXGivenZ p x z * condProbYGivenZ p y z * marginalZ p z =
      condProbXGivenZ p x z * marginalYZ p y z := by
    rw [mul_assoc, condProbYGivenZ_mul_marginalZ]
  rw [hlim]
  exact tendsto_const_nhds.mul (h.tendsto_sampleCountYZ_div y z)

/-- **Strong law of large numbers for i.i.d. discrete triple sequences**: if `(seq n)_{n ∈ ℕ}` are
independent and identically distributed with law `p.toMeasure` on `(Ω, P)`, then `P`-almost every
`ω` satisfies `IsGoodSamplePath p (fun n ↦ seq n ω)`. -/
theorem ae_isGoodSamplePath_of_iid [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} {seq : ℕ → Ω → 𝒳 × 𝒴 × 𝒵}
    (hmeas : ∀ n, Measurable (seq n))
    (hindep : iIndepFun seq P)
    (hlaw : ∀ n, P.map (seq n) = p.toMeasure) :
    ∀ᵐ ω ∂P, IsGoodSamplePath p (fun n ↦ seq n ω) := by
  classical
  simp only [isGoodSamplePath_iff]
  rw [ae_all_iff]; intro x
  rw [ae_all_iff]; intro y
  rw [ae_all_iff]; intro z
  let ind (w : 𝒳 × 𝒴 × 𝒵) : ℝ := if w = (x, y, z) then 1 else 0
  have hind_meas : Measurable ind := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_singleton (x, y, z)
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ind (seq n ω)
  have hY_int : Integrable (Y 0) P := by
    refine Integrable.of_bound (hind_meas.comp (hmeas 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    dsimp [Y, ind]; split_ifs <;> norm_num
  have hY_indep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := by
    intro i j hij
    exact (hindep.indepFun hij).comp hind_meas hind_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    { aemeasurable_fst := (hind_meas.comp (hmeas i)).aemeasurable
      aemeasurable_snd := (hind_meas.comp (hmeas 0)).aemeasurable
      map_eq := by
        change P.map (ind ∘ seq i) = P.map (ind ∘ seq 0)
        rw [← Measure.map_map hind_meas (hmeas i), ← Measure.map_map hind_meas (hmeas 0),
          hlaw i, hlaw 0] }
  have hmean : ∫ ω, Y 0 ω ∂P = jointProb p x y z := by
    have hset : Y 0 = (seq 0 ⁻¹' {(x, y, z)}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Y, ind, Set.indicator_apply]
    rw [hset, integral_indicator ((measurableSet_singleton _).preimage (hmeas 0)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      ← Measure.map_apply (hmeas 0) (measurableSet_singleton _), hlaw 0,
      p.toMeasure_apply_singleton _ (measurableSet_singleton _), jointProb_def]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr fun n ↦ ?_
  congr 1
  rw [sampleCountXYZ_eq_card_filter, Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [Y, ind]
  split_ifs <;> simp

end EmpiricalStrongLaw

end Papers.arxiv_2210_01516

end
