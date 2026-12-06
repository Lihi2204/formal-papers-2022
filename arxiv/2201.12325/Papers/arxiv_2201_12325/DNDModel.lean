module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundara Rajan Srinivasavaradhan, Pavlos
   Nikolopoulos, Christina Fragouli, Suhas Diggavi, "Improving Group Testing via Gradient
   Descent", arXiv:2201.12325 (v1), https://arxiv.org/abs/2201.12325. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution

/-!
# Nonadaptive Group Testing Model and Definite Non-Defectives Decoder

This module formalizes Section 2.1 (Eqs. (1)–(5), `main.tex:181–224`) of Srinivasavaradhan,
Nikolopoulos, Fragouli, and Diggavi, *"Improving Group Testing via Gradient Descent"*
(`arXiv:2201.12325v1`), in Lean with standard axioms:

1. **Testing model**: Binary testing matrices `UnitCommitment.IsBinaryMatrix`
   on $T \times N$ (`Matrix τ ι ℝ`), pooled test outcomes `testResult`, $\{0, 1\}$-valuedness, and
   exact positive/negative test characterizations (`testResult_eq_one_iff`,
   `testResult_eq_zero_iff`).
2. **Definite Non-Defectives (DND) decoder**: The DND estimate `dndEstimate`,
   $\{0, 1\}$-valuedness, characterizations of positive and negative estimates, and zero false
   negatives by construction (`dndEstimate_eq_one_of_infected`).
3. **Conditional expansion and $\gamma_{t, i}$**: The $\{0, 1\}$-exponent identity
   `one_sub_rpow_eq_one_sub_mul`, the per-test conditional term `gammaTerm`, factorization of
   `dndEstimate` when $U_i = \mathrm{false}$, the error count `errorCount` and false-positive
   identity, expected errors `expectedErrors` under `ProbabilityTheory.bernoulliProdMeasure`,
   conditional-probability and conditional-expectation decompositions, and the reduced
   leave-one-out expectation formula `expectedErrors_eq_sum_expectation_gamma`.
4. **Combinatorial optimization problem**: Attainment of a global
   minimizer of `expectedErrors p` over binary matrices (`exists_isMinOn_expectedErrors`), together
   with a concrete non-vacuity witness on `Fin 2 × Fin 3` (`exists_dnd_zero_fn_fp_witness`).

## Main declarations

- `Papers.arxiv_2201_12325.testResult`, `Papers.arxiv_2201_12325.testResult_eq_one_iff`,
  `Papers.arxiv_2201_12325.testResult_eq_zero_iff`: Pooled test outcome and characterizations.
- `Papers.arxiv_2201_12325.dndEstimate`, `Papers.arxiv_2201_12325.dndEstimate_eq_one_iff`,
  `Papers.arxiv_2201_12325.dndEstimate_eq_zero_iff`,
  `Papers.arxiv_2201_12325.dndEstimate_eq_one_of_infected`: Definite Non-Defectives decoder and
  zero false negatives.
- `Papers.arxiv_2201_12325.one_sub_rpow_eq_one_sub_mul`,
  `Papers.arxiv_2201_12325.gammaTerm`,
  `Papers.arxiv_2201_12325.dndEstimate_eq_prod_gammaTerm_of_eq_false`: Leave-one-out
  factorization for healthy items.
- `Papers.arxiv_2201_12325.errorCount`,
  `Papers.arxiv_2201_12325.errorCount_eq_sum_false_positive`,
  `Papers.arxiv_2201_12325.expectedErrors`,
  `Papers.arxiv_2201_12325.expectedErrors_eq_sum_cond_prob`,
  `Papers.arxiv_2201_12325.expectedErrors_eq_sum_one_sub_mul_cond_integral`,
  `Papers.arxiv_2201_12325.expectedErrors_eq_sum_expectation_gamma`: Error count and expected
  error decompositions.
- `Papers.arxiv_2201_12325.exists_isMinOn_expectedErrors`: Existence of an optimal binary
  testing matrix.
- `Papers.arxiv_2201_12325.exists_dnd_zero_fn_fp_witness`: Concrete `Fin 2 × Fin 3` witness with
  zero false negatives and strictly positive expected errors.

## Source correspondence

Section 2.1 of `main.tex` (`arXiv:2201.12325v1`):

- Eq. (1) (`main.tex:181–186`): `testResult`, `testResult_def`, `testResult_apply`,
  `testResult_zero_or_one`, `testResult_nonneg`, `testResult_le_one`, `testResult_eq_one_iff`,
  `testResult_eq_zero_iff`.
- Eq. (2) (`main.tex:188–195`): `dndEstimate`, `dndEstimate_def`, `dndEstimate_apply`,
  `dndEstimate_zero_or_one`, `dndEstimate_nonneg`, `dndEstimate_le_one`,
  `dndEstimate_eq_one_iff`, `dndEstimate_eq_zero_iff`, `dndEstimate_eq_one_of_infected`.
- Eq. (3) (`main.tex:196–204`): `errorCount`, `errorCount_def`, `errorCount_nonneg`,
  `errorCount_eq_sum_false_positive`, `errorCount_eq_sum_false_dndEstimate`, `expectedErrors`,
  `expectedErrors_def`, `expectedErrors_nonneg`, `expectedErrors_eq_sum_cond_prob`,
  `expectedErrors_eq_sum_one_sub_mul_cond_integral`.
- Eq. (4) (`main.tex:205–216`): `one_sub_rpow_eq_one_sub_mul`, `gammaTerm`, `gammaTerm_def`,
  `gammaTerm_apply`, `gammaTerm_zero_or_one`, `gammaTerm_nonneg`, `gammaTerm_le_one`,
  `dndEstimate_eq_prod_gammaTerm_of_eq_false`, `expectedErrors_eq_sum_expectation_gamma`.
- Eq. (5) (`main.tex:218–224`): `exists_isMinOn_expectedErrors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12325

open MeasureTheory PaperLib
open scoped BigOperators ProbabilityTheory unitInterval

section BinaryProductHelpers

private lemma prod_zero_or_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    (∏ a ∈ s, f a) = 0 ∨ (∏ a ∈ s, f a) = 1 := by
  classical
  by_cases h0 : ∃ a ∈ s, f a = 0
  · left; exact Finset.prod_eq_zero_iff.mpr h0
  · right
    refine Finset.prod_eq_one fun a ha ↦ ?_
    rcases hf a ha with hfa | hfa
    · exact False.elim (h0 ⟨a, ha, hfa⟩)
    · exact hfa

private lemma prod_eq_one_iff_of_zero_or_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    (∏ a ∈ s, f a) = 1 ↔ ∀ a ∈ s, f a = 1 := by
  refine ⟨fun hprod a ha ↦ ?_, fun h1 ↦ Finset.prod_eq_one h1⟩
  rcases hf a ha with h0 | h1
  · have hzero : (∏ x ∈ s, f x) = 0 := Finset.prod_eq_zero ha h0
    linarith
  · exact h1

end BinaryProductHelpers

/-! ### Pooled Test Results -/

section TestResults

variable {τ ι : Type*}

/-- Result $Y_t = 1 - \prod_{i} (1 - G_{ti} U_i)$ of pooled test $t \in \tau$ for testing
matrix $G : \mathrm{Matrix}\,\tau\,\iota\,\mathbb{R}$ and infection status vector
$U : \iota \to \mathrm{Bool}$. -/
@[expose, nolint defsWithUnderscore]
def testResult [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) (t : τ) : ℝ :=
  1 - ∏ i : ι, (1 - G t i * (U i).toReal)

/-- Functional unfolding formula for `testResult`. -/
lemma testResult_def [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) :
    testResult G U = fun t ↦ 1 - ∏ i : ι, (1 - G t i * (U i).toReal) :=
  rfl

/-- Pointwise evaluation formula for `testResult`. -/
@[simp, grind =]
lemma testResult_apply [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) (t : τ) :
    testResult G U t = 1 - ∏ i : ι, (1 - G t i * (U i).toReal) :=
  rfl

/-- Every pooled test result of a binary testing matrix is either $0$ or $1$. -/
theorem testResult_zero_or_one [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (t : τ) :
    testResult G U t = 0 ∨ testResult G U t = 1 := by
  have hfac : ∀ i ∈ (Finset.univ : Finset ι),
      (1 - G t i * (U i).toReal) = 0 ∨ (1 - G t i * (U i).toReal) = 1 := by
    intro i _
    rcases hG t i with h | h <;> cases U i <;> simp [h]
  rw [testResult_apply]
  rcases prod_zero_or_one Finset.univ hfac with hp0 | hp1
  · right; linarith
  · left; linarith

/-- Every pooled test result of a binary testing matrix is nonnegative. -/
theorem testResult_nonneg [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (t : τ) :
    0 ≤ testResult G U t := by
  rcases testResult_zero_or_one hG U t with h0 | h1 <;> linarith

/-- Every pooled test result of a binary testing matrix is at most $1$. -/
theorem testResult_le_one [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (t : τ) :
    testResult G U t ≤ 1 := by
  rcases testResult_zero_or_one hG U t with h0 | h1 <;> linarith

/-- Under a binary testing matrix $G$, test $t$ is positive ($Y_t = 1$) if and only if some
infected individual participates in test $t$. -/
theorem testResult_eq_one_iff [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (t : τ) :
    testResult G U t = 1 ↔ ∃ i : ι, G t i = 1 ∧ U i = true := by
  rw [testResult_apply, sub_eq_self, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    refine ⟨i, ?_⟩
    rcases hG t i with h0 | h1 <;> cases hU : U i <;> simp_all
  · rintro ⟨i, hGi, hUi⟩
    exact ⟨i, Finset.mem_univ i, by simp [hGi, hUi]⟩

/-- Under a binary testing matrix $G$, test $t$ is negative ($Y_t = 0$) if and only if every
individual participating in test $t$ is healthy. -/
theorem testResult_eq_zero_iff [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (t : τ) :
    testResult G U t = 0 ↔ ∀ i : ι, G t i = 1 → U i = false := by
  have hfac : ∀ i ∈ (Finset.univ : Finset ι),
      (1 - G t i * (U i).toReal) = 0 ∨ (1 - G t i * (U i).toReal) = 1 := by
    intro i _
    rcases hG t i with h | h <;> cases U i <;> simp [h]
  rw [testResult_apply, sub_eq_zero, eq_comm, prod_eq_one_iff_of_zero_or_one Finset.univ hfac]
  constructor
  · intro hall i hGi
    have hi := hall i (Finset.mem_univ i)
    cases hU : U i
    · rfl
    · simp [hGi, hU] at hi
  · intro hall i _
    rcases hG t i with h0 | h1
    · simp [h0]
    · simp [h1, hall i h1]

end TestResults

/-! ### Definite Non-Defectives (DND) Decoder -/

section DNDDecoder

variable {τ ι : Type*}

/-- Definite Non-Defectives (DND) decoder estimate $\widehat{U}_i = \prod_{t} Y_t^{G_{ti}}$ for
individual $i \in \iota$ given testing matrix $G$ and infection statuses $U$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dndEstimate [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool)
    (i : ι) : ℝ :=
  ∏ t : τ, (testResult G U t) ^ (G t i)

/-- Functional unfolding formula for `dndEstimate`. -/
lemma dndEstimate_def [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) :
    dndEstimate G U = fun i ↦ ∏ t : τ, (testResult G U t) ^ (G t i) :=
  rfl

/-- Pointwise evaluation formula for `dndEstimate`. -/
@[simp, grind =]
lemma dndEstimate_apply [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) (i : ι) :
    dndEstimate G U i = ∏ t : τ, (testResult G U t) ^ (G t i) :=
  rfl

/-- Every DND estimate under a binary testing matrix is either $0$ or $1$. -/
theorem dndEstimate_zero_or_one [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (i : ι) :
    dndEstimate G U i = 0 ∨ dndEstimate G U i = 1 := by
  have hfac : ∀ t ∈ (Finset.univ : Finset τ),
      (testResult G U t) ^ (G t i) = 0 ∨ (testResult G U t) ^ (G t i) = 1 := by
    intro t _
    rcases hG t i with hg0 | hg1
    · right; simp [hg0]
    · rcases testResult_zero_or_one hG U t with hy0 | hy1
      · left; rw [hg1, hy0]; norm_num
      · right; rw [hg1, hy1]; norm_num
  rw [dndEstimate_apply]
  exact prod_zero_or_one Finset.univ hfac

/-- Every DND estimate under a binary testing matrix is nonnegative. -/
theorem dndEstimate_nonneg [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (i : ι) :
    0 ≤ dndEstimate G U i := by
  rcases dndEstimate_zero_or_one hG U i with h0 | h1 <;> linarith

/-- Every DND estimate under a binary testing matrix is at most $1$. -/
theorem dndEstimate_le_one [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (i : ι) :
    dndEstimate G U i ≤ 1 := by
  rcases dndEstimate_zero_or_one hG U i with h0 | h1 <;> linarith

/-- Under a binary testing matrix $G$, the DND decoder declares individual $i$ infected
($\widehat{U}_i = 1$) if and only if every test containing $i$ is positive. -/
theorem dndEstimate_eq_one_iff [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (i : ι) :
    dndEstimate G U i = 1 ↔ ∀ t : τ, G t i = 1 → testResult G U t = 1 := by
  have hfac : ∀ t ∈ (Finset.univ : Finset τ),
      (testResult G U t) ^ (G t i) = 0 ∨ (testResult G U t) ^ (G t i) = 1 := by
    intro t _
    rcases hG t i with hg0 | hg1
    · right; simp [hg0]
    · rcases testResult_zero_or_one hG U t with hy0 | hy1
      · left; rw [hg1, hy0]; norm_num
      · right; rw [hg1, hy1]; norm_num
  rw [dndEstimate_apply, prod_eq_one_iff_of_zero_or_one Finset.univ hfac]
  constructor
  · intro hall t hGt
    have ht := hall t (Finset.mem_univ t)
    rw [hGt, Real.rpow_one] at ht
    exact ht
  · intro hall t _
    rcases hG t i with hg0 | hg1
    · simp [hg0]
    · rw [hg1, hall t hg1, Real.rpow_one]

/-- Under a binary testing matrix $G$, the DND decoder declares individual $i$ healthy
($\widehat{U}_i = 0$) if and only if individual $i$ participates in at least one negative test. -/
theorem dndEstimate_eq_zero_iff [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) (i : ι) :
    dndEstimate G U i = 0 ↔ ∃ t : τ, G t i = 1 ∧ testResult G U t = 0 := by
  rw [dndEstimate_apply, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨t, _, ht⟩
    rcases hG t i with hg0 | hg1
    · simp [hg0] at ht
    · refine ⟨t, hg1, ?_⟩
      rwa [hg1, Real.rpow_one] at ht
  · rintro ⟨t, hGt, hYt⟩
    exact ⟨t, Finset.mem_univ t, by rw [hGt, hYt, Real.rpow_one]⟩

/-- **Zero false negatives**: under a binary testing matrix $G$, any infected individual
($U_i = \mathrm{true}$) is always estimated as infected ($\widehat{U}_i = 1$) by the DND decoder.
-/
theorem dndEstimate_eq_one_of_infected [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) {U : ι → Bool} {i : ι} (hUi : U i = true) :
    dndEstimate G U i = 1 :=
  (dndEstimate_eq_one_iff hG U i).mpr fun t hGt ↦
    (testResult_eq_one_iff hG U t).mpr ⟨i, hGt, hUi⟩

end DNDDecoder

/-! ### Leave-One-Out Factorization and Gamma Terms -/

section GammaFactorization

variable {τ ι : Type*}

/-- Exponent-linearization identity $(1 - x)^y = 1 - x y$ for binary exponents $y \in \{0, 1\}$. -/
lemma one_sub_rpow_eq_one_sub_mul {x y : ℝ} (hy : y = 0 ∨ y = 1) :
    (1 - x) ^ y = 1 - x * y := by
  rcases hy with rfl | rfl <;> simp

/-- Leave-one-out per-test factor
$\gamma_{t,i}(u) = 1 - G_{ti} \prod_{j \ne i} (1 - G_{tj} u_j)$ depending on the infection statuses
$u : \{j : \iota \mid j \ne i\} \to \mathrm{Bool}$ of all individuals other than $i$. -/
@[expose, nolint defsWithUnderscore]
def gammaTerm [Fintype ι] [DecidableEq ι] (G : Matrix τ ι ℝ) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) : ℝ :=
  1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal)

/-- Functional unfolding formula for `gammaTerm`. -/
lemma gammaTerm_def [Fintype ι] [DecidableEq ι] (G : Matrix τ ι ℝ) (t : τ) (i : ι) :
    gammaTerm G t i =
      fun u ↦ 1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal) :=
  rfl

/-- Pointwise evaluation formula for `gammaTerm`. -/
@[simp, grind =]
lemma gammaTerm_apply [Fintype ι] [DecidableEq ι] (G : Matrix τ ι ℝ) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) :
    gammaTerm G t i u = 1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal) :=
  rfl

/-- Under a binary testing matrix $G$, each factor `gammaTerm G t i u` is either $0$ or $1$. -/
theorem gammaTerm_zero_or_one [Fintype ι] [DecidableEq ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) :
    gammaTerm G t i u = 0 ∨ gammaTerm G t i u = 1 := by
  have hfac : ∀ j ∈ (Finset.univ : Finset {j : ι // j ≠ i}),
      (1 - G t j.1 * (u j).toReal) = 0 ∨ (1 - G t j.1 * (u j).toReal) = 1 := by
    intro j _
    rcases hG t j.1 with h | h <;> cases u j <;> simp [h]
  rw [gammaTerm_apply]
  rcases hG t i with hg0 | hg1
  · right; simp [hg0]
  · rcases prod_zero_or_one Finset.univ hfac with hp0 | hp1
    · right; simp [hg1, hp0]
    · left; simp [hg1, hp1]

/-- Under a binary testing matrix $G$, each factor `gammaTerm G t i u` is nonnegative. -/
theorem gammaTerm_nonneg [Fintype ι] [DecidableEq ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) :
    0 ≤ gammaTerm G t i u := by
  rcases gammaTerm_zero_or_one hG t i u with h0 | h1 <;> linarith

/-- Under a binary testing matrix $G$, each factor `gammaTerm G t i u` is at most $1$. -/
theorem gammaTerm_le_one [Fintype ι] [DecidableEq ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) :
    gammaTerm G t i u ≤ 1 := by
  rcases gammaTerm_zero_or_one hG t i u with h0 | h1 <;> linarith

/-- When individual $i$ is healthy ($U_i = \mathrm{false}$) and $G$ is binary, the DND estimate
$\widehat{U}_i$ factors as the product $\prod_{t} \gamma_{t,i}(U_{-i})$. -/
theorem dndEstimate_eq_prod_gammaTerm_of_eq_false [Fintype τ] [Fintype ι] [DecidableEq ι]
    {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) {U : ι → Bool} {i : ι}
    (hUi : U i = false) :
    dndEstimate G U i = ∏ t : τ, gammaTerm G t i (fun j ↦ U j.1) := by
  rw [dndEstimate_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have htest : testResult G U t =
      1 - ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (U j.1).toReal) := by
    rw [testResult_apply]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hUi]
    simp only [Bool.toReal_false, mul_zero, sub_zero, one_mul]
    rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)]
  rw [htest, one_sub_rpow_eq_one_sub_mul (hG t i), gammaTerm_apply, mul_comm (G t i)]

end GammaFactorization

/-! ### Error Count, Expected Errors, and Combinatorial Optimization -/

section ExpectedErrors

variable {τ ι : Type*}

/-- Number of classification errors $\sum_{i} \mathbf{1}\{\widehat{U}_i \neq U_i\}$ made by the
DND decoder on testing matrix $G$ and infection vector $U$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def errorCount [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) : ℝ :=
  ∑ i : ι, if dndEstimate G U i ≠ (U i).toReal then (1 : ℝ) else 0

/-- Unfolding formula for `errorCount`. -/
lemma errorCount_def [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) :
    errorCount G U = ∑ i : ι, if dndEstimate G U i ≠ (U i).toReal then (1 : ℝ) else 0 :=
  rfl

/-- Every error count `errorCount G U` is nonnegative. -/
theorem errorCount_nonneg [Fintype τ] [Fintype ι] (G : Matrix τ ι ℝ) (U : ι → Bool) :
    0 ≤ errorCount G U := by
  rw [errorCount_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Under a binary testing matrix $G$, the DND decoder has zero false negatives, so every error is
a false positive: $\widehat{U}_i \neq U_i$ reduces to $U_i = \mathrm{false} \wedge
\widehat{U}_i = 1$. -/
theorem errorCount_eq_sum_false_positive [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) :
    errorCount G U =
      ∑ i : ι, if U i = false ∧ dndEstimate G U i = 1 then (1 : ℝ) else 0 := by
  rw [errorCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hUi : U i
  · rcases dndEstimate_zero_or_one hG U i with hd | hd
    · simp only [hd, Bool.toReal_false, ne_eq, not_true_eq_false, ↓reduceIte,
        zero_ne_one, and_false]
    · simp only [hd, Bool.toReal_false, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
        and_self]
  · rw [dndEstimate_eq_one_of_infected hG hUi]
    simp

/-- Under a binary testing matrix $G$, `errorCount G U` equals the sum of DND estimates over
healthy individuals $U_i = \mathrm{false}$. -/
theorem errorCount_eq_sum_false_dndEstimate [Fintype τ] [Fintype ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) (U : ι → Bool) :
    errorCount G U = ∑ i : ι, if U i = false then dndEstimate G U i else 0 := by
  rw [errorCount_eq_sum_false_positive hG]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hUi : U i
  · rcases dndEstimate_zero_or_one hG U i with hd | hd
    · rw [hd]; simp
    · rw [hd]; simp
  · simp

/-- Expected number of errors $\mathcal{E}(G) = \mathbb{E}[\sum_i \mathbf{1}\{\widehat{U}_i \neq
U_i\}]$ under independent non-identical priors $U_i \sim \mathrm{Ber}(p_i)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def expectedErrors [Fintype τ] [Fintype ι] (p : ι → unitInterval)
    (G : Matrix τ ι ℝ) : ℝ :=
  ∫ U : ι → Bool, errorCount G U ∂(ProbabilityTheory.bernoulliProdMeasure p)

/-- Unfolding formula for `expectedErrors`. -/
lemma expectedErrors_def [Fintype τ] [Fintype ι] (p : ι → unitInterval) (G : Matrix τ ι ℝ) :
    expectedErrors p G =
      ∫ U : ι → Bool, errorCount G U ∂(ProbabilityTheory.bernoulliProdMeasure p) :=
  rfl

/-- Expected errors under the DND decoder are always nonnegative. -/
theorem expectedErrors_nonneg [Fintype τ] [Fintype ι] (p : ι → unitInterval)
    (G : Matrix τ ι ℝ) :
    0 ≤ expectedErrors p G := by
  rw [expectedErrors_def]
  exact integral_nonneg fun U ↦ errorCount_nonneg G U

/-- Conditional-probability decomposition of `expectedErrors`:
$\mathcal{E}(G) = \sum_i \Pr(U_i = \mathrm{false}) \Pr(\widehat{U}_i = 1 \mid U_i = \mathrm{false})$
under any binary testing matrix $G$. -/
theorem expectedErrors_eq_sum_cond_prob [Fintype τ] [Fintype ι] (p : ι → unitInterval)
    {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) :
    expectedErrors p G =
      ∑ i : ι,
        (ProbabilityTheory.bernoulliProdMeasure p).real {U | U i = false} *
          ((ProbabilityTheory.bernoulliProdMeasure p)[|{U | U i = false}]).real
            {U | dndEstimate G U i = 1} := by
  let μ : Measure (ι → Bool) := ProbabilityTheory.bernoulliProdMeasure p
  have hm : ∀ s : Set (ι → Bool), MeasurableSet s :=
    fun s ↦ Set.Countable.measurableSet (Set.to_countable s)
  calc
    expectedErrors p G
        = ∫ U, ∑ i : ι, (if U i = false ∧ dndEstimate G U i = 1 then (1 : ℝ) else 0) ∂μ := by
            rw [expectedErrors_def]
            refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
            exact errorCount_eq_sum_false_positive hG U
    _ = ∑ i : ι, ∫ U, (if U i = false ∧ dndEstimate G U i = 1 then (1 : ℝ) else 0) ∂μ :=
          integral_finsetSum _ fun i _ ↦ Integrable.of_finite
    _ = ∑ i : ι, μ.real ({U | U i = false} ∩ {U | dndEstimate G U i = 1}) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hind :
              (fun U : ι → Bool ↦ if U i = false ∧ dndEstimate G U i = 1 then (1 : ℝ) else 0) =
                ({U : ι → Bool | U i = false} ∩ {U | dndEstimate G U i = 1}).indicator 1 := by
            ext U
            by_cases hmem : U i = false ∧ dndEstimate G U i = 1
            · simp only [hmem, and_self, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
                Set.indicator_of_mem, Pi.one_apply]
            · simp only [hmem, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq,
                not_false_eq_true, Set.indicator_of_notMem]
          rw [hind, integral_indicator_one (hm _)]
    _ = ∑ i : ι, μ.real {U | U i = false} * (μ[|{U | U i = false}]).real
          {U | dndEstimate G U i = 1} := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmul :
              μ ({U | U i = false} ∩ {U | dndEstimate G U i = 1}) =
                μ {U | U i = false} * (μ[|{U | U i = false}]) {U | dndEstimate G U i = 1} := by
            rw [mul_comm]
            exact (ProbabilityTheory.cond_mul_eq_inter (hm _) _ μ).symm
          rw [measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]

/-- Conditional-expectation decomposition of `expectedErrors`:
$\mathcal{E}(G) = \sum_i (1 - p_i) \mathbb{E}[\widehat{U}_i \mid U_i = \mathrm{false}]$ under any
binary testing matrix $G$. -/
theorem expectedErrors_eq_sum_one_sub_mul_cond_integral [Fintype τ] [Fintype ι]
    (p : ι → unitInterval) {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) :
    expectedErrors p G =
      ∑ i : ι, (1 - (p i : ℝ)) *
        ∫ U, dndEstimate G U i ∂((ProbabilityTheory.bernoulliProdMeasure p)[|{U | U i = false}]) :=
  by
  rw [expectedErrors_eq_sum_cond_prob p hG]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.bernoulliProdMeasure_real_eval_false]
  congr 1
  have hmeas : MeasurableSet {U : ι → Bool | dndEstimate G U i = 1} :=
    Set.Countable.measurableSet (Set.to_countable _)
  rw [← integral_indicator_one hmeas]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  rcases dndEstimate_zero_or_one hG U i with h | h
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, zero_ne_one, ↓reduceIte]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply]

/-- Reduced leave-one-out expectation formula for `expectedErrors`:
$\mathcal{E}(G) = \sum_i (1 - p_i) \mathbb{E}_{U_{-i}}[\prod_{t} \gamma_{t,i}(U_{-i})]$ under
any binary testing matrix $G$. -/
theorem expectedErrors_eq_sum_expectation_gamma [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) :
    expectedErrors p G =
      ∑ i : ι, (1 - (p i : ℝ)) *
        ∫ u : ({j : ι // j ≠ i} → Bool), (∏ t : τ, gammaTerm G t i u)
          ∂(ProbabilityTheory.bernoulliProdMeasure (fun j ↦ p j.1)) := by
  let μ : Measure (ι → Bool) := ProbabilityTheory.bernoulliProdMeasure p
  let F : ι → Bool → ℝ := fun j b ↦ if b then (p j : ℝ) else 1 - (p j : ℝ)
  calc
    expectedErrors p G
        = ∫ U, ∑ i : ι, (if U i = false then dndEstimate G U i else 0) ∂μ := by
            rw [expectedErrors_def]
            refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
            exact errorCount_eq_sum_false_dndEstimate hG U
    _ = ∑ i : ι, ∫ U, (if U i = false then dndEstimate G U i else 0) ∂μ :=
          integral_finsetSum _ fun i _ ↦ Integrable.of_finite
    _ = ∑ i : ι, (1 - (p i : ℝ)) *
          ∫ u : ({j : ι // j ≠ i} → Bool), (∏ t : τ, gammaTerm G t i u)
            ∂(ProbabilityTheory.bernoulliProdMeasure (fun j ↦ p j.1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype,
            ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
          have hsplit := ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := fun _ : ι ↦ Bool)
            i (fun U ↦ (∏ j : ι, F j (U j)) * (if U i = false then dndEstimate G U i else 0))
          rw [hsplit, Fintype.sum_bool]
          have htrue :
              (∑ u : ProbabilityTheory.OtherTypes (fun _ : ι ↦ Bool) i,
                (∏ j : ι, F j (ProbabilityTheory.extendProfile i true u j)) *
                  if ProbabilityTheory.extendProfile i true u i = false then
                    dndEstimate G (ProbabilityTheory.extendProfile i true u) i
                  else 0) = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            simp [ProbabilityTheory.extendProfile_self]
          rw [htrue, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hprod_split :
              (∏ j : ι, F j (ProbabilityTheory.extendProfile i false u j)) =
                (1 - (p i : ℝ)) * ∏ j : {j : ι // j ≠ i}, F j.1 (u j) := by
            simpa [ProbabilityTheory.prodTypeDist_apply, ProbabilityTheory.otherTypeDist_apply,
              F] using ProbabilityTheory.prodTypeDist_extendProfile F i false u
          have hdnd :
              dndEstimate G (ProbabilityTheory.extendProfile i false u) i =
                ∏ t : τ, gammaTerm G t i u := by
            have hself : ProbabilityTheory.extendProfile (Θ := fun _ : ι ↦ Bool) i false u i =
                false :=
              ProbabilityTheory.extendProfile_self i false u
            rw [dndEstimate_eq_prod_gammaTerm_of_eq_false hG hself]
            refine Finset.prod_congr rfl fun t _ ↦ ?_
            congr 1
            ext j
            exact ProbabilityTheory.extendProfile_ne j.2 false u
          simp only [ProbabilityTheory.extendProfile_self, ↓reduceIte]
          rw [hprod_split, hdnd]
          simp only [F]
          ring

/-- Existence of a globally optimal binary testing matrix minimizing `expectedErrors p` over all
$T \times N$ binary matrices. -/
theorem exists_isMinOn_expectedErrors [Fintype τ] [Fintype ι] (p : ι → unitInterval) :
    ∃ GOpt : Matrix τ ι ℝ, UnitCommitment.IsBinaryMatrix GOpt ∧
      IsMinOn (expectedErrors p) {G | UnitCommitment.IsBinaryMatrix G} GOpt := by
  have hfin : {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}.Finite :=
    UnitCommitment.finite_isBinaryMatrix
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, UnitCommitment.IsBinaryMatrix.zero⟩
  obtain ⟨GOpt, hGOptMem, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (expectedErrors p) hne
  exact ⟨GOpt, hfin.mem_toFinset.mp hGOptMem,
    fun G hG ↦ hmin G (hfin.mem_toFinset.mpr hG)⟩

end ExpectedErrors

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 2 × Fin 3`: an explicit binary testing matrix $G$, uniform
prior $p_i = 1/2$, and infection configuration $U$ exhibiting zero false negatives, a false
positive, and strictly positive expected errors. -/
theorem exists_dnd_zero_fn_fp_witness :
    ∃ (G : Matrix (Fin 2) (Fin 3) ℝ) (p : Fin 3 → unitInterval) (U : Fin 3 → Bool),
      UnitCommitment.IsBinaryMatrix G ∧
      (∀ U' i, U' i = true → dndEstimate G U' i = 1) ∧
      (∃ i, U i = false ∧ dndEstimate G U i = 1) ∧
      0 < expectedErrors p G := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 3 → unitInterval := fun _ ↦ half
  let U : Fin 3 → Bool := ![true, false, true]
  have hG : UnitCommitment.IsBinaryMatrix G := by
    intro t i
    fin_cases t <;> fin_cases i <;> simp [G]
  have hzero_fn : ∀ U' i, U' i = true → dndEstimate G U' i = 1 :=
    fun U' i hi ↦ dndEstimate_eq_one_of_infected hG hi
  have hfp : dndEstimate G U 1 = 1 := by
    rw [dndEstimate_eq_one_iff hG]
    intro t ht
    rw [testResult_eq_one_iff hG]
    fin_cases t
    · exact ⟨0, by simp [G], rfl⟩
    · exact ⟨2, by simp [G], rfl⟩
  have hpos : 0 < expectedErrors p G := by
    rw [expectedErrors_def, ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
    let w : (Fin 3 → Bool) → ℝ :=
      fun U' ↦ (∏ i : Fin 3, if U' i then (p i : ℝ) else 1 - (p i : ℝ)) * errorCount G U'
    have hw_nonneg : ∀ U' ∈ (Finset.univ : Finset (Fin 3 → Bool)), 0 ≤ w U' := by
      intro U' _
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (errorCount_nonneg G U')
      cases U' i
      · simp only [p, half]; norm_num
      · simp only [p, half]; norm_num
    have hU_err : 1 ≤ errorCount G U := by
      rw [errorCount_def]
      have hU1 : U 1 = false := rfl
      have hne : dndEstimate G U 1 ≠ (U 1).toReal := by
        rw [hfp, hU1]
        norm_num
      calc
        (1 : ℝ) = if dndEstimate G U 1 ≠ (U 1).toReal then (1 : ℝ) else 0 := by
          split_ifs
          rfl
        _ ≤ ∑ i : Fin 3, if dndEstimate G U i ≠ (U i).toReal then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun i : Fin 3 ↦ if dndEstimate G U i ≠ (U i).toReal then (1 : ℝ) else 0)
            (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (1 : Fin 3))
    have hU_prob : (∏ i : Fin 3, if U i then (p i : ℝ) else 1 - (p i : ℝ)) = 1 / 8 := by
      rw [Fin.prod_univ_three]
      norm_num [U, p, half]
    have hsingle : (1 / 8 : ℝ) ≤ w U := by
      dsimp only [w]
      rw [hU_prob]
      nlinarith
    have hle : w U ≤ ∑ U' : Fin 3 → Bool, w U' :=
      Finset.single_le_sum hw_nonneg (Finset.mem_univ U)
    change (0 : ℝ) < ∑ U' : Fin 3 → Bool, w U'
    linarith
  exact ⟨G, p, U, hG, hzero_fn, ⟨1, rfl, hfp⟩, hpos⟩

end Witness

end Papers.arxiv_2201_12325
