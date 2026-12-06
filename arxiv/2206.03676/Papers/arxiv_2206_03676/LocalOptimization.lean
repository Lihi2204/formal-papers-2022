module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03676.TwoByTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submatrix Local Optimization, Two-State Solution, and Column/Row Reduction

Formalization of the $n \times n$ submatrix local optimization theorem, the exact $2 \times 2$
minimum-entropy coupling formula, and the column/row clearing reduction from
Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`).

## Main declarations

- `submatrix2x2`, `replaceSubmatrix2x2`, `localOptMove`, `localOptMovePMF`:
  $2 \times 2$ submatrix extraction, replacement, and local mass-shifting on $n \times n$
  matrices and joint PMFs.
- `matrixEntropy_localOptMove_sub`, `mem_isoentropyCouplingSet_localOptMovePMF`,
  `entropy_localOptMovePMF_le`, `entropy_localOptMovePMF_lt`:
  preservation of isoentropy marginals and entropy monotonicity under local $2 \times 2$ moves.
- `optimalCoupling2x2`, `optimalCoupling2x2_mem_orderPreserving`, `entropy_optimalCoupling2x2`,
  `entropy_optimalCoupling2x2_le`, `sInf_entropy_isoentropyCouplingSet_two`:
  explicit optimal coupling and closed-form minimum joint entropy for $n = 2$.
- `OptTrace`, `OptTrace.trans`, `OptTrace.entropy_le`, `OptTrace.entropy_lt_of_hasStrictStep`,
  `OptTrace.permEquiv_of_not_hasStrictStep`, `OptTrace.transposeRev`,
  `OptTrace.embedSucc`, `OptTrace.embedCastSucc`:
  transformation calculus for sequences of row/column swaps and local optimization moves.
- `lemma4Primary`, `lemma4Resp`:
  iterative clearing of off-corner entries in the extremal column or row using at most
  $2(n - 1)$ local optimization moves.

## Source correspondence

In `main.tex` (`arXiv:2206.03676v1`):
- Section 2, Theorem 2.4: `submatrix2x2`, `replaceSubmatrix2x2`, `localOptMove`,
  `localOptMovePMF`, `mem_isoentropyCouplingSet_localOptMovePMF`,
  `entropy_localOptMovePMF_le`, `entropy_localOptMovePMF_lt`.
- Section 2, Theorem 2.5: `optimalCoupling2x2`, `optimalCoupling2x2_mem_orderPreserving`,
  `entropy_optimalCoupling2x2`, `entropy_optimalCoupling2x2_le`,
  `sInf_entropy_isoentropyCouplingSet_two`.
- Section 3, Lemma 3.1 and Eqs. `(3.1)`-`(3.3)`: `OptTrace`, `lemma4Primary`, `lemma4Resp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2206_03676

section SubmatrixLocalOptimization

/-- Extract the $2 \times 2$ submatrix of `M` at rows `i, k` and columns `j, l`. -/
@[expose, nolint defsWithUnderscore]
def submatrix2x2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => M i j | 0, 1 => M i l | 1, 0 => M k j | 1, 1 => M k l

/-- Definitional unfolding of `submatrix2x2`. -/
lemma submatrix2x2_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    submatrix2x2 M i k j l = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => M i j | 0, 1 => M i l | 1, 0 => M k j | 1, 1 => M k l := rfl

/-- Entry `(0, 0)` of `submatrix2x2 M i k j l`. -/
@[simp]
theorem submatrix2x2_zero_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    submatrix2x2 M i k j l 0 0 = M i j := rfl

/-- Entry `(0, 1)` of `submatrix2x2 M i k j l`. -/
@[simp]
theorem submatrix2x2_zero_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    submatrix2x2 M i k j l 0 1 = M i l := rfl

/-- Entry `(1, 0)` of `submatrix2x2 M i k j l`. -/
@[simp]
theorem submatrix2x2_one_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    submatrix2x2 M i k j l 1 0 = M k j := rfl

/-- Entry `(1, 1)` of `submatrix2x2 M i k j l`. -/
@[simp]
theorem submatrix2x2_one_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    submatrix2x2 M i k j l 1 1 = M k l := rfl

/-- Nonnegativity is inherited by `submatrix2x2`. -/
theorem submatrix2x2_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) (i k j l : Fin n) :
    ∀ r c, 0 ≤ submatrix2x2 M i k j l r c := fun r c ↦ by
  fin_cases r <;> fin_cases c <;> exact hM _ _

/-- Replace the $2 \times 2$ submatrix at rows `i, k` and columns `j, l` of `M` by `A'`. -/
@[expose, nolint defsWithUnderscore]
def replaceSubmatrix2x2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n)
    (A' : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r = i ∧ c = j then A' 0 0
    else if r = i ∧ c = l then A' 0 1
    else if r = k ∧ c = j then A' 1 0
    else if r = k ∧ c = l then A' 1 1
    else M r c

/-- Definitional unfolding of `replaceSubmatrix2x2`. -/
lemma replaceSubmatrix2x2_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n)
    (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' = Matrix.of fun r c ↦
      if r = i ∧ c = j then A' 0 0
      else if r = i ∧ c = l then A' 0 1
      else if r = k ∧ c = j then A' 1 0
      else if r = k ∧ c = l then A' 1 1
      else M r c := rfl

/-- Entrywise evaluation of `replaceSubmatrix2x2`. -/
lemma replaceSubmatrix2x2_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l r c : Fin n)
    (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' r c =
      if r = i ∧ c = j then A' 0 0
      else if r = i ∧ c = l then A' 0 1
      else if r = k ∧ c = j then A' 1 0
      else if r = k ∧ c = l then A' 1 1
      else M r c := rfl

/-- Entry `(i, j)` of `replaceSubmatrix2x2 M i k j l A'`. -/
@[simp]
theorem replaceSubmatrix2x2_apply_fst_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i k j l : Fin n) (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' i j = A' 0 0 := by
  rw [replaceSubmatrix2x2_apply]; simp

/-- Entry `(i, l)` of `replaceSubmatrix2x2 M i k j l A'` when `j < l`. -/
theorem replaceSubmatrix2x2_apply_fst_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hjl : j < l) (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' i l = A' 0 1 := by
  rw [replaceSubmatrix2x2_apply]; simp [hjl.ne']

/-- Entry `(k, j)` of `replaceSubmatrix2x2 M i k j l A'` when `i < k`. -/
theorem replaceSubmatrix2x2_apply_snd_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' k j = A' 1 0 := by
  rw [replaceSubmatrix2x2_apply]; simp [hik.ne']

/-- Entry `(k, l)` of `replaceSubmatrix2x2 M i k j l A'` when `i < k` and `j < l`. -/
theorem replaceSubmatrix2x2_apply_snd_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' k l = A' 1 1 := by
  rw [replaceSubmatrix2x2_apply]; simp [hik.ne', hjl.ne']

/-- Off-submatrix entries are unchanged by `replaceSubmatrix2x2`. -/
theorem replaceSubmatrix2x2_apply_of_ne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l r c : Fin n} (hrc : (r ≠ i ∧ r ≠ k) ∨ (c ≠ j ∧ c ≠ l))
    (A' : Matrix (Fin 2) (Fin 2) ℝ) :
    replaceSubmatrix2x2 M i k j l A' r c = M r c := by
  rw [replaceSubmatrix2x2_apply]
  rcases hrc with ⟨hri, hrk⟩ | ⟨hcj, hcl⟩
  · simp [hri, hrk]
  · split_ifs with h1 h2 h3 h4 <;> simp_all

/-- Local $2 \times 2$ optimization move on an $n \times n$ real matrix `M` at rows `i, k`
and columns `j, l`. -/
@[expose, nolint defsWithUnderscore]
def localOptMove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  replaceSubmatrix2x2 M i k j l (localOpt2x2 (submatrix2x2 M i k j l))

/-- Definitional unfolding of `localOptMove`. -/
lemma localOptMove_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i k j l : Fin n) :
    localOptMove M i k j l =
      replaceSubmatrix2x2 M i k j l (localOpt2x2 (submatrix2x2 M i k j l)) := rfl

/-- Entry `(i, j)` of `localOptMove M i k j l`. -/
theorem localOptMove_apply_fst_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i k j l : Fin n) :
    localOptMove M i k j l i j = M i j + min (M i l) (M k j) := by
  rw [localOptMove_def, replaceSubmatrix2x2_apply_fst_fst, localOpt2x2_zero_zero]; rfl

/-- Entry `(i, l)` of `localOptMove M i k j l` when `j < l`. -/
theorem localOptMove_apply_fst_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hjl : j < l) :
    localOptMove M i k j l i l = M i l - min (M i l) (M k j) := by
  rw [localOptMove_def, replaceSubmatrix2x2_apply_fst_snd M hjl, localOpt2x2_zero_one]; rfl

/-- Entry `(k, j)` of `localOptMove M i k j l` when `i < k`. -/
theorem localOptMove_apply_snd_fst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) :
    localOptMove M i k j l k j = M k j - min (M i l) (M k j) := by
  rw [localOptMove_def, replaceSubmatrix2x2_apply_snd_fst M hik, localOpt2x2_one_zero]; rfl

/-- Entry `(k, l)` of `localOptMove M i k j l` when `i < k` and `j < l`. -/
theorem localOptMove_apply_snd_snd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) :
    localOptMove M i k j l k l = M k l + min (M i l) (M k j) := by
  rw [localOptMove_def, replaceSubmatrix2x2_apply_snd_snd M hik hjl, localOpt2x2_one_one]; rfl

/-- Off-submatrix entries are unchanged by `localOptMove`. -/
theorem localOptMove_apply_of_ne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l r c : Fin n} (hrc : (r ≠ i ∧ r ≠ k) ∨ (c ≠ j ∧ c ≠ l)) :
    localOptMove M i k j l r c = M r c :=
  replaceSubmatrix2x2_apply_of_ne M hrc _

/-- `localOptMove` preserves entrywise nonnegativity. -/
theorem localOptMove_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) (i k j l : Fin n) :
    ∀ r c, 0 ≤ localOptMove M i k j l r c := by
  intro r c
  have h2 := localOpt2x2_nonneg (submatrix2x2_nonneg hM i k j l)
  rw [localOptMove_def, replaceSubmatrix2x2_apply]
  split_ifs
  · exact h2 0 0
  · exact h2 0 1
  · exact h2 1 0
  · exact h2 1 1
  · exact hM r c

private lemma replaceSubmatrix2x2_sub_eq_ite {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) (A' : Matrix (Fin 2) (Fin 2) ℝ)
    (f : ℝ → ℝ) (r c : Fin n) :
    f (replaceSubmatrix2x2 M i k j l A' r c) - f (M r c) =
      (if r = i ∧ c = j then f (A' 0 0) - f (M i j) else 0) +
      (if r = i ∧ c = l then f (A' 0 1) - f (M i l) else 0) +
      (if r = k ∧ c = j then f (A' 1 0) - f (M k j) else 0) +
      (if r = k ∧ c = l then f (A' 1 1) - f (M k l) else 0) := by
  rw [replaceSubmatrix2x2_apply]
  rcases eq_or_ne r i with rfl | hri <;> rcases eq_or_ne c j with rfl | hcj
  · simp [hik.ne, hjl.ne]
  · rcases eq_or_ne c l with rfl | hcl
    · simp [hik.ne, hjl.ne']
    · simp [hcj, hcl]
  · rcases eq_or_ne r k with rfl | hrk
    · simp [hik.ne', hjl.ne]
    · simp [hri, hrk]
  · rcases eq_or_ne r k with rfl | hrk <;> rcases eq_or_ne c l with rfl | hcl
    · simp [hik.ne', hjl.ne']
    · simp [hcj, hcl]
    · simp [hri, hrk]
    · simp [hri, hrk]

private lemma sum_ite_pair_eq {n : ℕ} (a b : Fin n) (x : ℝ) :
    (∑ r : Fin n, ∑ c : Fin n, if r = a ∧ c = b then x else 0) = x := by
  have hrow : ∀ r : Fin n, (∑ c : Fin n, if r = a ∧ c = b then x else 0) =
      if r = a then x else 0 := fun r ↦ by rcases eq_or_ne r a with rfl | hra <;> simp [*]
  simp_rw [hrow]; simp

private lemma sum_ite_col_eq {n : ℕ} (r a b : Fin n) (x : ℝ) :
    (∑ c : Fin n, if r = a ∧ c = b then x else 0) = if r = a then x else 0 := by
  rcases eq_or_ne r a with rfl | hra <;> simp [*]

private lemma sum_ite_row_eq {n : ℕ} (c a b : Fin n) (x : ℝ) :
    (∑ r : Fin n, if r = a ∧ c = b then x else 0) = if c = b then x else 0 := by
  rcases eq_or_ne c b with rfl | hcb <;> simp [*]

/-- Row sums are preserved by `localOptMove` when `i < k` and `j < l`. -/
theorem localOptMove_row_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) (r : Fin n) :
    ∑ c : Fin n, localOptMove M i k j l r c = ∑ c : Fin n, M r c := by
  let A' := localOpt2x2 (submatrix2x2 M i k j l)
  have hsub : ∑ c : Fin n, (localOptMove M i k j l r c - M r c) = 0 := by
    have hpt : ∀ c, localOptMove M i k j l r c - M r c =
        (if r = i ∧ c = j then A' 0 0 - M i j else 0) +
        (if r = i ∧ c = l then A' 0 1 - M i l else 0) +
        (if r = k ∧ c = j then A' 1 0 - M k j else 0) +
        (if r = k ∧ c = l then A' 1 1 - M k l else 0) :=
      fun c ↦ replaceSubmatrix2x2_sub_eq_ite M hik hjl A' id r c
    simp_rw [hpt, Finset.sum_add_distrib, sum_ite_col_eq]
    have hr0 := localOpt2x2_row_sum (submatrix2x2 M i k j l) 0
    have hr1 := localOpt2x2_row_sum (submatrix2x2 M i k j l) 1
    simp only [Fin.sum_univ_two, submatrix2x2_zero_zero, submatrix2x2_zero_one,
      submatrix2x2_one_zero, submatrix2x2_one_one] at hr0 hr1
    split_ifs <;> linarith
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using hsub

/-- Column sums are preserved by `localOptMove` when `i < k` and `j < l`. -/
theorem localOptMove_col_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) (c : Fin n) :
    ∑ r : Fin n, localOptMove M i k j l r c = ∑ r : Fin n, M r c := by
  let A' := localOpt2x2 (submatrix2x2 M i k j l)
  have hsub : ∑ r : Fin n, (localOptMove M i k j l r c - M r c) = 0 := by
    have hpt : ∀ r, localOptMove M i k j l r c - M r c =
        (if r = i ∧ c = j then A' 0 0 - M i j else 0) +
        (if r = i ∧ c = l then A' 0 1 - M i l else 0) +
        (if r = k ∧ c = j then A' 1 0 - M k j else 0) +
        (if r = k ∧ c = l then A' 1 1 - M k l else 0) :=
      fun r ↦ replaceSubmatrix2x2_sub_eq_ite M hik hjl A' id r c
    simp_rw [hpt, Finset.sum_add_distrib, sum_ite_row_eq]
    have hc0 := localOpt2x2_col_sum (submatrix2x2 M i k j l) 0
    have hc1 := localOpt2x2_col_sum (submatrix2x2 M i k j l) 1
    simp only [Fin.sum_univ_two, submatrix2x2_zero_zero, submatrix2x2_zero_one,
      submatrix2x2_one_zero, submatrix2x2_one_one] at hc0 hc1
    split_ifs <;> linarith
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using hsub

/-- `localOptMove` leaves `M` unchanged when `min (M i l) (M k j) = 0`. -/
theorem localOptMove_eq_self_of_min_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i k j l : Fin n) (hb : min (M i l) (M k j) = 0) :
    localOptMove M i k j l = M := by
  ext r c
  rw [localOptMove_def, replaceSubmatrix2x2_apply]
  split_ifs with h1 h2 h3 h4 <;>
    simp only [localOpt2x2_zero_zero, localOpt2x2_zero_one, localOpt2x2_one_zero,
      localOpt2x2_one_one, submatrix2x2_zero_zero, submatrix2x2_zero_one, submatrix2x2_one_zero,
      submatrix2x2_one_one, hb, add_zero, sub_zero]
  · rw [h1.1, h1.2]
  · rw [h2.1, h2.2]
  · rw [h3.1, h3.2]
  · rw [h4.1, h4.2]

/-- Entropy change under `localOptMove` reduces to the entropy change of the $2 \times 2$
submatrix. -/
theorem matrixEntropy_localOptMove_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) :
    matrixEntropy (localOptMove M i k j l) - matrixEntropy M =
      matrixEntropy (localOpt2x2 (submatrix2x2 M i k j l)) -
        matrixEntropy (submatrix2x2 M i k j l) := by
  let A' := localOpt2x2 (submatrix2x2 M i k j l)
  rw [matrixEntropy_eq_sum_negMulLog, matrixEntropy_eq_sum_negMulLog,
    matrixEntropy_eq_sum_negMulLog, matrixEntropy_eq_sum_negMulLog, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hpt : ∀ r c, Real.negMulLog (localOptMove M i k j l r c) - Real.negMulLog (M r c) =
      (if r = i ∧ c = j then Real.negMulLog (A' 0 0) - Real.negMulLog (M i j) else 0) +
      (if r = i ∧ c = l then Real.negMulLog (A' 0 1) - Real.negMulLog (M i l) else 0) +
      (if r = k ∧ c = j then Real.negMulLog (A' 1 0) - Real.negMulLog (M k j) else 0) +
      (if r = k ∧ c = l then Real.negMulLog (A' 1 1) - Real.negMulLog (M k l) else 0) :=
    fun r c ↦ replaceSubmatrix2x2_sub_eq_ite M hik hjl A' Real.negMulLog r c
  simp_rw [hpt, Finset.sum_add_distrib, sum_ite_pair_eq]
  simp only [Fin.sum_univ_two, submatrix2x2_zero_zero, submatrix2x2_zero_one,
    submatrix2x2_one_zero, submatrix2x2_one_one]
  ring

/-- Weak matrix entropy reduction under `localOptMove` for diagonally dominant submatrices. -/
theorem matrixEntropy_localOptMove_le_of_diagDom {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) {i k j l : Fin n} (hik : i < k) (hjl : j < l)
    (hdom : IsDiagDom2x2 (submatrix2x2 M i k j l)) :
    matrixEntropy (localOptMove M i k j l) ≤ matrixEntropy M := by
  rw [IsDiagDom2x2_iff] at hdom
  linarith [entropy_localOpt2x2_le_of_diagDom (submatrix2x2_nonneg hM i k j l) hdom,
    matrixEntropy_localOptMove_sub M hik hjl]

/-- Strict matrix entropy reduction under `localOptMove` for diagonally dominant submatrices
with strictly positive off-diagonal entries. -/
theorem matrixEntropy_localOptMove_lt_of_diagDom {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) {i k j l : Fin n} (hik : i < k) (hjl : j < l)
    (hdom : IsDiagDom2x2 (submatrix2x2 M i k j l))
    (hb : 0 < min (M i l) (M k j)) :
    matrixEntropy (localOptMove M i k j l) < matrixEntropy M := by
  rw [IsDiagDom2x2_iff] at hdom
  linarith [entropy_localOpt2x2_lt_of_diagDom (submatrix2x2_nonneg hM i k j l) hdom hb,
    matrixEntropy_localOptMove_sub M hik hjl]

/-- Weak matrix entropy reduction under `localOptMove` for marginal-ordered submatrices. -/
theorem matrixEntropy_localOptMove_le_of_marginalOrdered {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) {i k j l : Fin n} (hik : i < k) (hjl : j < l)
    (hord : IsMarginalOrdered2x2 (submatrix2x2 M i k j l)) :
    matrixEntropy (localOptMove M i k j l) ≤ matrixEntropy M := by
  linarith [entropy_localOpt2x2_le_of_marginalOrdered (submatrix2x2_nonneg hM i k j l) hord,
    matrixEntropy_localOptMove_sub M hik hjl]

/-- Local $2 \times 2$ optimization move lifted to a joint PMF on $\mathrm{Fin}\,n \times
\mathrm{Fin}\,n$. -/
@[expose, nolint defsWithUnderscore]
def localOptMovePMF {n : ℕ} (P : PMF (Fin n × Fin n)) (i k j l : Fin n)
    (hik : i < k) (hjl : j < l) : PMF (Fin n × Fin n) :=
  PMF.ofFintype
    (fun z : Fin n × Fin n ↦ ENNReal.ofReal (localOptMove (toRealMatrix P) i k j l z.1 z.2))
    (by
      have hnn := localOptMove_nonneg (toRealMatrix_nonneg P) i k j l
      rw [Fintype.sum_prod_type]
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ hnn _ c),
        localOptMove_row_sum (toRealMatrix P) hik hjl]
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
        toRealMatrix_nonneg P r c, toRealMatrix_sum P, ENNReal.ofReal_one])

/-- Pointwise evaluation of `localOptMovePMF`. -/
@[simp]
theorem localOptMovePMF_apply {n : ℕ} (P : PMF (Fin n × Fin n)) (i k j l : Fin n)
    (hik : i < k) (hjl : j < l) (z : Fin n × Fin n) :
    localOptMovePMF P i k j l hik hjl z =
      ENNReal.ofReal (localOptMove (toRealMatrix P) i k j l z.1 z.2) := rfl

/-- Real matrix of `localOptMovePMF P i k j l hik hjl` coincides with
`localOptMove (toRealMatrix P) i k j l`. -/
@[simp]
theorem toRealMatrix_localOptMovePMF {n : ℕ} (P : PMF (Fin n × Fin n)) (i k j l : Fin n)
    (hik : i < k) (hjl : j < l) :
    toRealMatrix (localOptMovePMF P i k j l hik hjl) =
      localOptMove (toRealMatrix P) i k j l := by
  ext r c
  rw [toRealMatrix_apply, localOptMovePMF_apply]
  exact ENNReal.toReal_ofReal (localOptMove_nonneg (toRealMatrix_nonneg P) i k j l r c)

/-- `localOptMovePMF` preserves the first marginal of `P`. -/
@[simp]
theorem map_fst_localOptMovePMF {n : ℕ} (P : PMF (Fin n × Fin n)) (i k j l : Fin n)
    (hik : i < k) (hjl : j < l) :
    (localOptMovePMF P i k j l hik hjl).map Prod.fst = P.map Prod.fst := by
  let Q := localOptMovePMF P i k j l hik hjl
  rw [Q.map_fst_eq_iff_fintype (P.map Prod.fst)]
  intro r
  rw [← (P.map_fst_eq_iff_fintype (P.map Prod.fst)).1 rfl r]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.mpr fun c _ ↦ Q.apply_ne_top (r, c))
    (ENNReal.sum_ne_top.mpr fun c _ ↦ P.apply_ne_top (r, c))).1 ?_
  rw [ENNReal.toReal_sum fun c _ ↦ Q.apply_ne_top (r, c),
    ENNReal.toReal_sum fun c _ ↦ P.apply_ne_top (r, c)]
  simp_rw [← toRealMatrix_apply, show toRealMatrix Q = localOptMove (toRealMatrix P) i k j l
    from toRealMatrix_localOptMovePMF P i k j l hik hjl]
  exact localOptMove_row_sum (toRealMatrix P) hik hjl r

/-- `localOptMovePMF` preserves the second marginal of `P`. -/
@[simp]
theorem map_snd_localOptMovePMF {n : ℕ} (P : PMF (Fin n × Fin n)) (i k j l : Fin n)
    (hik : i < k) (hjl : j < l) :
    (localOptMovePMF P i k j l hik hjl).map Prod.snd = P.map Prod.snd := by
  let Q := localOptMovePMF P i k j l hik hjl
  rw [Q.map_snd_eq_iff_fintype (P.map Prod.snd)]
  intro c
  rw [← (P.map_snd_eq_iff_fintype (P.map Prod.snd)).1 rfl c]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.mpr fun r _ ↦ Q.apply_ne_top (r, c))
    (ENNReal.sum_ne_top.mpr fun r _ ↦ P.apply_ne_top (r, c))).1 ?_
  rw [ENNReal.toReal_sum fun r _ ↦ Q.apply_ne_top (r, c),
    ENNReal.toReal_sum fun r _ ↦ P.apply_ne_top (r, c)]
  simp_rw [← toRealMatrix_apply, show toRealMatrix Q = localOptMove (toRealMatrix P) i k j l
    from toRealMatrix_localOptMovePMF P i k j l hik hjl]
  exact localOptMove_col_sum (toRealMatrix P) hik hjl c

/-- `localOptMovePMF` preserves membership in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem mem_isoentropyCouplingSet_localOptMovePMF {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q)
    (i k j l : Fin n) (hik : i < k) (hjl : j < l) :
    localOptMovePMF P i k j l hik hjl ∈ IsoentropyCouplingSet p q := by
  rw [mem_isoentropyCouplingSet_iff] at hP ⊢
  simpa only [map_fst_localOptMovePMF, map_snd_localOptMovePMF] using hP

/-- Submatrix local optimization theorem: replacing a $2 \times 2$ submatrix satisfying diagonal
dominance or marginal ordering by its `localOpt2x2` image preserves $\mathcal{C}_e(\mathbf{p},
\mathbf{q})$ and does not increase joint Shannon entropy. -/
theorem entropy_localOptMovePMF_le {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q)
    (i k j l : Fin n) (hik : i < k) (hjl : j < l)
    (hcond : IsDiagDom2x2 (submatrix2x2 (toRealMatrix P) i k j l) ∨
      IsMarginalOrdered2x2 (submatrix2x2 (toRealMatrix P) i k j l)) :
    localOptMovePMF P i k j l hik hjl ∈ IsoentropyCouplingSet p q ∧
      InformationTheory.pmfShannonEntropyReal (localOptMovePMF P i k j l hik hjl) ≤
        InformationTheory.pmfShannonEntropyReal P := by
  refine ⟨mem_isoentropyCouplingSet_localOptMovePMF hP i k j l hik hjl, ?_⟩
  rw [← matrixEntropy_toRealMatrix, ← matrixEntropy_toRealMatrix, toRealMatrix_localOptMovePMF]
  rcases hcond with hdom | hord
  · exact matrixEntropy_localOptMove_le_of_diagDom (toRealMatrix_nonneg P) hik hjl hdom
  · exact matrixEntropy_localOptMove_le_of_marginalOrdered (toRealMatrix_nonneg P) hik hjl hord

/-- Strict entropy decrease under `localOptMovePMF` for diagonally dominant submatrices with
strictly positive off-diagonal entries. -/
theorem entropy_localOptMovePMF_lt {n : ℕ} {P : PMF (Fin n × Fin n)}
    (i k j l : Fin n) (hik : i < k) (hjl : j < l)
    (hdom : IsDiagDom2x2 (submatrix2x2 (toRealMatrix P) i k j l))
    (hb : 0 < min ((P (i, l)).toReal) ((P (k, j)).toReal)) :
    InformationTheory.pmfShannonEntropyReal (localOptMovePMF P i k j l hik hjl) <
      InformationTheory.pmfShannonEntropyReal P := by
  rw [← matrixEntropy_toRealMatrix, ← matrixEntropy_toRealMatrix, toRealMatrix_localOptMovePMF]
  exact matrixEntropy_localOptMove_lt_of_diagDom (toRealMatrix_nonneg P) hik hjl hdom hb

end SubmatrixLocalOptimization

section TwoStateExactSolution

private lemma add_ofReal_sub_eq (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hab : a ≤ b) :
    a + ENNReal.ofReal (b.toReal - a.toReal) = b := by
  have hsub : 0 ≤ b.toReal - a.toReal := sub_nonneg.mpr (ENNReal.toReal_mono hb hab)
  have h : ENNReal.ofReal a.toReal + ENNReal.ofReal (b.toReal - a.toReal) =
      ENNReal.ofReal b.toReal := by
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hsub, add_sub_cancel]
  simpa [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb] using h

/-- Explicit order-preserving coupling $\hat{P}$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ for
distributions $\mathbf{p}, \mathbf{q}$ on $\mathrm{Fin}\,2$ with $q_0 \le p_0$:
$\hat{P}(0,0) = q_0$, $\hat{P}(0,1) = p_0 - q_0$, $\hat{P}(1,0) = 0$, $\hat{P}(1,1) = p_1$. -/
@[expose, nolint defsWithUnderscore]
def optimalCoupling2x2 (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun z : Fin 2 × Fin 2 ↦ match z.1, z.2 with
      | 0, 0 => q 0
      | 0, 1 => ENNReal.ofReal ((p 0).toReal - (q 0).toReal)
      | 1, 0 => 0
      | 1, 1 => p 1)
    (by
      have hsub : 0 ≤ (p 0).toReal - (q 0).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top 0) hpq)
      have h01 : q 0 + ENNReal.ofReal ((p 0).toReal - (q 0).toReal) = p 0 := by
        have h : ENNReal.ofReal (q 0).toReal + ENNReal.ofReal ((p 0).toReal - (q 0).toReal) =
            ENNReal.ofReal (p 0).toReal := by
          rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hsub, add_sub_cancel]
        simpa [ENNReal.ofReal_toReal (q.apply_ne_top 0),
          ENNReal.ofReal_toReal (p.apply_ne_top 0)] using h
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      rw [h01, zero_add]
      simpa only [tsum_fintype, Fin.sum_univ_two] using p.tsum_coe)

/-- Entry `(0, 0)` of `optimalCoupling2x2 p q hpq`. -/
@[simp]
theorem optimalCoupling2x2_zero_zero (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq (0, 0) = q 0 := rfl

/-- Entry `(0, 1)` of `optimalCoupling2x2 p q hpq`. -/
@[simp]
theorem optimalCoupling2x2_zero_one (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq (0, 1) =
      ENNReal.ofReal ((p 0).toReal - (q 0).toReal) := rfl

/-- Entry `(1, 0)` of `optimalCoupling2x2 p q hpq`. -/
@[simp]
theorem optimalCoupling2x2_one_zero (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq (1, 0) = 0 := rfl

/-- Entry `(1, 1)` of `optimalCoupling2x2 p q hpq`. -/
@[simp]
theorem optimalCoupling2x2_one_one (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq (1, 1) = p 1 := rfl

private lemma pmf_fin2_one_toReal (p : PMF (Fin 2)) :
    (p 1).toReal = 1 - (p 0).toReal := by
  have h := p.sum_toReal_eq_one
  rw [Fin.sum_univ_two] at h
  linarith

/-- First marginal of `optimalCoupling2x2 p q hpq` is `p`. -/
@[simp]
theorem map_fst_optimalCoupling2x2 (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    (optimalCoupling2x2 p q hpq).map Prod.fst = p := by
  rw [(optimalCoupling2x2 p q hpq).map_fst_eq_iff_fintype p]
  intro i
  fin_cases i <;> dsimp <;> rw [Fin.sum_univ_two]
  · exact add_ofReal_sub_eq (q 0) (p 0) (q.apply_ne_top 0) (p.apply_ne_top 0) hpq
  · simp

/-- Second marginal of `optimalCoupling2x2 p q hpq` is `q`. -/
@[simp]
theorem map_snd_optimalCoupling2x2 (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    (optimalCoupling2x2 p q hpq).map Prod.snd = q := by
  rw [(optimalCoupling2x2 p q hpq).map_snd_eq_iff_fintype q]
  intro j
  fin_cases j <;> dsimp <;> rw [Fin.sum_univ_two]
  · simp
  · have hsub : 0 ≤ (p 0).toReal - (q 0).toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top 0) hpq)
    have hreal : ((p 0).toReal - (q 0).toReal) + (p 1).toReal = (q 1).toReal := by
      rw [pmf_fin2_one_toReal p, pmf_fin2_one_toReal q]
      ring
    rw [optimalCoupling2x2_zero_one, optimalCoupling2x2_one_one,
      ← ENNReal.ofReal_toReal (p.apply_ne_top 1),
      ← ENNReal.ofReal_add hsub ENNReal.toReal_nonneg,
      hreal, ENNReal.ofReal_toReal (q.apply_ne_top 1)]

/-- `optimalCoupling2x2 p q hpq` lies in $\mathcal{C}(\mathbf{p}, \mathbf{q})$. -/
theorem optimalCoupling2x2_mem_couplingSet (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq ∈ CouplingSet p q :=
  (mem_couplingSet_iff p q _).2
    ⟨map_fst_optimalCoupling2x2 p q hpq, map_snd_optimalCoupling2x2 p q hpq⟩

/-- `optimalCoupling2x2 p q hpq` lies in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem optimalCoupling2x2_mem_isoentropy (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq ∈ IsoentropyCouplingSet p q :=
  couplingSet_subset_isoentropyCouplingSet p q (optimalCoupling2x2_mem_couplingSet p q hpq)

/-- `optimalCoupling2x2 p q hpq` is order-preserving, hence lies in
$\mathcal{O}(\mathbf{p}, \mathbf{q})$. -/
theorem optimalCoupling2x2_mem_orderPreserving (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    optimalCoupling2x2 p q hpq ∈ OrderPreservingCouplingSet p q := by
  refine (mem_orderPreservingCouplingSet_iff p q _).2
    ⟨optimalCoupling2x2_mem_isoentropy p q hpq, (isOrderPreserving_iff _).2 fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Closed-form joint Shannon entropy of `optimalCoupling2x2 p q hpq`. -/
theorem entropy_optimalCoupling2x2 (p q : PMF (Fin 2)) (hpq : q 0 ≤ p 0) :
    InformationTheory.pmfShannonEntropyReal (optimalCoupling2x2 p q hpq) =
      -((q 0).toReal * Real.log (q 0).toReal +
        (1 - (p 0).toReal) * Real.log (1 - (p 0).toReal) +
        ((p 0).toReal - (q 0).toReal) * Real.log ((p 0).toReal - (q 0).toReal)) := by
  have hsub : 0 ≤ (p 0).toReal - (q 0).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top 0) hpq)
  rw [← matrixEntropy_toRealMatrix, matrixEntropy_def, matrixNegEntropy_def]
  simp only [Fin.sum_univ_two, toRealMatrix_apply, optimalCoupling2x2_zero_zero,
    optimalCoupling2x2_zero_one, optimalCoupling2x2_one_zero, optimalCoupling2x2_one_one,
    ENNReal.toReal_zero, zero_mul, ENNReal.toReal_ofReal hsub, pmf_fin2_one_toReal p]
  ring

/-- `optimalCoupling2x2 p q hpq` achieves the minimum joint Shannon entropy among all
couplings in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ when $\mathbf{p}, \mathbf{q} \in
\bar{\mathcal{P}}_2$. -/
theorem entropy_optimalCoupling2x2_le (p q : PMF (Fin 2)) (hp : IsIsoentropy p)
    (hq : IsIsoentropy q) (hpq : q 0 ≤ p 0)
    {P : PMF (Fin 2 × Fin 2)} (hP : P ∈ IsoentropyCouplingSet p q) :
    InformationTheory.pmfShannonEntropyReal (optimalCoupling2x2 p q hpq) ≤
      InformationTheory.pmfShannonEntropyReal P := by
  obtain ⟨σ, τ, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q P).1 hP
  let Q : PMF (Fin 2 × Fin 2) := P.map (Prod.map σ τ)
  have hQfst : Q.map Prod.fst = p := by
    rw [PMF.map_comp, show Prod.fst ∘ Prod.map σ τ = σ ∘ Prod.fst from rfl, ← PMF.map_comp,
      hfst, permDist_def, PMF.map_comp]
    simp [PMF.map_id]
  have hQsnd : Q.map Prod.snd = q := by
    rw [PMF.map_comp, show Prod.snd ∘ Prod.map σ τ = τ ∘ Prod.snd from rfl, ← PMF.map_comp,
      hsnd, permDist_def, PMF.map_comp]
    simp [PMF.map_id]
  have hQP : MatrixPermEquiv Q P := by
    refine (matrixPermEquiv_iff_exists_perm Q P).2 ⟨σ.symm, τ.symm, fun i j ↦ ?_⟩
    rw [PMF.map_apply, tsum_eq_single (σ.symm i, τ.symm j)]
    · simp
    · rintro ⟨x, y⟩ hxy
      have hne : (i, j) ≠ (σ x, τ y) := fun hEq ↦ hxy <| by
        rcases Prod.ext_iff.1 hEq with ⟨rfl, rfl⟩
        simp
      simp [hne]
  let M := toRealMatrix Q
  have hrowM : ∀ i : Fin 2, ∑ j : Fin 2, M i j = (p i).toReal := fun i ↦ by
    have hreal := congrArg ENNReal.toReal ((Q.map_fst_eq_iff_fintype p).1 hQfst i)
    rw [ENNReal.toReal_sum fun j _ ↦ Q.apply_ne_top (i, j)] at hreal
    simpa [M, toRealMatrix_apply] using hreal
  have hcolM : ∀ j : Fin 2, ∑ i : Fin 2, M i j = (q j).toReal := fun j ↦ by
    have hreal := congrArg ENNReal.toReal ((Q.map_snd_eq_iff_fintype q).1 hQsnd j)
    rw [ENNReal.toReal_sum fun i _ ↦ Q.apply_ne_top (i, j)] at hreal
    simpa [M, toRealMatrix_apply] using hreal
  have hr0 := hrowM 0; have hr1 := hrowM 1; have hc0 := hcolM 0; have hc1 := hcolM 1
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0 hc1
  have hp01 : (p 1).toReal ≤ (p 0).toReal :=
    (isIsoentropy_iff_toReal p).1 hp (by decide : (0 : Fin 2) ≤ 1)
  have hq01 : (q 1).toReal ≤ (q 0).toReal :=
    (isIsoentropy_iff_toReal q).1 hq (by decide : (0 : Fin 2) ≤ 1)
  have hqp0 : (q 0).toReal ≤ (p 0).toReal := ENNReal.toReal_mono (p.apply_ne_top 0) hpq
  have hord : IsMarginalOrdered2x2 M :=
    (IsMarginalOrdered2x2_iff M).2 ⟨by linarith, by linarith, by linarith⟩
  have hsub : 0 ≤ (p 0).toReal - (q 0).toReal := sub_nonneg.mpr hqp0
  have hopt_eq : localOpt2x2 M = toRealMatrix (optimalCoupling2x2 p q hpq) := by
    have h10 : localOpt2x2 M 1 0 = 0 := localOpt2x2_one_zero_eq_zero_of_marginalOrdered hord
    have hlr0 := localOpt2x2_row_sum M 0; have hlr1 := localOpt2x2_row_sum M 1
    have hlc0 := localOpt2x2_col_sum M 0
    simp only [Fin.sum_univ_two] at hlr0 hlr1 hlc0
    ext i j
    fin_cases i <;> fin_cases j
    · change localOpt2x2 M 0 0 = toRealMatrix (optimalCoupling2x2 p q hpq) 0 0
      simp only [toRealMatrix_apply, optimalCoupling2x2_zero_zero]; linarith
    · change localOpt2x2 M 0 1 = toRealMatrix (optimalCoupling2x2 p q hpq) 0 1
      simp only [toRealMatrix_apply, optimalCoupling2x2_zero_one, ENNReal.toReal_ofReal hsub]
      linarith
    · change localOpt2x2 M 1 0 = toRealMatrix (optimalCoupling2x2 p q hpq) 1 0
      simp [h10]
    · change localOpt2x2 M 1 1 = toRealMatrix (optimalCoupling2x2 p q hpq) 1 1
      simp only [toRealMatrix_apply, optimalCoupling2x2_one_one]; linarith
  have hle := entropy_localOpt2x2_le_of_marginalOrdered (toRealMatrix_nonneg Q) hord
  rw [hopt_eq, matrixEntropy_toRealMatrix, matrixEntropy_toRealMatrix,
    entropy_eq_of_matrixPermEquiv hQP] at hle
  exact hle

/-- Exact minimum joint entropy for $n = 2$: `optimalCoupling2x2 p q hpq` attains
the infimum of joint Shannon entropy over $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem sInf_entropy_isoentropyCouplingSet_two (p q : PMF (Fin 2)) (hp : IsIsoentropy p)
    (hq : IsIsoentropy q) (hpq : q 0 ≤ p 0) :
    InformationTheory.pmfShannonEntropyReal (optimalCoupling2x2 p q hpq) =
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) := by
  have hmem : InformationTheory.pmfShannonEntropyReal (optimalCoupling2x2 p q hpq) ∈
      InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q :=
    ⟨optimalCoupling2x2 p q hpq, optimalCoupling2x2_mem_isoentropy p q hpq, rfl⟩
  have hbdd : BddBelow (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) :=
    ⟨_, fun _ ⟨_, hP, hEq⟩ ↦ hEq ▸ entropy_optimalCoupling2x2_le p q hp hq hpq hP⟩
  exact le_antisymm (le_csInf ⟨_, hmem⟩ fun _ ⟨_, hP, hEq⟩ ↦
    hEq ▸ entropy_optimalCoupling2x2_le p q hp hq hpq hP) (csInf_le hbdd hmem)

/-- Closed-form formula for the minimum joint Shannon entropy over
$\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ when $n = 2$ and $q_0 \le p_0$. -/
theorem sInf_entropy_isoentropyCouplingSet_two_eq (p q : PMF (Fin 2)) (hp : IsIsoentropy p)
    (hq : IsIsoentropy q) (hpq : q 0 ≤ p 0) :
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) =
      -((q 0).toReal * Real.log (q 0).toReal +
        (1 - (p 0).toReal) * Real.log (1 - (p 0).toReal) +
        ((p 0).toReal - (q 0).toReal) * Real.log ((p 0).toReal - (q 0).toReal)) := by
  rw [← sInf_entropy_isoentropyCouplingSet_two p q hp hq hpq, entropy_optimalCoupling2x2]

end TwoStateExactSolution

section OptTraceCalculus

/-- Sequence of elementary row/column swaps and diagonally dominant $2 \times 2$ local
optimization moves transforming an $n \times n$ real matrix `A` into `B`. -/
inductive OptTrace {n : ℕ} : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Type
  | nil {A : Matrix (Fin n) (Fin n) ℝ} : OptTrace A A
  | swapRow {A B : Matrix (Fin n) (Fin n) ℝ} (k l : Fin n)
      (t : OptTrace (swapMatrix k l * A) B) : OptTrace A B
  | swapCol {A B : Matrix (Fin n) (Fin n) ℝ} (k l : Fin n)
      (t : OptTrace (A * swapMatrix k l) B) : OptTrace A B
  | localOpt {A B : Matrix (Fin n) (Fin n) ℝ} (i k j l : Fin n)
      (hik : i < k) (hjl : j < l)
      (hdom : IsDiagDom2x2 (submatrix2x2 A i k j l))
      (t : OptTrace (localOptMove A i k j l) B) : OptTrace A B

namespace OptTrace

/-- Concatenation of two transformation traces. -/
@[expose, nolint defsWithUnderscore]
def trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ} :
    OptTrace A B → OptTrace B C → OptTrace A C
  | nil, t₂ => t₂
  | swapRow k l t₁, t₂ => swapRow k l (t₁.trans t₂)
  | swapCol k l t₁, t₂ => swapCol k l (t₁.trans t₂)
  | localOpt i k j l hik hjl hdom t₁, t₂ => localOpt i k j l hik hjl hdom (t₁.trans t₂)

/-- Transport an `OptTrace` along endpoint matrix equalities. -/
@[expose, nolint defsWithUnderscore]
def cast {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (t : OptTrace A₁ B₁) : OptTrace A₂ B₂ :=
  hA ▸ hB ▸ t

/-- Entrywise nonnegativity is preserved along any `OptTrace`. -/
theorem nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) (hA : ∀ i j, 0 ≤ A i j) : ∀ i j, 0 ≤ B i j :=
  match t with
  | .nil => hA
  | .swapRow k l t' => t'.nonneg fun i j ↦ by rw [swapMatrix_mul_apply]; exact hA _ _
  | .swapCol k l t' => t'.nonneg fun i j ↦ by rw [mul_swapMatrix_apply]; exact hA _ _
  | .localOpt i k j l _ _ _ t' => t'.nonneg (localOptMove_nonneg hA i k j l)

private lemma matrixEntropy_swapMatrix_mul {n : ℕ} (k l : Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntropy (swapMatrix k l * A) = matrixEntropy A := by
  have hsub : swapMatrix k l * A = A.submatrix (Equiv.swap k l) (Equiv.refl (Fin n)) := by
    ext i j; simp
  rw [hsub, matrixEntropy_submatrix_perm]

private lemma matrixEntropy_mul_swapMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k l : Fin n) :
    matrixEntropy (A * swapMatrix k l) = matrixEntropy A := by
  have hsub : A * swapMatrix k l = A.submatrix (Equiv.refl (Fin n)) (Equiv.swap k l) := by
    ext i j; simp
  rw [hsub, matrixEntropy_submatrix_perm]

/-- Matrix entropy is nonincreasing along any `OptTrace` starting from a nonnegative matrix. -/
theorem entropy_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) (hA : ∀ i j, 0 ≤ A i j) :
    matrixEntropy B ≤ matrixEntropy A :=
  match t with
  | .nil => le_rfl
  | .swapRow k l t' =>
    (t'.entropy_le fun i j ↦ by rw [swapMatrix_mul_apply]; exact hA _ _).trans_eq
      (matrixEntropy_swapMatrix_mul k l _)
  | .swapCol k l t' =>
    (t'.entropy_le fun i j ↦ by rw [mul_swapMatrix_apply]; exact hA _ _).trans_eq
      (matrixEntropy_mul_swapMatrix _ k l)
  | .localOpt i k j l hik hjl hdom t' =>
    (t'.entropy_le (localOptMove_nonneg hA i k j l)).trans
      (matrixEntropy_localOptMove_le_of_diagDom hA hik hjl hdom)

/-- Predicate indicating that a trace contains at least one concrete local optimization step with
nonzero off-diagonal minimum. -/
@[expose, nolint defsWithUnderscore]
def hasStrictStep {n : ℕ} : {A B : Matrix (Fin n) (Fin n) ℝ} → OptTrace A B → Prop
  | _, _, nil => False
  | _, _, swapRow _ _ t => t.hasStrictStep
  | _, _, swapCol _ _ t => t.hasStrictStep
  | A, _, localOpt i k j l _ _ _ t => min (A i l) (A k j) ≠ 0 ∨ t.hasStrictStep

/-- `OptTrace.cast` preserves `hasStrictStep`. -/
@[simp]
theorem hasStrictStep_cast {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (t : OptTrace A₁ B₁) :
    (t.cast hA hB).hasStrictStep ↔ t.hasStrictStep := by
  subst hA hB; rfl

/-- Strict matrix entropy decrease along any `OptTrace` with `hasStrictStep`. -/
theorem entropy_lt_of_hasStrictStep {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) (hA : ∀ i j, 0 ≤ A i j) (ht : t.hasStrictStep) :
    matrixEntropy B < matrixEntropy A :=
  match t with
  | .nil => False.elim ht
  | .swapRow k l t' =>
    (t'.entropy_lt_of_hasStrictStep (fun i j ↦ by rw [swapMatrix_mul_apply]; exact hA _ _)
      ht).trans_eq (matrixEntropy_swapMatrix_mul k l _)
  | .swapCol k l t' =>
    (t'.entropy_lt_of_hasStrictStep (fun i j ↦ by rw [mul_swapMatrix_apply]; exact hA _ _)
      ht).trans_eq (matrixEntropy_mul_swapMatrix _ k l)
  | .localOpt i k j l hik hjl hdom t' =>
    have hA' := localOptMove_nonneg hA i k j l
    match ht with
    | Or.inl hne =>
      have hbpos : 0 < min (A i l) (A k j) :=
        lt_of_le_of_ne (le_min (hA i l) (hA k j)) hne.symm
      (t'.entropy_le hA').trans_lt
        (matrixEntropy_localOptMove_lt_of_diagDom hA hik hjl hdom hbpos)
    | Or.inr ht' =>
      (t'.entropy_lt_of_hasStrictStep hA' ht').trans_le
        (matrixEntropy_localOptMove_le_of_diagDom hA hik hjl hdom)

/-- If an `OptTrace` has no strict step, `B` is obtained from `A` by permuting rows and
columns. -/
theorem permEquiv_of_not_hasStrictStep {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) (ht : ¬ t.hasStrictStep) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ i j, B i j = A (σ i) (τ j) :=
  match t with
  | .nil => ⟨1, 1, fun _ _ ↦ rfl⟩
  | .swapRow k l t' =>
    let ⟨σ, τ, h⟩ := t'.permEquiv_of_not_hasStrictStep ht
    ⟨Equiv.swap k l * σ, τ, fun i j ↦ by simpa using h i j⟩
  | .swapCol k l t' =>
    let ⟨σ, τ, h⟩ := t'.permEquiv_of_not_hasStrictStep ht
    ⟨σ, Equiv.swap k l * τ, fun i j ↦ by simpa using h i j⟩
  | .localOpt i k j l _ _ _ t' =>
    have ht' := not_or.1 ht
    let ⟨σ, τ, h⟩ := t'.permEquiv_of_not_hasStrictStep ht'.2
    ⟨σ, τ, fun r c ↦ by
      rw [h r c, localOptMove_eq_self_of_min_eq_zero A i k j l (not_not.1 ht'.1)]⟩

/-- For any nonnegative matrix `A` and `t : OptTrace A B`, entropy equality holds if and only
if `¬ t.hasStrictStep`. -/
theorem entropy_eq_iff_not_hasStrictStep {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) (hA : ∀ i j, 0 ≤ A i j) :
    matrixEntropy B = matrixEntropy A ↔ ¬ t.hasStrictStep := by
  constructor
  · intro heq hstrict
    exact (t.entropy_lt_of_hasStrictStep hA hstrict).ne heq
  · intro hnstrict
    obtain ⟨σ, τ, h⟩ := t.permEquiv_of_not_hasStrictStep hnstrict
    rw [show B = A.submatrix σ τ from Matrix.ext h, matrixEntropy_submatrix_perm]

/-- Any `OptTrace A B` preserves row and column marginals up to permutations $\sigma, \tau$. -/
theorem exists_perm_marginals {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) :
    ∃ σ τ : Equiv.Perm (Fin n),
      (∀ i, ∑ j, B i j = ∑ j, A (σ i) j) ∧ (∀ j, ∑ i, B i j = ∑ i, A i (τ j)) :=
  match t with
  | .nil => ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | .swapRow k l t' =>
    let ⟨σ, τ, hr, hc⟩ := t'.exists_perm_marginals
    ⟨Equiv.swap k l * σ, τ, fun i ↦ by simpa using hr i, fun j ↦ by
      rw [hc j]
      simpa [swapMatrix_mul_apply] using
        Fintype.sum_equiv (Equiv.swap k l) (fun i ↦ A (Equiv.swap k l i) (τ j))
          (fun i ↦ A i (τ j)) fun _ ↦ rfl⟩
  | .swapCol k l t' =>
    let ⟨σ, τ, hr, hc⟩ := t'.exists_perm_marginals
    ⟨σ, Equiv.swap k l * τ, fun i ↦ by
      rw [hr i]
      simpa [mul_swapMatrix_apply] using
        Fintype.sum_equiv (Equiv.swap k l) (fun j ↦ A (σ i) (Equiv.swap k l j))
          (fun j ↦ A (σ i) j) fun _ ↦ rfl,
      fun j ↦ by simpa using hc j⟩
  | .localOpt i k j l hik hjl _ t' =>
    let ⟨σ, τ, hr, hc⟩ := t'.exists_perm_marginals
    ⟨σ, τ, fun r ↦ (hr r).trans (localOptMove_row_sum _ hik hjl (σ r)),
      fun c ↦ (hc c).trans (localOptMove_col_sum _ hik hjl (τ c))⟩

/-- Number of `localOpt` moves in an `OptTrace`. -/
@[expose, nolint defsWithUnderscore]
def localOptCount {n : ℕ} : {A B : Matrix (Fin n) (Fin n) ℝ} → OptTrace A B → ℕ
  | _, _, nil => 0
  | _, _, swapRow _ _ t => t.localOptCount
  | _, _, swapCol _ _ t => t.localOptCount
  | _, _, localOpt _ _ _ _ _ _ _ t => t.localOptCount + 1

/-- `OptTrace.cast` preserves `localOptCount`. -/
@[simp]
theorem localOptCount_cast {n : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (t : OptTrace A₁ B₁) :
    (t.cast hA hB).localOptCount = t.localOptCount := by
  subst hA hB; rfl

/-- `localOptCount` is additive under trace concatenation. -/
@[simp]
theorem localOptCount_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (t₁ : OptTrace A B) (t₂ : OptTrace B C) :
    (t₁.trans t₂).localOptCount = t₁.localOptCount + t₂.localOptCount :=
  match A, B, t₁ with
  | _, _, .nil => (Nat.zero_add _).symm
  | _, _, .swapRow _ _ t₁' => t₁'.localOptCount_trans t₂
  | _, _, .swapCol _ _ t₁' => t₁'.localOptCount_trans t₂
  | _, _, .localOpt _ _ _ _ _ _ _ t₁' => by
    simp [trans, localOptCount, t₁'.localOptCount_trans t₂]; omega

end OptTrace

/-- Transpose followed by reversing both row and column order on $\mathrm{Fin}\,n$:
`(transposeRevMatrix M) i j = M (Fin.rev j) (Fin.rev i)`. -/
@[expose, nolint defsWithUnderscore]
def transposeRevMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M (Fin.rev j) (Fin.rev i)

/-- Entrywise evaluation of `transposeRevMatrix`. -/
@[simp]
theorem transposeRevMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    transposeRevMatrix M i j = M (Fin.rev j) (Fin.rev i) := rfl

/-- `transposeRevMatrix` is an involution. -/
@[simp]
theorem transposeRevMatrix_invol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    transposeRevMatrix (transposeRevMatrix M) = M := by
  ext i j; simp

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- `transposeRevMatrix` preserves matrix entropy. -/
@[simp]
theorem matrixEntropy_transposeRevMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntropy (transposeRevMatrix M) = matrixEntropy M := by
  have h : transposeRevMatrix M = Mᵀ.submatrix (revPerm n) (revPerm n) := rfl
  rw [h, matrixEntropy_submatrix_perm, matrixEntropy_transpose]

private lemma fin_rev_lt_rev {n : ℕ} {a b : Fin n} (hab : a < b) :
    Fin.rev b < Fin.rev a := by
  rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega

private lemma fin_rev_ne_iff {n : ℕ} (a b : Fin n) :
    Fin.rev a ≠ b ↔ a ≠ Fin.rev b :=
  ⟨fun h hab ↦ h (by rw [hab, Fin.rev_rev]), fun h hab ↦ h (by rw [← hab, Fin.rev_rev])⟩

private lemma fin_rev_swap {n : ℕ} (k l x : Fin n) :
    Fin.rev (Equiv.swap (Fin.rev k) (Fin.rev l) x) = Equiv.swap k l (Fin.rev x) := by
  rcases eq_or_ne x (Fin.rev k) with rfl | hxk
  · simp
  · rcases eq_or_ne x (Fin.rev l) with rfl | hxl
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne hxk hxl,
        Equiv.swap_apply_of_ne_of_ne ((fin_rev_ne_iff x k).2 hxk) ((fin_rev_ne_iff x l).2 hxl)]

private lemma transposeRevMatrix_swapMatrix_mul {n : ℕ} (k l : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    transposeRevMatrix (swapMatrix k l * M) =
      transposeRevMatrix M * swapMatrix (Fin.rev k) (Fin.rev l) := by
  ext i j; simp [fin_rev_swap]

private lemma transposeRevMatrix_mul_swapMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (k l : Fin n) :
    transposeRevMatrix (M * swapMatrix k l) =
      swapMatrix (Fin.rev k) (Fin.rev l) * transposeRevMatrix M := by
  ext i j; simp [fin_rev_swap]

private lemma isDiagDom2x2_transposeRev {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {i k j l : Fin n} (hdom : IsDiagDom2x2 (submatrix2x2 M i k j l)) :
    IsDiagDom2x2
      (submatrix2x2 (transposeRevMatrix M) (Fin.rev l) (Fin.rev j) (Fin.rev k) (Fin.rev i)) := by
  rw [IsDiagDom2x2_iff] at hdom ⊢
  simp only [submatrix2x2_zero_zero, submatrix2x2_zero_one, submatrix2x2_one_zero,
    submatrix2x2_one_one, transposeRevMatrix_apply, Fin.rev_rev] at hdom ⊢
  simpa only [max_comm (M k l) (M i j)] using hdom

private lemma transposeRevMatrix_localOptMove {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i k j l : Fin n} (hik : i < k) (hjl : j < l) :
    transposeRevMatrix (localOptMove M i k j l) =
      localOptMove (transposeRevMatrix M) (Fin.rev l) (Fin.rev j) (Fin.rev k) (Fin.rev i) := by
  have hik' : Fin.rev k < Fin.rev i := fin_rev_lt_rev hik
  have hjl' : Fin.rev l < Fin.rev j := fin_rev_lt_rev hjl
  ext r c
  rw [transposeRevMatrix_apply]
  by_cases hrl : r = Fin.rev l <;> by_cases hrj : r = Fin.rev j
  · exact absurd (hrl.symm.trans hrj) hjl'.ne
  · by_cases hck : c = Fin.rev k <;> by_cases hci : c = Fin.rev i
    · exact absurd (hck.symm.trans hci) hik'.ne
    · subst hrl hck; simp [localOptMove_apply_fst_fst, localOptMove_apply_snd_snd M hik hjl]
    · subst hrl hci; simp [localOptMove_apply_fst_snd (transposeRevMatrix M) hik',
        localOptMove_apply_fst_snd M hjl]
    · simp [localOptMove_apply_of_ne, hck, hci,
        (fin_rev_ne_iff c i).2 hci, (fin_rev_ne_iff c k).2 hck]
  · by_cases hck : c = Fin.rev k <;> by_cases hci : c = Fin.rev i
    · exact absurd (hck.symm.trans hci) hik'.ne
    · subst hrj hck; simp [localOptMove_apply_snd_fst (transposeRevMatrix M) hjl',
        localOptMove_apply_snd_fst M hik]
    · subst hrj hci; simp [localOptMove_apply_snd_snd (transposeRevMatrix M) hjl' hik',
        localOptMove_apply_fst_fst]
    · simp [localOptMove_apply_of_ne, hck, hci,
        (fin_rev_ne_iff c i).2 hci, (fin_rev_ne_iff c k).2 hck]
  · simp [localOptMove_apply_of_ne, hrl, hrj,
      (fin_rev_ne_iff r j).2 hrj, (fin_rev_ne_iff r l).2 hrl]

/-- Dualize an `OptTrace A B` via matrix transposition and index reversal. -/
@[nolint defsWithUnderscore]
def OptTrace.transposeRev {n : ℕ} :
    {A B : Matrix (Fin n) (Fin n) ℝ} → OptTrace A B →
      OptTrace (transposeRevMatrix A) (transposeRevMatrix B)
  | _, _, .nil => .nil
  | A, _, .swapRow k l t =>
    OptTrace.swapCol (Fin.rev k) (Fin.rev l)
      (t.transposeRev.cast (transposeRevMatrix_swapMatrix_mul k l A) rfl)
  | A, _, .swapCol k l t =>
    OptTrace.swapRow (Fin.rev k) (Fin.rev l)
      (t.transposeRev.cast (transposeRevMatrix_mul_swapMatrix A k l) rfl)
  | A, _, .localOpt i k j l hik hjl hdom t =>
    OptTrace.localOpt (Fin.rev l) (Fin.rev j) (Fin.rev k) (Fin.rev i)
      (fin_rev_lt_rev hjl) (fin_rev_lt_rev hik) (isDiagDom2x2_transposeRev hdom)
      (t.transposeRev.cast (transposeRevMatrix_localOptMove A hik hjl) rfl)

/-- `OptTrace.transposeRev` preserves `localOptCount`. -/
@[simp]
theorem OptTrace.localOptCount_transposeRev {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) : t.transposeRev.localOptCount = t.localOptCount :=
  match t with
  | .nil => rfl
  | .swapRow _ _ t' => by simp [OptTrace.transposeRev, OptTrace.localOptCount,
      t'.localOptCount_transposeRev]
  | .swapCol _ _ t' => by simp [OptTrace.transposeRev, OptTrace.localOptCount,
      t'.localOptCount_transposeRev]
  | .localOpt _ _ _ _ _ _ _ t' => by simp [OptTrace.transposeRev, OptTrace.localOptCount,
      t'.localOptCount_transposeRev]

/-- `OptTrace.transposeRev` preserves `hasStrictStep`. -/
@[simp]
theorem OptTrace.hasStrictStep_transposeRev {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace A B) : t.transposeRev.hasStrictStep ↔ t.hasStrictStep :=
  match t with
  | .nil => Iff.rfl
  | .swapRow _ _ t' => by simp [OptTrace.transposeRev, OptTrace.hasStrictStep,
      t'.hasStrictStep_transposeRev]
  | .swapCol _ _ t' => by simp [OptTrace.transposeRev, OptTrace.hasStrictStep,
      t'.hasStrictStep_transposeRev]
  | .localOpt _ _ _ _ _ _ _ t' => by simp [OptTrace.transposeRev, OptTrace.hasStrictStep,
      t'.hasStrictStep_transposeRev]

private lemma swap_apply_emb {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (k l x : Fin n) : Equiv.swap (f k) (f l) (f x) = f (Equiv.swap k l x) := by
  rcases eq_or_ne x k with rfl | hxk
  · simp
  · rcases eq_or_ne x l with rfl | hxl
    · simp
    · simp [Equiv.swap_apply_of_ne_of_ne (hf.ne hxk) (hf.ne hxl),
        Equiv.swap_apply_of_ne_of_ne hxk hxl]

private lemma submatrix_swapMatrix_mul {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin n) :
    (swapMatrix (f k) (f l) * A).submatrix f f = swapMatrix k l * A.submatrix f f := by
  ext i j; simp [swap_apply_emb hf]

private lemma submatrix_mul_swapMatrix {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (A : Matrix (Fin m) (Fin m) ℝ) (k l : Fin n) :
    (A * swapMatrix (f k) (f l)).submatrix f f = A.submatrix f f * swapMatrix k l := by
  ext i j; simp [swap_apply_emb hf]

private lemma submatrix_localOptMove {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (A : Matrix (Fin m) (Fin m) ℝ) (i k j l : Fin n) :
    (localOptMove A (f i) (f k) (f j) (f l)).submatrix f f =
      localOptMove (A.submatrix f f) i k j l := by
  ext r c
  simp only [Matrix.submatrix_apply, localOptMove_def, replaceSubmatrix2x2_apply, hf.eq_iff]
  rfl

private def embedOrderAux {n m : ℕ} (f : Fin n → Fin m) (hf_inj : Function.Injective f)
    (hf_mono : StrictMono f) (z₀ : Fin m) (hz₀ : ∀ i : Fin n, f i ≠ z₀)
    {M M' : Matrix (Fin n) (Fin n) ℝ} (t₀ : OptTrace M M') (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.submatrix f f = M) :
    Σ B : Matrix (Fin m) (Fin m) ℝ,
      { t : OptTrace A B //
        B.submatrix f f = M' ∧ B z₀ z₀ = A z₀ z₀ ∧
        ((∀ i : Fin n, A (f i) z₀ = 0) → ∀ i : Fin n, B (f i) z₀ = 0) ∧
        ((∀ j : Fin n, A z₀ (f j) = 0) → ∀ j : Fin n, B z₀ (f j) = 0) ∧
        t.localOptCount = t₀.localOptCount ∧ (t.hasStrictStep ↔ t₀.hasStrictStep) } :=
  match t₀ with
  | .nil => ⟨A, .nil, hA, rfl, id, id, rfl, Iff.rfl⟩
  | .swapRow k l t =>
    let ⟨B, t', hsub, hz, hcol, hrow, hcnt, hstr⟩ :=
      embedOrderAux f hf_inj hf_mono z₀ hz₀ t (swapMatrix (f k) (f l) * A)
        (by rw [submatrix_swapMatrix_mul hf_inj, hA])
    ⟨B, .swapRow (f k) (f l) t', hsub,
      by rw [swapMatrix_mul_apply, Equiv.swap_apply_of_ne_of_ne (hz₀ k).symm (hz₀ l).symm] at hz
         exact hz,
      fun h ↦ hcol fun r ↦ by rw [swapMatrix_mul_apply, swap_apply_emb hf_inj]; exact h _,
      fun h ↦ hrow fun c ↦ by
        rw [swapMatrix_mul_apply, Equiv.swap_apply_of_ne_of_ne (hz₀ k).symm (hz₀ l).symm]
        exact h c,
      hcnt, hstr⟩
  | .swapCol k l t =>
    let ⟨B, t', hsub, hz, hcol, hrow, hcnt, hstr⟩ :=
      embedOrderAux f hf_inj hf_mono z₀ hz₀ t (A * swapMatrix (f k) (f l))
        (by rw [submatrix_mul_swapMatrix hf_inj, hA])
    ⟨B, .swapCol (f k) (f l) t', hsub,
      by rw [mul_swapMatrix_apply, Equiv.swap_apply_of_ne_of_ne (hz₀ k).symm (hz₀ l).symm] at hz
         exact hz,
      fun h ↦ hcol fun r ↦ by
        rw [mul_swapMatrix_apply, Equiv.swap_apply_of_ne_of_ne (hz₀ k).symm (hz₀ l).symm]
        exact h r,
      fun h ↦ hrow fun c ↦ by rw [mul_swapMatrix_apply, swap_apply_emb hf_inj]; exact h _,
      hcnt, hstr⟩
  | .localOpt i k j l hik hjl hdom t =>
    have hdom' : IsDiagDom2x2 (submatrix2x2 A (f i) (f k) (f j) (f l)) :=
      (show submatrix2x2 A (f i) (f k) (f j) (f l) = submatrix2x2 M i k j l from
        by rw [← hA]; rfl) ▸ hdom
    let ⟨B, t', hsub, hz, hcol, hrow, hcnt, hstr⟩ :=
      embedOrderAux f hf_inj hf_mono z₀ hz₀ t (localOptMove A (f i) (f k) (f j) (f l))
        (by rw [submatrix_localOptMove hf_inj, hA])
    ⟨B, .localOpt (f i) (f k) (f j) (f l) (hf_mono hik) (hf_mono hjl) hdom' t', hsub,
      by rw [hz, localOptMove_apply_of_ne A (Or.inl ⟨(hz₀ i).symm, (hz₀ k).symm⟩)],
      fun h ↦ hcol fun q ↦ by
        rw [localOptMove_apply_of_ne A (Or.inr ⟨(hz₀ j).symm, (hz₀ l).symm⟩)]; exact h q,
      fun h ↦ hrow fun q ↦ by
        rw [localOptMove_apply_of_ne A (Or.inl ⟨(hz₀ i).symm, (hz₀ k).symm⟩)]; exact h q,
      congrArg (· + 1) hcnt,
      by have hmin : min (A (f i) (f l)) (A (f k) (f j)) = min (M i l) (M k j) := by
           rw [← hA]; rfl
         simp only [OptTrace.hasStrictStep, hmin, hstr]⟩

/-- Lift an `OptTrace` on the bottom-right $n \times n$ block `A.submatrix Fin.succ Fin.succ`
to an `OptTrace` on `(n + 1) \times (n + 1)` matrices, preserving row/column zero invariants. -/
@[nolint defsWithUnderscore]
def OptTrace.embedSucc {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {M' : Matrix (Fin n) (Fin n) ℝ} (t : OptTrace (A.submatrix Fin.succ Fin.succ) M') :
    Σ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      { t' : OptTrace A B //
        B.submatrix Fin.succ Fin.succ = M' ∧ B 0 0 = A 0 0 ∧
        ((∀ i : Fin n, A i.succ 0 = 0) → ∀ i : Fin n, B i.succ 0 = 0) ∧
        t'.localOptCount = t.localOptCount ∧ (t'.hasStrictStep ↔ t.hasStrictStep) } :=
  let r := embedOrderAux Fin.succ (Fin.succ_injective n)
    (fun _ _ h ↦ Fin.succ_lt_succ_iff.2 h) 0 (fun i ↦ Fin.succ_ne_zero i) t A rfl
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩

/-- Lift an `OptTrace` on the top-left $n \times n$ block `A.submatrix Fin.castSucc Fin.castSucc`
to an `OptTrace` on `(n + 1) \times (n + 1)` matrices, preserving last row/column invariants. -/
@[nolint defsWithUnderscore]
def OptTrace.embedCastSucc {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {M' : Matrix (Fin n) (Fin n) ℝ}
    (t : OptTrace (A.submatrix Fin.castSucc Fin.castSucc) M') :
    Σ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      { t' : OptTrace A B //
        B.submatrix Fin.castSucc Fin.castSucc = M' ∧
        B (Fin.last n) (Fin.last n) = A (Fin.last n) (Fin.last n) ∧
        ((∀ j : Fin n, A (Fin.last n) j.castSucc = 0) →
          ∀ j : Fin n, B (Fin.last n) j.castSucc = 0) ∧
        t'.localOptCount = t.localOptCount ∧ (t'.hasStrictStep ↔ t.hasStrictStep) } :=
  let r := embedOrderAux Fin.castSucc (Fin.castSucc_injective n)
    (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.2 h) (Fin.last n)
    (fun i ↦ Fin.castSucc_ne_last i) t A rfl
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩

end OptTraceCalculus

section Lemma4Reduction

private def posCol0 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase (0 : Fin n)).filter fun i ↦ 0 < A i 0

private def posRow0 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase (0 : Fin n)).filter fun j ↦ 0 < A 0 j

private lemma mem_posCol0 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    i ∈ posCol0 A ↔ (0 : Fin n) < i ∧ 0 < A i 0 := by
  classical
  simp [posCol0, Fin.pos_iff_ne_zero, and_comm]

private lemma mem_posRow0 {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    j ∈ posRow0 A ↔ (0 : Fin n) < j ∧ 0 < A 0 j := by
  classical
  simp [posRow0, Fin.pos_iff_ne_zero, and_comm]

private lemma card_erase_sub_le {α : Type*} {s t : Finset α} {x : α}
    (hst : s ⊆ t) (hx_t : x ∈ t) (hx_s : x ∉ s) : s.card ≤ t.card - 1 := by
  classical
  exact (Finset.card_le_card (Finset.subset_erase.2 ⟨hst, hx_s⟩)).trans_eq
    (Finset.card_erase_of_mem hx_t)

private lemma posCol0_card_le {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    (posCol0 A).card ≤ n - 1 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin])

private lemma posRow0_card_le {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    (posRow0 A).card ≤ n - 1 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin])

private lemma exists_posRow0_of_nonempty {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hsum : ∑ i, A i 0 ≤ ∑ j, A 0 j)
    (hI : (posCol0 A).Nonempty) : (posRow0 A).Nonempty := by
  by_contra hJ
  rw [Finset.not_nonempty_iff_eq_empty] at hJ
  have hrow_zero : ∀ j ∈ Finset.univ.erase (0 : Fin n), A 0 j = 0 := fun j hj ↦ by
    have hj0 : (0 : Fin n) < j := Fin.pos_iff_ne_zero.2 (Finset.mem_erase.1 hj).1
    have hnot : j ∉ posRow0 A := by rw [hJ]; exact Finset.notMem_empty j
    exact le_antisymm (not_lt.1 fun hlt ↦ hnot ((mem_posRow0 A j).2 ⟨hj0, hlt⟩)) (hA 0 j)
  have hrow_sum : ∑ j : Fin n, A 0 j = A 0 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A 0 j) (Finset.mem_univ 0),
      Finset.sum_eq_zero hrow_zero, add_zero]
  obtain ⟨i₀, hi₀⟩ := hI
  rw [mem_posCol0] at hi₀
  have hcol_gt : A 0 0 < ∑ i : Fin n, A i 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i 0) (Finset.mem_univ 0)]
    have hsingle : A i₀ 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin n), A i 0 :=
      Finset.single_le_sum (fun i _ ↦ hA i 0)
        (Finset.mem_erase.2 ⟨hi₀.1.ne', Finset.mem_univ i₀⟩)
    linarith [hi₀.2]
  rw [hrow_sum] at hsum
  exact not_lt_of_ge hsum hcol_gt

private def clearCol0Aux {n : ℕ} [NeZero n] :
    (k : ℕ) → (A : Matrix (Fin n) (Fin n) ℝ) →
    (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ A 0 0) → (∑ i, A i 0 ≤ ∑ j, A 0 j) →
    (posCol0 A).card + (posRow0 A).card ≤ k →
    Σ A' : Matrix (Fin n) (Fin n) ℝ,
      { t : OptTrace A A' //
        t.localOptCount ≤ k ∧ (∀ i j, 0 ≤ A' i j) ∧
        (∀ i, ∑ j, A' i j = ∑ j, A i j) ∧ (∀ j, ∑ i, A' i j = ∑ i, A i j) ∧
        A 0 0 ≤ A' 0 0 ∧ (∀ i : Fin n, (0 : Fin n) < i → A' i 0 = 0) ∧
        (t.hasStrictStep → A 0 0 < A' 0 0) }
  | 0, A, hA, _, _, hk =>
    ⟨A, .nil, Nat.zero_le 0, hA, fun _ ↦ rfl, fun _ ↦ rfl, le_rfl,
      fun i hi ↦ by
        have hempty : posCol0 A = ∅ := Finset.card_eq_zero.1 (by omega)
        have hnot : i ∉ posCol0 A := by rw [hempty]; exact Finset.notMem_empty i
        exact le_antisymm (not_lt.1 fun hlt ↦ hnot ((mem_posCol0 A i).2 ⟨hi, hlt⟩)) (hA i 0),
      fun h ↦ False.elim h⟩
  | k + 1, A, hA, hmax, hsum, hk => by
    classical
    by_cases hI : (posCol0 A).Nonempty
    · let i₀ : Fin n := Classical.choose hI
      have hi₀_spec : (0 : Fin n) < i₀ ∧ 0 < A i₀ 0 :=
        (mem_posCol0 A i₀).1 (Classical.choose_spec hI)
      have hJ : (posRow0 A).Nonempty := exists_posRow0_of_nonempty A hA hsum hI
      let j₀ : Fin n := Classical.choose hJ
      have hj₀_spec : (0 : Fin n) < j₀ ∧ 0 < A 0 j₀ :=
        (mem_posRow0 A j₀).1 (Classical.choose_spec hJ)
      let A₁ := localOptMove A 0 i₀ 0 j₀
      let b := min (A 0 j₀) (A i₀ 0)
      have hb_pos : 0 < b := lt_min hj₀_spec.2 hi₀_spec.2
      have hdom : IsDiagDom2x2 (submatrix2x2 A 0 i₀ 0 j₀) := by
        rw [IsDiagDom2x2_iff]
        exact (max_le (hmax 0 j₀) (hmax i₀ 0)).trans (le_max_left _ _)
      have hA₁ : ∀ r c, 0 ≤ A₁ r c := localOptMove_nonneg hA 0 i₀ 0 j₀
      have hA₁_00 : A₁ 0 0 = A 0 0 + b := localOptMove_apply_fst_fst A 0 i₀ 0 j₀
      have hmax₁ : ∀ r c, A₁ r c ≤ A₁ 0 0 := fun r c ↦ by
        rw [hA₁_00]
        change replaceSubmatrix2x2 A 0 i₀ 0 j₀
          (localOpt2x2 (submatrix2x2 A 0 i₀ 0 j₀)) r c ≤ A 0 0 + b
        rw [replaceSubmatrix2x2_apply]
        split_ifs <;> try simp only [localOpt2x2_zero_zero, localOpt2x2_zero_one,
          localOpt2x2_one_zero, localOpt2x2_one_one, submatrix2x2_zero_zero,
          submatrix2x2_zero_one, submatrix2x2_one_zero, submatrix2x2_one_one]
        all_goals linarith [hmax 0 j₀, hmax i₀ 0, hmax i₀ j₀, hmax r c]
      have hsum₁ : ∑ i, A₁ i 0 ≤ ∑ j, A₁ 0 j := by
        rw [localOptMove_col_sum A hi₀_spec.1 hj₀_spec.1 0,
          localOptMove_row_sum A hi₀_spec.1 hj₀_spec.1 0]
        exact hsum
      have hsubI : posCol0 A₁ ⊆ posCol0 A := fun r hr ↦ by
        rw [mem_posCol0] at hr ⊢
        refine ⟨hr.1, ?_⟩
        rcases eq_or_ne r i₀ with rfl | hri
        · exact hi₀_spec.2
        · have hr2 : 0 < localOptMove A 0 i₀ 0 j₀ r 0 := hr.2
          rwa [localOptMove_apply_of_ne A (Or.inl ⟨hr.1.ne', hri⟩)] at hr2
      have hsubJ : posRow0 A₁ ⊆ posRow0 A := fun c hc ↦ by
        rw [mem_posRow0] at hc ⊢
        refine ⟨hc.1, ?_⟩
        rcases eq_or_ne c j₀ with rfl | hcj
        · exact hj₀_spec.2
        · have hc2 : 0 < localOptMove A 0 i₀ 0 j₀ 0 c := hc.2
          rwa [localOptMove_apply_of_ne A (Or.inr ⟨hc.1.ne', hcj⟩)] at hc2
      have hk₁ : (posCol0 A₁).card + (posRow0 A₁).card ≤ k := by
        rcases le_total (A i₀ 0) (A 0 j₀) with hle | hle
        · have hi₀_not : i₀ ∉ posCol0 A₁ := fun h ↦ by
            have h2 : 0 < localOptMove A 0 i₀ 0 j₀ i₀ 0 := ((mem_posCol0 A₁ i₀).1 h).2
            rw [localOptMove_apply_snd_fst A hi₀_spec.1, min_eq_right hle, sub_self] at h2
            exact lt_irrefl 0 h2
          have hcardI := card_erase_sub_le hsubI (Classical.choose_spec hI) hi₀_not
          have hcardJ := Finset.card_le_card hsubJ
          have hposI : 0 < (posCol0 A).card := Finset.card_pos.2 hI
          omega
        · have hj₀_not : j₀ ∉ posRow0 A₁ := fun h ↦ by
            have h2 : 0 < localOptMove A 0 i₀ 0 j₀ 0 j₀ := ((mem_posRow0 A₁ j₀).1 h).2
            rw [localOptMove_apply_fst_snd A hj₀_spec.1, min_eq_left hle, sub_self] at h2
            exact lt_irrefl 0 h2
          have hcardJ := card_erase_sub_le hsubJ (Classical.choose_spec hJ) hj₀_not
          have hcardI := Finset.card_le_card hsubI
          have hposJ : 0 < (posRow0 A).card := Finset.card_pos.2 hJ
          omega
      obtain ⟨A', t₁, hcnt, hA', hrow', hcol', h00', hclr, _⟩ :=
        clearCol0Aux k A₁ hA₁ hmax₁ hsum₁ hk₁
      refine ⟨A', .localOpt 0 i₀ 0 j₀ hi₀_spec.1 hj₀_spec.1 hdom t₁, Nat.succ_le_succ hcnt, hA',
        fun r ↦ (hrow' r).trans (localOptMove_row_sum A hi₀_spec.1 hj₀_spec.1 r),
        fun c ↦ (hcol' c).trans (localOptMove_col_sum A hi₀_spec.1 hj₀_spec.1 c),
        by linarith, hclr, fun _ ↦ by linarith⟩
    · exact ⟨A, .nil, Nat.zero_le (k + 1), hA, fun _ ↦ rfl, fun _ ↦ rfl, le_rfl,
        fun i hi ↦ le_antisymm (not_lt.1 fun hlt ↦ hI ⟨i, (mem_posCol0 A i).2 ⟨hi, hlt⟩⟩)
          (hA i 0),
        fun h ↦ False.elim h⟩

/-- Primary case of column/row clearing reduction: given $n \ge 2$ and a nonnegative matrix `A`
with `A i j ≤ A 0 0` and `∑ i, A i 0 ≤ ∑ j, A 0 j`, constructs `A'` and `t : OptTrace A A'`
using at most $2(n - 1)$ local optimization moves such that column `0` is cleared below `(0, 0)`
and `matrixEntropy A' = matrixEntropy A ↔ A' 0 0 = A 0 0`. -/
@[nolint defsWithUnderscore]
def lemma4Primary {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hmax : ∀ i j, A i j ≤ A ⟨0, by omega⟩ ⟨0, by omega⟩)
    (hsum : ∑ i, A i ⟨0, by omega⟩ ≤ ∑ j, A ⟨0, by omega⟩ j) :
    let z : Fin n := ⟨0, by omega⟩
    Σ A' : Matrix (Fin n) (Fin n) ℝ,
      { t : OptTrace A A' //
        t.localOptCount ≤ 2 * (n - 1) ∧
        (∀ i j, 0 ≤ A' i j) ∧
        matrixEntropy A' ≤ matrixEntropy A ∧
        ((∀ i, ∑ j, A' i j = ∑ j, A i j) ∧ (∀ j, ∑ i, A' i j = ∑ i, A i j)) ∧
        (A' z z = ∑ i, A i z ∧ ∀ i : Fin n, 0 < i.val → A' i z = 0) ∧
        (matrixEntropy A' = matrixEntropy A ↔ A' z z = A z z) ∧
        (¬ t.hasStrictStep ↔ A' z z = A z z) } := by
  intro z
  let _ : NeZero n := ⟨by omega⟩
  change ∀ i j, A i j ≤ A 0 0 at hmax
  change ∑ i, A i 0 ≤ ∑ j, A 0 j at hsum
  have hk : (posCol0 A).card + (posRow0 A).card ≤ 2 * (n - 1) := by
    have h1 := posCol0_card_le A; have h2 := posRow0_card_le A; omega
  obtain ⟨A', t, hcnt, hA', hrow', hcol', h00_le, hclr, hstr⟩ :=
    clearCol0Aux (2 * (n - 1)) A hA hmax hsum hk
  have hclr' : ∀ i : Fin n, 0 < i.val → A' i 0 = 0 := fun i hi ↦
    hclr i (Fin.pos_iff_ne_zero.2 (Fin.ne_of_val_ne (Nat.ne_of_gt hi)))
  have hA'00 : A' 0 0 = ∑ i, A i 0 := by
    rw [← hcol' 0, ← Finset.add_sum_erase Finset.univ (fun i ↦ A' i 0) (Finset.mem_univ 0)]
    have hzero : ∑ i ∈ Finset.univ.erase (0 : Fin n), A' i 0 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hclr i (Fin.pos_iff_ne_zero.2 (Finset.mem_erase.1 hi).1)
    rw [hzero, add_zero]
  have hnstrict_iff : ¬ t.hasStrictStep ↔ A' 0 0 = A 0 0 := by
    refine ⟨fun hnstrict ↦ ?_, fun heq hs ↦ (hstr hs).ne heq.symm⟩
    obtain ⟨σ, τ, hperm⟩ := t.permEquiv_of_not_hasStrictStep hnstrict
    exact le_antisymm (by rw [hperm 0 0]; exact hmax (σ 0) (τ 0)) h00_le
  exact ⟨A', t, hcnt, hA', t.entropy_le hA, ⟨hrow', hcol'⟩, ⟨hA'00, hclr'⟩,
    (t.entropy_eq_iff_not_hasStrictStep hA).trans hnstrict_iff, hnstrict_iff⟩

private lemma fin_rev_zero_eq_last {n : ℕ} [NeZero n] :
    Fin.rev (0 : Fin n) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
  ext; simp [Fin.val_rev]

private lemma fin_rev_last_eq_zero {n : ℕ} [NeZero n] :
    Fin.rev (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ : Fin n) = 0 := by
  ext; simp [Fin.val_rev]; omega

private lemma sum_transposeRev_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, transposeRevMatrix M i j = ∑ r : Fin n, M r (Fin.rev i) :=
  Fintype.sum_equiv (revPerm n) _ _ fun _ ↦ rfl

private lemma sum_transposeRev_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i : Fin n, transposeRevMatrix M i j = ∑ c : Fin n, M (Fin.rev j) c :=
  Fintype.sum_equiv (revPerm n) _ _ fun _ ↦ rfl

/-- Dual (`resp.`) case of column/row clearing reduction: given $n \ge 2$ and a nonnegative matrix
`A` with `A i j ≤ A last last` and `∑ j, A last j ≤ ∑ i, A i last`, constructs `A'` and
`t : OptTrace A A'` via `OptTrace.transposeRev` using at most $2(n - 1)$ local optimization moves
such that row `last` is cleared before `(last, last)` and
`matrixEntropy A' = matrixEntropy A ↔ A' last last = A last last`. -/
@[nolint defsWithUnderscore]
def lemma4Resp {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hmax : ∀ i j, A i j ≤ A ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩)
    (hsum : ∑ j, A ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ j ≤
      ∑ i, A i ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
    Σ A' : Matrix (Fin n) (Fin n) ℝ,
      { t : OptTrace A A' //
        t.localOptCount ≤ 2 * (n - 1) ∧
        (∀ i j, 0 ≤ A' i j) ∧
        matrixEntropy A' ≤ matrixEntropy A ∧
        ((∀ i, ∑ j, A' i j = ∑ j, A i j) ∧ (∀ j, ∑ i, A' i j = ∑ i, A i j)) ∧
        (A' last last = ∑ j, A last j ∧ ∀ j : Fin n, j.val < n - 1 → A' last j = 0) ∧
        (matrixEntropy A' = matrixEntropy A ↔ A' last last = A last last) ∧
        (¬ t.hasStrictStep ↔ A' last last = A last last) } := by
  intro last
  let _ : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let B := transposeRevMatrix A
  have hrev0 : Fin.rev z = last := fin_rev_zero_eq_last
  have hrevL : Fin.rev last = z := fin_rev_last_eq_zero
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ hA (Fin.rev j) (Fin.rev i)
  have hB00 : B z z = A last last := by simp [B, hrev0]
  have hmaxB : ∀ i j, B i j ≤ B z z := fun i j ↦ by
    rw [hB00]; exact hmax (Fin.rev j) (Fin.rev i)
  have hsumB_col : ∑ i, B i z = ∑ j, A last j := by rw [sum_transposeRev_col, hrev0]
  have hsumB_row : ∑ j, B z j = ∑ i, A i last := by rw [sum_transposeRev_row, hrev0]
  obtain ⟨B', tB, hcnt, hB', hent, ⟨hrowB, hcolB⟩, ⟨hB'00, hclrB⟩, hent_iff, hnstrict_iff⟩ :=
    lemma4Primary hn B hB hmaxB (by linarith)
  change matrixEntropy B' = matrixEntropy B ↔ B' z z = B z z at hent_iff
  change ¬ tB.hasStrictStep ↔ B' z z = B z z at hnstrict_iff
  let A' := transposeRevMatrix B'
  let t : OptTrace A A' := tB.transposeRev.cast (transposeRevMatrix_invol A) rfl
  have hA'00 : A' last last = B' z z := by simp [A', hrevL]
  refine ⟨A', t, by simpa [t] using hcnt, fun i j ↦ hB' (Fin.rev j) (Fin.rev i), ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [A', B, matrixEntropy_transposeRevMatrix] using hent
  · intro i
    rw [sum_transposeRev_row, hcolB (Fin.rev i), ← sum_transposeRev_row, transposeRevMatrix_invol]
  · intro j
    rw [sum_transposeRev_col, hrowB (Fin.rev j), ← sum_transposeRev_col, transposeRevMatrix_invol]
  · rw [hA'00, hB'00, hsumB_col]
  · intro j hj
    simp only [A', transposeRevMatrix_apply, hrevL]
    exact hclrB (Fin.rev j) (by rw [Fin.val_rev]; omega)
  · simpa only [A', B, matrixEntropy_transposeRevMatrix, hA'00, hB00] using hent_iff
  · simpa only [t, OptTrace.hasStrictStep_cast, OptTrace.hasStrictStep_transposeRev,
      hA'00, hB00] using hnstrict_iff

end Lemma4Reduction

end Papers.arxiv_2206_03676

end
