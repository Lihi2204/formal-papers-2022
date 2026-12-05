module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, Mariam
   Zaarour, "Integer Representations of Classical Weyl Groups", arXiv:2211.00427,
   https://arxiv.org/abs/2211.00427. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PerfectComplement
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Construction of the $D_n$-type Number System

This module formalizes Section 2 ("Construction of $D_n$-type Number System") of
Hasan Arslan, Alnour Altoum, and Mariam Zaarour, "Integer Representations of Classical
Weyl Groups" (`arXiv:2211.00427`).

Every positive integer $x$ is represented uniquely in a variable-length mixed-radix system
whose place values are $D_i = 2^{i - 1} i!$ for $i \ge 1$ and whose $i$-th digit $d_i$ satisfies
$0 \le d_i \le 2i + 1$, with nonzero leading digit. At fixed rank $n$, $n - 1$ digits
$(d_{n-1} : \cdots : d_1)_{D_n}$ biject with $\{0, \dots, D_n - 1\}$, of cardinality
$D_n = 2^{n - 1} n!$.

## Main declarations

- `typeDWeight`, `typeDWeight_def`, `typeDWeight_zero`, `typeDWeight_one`, `typeDWeight_pos`,
  `typeDWeight_succ_pos`, `telescoping_typeDWeight`: place-value weights $D_i = 2^{i - 1} i!$.
- `typeDRadix`, `typeDRadix_def`, `two_le_typeDRadix`, `typeDWeight_succ_eq_mixedRadixProd`:
  mixed-radix bases $2j + 4$ and bridge to `Nat.mixedRadixProd`.
- `TypeDDigits`, `TypeDDigits.digitLe`, `TypeDDigits.ofNatFun`, `TypeDDigits.val_ofNatFun`,
  `TypeDDigits.restrict`, `TypeDDigits.snoc`, `TypeDDigits.snoc_castSucc`, `TypeDDigits.snoc_last`,
  `TypeDDigits.restrict_snoc`, `TypeDDigits.snoc_restrict`: fixed-rank $D_n$-type digit tuples.
- `evalTypeDDigits`, `evalTypeDDigits_def`, `evalTypeDDigits_zero`, `evalTypeDDigits_one`,
  `evalTypeDDigits_succ_succ`, `evalTypeDDigits_snoc`, `TypeDDigits.toFinsupp`,
  `evalTypeDDigits_eq_mixedRadixEval`: evaluation of $D_n$-type digit tuples and bridge to
  `Nat.mixedRadixEval`.
- `evalTypeDDigits_le_pred`, `evalTypeDDigits_lt`, `card_typeDDigits`,
  `card_typeDDigits_eq_weight`, `leading_digit_mul_le_eval`, `eval_lt_succ_leading_digit_mul`:
  range bounds, cardinalities, and leading-digit interval bounds.
- `typeDDivQuot`, `typeDDivQuot_zero`, `typeDDivQuot_succ`, `typeDDivRem`, `typeDDivRem_def`,
  `typeDDivRem_lt`, `typeDDiv_invariant`, `divAlgFixed`, `evalTypeDDigits_divAlgFixed`,
  `evalTypeDDigits_injective`, `divAlgFixed_evalTypeDDigits`, `existsUnique_typeDDigits`,
  `natLtEquivTypeDDigits`, `finEquivTypeDDigits`: computable division algorithm, fixed-rank
  uniqueness, and equivalences.
- `LeadingNonzeroTypeDDigits`, `evalTypeDDigits_pos_of_leadingNonzero`, `typeDLengthAux`,
  `existsUnique_pos_typeDRep`, `divAlgPos`, `evalTypeDDigits_divAlgPos`,
  `divAlgPos_evalTypeDDigits`, `posNatEquivLeadingNonzeroTypeDDigits`: variable-length division
  algorithm and unique representation of positive integers.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2211.00427`):

- `\label{def}`: `typeDWeight`, `TypeDDigits`, `evalTypeDDigits`
- `\label{first}`: `telescoping_typeDWeight`, `evalTypeDDigits_le_pred`, `evalTypeDDigits_lt`,
  `card_typeDDigits`, `card_typeDDigits_eq_weight`
- `\label{second}`: `leading_digit_mul_le_eval`, `eval_lt_succ_leading_digit_mul`
- `\label{exp}`: `LeadingNonzeroTypeDDigits`, `existsUnique_pos_typeDRep`,
  `posNatEquivLeadingNonzeroTypeDDigits`
- `\label{intrep}`: `typeDDivQuot`, `typeDDivRem`, `typeDDiv_invariant`, `divAlgFixed`,
  `evalTypeDDigits_divAlgFixed`, `divAlgPos`
-/

@[expose] public section

namespace Papers.arxiv_2211_00427

/-! ### 1. Weights and Radices -/

section WeightsAndRadices

/-- Place-value weight `D_i = 2 ^ (i - 1) * i!` in the `D_n`-type number system. -/
def typeDWeight (i : ℕ) : ℕ :=
  2 ^ (i - 1) * i.factorial

/-- Definitional unfolding of `typeDWeight`. -/
theorem typeDWeight_def (i : ℕ) : typeDWeight i = 2 ^ (i - 1) * i.factorial := rfl

/-- Base value `typeDWeight 0 = 1`. -/
@[simp, grind =]
theorem typeDWeight_zero : typeDWeight 0 = 1 := by
  simp [typeDWeight_def]

/-- Base value `typeDWeight 1 = 1`. -/
@[simp, grind =]
theorem typeDWeight_one : typeDWeight 1 = 1 := by
  simp [typeDWeight_def]

/-- Every `D_n`-type place-value weight is positive. -/
theorem typeDWeight_pos (i : ℕ) : 0 < typeDWeight i := by
  rw [typeDWeight_def]
  positivity

/-- Multiplicative recurrence `D_{i + 1} = (2 * i + 2) * D_i` for `1 ≤ i`. -/
theorem typeDWeight_succ_pos {i : ℕ} (hi : 1 ≤ i) :
    typeDWeight (i + 1) = (2 * i + 2) * typeDWeight i := by
  rw [typeDWeight_def, typeDWeight_def, Nat.add_sub_cancel, Nat.factorial_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Nat.add_sub_cancel, pow_succ']
  ring

/-- Telescoping identity `(2 * i + 1) * D_i = D_{i + 1} - D_i` for `1 ≤ i`. -/
theorem telescoping_typeDWeight {i : ℕ} (hi : 1 ≤ i) :
    (2 * i + 1) * typeDWeight i = typeDWeight (i + 1) - typeDWeight i := by
  rw [typeDWeight_succ_pos hi,
    show (2 * i + 2) * typeDWeight i = (2 * i + 1) * typeDWeight i + typeDWeight i by ring,
    Nat.add_sub_cancel]

/-- Radix `2 * j + 4` at zero-based digit index `j` (corresponding to `2 * (j + 1) + 2`). -/
def typeDRadix (j : ℕ) : ℕ :=
  2 * j + 4

/-- Definitional unfolding of `typeDRadix`. -/
theorem typeDRadix_def (j : ℕ) : typeDRadix j = 2 * j + 4 := rfl

private lemma typeDRadix_pos (j : ℕ) : 0 < typeDRadix j := by
  rw [typeDRadix_def]
  omega

/-- Every radix `typeDRadix j` is at least `2`. -/
theorem two_le_typeDRadix (j : ℕ) : 2 ≤ typeDRadix j := by
  rw [typeDRadix_def]
  omega

/-- Place-value weight `typeDWeight (j + 1)` equals the mixed-radix product
`Nat.mixedRadixProd typeDRadix j`. -/
theorem typeDWeight_succ_eq_mixedRadixProd (j : ℕ) :
    typeDWeight (j + 1) = Nat.mixedRadixProd typeDRadix j := by
  induction j with
  | zero => simp [Nat.mixedRadixProd_zero]
  | succ j ih =>
    rw [typeDWeight_succ_pos (by omega), ih, Nat.mixedRadixProd_succ, typeDRadix_def]
    ring

private lemma typeDWeight_succ_lt_succ (k : ℕ) :
    typeDWeight (k + 1) < typeDWeight (k + 2) := by
  rw [typeDWeight_succ_pos (Nat.succ_pos k)]
  calc typeDWeight (k + 1)
      = 1 * typeDWeight (k + 1) := (one_mul _).symm
    _ < (2 * (k + 1) + 2) * typeDWeight (k + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (typeDWeight_pos (k + 1))

private lemma typeDWeight_mono {a b : ℕ} (hab : a ≤ b) :
    typeDWeight a ≤ typeDWeight b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rcases b with _ | b
      · obtain rfl : a = 0 := Nat.le_zero.mp hab'
        simp
      · exact (ih hab').trans (typeDWeight_succ_lt_succ b).le

end WeightsAndRadices

/-! ### 2. Digit Representation and Evaluation -/

section DigitRepresentation

/-- Fixed-rank `D_n`-type digit tuple `(d_{n-1} : ⋯ : d_1)_{D_n}`, where zero-based index
`j : Fin (n - 1)` corresponds to `i = j + 1` and `d_i < 2 * i + 2 = 2 * j + 4`. -/
abbrev TypeDDigits (n : ℕ) :=
  (j : Fin (n - 1)) → Fin (2 * j.val + 4)

namespace TypeDDigits

/-- Every digit `d j` in a `D_n`-type digit tuple satisfies `(d j).val ≤ 2 * (j.val + 1) + 1`. -/
theorem digitLe {n : ℕ} (d : TypeDDigits n) (j : Fin (n - 1)) :
    (d j).val ≤ 2 * (j.val + 1) + 1 := by
  have hlt := (d j).isLt
  omega

/-- Construct a `TypeDDigits n` tuple from a bounded function `Fin (n - 1) → ℕ`. -/
def ofNatFun {n : ℕ} (g : Fin (n - 1) → ℕ) (hg : ∀ j, g j ≤ 2 * (j.val + 1) + 1) :
    TypeDDigits n :=
  fun j ↦ ⟨g j, by have := hg j; omega⟩

/-- Value of `TypeDDigits.ofNatFun` at index `j`. -/
@[simp]
theorem val_ofNatFun {n : ℕ} (g : Fin (n - 1) → ℕ) (hg : ∀ j, g j ≤ 2 * (j.val + 1) + 1)
    (j : Fin (n - 1)) :
    (ofNatFun g hg j).val = g j := rfl

/-- Drop the leading digit of a `TypeDDigits (n + 2)` tuple to obtain a `TypeDDigits (n + 1)`
tuple. -/
def restrict {n : ℕ} (d : TypeDDigits (n + 2)) : TypeDDigits (n + 1) :=
  fun j ↦ d (Fin.castSucc j)

/-- Append a new leading digit `c : Fin (2 * n + 4)` to a `TypeDDigits (n + 1)` tuple to form a
`TypeDDigits (n + 2)` tuple. -/
def snoc {n : ℕ} (d : TypeDDigits (n + 1)) (c : Fin (2 * n + 4)) : TypeDDigits (n + 2) :=
  Fin.snoc (α := fun j : Fin (n + 1) ↦ Fin (2 * j.val + 4)) d c

/-- Evaluating `TypeDDigits.snoc d c` on an embedded lower index `Fin.castSucc j` returns
`d j`. -/
@[simp]
theorem snoc_castSucc {n : ℕ} (d : TypeDDigits (n + 1)) (c : Fin (2 * n + 4)) (j : Fin n) :
    snoc d c (Fin.castSucc j) = d j := by
  simp [snoc]

/-- Evaluating `TypeDDigits.snoc d c` at the leading index `Fin.last n` returns `c`. -/
@[simp]
theorem snoc_last {n : ℕ} (d : TypeDDigits (n + 1)) (c : Fin (2 * n + 4)) :
    snoc d c (Fin.last n) = c := by
  simp [snoc]

/-- Restricting `TypeDDigits.snoc d c` recovers `d`. -/
@[simp]
theorem restrict_snoc {n : ℕ} (d : TypeDDigits (n + 1)) (c : Fin (2 * n + 4)) :
    restrict (snoc d c) = d := by
  funext j
  exact snoc_castSucc d c j

/-- Re-appending the leading digit `d (Fin.last n)` to `TypeDDigits.restrict d` recovers `d`. -/
@[simp]
theorem snoc_restrict {n : ℕ} (d : TypeDDigits (n + 2)) :
    snoc (restrict d) (d (Fin.last n)) = d := by
  funext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact snoc_last (restrict d) (d (Fin.last n))
  · exact snoc_castSucc (restrict d) (d (Fin.last n)) i

/-- Embed a fixed-rank `TypeDDigits n` tuple into finitely supported functions `ℕ →₀ ℕ`. -/
noncomputable def toFinsupp {n : ℕ} (d : TypeDDigits n) : ℕ →₀ ℕ :=
  ∑ j : Fin (n - 1), Finsupp.single j.val (d j).val

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (i : ℕ) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma toFinsupp_apply_lt {n : ℕ} (d : TypeDDigits n) {i : ℕ} (hi : i < n - 1) :
    d.toFinsupp i = (d ⟨i, hi⟩).val := by
  rw [toFinsupp, finsupp_finset_sum_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj
    have hne : j.val ≠ i := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨i, hi⟩ : Fin (n - 1))) hmem

private lemma toFinsupp_apply_ge {n : ℕ} (d : TypeDDigits n) {i : ℕ} (hi : n - 1 ≤ i) :
    d.toFinsupp i = 0 := by
  rw [toFinsupp, finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : j.val ≠ i := by omega
  simp [hne]

private lemma toFinsupp_lt_radix {n : ℕ} (d : TypeDDigits n) (i : ℕ) :
    d.toFinsupp i < typeDRadix i := by
  by_cases hi : i < n - 1
  · rw [toFinsupp_apply_lt d hi, typeDRadix_def]
    exact (d ⟨i, hi⟩).isLt
  · rw [toFinsupp_apply_ge d (Nat.not_lt.mp hi)]
    exact typeDRadix_pos i

end TypeDDigits

/-- Integer value `∑ i = 1}^{n - 1} d_i D_i` represented by a `D_n`-type digit tuple `d`. -/
def evalTypeDDigits {n : ℕ} (d : TypeDDigits n) : ℕ :=
  ∑ j : Fin (n - 1), (d j).val * typeDWeight (j.val + 1)

/-- Definitional unfolding of `evalTypeDDigits`. -/
theorem evalTypeDDigits_def {n : ℕ} (d : TypeDDigits n) :
    evalTypeDDigits d = ∑ j : Fin (n - 1), (d j).val * typeDWeight (j.val + 1) := rfl

/-- Evaluation of any `TypeDDigits 0` tuple is `0`. -/
@[simp]
theorem evalTypeDDigits_zero (d : TypeDDigits 0) : evalTypeDDigits d = 0 := by
  simp [evalTypeDDigits_def]

/-- Evaluation of any `TypeDDigits 1` tuple is `0`. -/
@[simp]
theorem evalTypeDDigits_one (d : TypeDDigits 1) : evalTypeDDigits d = 0 := by
  simp [evalTypeDDigits_def]

/-- Recursive decomposition of `evalTypeDDigits` on `TypeDDigits (n + 2)` into its restriction
and leading digit. -/
theorem evalTypeDDigits_succ_succ {n : ℕ} (d : TypeDDigits (n + 2)) :
    evalTypeDDigits d =
      evalTypeDDigits (TypeDDigits.restrict d) + (d (Fin.last n)).val * typeDWeight (n + 1) := by
  rw [evalTypeDDigits_def, evalTypeDDigits_def]
  change ∑ j : Fin (n + 1), (d j).val * typeDWeight (j.val + 1) = _
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Evaluation of `TypeDDigits.snoc d c` splits as `evalTypeDDigits d + c.val * D_{n + 1}`. -/
theorem evalTypeDDigits_snoc {n : ℕ} (d : TypeDDigits (n + 1)) (c : Fin (2 * n + 4)) :
    evalTypeDDigits (TypeDDigits.snoc d c) =
      evalTypeDDigits d + c.val * typeDWeight (n + 1) := by
  rw [evalTypeDDigits_succ_succ, TypeDDigits.restrict_snoc, TypeDDigits.snoc_last]

private lemma mixedRadixEval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    Nat.mixedRadixEval typeDRadix (∑ x ∈ s, f x) =
      ∑ x ∈ s, Nat.mixedRadixEval typeDRadix (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [Nat.mixedRadixEval_def]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Bridge between `evalTypeDDigits` and `Nat.mixedRadixEval typeDRadix`. -/
theorem evalTypeDDigits_eq_mixedRadixEval {n : ℕ} (d : TypeDDigits n) :
    evalTypeDDigits d = Nat.mixedRadixEval typeDRadix (TypeDDigits.toFinsupp d) := by
  rw [evalTypeDDigits_def, TypeDDigits.toFinsupp, mixedRadixEval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.mixedRadixEval_single, typeDWeight_succ_eq_mixedRadixProd]

end DigitRepresentation

/-! ### 3. Bounds, Cardinality, and Leading-Digit Interval -/

section BoundsAndCardinality

/-- Strict upper bound `evalTypeDDigits d < typeDWeight n` for every `D_n`-type digit tuple. -/
theorem evalTypeDDigits_lt (n : ℕ) (d : TypeDDigits n) :
    evalTypeDDigits d < typeDWeight n := by
  rcases n with _ | k
  · rw [evalTypeDDigits_zero, typeDWeight_zero]
    exact Nat.one_pos
  · rw [evalTypeDDigits_eq_mixedRadixEval, typeDWeight_succ_eq_mixedRadixProd]
    exact Nat.mixedRadixEval_lt_mixedRadixProd
      (TypeDDigits.toFinsupp_lt_radix d)
      (fun i hi ↦ TypeDDigits.toFinsupp_apply_ge d hi)
      (fun i _ ↦ typeDRadix_pos i)

/-- Inclusive upper bound `evalTypeDDigits d ≤ typeDWeight n - 1` for every `D_n`-type digit
tuple. -/
theorem evalTypeDDigits_le_pred (n : ℕ) (d : TypeDDigits n) :
    evalTypeDDigits d ≤ typeDWeight n - 1 := by
  have hlt := evalTypeDDigits_lt n d
  omega

/-- The cardinality of `TypeDDigits n` equals the place-value weight `typeDWeight n`. -/
theorem card_typeDDigits_eq_weight (n : ℕ) :
    Fintype.card (TypeDDigits n) = typeDWeight n := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ 2 * j + 4)]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel, typeDWeight_succ_eq_mixedRadixProd, Nat.mixedRadixProd_def]
    rfl

/-- For `1 ≤ n`, there are exactly `2 ^ (n - 1) * n!` tuples in `TypeDDigits n`. -/
theorem card_typeDDigits (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (TypeDDigits n) = 2 ^ (n - 1) * n.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_typeDDigits_eq_weight, typeDWeight_def]

/-- Lower bound on `evalTypeDDigits d` in terms of the leading digit of
`d : TypeDDigits (n + 2)`. -/
theorem leading_digit_mul_le_eval {n : ℕ} (d : TypeDDigits (n + 2)) :
    (d ⟨n, Nat.lt_succ_self n⟩).val * typeDWeight (n + 1) ≤ evalTypeDDigits d := by
  rw [evalTypeDDigits_succ_succ]
  exact Nat.le_add_left _ _

/-- Strict upper bound on `evalTypeDDigits d` in terms of the successor of the leading digit of
`d : TypeDDigits (n + 2)`. -/
theorem eval_lt_succ_leading_digit_mul {n : ℕ} (d : TypeDDigits (n + 2)) :
    evalTypeDDigits d < ((d ⟨n, Nat.lt_succ_self n⟩).val + 1) * typeDWeight (n + 1) := by
  rw [evalTypeDDigits_succ_succ, add_mul, one_mul, add_comm]
  exact Nat.add_lt_add_left (evalTypeDDigits_lt (n + 1) (TypeDDigits.restrict d)) _

end BoundsAndCardinality

/-! ### 4. Division Algorithm and Uniqueness Theorems -/

section DivisionAndUniqueness

/-- Iterated quotient sequence `q_k` in the `D_n`-type division algorithm starting from `x`. -/
def typeDDivQuot (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => typeDDivQuot x k / typeDRadix k

/-- Base case `typeDDivQuot x 0 = x`. -/
@[simp, grind =]
theorem typeDDivQuot_zero (x : ℕ) : typeDDivQuot x 0 = x := rfl

/-- Step recurrence `typeDDivQuot x (k + 1) = typeDDivQuot x k / typeDRadix k`. -/
@[simp, grind =]
theorem typeDDivQuot_succ (x k : ℕ) :
    typeDDivQuot x (k + 1) = typeDDivQuot x k / typeDRadix k := rfl

/-- Digit remainder `r_{k + 1} = q_k % (2 * k + 4)` produced at step `k` of the `D_n`-type
division algorithm. -/
def typeDDivRem (x k : ℕ) : ℕ :=
  typeDDivQuot x k % typeDRadix k

/-- Definitional unfolding of `typeDDivRem`. -/
theorem typeDDivRem_def (x k : ℕ) :
    typeDDivRem x k = typeDDivQuot x k % typeDRadix k := rfl

/-- Every remainder `typeDDivRem x k` is strictly less than `typeDRadix k = 2 * k + 4`. -/
theorem typeDDivRem_lt (x k : ℕ) : typeDDivRem x k < typeDRadix k :=
  Nat.mod_lt _ (typeDRadix_pos k)

private lemma typeDDivQuot_eq_div (x k : ℕ) :
    typeDDivQuot x k = x / typeDWeight (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [typeDDivQuot_succ, ih, Nat.div_div_eq_div_mul, typeDRadix_def, mul_comm,
      show 2 * k + 4 = 2 * (k + 1) + 2 by omega, ← typeDWeight_succ_pos (by omega)]

/-- Telescoping invariant of the `D_n`-type division algorithm: after `m` steps,
`∑ j ∈ Finset.range m, typeDDivRem x j * D_{j + 1} + typeDDivQuot x m * D_{m + 1} = x`. -/
theorem typeDDiv_invariant (x m : ℕ) :
    ∑ j ∈ Finset.range m, typeDDivRem x j * typeDWeight (j + 1) +
      typeDDivQuot x m * typeDWeight (m + 1) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hw : typeDWeight (m + 1 + 1) = typeDRadix m * typeDWeight (m + 1) := by
      rw [typeDWeight_succ_pos (by omega), typeDRadix_def]
      ring_nf
    have hstep :
        typeDDivRem x m * typeDWeight (m + 1) +
          typeDDivQuot x (m + 1) * typeDWeight (m + 1 + 1) =
          typeDDivQuot x m * typeDWeight (m + 1) := by
      rw [hw, typeDDivRem_def, typeDDivQuot_succ]
      calc (typeDDivQuot x m % typeDRadix m) * typeDWeight (m + 1) +
            (typeDDivQuot x m / typeDRadix m) * (typeDRadix m * typeDWeight (m + 1))
          = (typeDDivQuot x m % typeDRadix m +
              typeDRadix m * (typeDDivQuot x m / typeDRadix m)) * typeDWeight (m + 1) := by ring
        _ = typeDDivQuot x m * typeDWeight (m + 1) := by rw [Nat.mod_add_div]
    omega

/-- Computable fixed-rank `D_n`-type division algorithm extracting `n - 1` digits for `x`. -/
def divAlgFixed (n x : ℕ) : TypeDDigits n :=
  fun j ↦ ⟨typeDDivRem x j.val, Nat.mod_lt _ (by rw [typeDRadix_def]; omega)⟩

private lemma evalTypeDDigits_divAlgFixed_eq_sum (n x : ℕ) :
    evalTypeDDigits (divAlgFixed n x) =
      ∑ j ∈ Finset.range (n - 1), typeDDivRem x j * typeDWeight (j + 1) := by
  rw [evalTypeDDigits_def]
  exact Fin.sum_univ_eq_sum_range (fun j ↦ typeDDivRem x j * typeDWeight (j + 1)) (n - 1)

/-- Correctness of `divAlgFixed`: for `x < D_n`, evaluating `divAlgFixed n x` recovers `x`. -/
theorem evalTypeDDigits_divAlgFixed {n x : ℕ} (hx : x < typeDWeight n) :
    evalTypeDDigits (divAlgFixed n x) = x := by
  rcases n with _ | m
  · rw [typeDWeight_zero] at hx
    obtain rfl : x = 0 := Nat.lt_one_iff.mp hx
    exact evalTypeDDigits_zero (divAlgFixed 0 0)
  · have hq : typeDDivQuot x m = 0 := by
      rw [typeDDivQuot_eq_div]
      exact Nat.div_eq_of_lt hx
    have hinv := typeDDiv_invariant x m
    rw [hq, zero_mul, add_zero] at hinv
    rw [evalTypeDDigits_divAlgFixed_eq_sum, Nat.add_sub_cancel, hinv]

/-- Injectivity of `evalTypeDDigits` at any fixed rank `n`. -/
theorem evalTypeDDigits_injective (n : ℕ) :
    Function.Injective (evalTypeDDigits (n := n)) := by
  intro d₁ d₂ heq
  rw [evalTypeDDigits_eq_mixedRadixEval, evalTypeDDigits_eq_mixedRadixEval] at heq
  have hfin : TypeDDigits.toFinsupp d₁ = TypeDDigits.toFinsupp d₂ :=
    Nat.injOn_mixedRadixEval two_le_typeDRadix
      (TypeDDigits.toFinsupp_lt_radix d₁) (TypeDDigits.toFinsupp_lt_radix d₂) heq
  funext j
  have hval : d₁.toFinsupp j.val = d₂.toFinsupp j.val := DFunLike.congr_fun hfin j.val
  rw [TypeDDigits.toFinsupp_apply_lt d₁ j.isLt, TypeDDigits.toFinsupp_apply_lt d₂ j.isLt] at hval
  exact Fin.ext hval

/-- Left-inverse property of `divAlgFixed`: running `divAlgFixed n` on `evalTypeDDigits d`
recovers `d`. -/
theorem divAlgFixed_evalTypeDDigits (n : ℕ) (d : TypeDDigits n) :
    divAlgFixed n (evalTypeDDigits d) = d :=
  evalTypeDDigits_injective n (evalTypeDDigits_divAlgFixed (evalTypeDDigits_lt n d))

/-- Unique fixed-rank `D_n`-type representation for every natural number `x < typeDWeight n`. -/
theorem existsUnique_typeDDigits (n : ℕ) {x : ℕ} (hx : x < typeDWeight n) :
    ∃! d : TypeDDigits n, evalTypeDDigits d = x := by
  refine ⟨divAlgFixed n x, evalTypeDDigits_divAlgFixed hx, fun d hd ↦ ?_⟩
  exact evalTypeDDigits_injective n (hd.trans (evalTypeDDigits_divAlgFixed hx).symm)

/-- Computable equivalence between `{x : ℕ // x < typeDWeight n}` and `TypeDDigits n`. -/
def natLtEquivTypeDDigits (n : ℕ) : {x : ℕ // x < typeDWeight n} ≃ TypeDDigits n where
  toFun x := divAlgFixed n x.1
  invFun d := ⟨evalTypeDDigits d, evalTypeDDigits_lt n d⟩
  left_inv x := Subtype.ext (evalTypeDDigits_divAlgFixed x.2)
  right_inv d := divAlgFixed_evalTypeDDigits n d

/-- Forward application of `natLtEquivTypeDDigits`. -/
@[simp, grind =]
theorem natLtEquivTypeDDigits_apply (n : ℕ) (x : {x : ℕ // x < typeDWeight n}) :
    natLtEquivTypeDDigits n x = divAlgFixed n x.1 := rfl

/-- Inverse application of `natLtEquivTypeDDigits`. -/
@[simp, grind =]
theorem natLtEquivTypeDDigits_symm_apply (n : ℕ) (d : TypeDDigits n) :
    (natLtEquivTypeDDigits n).symm d = ⟨evalTypeDDigits d, evalTypeDDigits_lt n d⟩ := rfl

/-- Computable equivalence between `Fin (2 ^ (n - 1) * n!)` and `TypeDDigits n` for `1 ≤ n`. -/
def finEquivTypeDDigits (n : ℕ) (hn : 1 ≤ n) :
    Fin (2 ^ (n - 1) * n.factorial) ≃ TypeDDigits n where
  toFun x := divAlgFixed n x.1
  invFun d := ⟨evalTypeDDigits d, by
    have hlt : evalTypeDDigits d < typeDWeight ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn]
      exact evalTypeDDigits_lt n d
    rwa [typeDWeight_def, Nat.sub_add_cancel hn] at hlt⟩
  left_inv x := Fin.ext (evalTypeDDigits_divAlgFixed (by rw [typeDWeight_def]; exact x.2))
  right_inv d := divAlgFixed_evalTypeDDigits n d

/-- Forward application of `finEquivTypeDDigits`. -/
@[simp, grind =]
theorem finEquivTypeDDigits_apply (n : ℕ) (hn : 1 ≤ n)
    (x : Fin (2 ^ (n - 1) * n.factorial)) :
    finEquivTypeDDigits n hn x = divAlgFixed n x.1 := rfl

/-- Inverse application of `finEquivTypeDDigits`. -/
@[simp, grind =]
theorem finEquivTypeDDigits_symm_apply (n : ℕ) (hn : 1 ≤ n) (d : TypeDDigits n) :
    (finEquivTypeDDigits n hn).symm d =
      ⟨evalTypeDDigits d, by rw [← typeDWeight_def]; exact evalTypeDDigits_lt n d⟩ := rfl

/-- Digit tuples of length `k + 1` (in `TypeDDigits (k + 2)`) whose leading digit `d_k` is
nonzero, representing integers in `[typeDWeight (k + 1), typeDWeight (k + 2))`. -/
abbrev LeadingNonzeroTypeDDigits (k : ℕ) :=
  {d : TypeDDigits (k + 2) // (d ⟨k, Nat.lt_succ_self k⟩).val ≠ 0}

private lemma weight_le_eval_of_leadingNonzero {k : ℕ} (d : LeadingNonzeroTypeDDigits k) :
    typeDWeight (k + 1) ≤ evalTypeDDigits d.1 := by
  have hpos : 1 ≤ (d.1 ⟨k, Nat.lt_succ_self k⟩).val := Nat.pos_of_ne_zero d.2
  calc typeDWeight (k + 1)
      = 1 * typeDWeight (k + 1) := (one_mul _).symm
    _ ≤ (d.1 ⟨k, Nat.lt_succ_self k⟩).val * typeDWeight (k + 1) :=
        Nat.mul_le_mul_right _ hpos
    _ ≤ evalTypeDDigits d.1 := leading_digit_mul_le_eval d.1

/-- Evaluation of any leading-nonzero `D_n`-type digit tuple is positive. -/
theorem evalTypeDDigits_pos_of_leadingNonzero {k : ℕ} (d : LeadingNonzeroTypeDDigits k) :
    0 < evalTypeDDigits d.1 :=
  lt_of_lt_of_le (typeDWeight_pos (k + 1)) (weight_le_eval_of_leadingNonzero d)

/-- Auxiliary division loop computing the highest nonzero digit index starting from step `k`
and quotient `q`. -/
def typeDLengthAux (k q : ℕ) : ℕ :=
  if q / typeDRadix k = 0 then k
  else typeDLengthAux (k + 1) (q / typeDRadix k)
termination_by q
decreasing_by
  rcases q with _ | q
  · simp_all
  · exact Nat.div_lt_self (Nat.succ_pos q) (by have := two_le_typeDRadix k; omega)

private lemma typeDLengthAux_spec_aux (x k q : ℕ) (hq_eq : q = typeDDivQuot x k) (hq : 0 < q) :
    0 < typeDDivQuot x (typeDLengthAux k q) ∧
      typeDDivQuot x (typeDLengthAux k q + 1) = 0 := by
  rw [typeDLengthAux]
  split_ifs with hdiv
  · refine ⟨hq_eq ▸ hq, ?_⟩
    rw [typeDDivQuot_succ, ← hq_eq, hdiv]
  · have hq' : 0 < q / typeDRadix k := Nat.pos_of_ne_zero hdiv
    have hq'_eq : q / typeDRadix k = typeDDivQuot x (k + 1) := by
      rw [typeDDivQuot_succ, ← hq_eq]
    exact typeDLengthAux_spec_aux x (k + 1) (q / typeDRadix k) hq'_eq hq'
termination_by q
decreasing_by
  exact Nat.div_lt_self hq (by have := two_le_typeDRadix k; omega)

/-- Computable variable-length `D_n`-type division algorithm mapping any positive integer `x`
to its unique representation `⟨k, d⟩` with nonzero leading digit. -/
def divAlgPos (x : ℕ) (hx : 0 < x) : Σ k : ℕ, LeadingNonzeroTypeDDigits k :=
  let k := typeDLengthAux 0 x
  ⟨k, ⟨divAlgFixed (k + 2) x, by
    obtain ⟨hpos, hzero⟩ := typeDLengthAux_spec_aux x 0 x rfl hx
    have hzero' : typeDDivQuot x k / typeDRadix k = 0 := by
      simpa [k, typeDDivQuot_succ] using hzero
    have hlt_radix : typeDDivQuot x k < typeDRadix k :=
      Nat.lt_of_div_eq_zero (typeDRadix_pos k) hzero'
    change typeDDivRem x k ≠ 0
    rw [typeDDivRem_def, Nat.mod_eq_of_lt hlt_radix]
    exact Nat.ne_of_gt hpos⟩⟩

/-- Correctness of `divAlgPos`: evaluating the digit tuple produced by `divAlgPos x hx`
recovers `x`. -/
theorem evalTypeDDigits_divAlgPos (x : ℕ) (hx : 0 < x) :
    evalTypeDDigits (divAlgPos x hx).2.1 = x := by
  obtain ⟨_, hzero⟩ := typeDLengthAux_spec_aux x 0 x rfl hx
  rw [typeDDivQuot_eq_div] at hzero
  exact evalTypeDDigits_divAlgFixed (Nat.lt_of_div_eq_zero (typeDWeight_pos _) hzero)

private lemma sigma_leadingNonzero_ext {k₁ k₂ : ℕ}
    {d₁ : LeadingNonzeroTypeDDigits k₁} {d₂ : LeadingNonzeroTypeDDigits k₂}
    (hk : k₁ = k₂) (heval : evalTypeDDigits d₁.1 = evalTypeDDigits d₂.1) :
    (⟨k₁, d₁⟩ : Σ k : ℕ, LeadingNonzeroTypeDDigits k) = ⟨k₂, d₂⟩ := by
  subst hk
  congr 1
  exact Subtype.ext (evalTypeDDigits_injective (k₁ + 2) heval)

private lemma eq_of_leadingNonzero_eval_eq {k₁ k₂ : ℕ}
    {d₁ : LeadingNonzeroTypeDDigits k₁} {d₂ : LeadingNonzeroTypeDDigits k₂}
    (heval : evalTypeDDigits d₁.1 = evalTypeDDigits d₂.1) :
    (⟨k₁, d₁⟩ : Σ k : ℕ, LeadingNonzeroTypeDDigits k) = ⟨k₂, d₂⟩ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := evalTypeDDigits_lt (k₁ + 2) d₁.1
      have h2 := weight_le_eval_of_leadingNonzero d₂
      have hm : typeDWeight (k₁ + 2) ≤ typeDWeight (k₂ + 1) :=
        typeDWeight_mono (by omega)
      omega
    · have h1 := weight_le_eval_of_leadingNonzero d₁
      have h2 := evalTypeDDigits_lt (k₂ + 2) d₂.1
      have hm : typeDWeight (k₂ + 2) ≤ typeDWeight (k₁ + 1) :=
        typeDWeight_mono (by omega)
      omega
  exact sigma_leadingNonzero_ext hk heval

/-- Left-inverse property of `divAlgPos` on leading-nonzero `D_n`-type digit tuples. -/
theorem divAlgPos_evalTypeDDigits (p : Σ k : ℕ, LeadingNonzeroTypeDDigits k) :
    divAlgPos (evalTypeDDigits p.2.1) (evalTypeDDigits_pos_of_leadingNonzero p.2) = p :=
  eq_of_leadingNonzero_eval_eq
    (evalTypeDDigits_divAlgPos _ (evalTypeDDigits_pos_of_leadingNonzero p.2))

/-- Unique variable-length `D_n`-type representation of every positive integer. -/
theorem existsUnique_pos_typeDRep (x : ℕ) (hx : 0 < x) :
    ∃! p : Σ k : ℕ, LeadingNonzeroTypeDDigits k, evalTypeDDigits p.2.1 = x := by
  refine ⟨divAlgPos x hx, evalTypeDDigits_divAlgPos x hx, fun p hp ↦ ?_⟩
  exact eq_of_leadingNonzero_eval_eq (hp.trans (evalTypeDDigits_divAlgPos x hx).symm)

/-- Computable equivalence between positive integers `{x : ℕ // 0 < x}` and variable-length
leading-nonzero `D_n`-type digit tuples `Σ k : ℕ, LeadingNonzeroTypeDDigits k`. -/
def posNatEquivLeadingNonzeroTypeDDigits :
    {x : ℕ // 0 < x} ≃ Σ k : ℕ, LeadingNonzeroTypeDDigits k where
  toFun x := divAlgPos x.1 x.2
  invFun p := ⟨evalTypeDDigits p.2.1, evalTypeDDigits_pos_of_leadingNonzero p.2⟩
  left_inv x := Subtype.ext (evalTypeDDigits_divAlgPos x.1 x.2)
  right_inv p := divAlgPos_evalTypeDDigits p

/-- Forward application of `posNatEquivLeadingNonzeroTypeDDigits`. -/
@[simp, grind =]
theorem posNatEquivLeadingNonzeroTypeDDigits_apply (x : {x : ℕ // 0 < x}) :
    posNatEquivLeadingNonzeroTypeDDigits x = divAlgPos x.1 x.2 := rfl

/-- Inverse application of `posNatEquivLeadingNonzeroTypeDDigits`. -/
@[simp, grind =]
theorem posNatEquivLeadingNonzeroTypeDDigits_symm_apply
    (p : Σ k : ℕ, LeadingNonzeroTypeDDigits k) :
    posNatEquivLeadingNonzeroTypeDDigits.symm p =
      ⟨evalTypeDDigits p.2.1, evalTypeDDigits_pos_of_leadingNonzero p.2⟩ := rfl

end DivisionAndUniqueness

end Papers.arxiv_2211_00427
