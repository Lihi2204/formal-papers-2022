module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simion Breaz, Cristian Rafiliu,
   "Decompositions of matrices by using commutators", arXiv:2209.03195 (v1),
   https://arxiv.org/abs/2209.03195. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03195.MatrixCommutator

import Mathlib.Tactic.NoncommRing

/-!
# Matrices Whose Traces Are Sums of Commutators

This module formalizes Section 3.3 (*Matrices whose traces are sums of commutators*) of Simion
Breaz and Cristian Rafiliu, *Decompositions of matrices by using commutators*
(`arXiv:2209.03195v1`), over arbitrary unital associative (not necessarily commutative) rings
`[Ring R]`.

We analyze the ceiling-halving sequence `Papers.arxiv_2209_03195.halveCeilSeq n k` (`n_0 = n`,
`n_{k + 1} = ⌊(n_k + 1) / 2⌋`), prove its closed form `(n + 2 ^ k - 1) / 2 ^ k` and terminal value
`{1, 2}` at `Nat.log 2 n`, construct the lower-right block embedding
`Papers.arxiv_2209_03195.lowerRightBlock` with its `Matrix.fromBlocks` reindexing equivalence,
establish nilpotency and `(n - 1)`-term square-zero decompositions of strictly triangular matrices,
and iterate the outer-pair square-zero reduction `Papers.arxiv_2209_03195.outerPairSqZero`
`⌊log₂ n⌋` times to reduce any `n × n` matrix (`n ≥ 2`) to a lower-right `v × v` block
(`v ∈ {1, 2}`). Combining this reduction with `3 × 3` and `2 × 2` commutator-trace decompositions
yields the `⌊log₂ n⌋ + k + 2` nilpotent decomposition (`n ≥ 3`) and all square-zero refinements
(`n ≥ 2`).

## Main declarations

- `Papers.arxiv_2209_03195.halveCeilSeq`, `Papers.arxiv_2209_03195.halveCeilSeq_eq_div`,
  `Papers.arxiv_2209_03195.halveCeilSeq_le_self`,
  `Papers.arxiv_2209_03195.halveCeilSeq_log_two`: recursive ceiling-halving sequence, closed
  form, bound, and terminal value `{1, 2}` at `Nat.log 2 n`.
- `Papers.arxiv_2209_03195.lowerRightBlock`,
  `Papers.arxiv_2209_03195.lowerRightBlock_eq_reindex_fromBlocks`,
  `Papers.arxiv_2209_03195.trace_lowerRightBlock`,
  `Papers.arxiv_2209_03195.lowerRightBlock_mul_lowerRightBlock`,
  `Papers.arxiv_2209_03195.lowerRightBlock_pow_succ`,
  `Papers.arxiv_2209_03195.isNilpotent_lowerRightBlock_iff`,
  `Papers.arxiv_2209_03195.isUpperTriangular_lowerRightBlock_iff`,
  `Papers.arxiv_2209_03195.isLowerTriangular_lowerRightBlock_iff`,
  `Papers.arxiv_2209_03195.diag_lowerRightBlock_eq_zero_iff`,
  `Papers.arxiv_2209_03195.lowerRightBlock_lowerRightBlock`: lower-right `v × v` block embedding
  into `Matrix (Fin n) (Fin n) R` and its algebraic and structural API.
- `Papers.arxiv_2209_03195.pow_eq_zero_of_isUpperTriangular_diag_eq_zero`,
  `Papers.arxiv_2209_03195.isNilpotent_of_isUpperTriangular_diag_eq_zero`,
  `Papers.arxiv_2209_03195.pow_eq_zero_of_isLowerTriangular_diag_eq_zero`,
  `Papers.arxiv_2209_03195.isNilpotent_of_isLowerTriangular_diag_eq_zero`,
  `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isUpperTriangular_diag_eq_zero`,
  `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isLowerTriangular_diag_eq_zero`: nilpotency and
  `(n - 1)`-term square-zero decompositions of strictly triangular matrices over arbitrary rings.
- `Papers.arxiv_2209_03195.outerPairSqZero`,
  `Papers.arxiv_2209_03195.exists_outerPairSqZero_step`,
  `Papers.arxiv_2209_03195.exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp`,
  `Papers.arxiv_2209_03195.exists_sum_sq_zero_trace_zero_add_triangular_add_lowerRightBlock`:
  single-step outer-pair square-zero construction and `⌊log₂ n⌋`-step lower-right `{1, 2}`-block
  reduction.
- `Papers.arxiv_2209_03195.exists_isNilpotent_sum_of_isSumOfCommutators_trace`: decomposition of
  an `n × n` matrix (`n ≥ 3`) whose trace is a sum of `k` commutators into `⌊log₂ n⌋ + k + 2`
  nilpotent matrices.
- `Papers.arxiv_2209_03195.exists_cube_zero_triangular_sum_of_isSumOfCommutators_trace`,
  `Papers.arxiv_2209_03195.exists_sq_zero_add_diag_eq_zero_of_isCommutator_trace`,
  `Papers.arxiv_2209_03195.exists_sq_zero_triangular_sum_of_isSumOfCommutators_trace`,
  `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isSumOfCommutators_trace`: nilpotency-index
  refinement (`n ≥ 3`), `2 × 2` commutator-trace square-zero decomposition, `⌊log₂ n⌋ + 2k`
  square-zero plus triangular decomposition (`n ≥ 2`), and `⌊log₂ n⌋ + 2k + 2(n - 1)` square-zero
  decomposition (`n ≥ 2`).
- `Papers.arxiv_2209_03195.exists_noncomm_fin_four_nilpotent_and_sq_zero_decomp`: non-commutative
  intended-domain `4 × 4` witness over `Matrix (Fin 2) (Fin 2) ℤ`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (lines 355–471):
    - `\label{lem:descend-b2}`: `Papers.arxiv_2209_03195.halveCeilSeq`,
      `Papers.arxiv_2209_03195.halveCeilSeq_eq_div`,
      `Papers.arxiv_2209_03195.halveCeilSeq_log_two`.
    - `\label{lem:redu-case-3}`: `Papers.arxiv_2209_03195.lowerRightBlock`,
      `Papers.arxiv_2209_03195.lowerRightBlock_eq_reindex_fromBlocks`,
      `Papers.arxiv_2209_03195.outerPairSqZero`,
      `Papers.arxiv_2209_03195.exists_outerPairSqZero_step`,
      `Papers.arxiv_2209_03195.exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp`,
      `Papers.arxiv_2209_03195.exists_sum_sq_zero_trace_zero_add_triangular_add_lowerRightBlock`.
    - `\label{prop:nilp-dec}`:
      `Papers.arxiv_2209_03195.exists_isNilpotent_sum_of_isSumOfCommutators_trace`.
    - Remark (lines 469–471):
      `Papers.arxiv_2209_03195.exists_cube_zero_triangular_sum_of_isSumOfCommutators_trace`,
      `Papers.arxiv_2209_03195.exists_sq_zero_add_diag_eq_zero_of_isCommutator_trace`,
      `Papers.arxiv_2209_03195.exists_sq_zero_triangular_sum_of_isSumOfCommutators_trace`,
      `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isUpperTriangular_diag_eq_zero`,
      `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isLowerTriangular_diag_eq_zero`,
      `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isSumOfCommutators_trace`.

## Formalization Notes

None in Section 3.3.
-/

namespace Papers.arxiv_2209_03195

@[expose] public section

/-! ### Ceiling-halving sequence and binary logarithm descent -/

/-- The ceiling-halving sequence `n_k` starting at `n_0 = n` with recurrence
`n_{k + 1} = (n_k + 1) / 2` for all `k : ℕ`. -/
def halveCeilSeq (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => (halveCeilSeq n k + 1) / 2

theorem halveCeilSeq_def (n k : ℕ) :
    halveCeilSeq n k = match k with
      | 0 => n
      | k + 1 => (halveCeilSeq n k + 1) / 2 := by
  cases k <;> rfl

@[simp, grind =]
theorem halveCeilSeq_zero (n : ℕ) : halveCeilSeq n 0 = n :=
  rfl

@[simp, grind =]
theorem halveCeilSeq_succ (n k : ℕ) :
    halveCeilSeq n (k + 1) = (halveCeilSeq n k + 1) / 2 :=
  rfl

/-- Closed-form division formula for `Papers.arxiv_2209_03195.halveCeilSeq`: for all `n, k : ℕ`,
`halveCeilSeq n k = (n + 2 ^ k - 1) / 2 ^ k`. -/
theorem halveCeilSeq_eq_div (n k : ℕ) :
    halveCeilSeq n k = (n + 2 ^ k - 1) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hnum : n + 2 ^ k - 1 + 2 ^ k = n + 2 ^ (k + 1) - 1 := by
      rw [Nat.pow_succ]; omega
    rw [halveCeilSeq_succ, ih, ← Nat.add_div_right _ hpow, hnum, Nat.div_div_eq_div_mul,
      ← Nat.pow_succ]

/-- Every term of `Papers.arxiv_2209_03195.halveCeilSeq n` is bounded above by `n`. -/
theorem halveCeilSeq_le_self (n k : ℕ) : halveCeilSeq n k ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [halveCeilSeq_succ]; omega

/-- Evaluating `Papers.arxiv_2209_03195.halveCeilSeq n` at `m = Nat.log 2 n` for `0 < n` yields
`1` if `n = 2 ^ m` and `2` otherwise. -/
theorem halveCeilSeq_log_two {n : ℕ} (hn : 0 < n) :
    halveCeilSeq n (Nat.log 2 n) = if n = 2 ^ Nat.log 2 n then 1 else 2 := by
  set m := Nat.log 2 n
  have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hle : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [Nat.pow_succ] at hlt
  rw [halveCeilSeq_eq_div]
  split_ifs with heq
  · rw [heq]
    have hrew : 2 ^ m + 2 ^ m - 1 = 2 ^ m + (2 ^ m - 1) := by omega
    rw [hrew, Nat.add_div_left _ hpow_pos, Nat.div_eq_of_lt (by omega)]
  · have hstrict : 2 ^ m < n := lt_of_le_of_ne hle (Ne.symm heq)
    have hrew : n + 2 ^ m - 1 = 2 ^ m * 2 + (n - 2 ^ m - 1) := by omega
    rw [hrew, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt (by omega), add_zero]

/-! ### Lower-right block embedding and `fromBlocks` reindexing bridge -/

section LowerRightBlockZero

variable {R : Type*} [Zero R]

/-- Embed a `v × v` matrix `D` into the lower-right `v × v` corner of an `n × n` matrix (`v ≤ n`),
padding all rows and columns of index `< n - v` with zeros. -/
def lowerRightBlock (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if h : n - v ≤ i.val ∧ n - v ≤ j.val then
      D ⟨i.val - (n - v), by omega⟩ ⟨j.val - (n - v), by omega⟩
    else 0

theorem lowerRightBlock_def (n : ℕ) {v : ℕ} (hv : v ≤ n) (D : Matrix (Fin v) (Fin v) R) :
    lowerRightBlock n hv D = Matrix.of fun i j : Fin n ↦
      if h : n - v ≤ i.val ∧ n - v ≤ j.val then
        D ⟨i.val - (n - v), by omega⟩ ⟨j.val - (n - v), by omega⟩
      else 0 :=
  rfl

theorem lowerRightBlock_apply (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) (i j : Fin n) :
    lowerRightBlock n hv D i j =
      if h : n - v ≤ i.val ∧ n - v ≤ j.val then
        D ⟨i.val - (n - v), by omega⟩ ⟨j.val - (n - v), by omega⟩
      else 0 :=
  rfl

@[simp]
theorem lowerRightBlock_apply_of_le (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) {i j : Fin n}
    (hi : n - v ≤ i.val) (hj : n - v ≤ j.val) :
    lowerRightBlock n hv D i j =
      D ⟨i.val - (n - v), by omega⟩ ⟨j.val - (n - v), by omega⟩ :=
  dite_eq_left ⟨hi, hj⟩

@[simp]
theorem lowerRightBlock_apply_of_lt_left (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) {i j : Fin n} (hi : i.val < n - v) :
    lowerRightBlock n hv D i j = 0 :=
  dite_eq_right fun h ↦ by omega

@[simp]
theorem lowerRightBlock_apply_of_lt_right (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) {i j : Fin n} (hj : j.val < n - v) :
    lowerRightBlock n hv D i j = 0 :=
  dite_eq_right fun h ↦ by omega

/-- Evaluating `Papers.arxiv_2209_03195.lowerRightBlock n hv D` on indices shifted by `n - v`
recovers `D i j`. -/
theorem lowerRightBlock_apply_natAdd (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) (i j : Fin v) :
    lowerRightBlock n hv D
      (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) i))
      (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) j)) = D i j := by
  rw [lowerRightBlock_apply_of_le]
  · congr <;> simp
  · simp
  · simp

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv D` coincides with the `2 × 2` block matrix
`Matrix.fromBlocks 0 0 0 D` reindexed along `Fin (n - v) ⊕ Fin v ≃ Fin n`. -/
theorem lowerRightBlock_eq_reindex_fromBlocks (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) :
    lowerRightBlock n hv D =
      Matrix.reindex
        (finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hv)).toEquiv)
        (finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hv)).toEquiv)
        (Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 D) := by
  let e : Fin (n - v) ⊕ Fin v ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hv)).toEquiv
  change lowerRightBlock n hv D =
    Matrix.reindex e e (Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 D)
  ext i j
  obtain ⟨i', rfl⟩ := e.surjective i
  obtain ⟨j', rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i' with i₁ | i₂ <;> rcases j' with j₁ | j₂
  · have hi₁ : (e (Sum.inl i₁)).val < n - v := by simp [e, finSumFinEquiv_apply_left]
    simp [hi₁]
  · have hi₁ : (e (Sum.inl i₁)).val < n - v := by simp [e, finSumFinEquiv_apply_left]
    simp [hi₁]
  · have hj₁ : (e (Sum.inl j₁)).val < n - v := by simp [e, finSumFinEquiv_apply_left]
    simp [hj₁]
  · simp [e, finSumFinEquiv_apply_right]

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv` is injective. -/
theorem lowerRightBlock_injective (n : ℕ) {v : ℕ} (hv : v ≤ n) :
    Function.Injective (lowerRightBlock (R := R) n hv) := by
  intro D₁ D₂ h
  ext i j
  have hij := congr_fun (congr_fun h
    (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) i)))
    (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) j))
  simpa using hij

@[simp]
theorem lowerRightBlock_self (n : ℕ) (hv : n ≤ n) (D : Matrix (Fin n) (Fin n) R) :
    lowerRightBlock n hv D = D := by
  ext i j
  rw [lowerRightBlock_apply_of_le n hv D (by simp) (by simp)]
  congr 1 <;> ext <;> simp

@[simp]
theorem lowerRightBlock_zero (n : ℕ) {v : ℕ} (hv : v ≤ n) :
    lowerRightBlock n hv (0 : Matrix (Fin v) (Fin v) R) = 0 := by
  ext i j
  simp [lowerRightBlock_apply]

@[simp]
theorem lowerRightBlock_eq_zero_iff (n : ℕ) {v : ℕ} (hv : v ≤ n)
    {D : Matrix (Fin v) (Fin v) R} :
    lowerRightBlock n hv D = 0 ↔ D = 0 :=
  ⟨fun h ↦ lowerRightBlock_injective n hv (h.trans (lowerRightBlock_zero n hv).symm),
    fun h ↦ h ▸ lowerRightBlock_zero n hv⟩

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv D` is upper triangular if and only if `D` is
upper triangular. -/
theorem isUpperTriangular_lowerRightBlock_iff (n : ℕ) {v : ℕ} (hv : v ≤ n)
    {D : Matrix (Fin v) (Fin v) R} :
    (lowerRightBlock n hv D).IsUpperTriangular ↔ D.IsUpperTriangular := by
  refine ⟨fun h i j (hij : j < i) ↦ ?_, fun h i j (hij : j < i) ↦ ?_⟩
  · have hijv : j.val < i.val := hij
    have hij' : Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) j) <
        Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) i) := by
      rw [Fin.lt_def]; simp; omega
    simpa using h hij'
  · have hijv : j.val < i.val := hij
    rw [lowerRightBlock_apply]
    split_ifs with hle
    · exact h (show (⟨j.val - (n - v), _⟩ : Fin v) < ⟨i.val - (n - v), _⟩ by
        rw [Fin.lt_def]; simp; omega)
    · rfl

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv D` is lower triangular if and only if `D` is
lower triangular. -/
theorem isLowerTriangular_lowerRightBlock_iff (n : ℕ) {v : ℕ} (hv : v ≤ n)
    {D : Matrix (Fin v) (Fin v) R} :
    (lowerRightBlock n hv D).IsLowerTriangular ↔ D.IsLowerTriangular := by
  refine ⟨fun h i j (hij : i < j) ↦ ?_, fun h i j (hij : i < j) ↦ ?_⟩
  · have hijv : i.val < j.val := hij
    have hij' : Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) i) <
        Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) j) := by
      rw [Fin.lt_def]; simp; omega
    simpa using h hij'
  · have hijv : i.val < j.val := hij
    rw [lowerRightBlock_apply]
    split_ifs with hle
    · exact h (show (⟨i.val - (n - v), _⟩ : Fin v) < ⟨j.val - (n - v), _⟩ by
        rw [Fin.lt_def]; simp; omega)
    · rfl

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv D` has zero diagonal if and only if `D` has
zero diagonal. -/
theorem diag_lowerRightBlock_eq_zero_iff (n : ℕ) {v : ℕ} (hv : v ≤ n)
    {D : Matrix (Fin v) (Fin v) R} :
    (lowerRightBlock n hv D).diag = 0 ↔ D.diag = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    have hi := congr_fun h (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) i))
    simpa [Matrix.diag_apply] using hi
  · ext i
    simp only [Matrix.diag_apply, Pi.zero_apply, lowerRightBlock_apply]
    split_ifs with hle
    · exact congr_fun h ⟨i.val - (n - v), by omega⟩
    · rfl

/-- Nested lower-right block embeddings compose to a single lower-right block embedding. -/
theorem lowerRightBlock_lowerRightBlock (n : ℕ) {v₁ v₂ : ℕ} (hv₁ : v₁ ≤ v₂) (hv₂ : v₂ ≤ n)
    (D : Matrix (Fin v₁) (Fin v₁) R) :
    lowerRightBlock n hv₂ (lowerRightBlock v₂ hv₁ D) =
      lowerRightBlock n (hv₁.trans hv₂) D := by
  ext i j
  by_cases h₃ : n - v₁ ≤ i.val ∧ n - v₁ ≤ j.val
  · have hi₂ : n - v₂ ≤ i.val := by omega
    have hj₂ : n - v₂ ≤ j.val := by omega
    have hi₁ : v₂ - v₁ ≤ (⟨i.val - (n - v₂), by omega⟩ : Fin v₂).val := by simp; omega
    have hj₁ : v₂ - v₁ ≤ (⟨j.val - (n - v₂), by omega⟩ : Fin v₂).val := by simp; omega
    rw [lowerRightBlock_apply_of_le n hv₂ _ hi₂ hj₂,
      lowerRightBlock_apply_of_le v₂ hv₁ D hi₁ hj₁,
      lowerRightBlock_apply_of_le n (hv₁.trans hv₂) D h₃.1 h₃.2]
    congr 1 <;> ext <;> simp <;> omega
  · rcases not_and_or.mp h₃ with hi | hj
    · rw [lowerRightBlock_apply_of_lt_left n (hv₁.trans hv₂) D (by omega)]
      by_cases hi₂ : n - v₂ ≤ i.val ∧ n - v₂ ≤ j.val
      · rw [lowerRightBlock_apply_of_le n hv₂ _ hi₂.1 hi₂.2,
          lowerRightBlock_apply_of_lt_left v₂ hv₁ D (by simp; omega)]
      · rcases not_and_or.mp hi₂ with hlt | hlt
        · exact lowerRightBlock_apply_of_lt_left n hv₂ _ (by omega)
        · exact lowerRightBlock_apply_of_lt_right n hv₂ _ (by omega)
    · rw [lowerRightBlock_apply_of_lt_right n (hv₁.trans hv₂) D (by omega)]
      by_cases hj₂ : n - v₂ ≤ i.val ∧ n - v₂ ≤ j.val
      · rw [lowerRightBlock_apply_of_le n hv₂ _ hj₂.1 hj₂.2,
          lowerRightBlock_apply_of_lt_right v₂ hv₁ D (by simp; omega)]
      · rcases not_and_or.mp hj₂ with hlt | hlt
        · exact lowerRightBlock_apply_of_lt_left n hv₂ _ (by omega)
        · exact lowerRightBlock_apply_of_lt_right n hv₂ _ (by omega)

end LowerRightBlockZero

section LowerRightBlockAlgebra

variable {R : Type*}

/-- `Papers.arxiv_2209_03195.lowerRightBlock` preserves matrix addition. -/
theorem lowerRightBlock_add [AddZeroClass R] (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D E : Matrix (Fin v) (Fin v) R) :
    lowerRightBlock n hv (D + E) = lowerRightBlock n hv D + lowerRightBlock n hv E := by
  ext i j
  simp only [lowerRightBlock_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `Papers.arxiv_2209_03195.lowerRightBlock` commutes with finite sums. -/
theorem lowerRightBlock_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (n : ℕ) {v : ℕ} (hv : v ≤ n) (f : ι → Matrix (Fin v) (Fin v) R) :
    lowerRightBlock n hv (∑ x ∈ s, f x) = ∑ x ∈ s, lowerRightBlock n hv (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lowerRightBlock_add, ih, Finset.sum_insert ha]

@[simp]
theorem trace_lowerRightBlock [AddCommMonoid R] (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) :
    (lowerRightBlock n hv D).trace = D.trace := by
  let e : Fin (n - v) ⊕ Fin v ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hv)).toEquiv
  let FB : Matrix (Fin (n - v) ⊕ Fin v) (Fin (n - v) ⊕ Fin v) R :=
    Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 D
  rw [lowerRightBlock_eq_reindex_fromBlocks]
  change (∑ i : Fin n, FB (e.symm i) (e.symm i)) = D.trace
  rw [e.symm.sum_comp (fun x ↦ FB x x)]
  simp [FB, Fintype.sum_sum_type, Matrix.trace]

/-- `Papers.arxiv_2209_03195.lowerRightBlock` is multiplicative on products of `v × v` blocks. -/
theorem lowerRightBlock_mul_lowerRightBlock [NonUnitalNonAssocSemiring R]
    (n : ℕ) {v : ℕ} (hv : v ≤ n) (D E : Matrix (Fin v) (Fin v) R) :
    lowerRightBlock n hv D * lowerRightBlock n hv E = lowerRightBlock n hv (D * E) := by
  let e : Fin (n - v) ⊕ Fin v ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.sub_add_cancel hv)).toEquiv
  let FBD : Matrix (Fin (n - v) ⊕ Fin v) (Fin (n - v) ⊕ Fin v) R :=
    Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 D
  let FBE : Matrix (Fin (n - v) ⊕ Fin v) (Fin (n - v) ⊕ Fin v) R :=
    Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 E
  let FBDE : Matrix (Fin (n - v) ⊕ Fin v) (Fin (n - v) ⊕ Fin v) R :=
    Matrix.fromBlocks (0 : Matrix (Fin (n - v)) (Fin (n - v)) R) 0 0 (D * E)
  rw [lowerRightBlock_eq_reindex_fromBlocks n hv D,
    lowerRightBlock_eq_reindex_fromBlocks n hv E,
    lowerRightBlock_eq_reindex_fromBlocks n hv (D * E)]
  ext i j
  change (∑ k : Fin n, FBD (e.symm i) (e.symm k) * FBE (e.symm k) (e.symm j)) =
    FBDE (e.symm i) (e.symm j)
  rw [e.symm.sum_comp (fun k ↦ FBD (e.symm i) k * FBE k (e.symm j))]
  have hmul : FBD * FBE = FBDE := by
    simp [FBD, FBE, FBDE, Matrix.fromBlocks_multiply]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul (e.symm i)) (e.symm j)

/-- Positive powers of `Papers.arxiv_2209_03195.lowerRightBlock n hv D` equal
`Papers.arxiv_2209_03195.lowerRightBlock n hv (D ^ m)`. The hypothesis `1 ≤ m` is necessary
whenever `v < n`, since `(lowerRightBlock n hv D) ^ 0 = 1`. -/
theorem lowerRightBlock_pow_succ [Semiring R] (n : ℕ) {v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin v) R) {m : ℕ} (hm : 1 ≤ m) :
    lowerRightBlock n hv D ^ m = lowerRightBlock n hv (D ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [h1, pow_succ, ih, lowerRightBlock_mul_lowerRightBlock, ← pow_succ]

/-- `Papers.arxiv_2209_03195.lowerRightBlock n hv D` is nilpotent if and only if `D` is
nilpotent. -/
theorem isNilpotent_lowerRightBlock_iff [Semiring R] (n : ℕ) {v : ℕ} (hv : v ≤ n)
    {D : Matrix (Fin v) (Fin v) R} :
    IsNilpotent (lowerRightBlock n hv D) ↔ IsNilpotent D := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    have hm' : lowerRightBlock n hv D ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
    rwa [lowerRightBlock_pow_succ n hv D (by omega), lowerRightBlock_eq_zero_iff] at hm'
  · rintro ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    have hm' : D ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
    rw [lowerRightBlock_pow_succ n hv D (by omega), hm', lowerRightBlock_zero]

end LowerRightBlockAlgebra

/-! ### Nilpotency and square-zero decomposition of strictly triangular matrices -/

section StrictlyTriangular

variable {R : Type*} [Ring R]

private theorem pow_apply_eq_zero_of_strictUpper {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsUpperTriangular) (hd : T.diag = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (T ^ k) i j = 0
  | 0, i, j, hij => by
    simp only [pow_zero]
    exact Matrix.one_apply_ne fun h ↦ by subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases hℓ : ℓ.val < i.val + k
    · rw [pow_apply_eq_zero_of_strictUpper hT hd k i ℓ hℓ, zero_mul]
    · have hjℓ : j ≤ ℓ := Fin.le_iff_val_le_val.mpr (by omega)
      rcases hjℓ.lt_or_eq with hlt | rfl
      · rw [hT hlt, mul_zero]
      · rw [show T j j = 0 from congr_fun hd j, mul_zero]

private theorem pow_apply_eq_zero_of_strictLower {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsLowerTriangular) (hd : T.diag = 0) :
    ∀ (k : ℕ) (i j : Fin n), i.val < j.val + k → (T ^ k) i j = 0
  | 0, i, j, hij => by
    simp only [pow_zero]
    exact Matrix.one_apply_ne fun h ↦ by subst h; omega
  | k + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    by_cases hℓ : i.val < ℓ.val + k
    · rw [pow_apply_eq_zero_of_strictLower hT hd k i ℓ hℓ, zero_mul]
    · have hℓj : ℓ ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
      rcases hℓj.lt_or_eq with hlt | rfl
      · rw [show T ℓ j = 0 from hT hlt, mul_zero]
      · rw [show T ℓ ℓ = 0 from congr_fun hd ℓ, mul_zero]

/-- Every `n × n` upper triangular matrix over a ring `R` with zero diagonal satisfies
`T ^ n = 0`. -/
theorem pow_eq_zero_of_isUpperTriangular_diag_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsUpperTriangular) (hd : T.diag = 0) :
    T ^ n = 0 := by
  ext i j
  exact pow_apply_eq_zero_of_strictUpper hT hd n i j (by omega)

/-- Every `n × n` upper triangular matrix over a ring `R` with zero diagonal is nilpotent. -/
theorem isNilpotent_of_isUpperTriangular_diag_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsUpperTriangular) (hd : T.diag = 0) :
    IsNilpotent T :=
  ⟨n, pow_eq_zero_of_isUpperTriangular_diag_eq_zero hT hd⟩

/-- Every `n × n` lower triangular matrix over a ring `R` with zero diagonal satisfies
`T ^ n = 0`. -/
theorem pow_eq_zero_of_isLowerTriangular_diag_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsLowerTriangular) (hd : T.diag = 0) :
    T ^ n = 0 := by
  ext i j
  exact pow_apply_eq_zero_of_strictLower hT hd n i j (by omega)

/-- Every `n × n` lower triangular matrix over a ring `R` with zero diagonal is nilpotent. -/
theorem isNilpotent_of_isLowerTriangular_diag_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsLowerTriangular) (hd : T.diag = 0) :
    IsNilpotent T :=
  ⟨n, pow_eq_zero_of_isLowerTriangular_diag_eq_zero hT hd⟩

/-- Every `n × n` upper triangular matrix (`1 ≤ n`) over a ring `R` with zero diagonal is a sum
of `n - 1` square-zero matrices obtained by isolating columns `1, …, n - 1`. -/
theorem exists_sq_zero_sum_of_isUpperTriangular_diag_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (hd : T.diag = 0) :
    ∃ S : Fin (n - 1) → Matrix (Fin n) (Fin n) R,
      (∀ c, S c ^ 2 = 0) ∧ T = ∑ c, S c := by
  let S : Fin (n - 1) → Matrix (Fin n) (Fin n) R := fun c ↦
    Matrix.of fun i j ↦ if j.val = c.val + 1 then T i j else 0
  refine ⟨S, fun c ↦ ?_, ?_⟩
  · ext i j
    rw [sq, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    simp only [S, Matrix.of_apply]
    by_cases hℓ : ℓ.val = c.val + 1
    · by_cases hj : j.val = c.val + 1
      · obtain rfl : ℓ = j := Fin.ext (by omega)
        simp [hℓ, show T ℓ ℓ = 0 from congr_fun hd ℓ]
      · simp [hℓ, hj]
    · simp [hℓ]
  · ext i j
    simp only [Matrix.sum_apply, S, Matrix.of_apply]
    by_cases hj0 : j.val = 0
    · have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      have hTij : T i j = 0 := hji.lt_or_eq.elim (fun hlt ↦ hT hlt) (fun heq ↦ heq ▸ congr_fun hd j)
      rw [hTij, eq_comm]
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ by omega
    · let c₀ : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      have hc₀ : j.val = c₀.val + 1 := by simp [c₀]; omega
      rw [Finset.sum_eq_single c₀]
      · rw [ite_eq_left hc₀]
      · intro c _ hc
        refine ite_eq_right fun hcj ↦ hc ?_
        ext; simp [c₀]; omega
      · exact fun hc₀' ↦ absurd (Finset.mem_univ c₀) hc₀'

/-- Every `n × n` lower triangular matrix (`1 ≤ n`) over a ring `R` with zero diagonal is a sum
of `n - 1` square-zero matrices obtained by isolating rows `1, …, n - 1`. -/
theorem exists_sq_zero_sum_of_isLowerTriangular_diag_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsLowerTriangular) (hd : T.diag = 0) :
    ∃ S : Fin (n - 1) → Matrix (Fin n) (Fin n) R,
      (∀ r, S r ^ 2 = 0) ∧ T = ∑ r, S r := by
  let S : Fin (n - 1) → Matrix (Fin n) (Fin n) R := fun r ↦
    Matrix.of fun i j ↦ if i.val = r.val + 1 then T i j else 0
  refine ⟨S, fun r ↦ ?_, ?_⟩
  · ext i j
    rw [sq, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    simp only [S, Matrix.of_apply]
    by_cases hi : i.val = r.val + 1
    · by_cases hℓ : ℓ.val = r.val + 1
      · obtain rfl : i = ℓ := Fin.ext (by omega)
        simp [hi, show T i i = 0 from congr_fun hd i]
      · simp [hi, hℓ]
    · simp [hi]
  · ext i j
    simp only [Matrix.sum_apply, S, Matrix.of_apply]
    by_cases hi0 : i.val = 0
    · have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
      have hTij : T i j = 0 := hij.lt_or_eq.elim (fun hlt ↦ hT hlt) (fun heq ↦ heq ▸ congr_fun hd i)
      rw [hTij, eq_comm]
      exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ by omega
    · let r₀ : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hr₀ : i.val = r₀.val + 1 := by simp [r₀]; omega
      rw [Finset.sum_eq_single r₀]
      · rw [ite_eq_left hr₀]
      · intro r _ hr
        refine ite_eq_right fun hri ↦ hr ?_
        ext; simp [r₀]; omega
      · exact fun hr₀' ↦ absurd (Finset.mem_univ r₀) hr₀'

end StrictlyTriangular

/-! ### Outer-pair square-zero matrix and `⌊log₂ n⌋`-step block reduction -/

section OuterPairReduction

variable {R : Type*} [Ring R]

/-- Single-step outer-pair square-zero matrix `N_n(A)` attached to `A : Matrix (Fin n) (Fin n) R`:
for each index `0 ≤ i < n / 2` and its reflected partner `j = n - 1 - i`, the `2 × 2` principal
submatrix on `{i, j}` equals `[[A i i, A i i], [-A i i, -A i i]]`, and all other entries are `0`. -/
def outerPairSqZero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if _ : i.val < n / 2 then
      if j.val = i.val ∨ j.val = n - 1 - i.val then A i i else 0
    else if _ : (n + 1) / 2 ≤ i.val then
      if j.val = n - 1 - i.val ∨ j.val = i.val then
        -A ⟨n - 1 - i.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
      else 0
    else 0

theorem outerPairSqZero_def {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    outerPairSqZero A = Matrix.of fun i j : Fin n ↦
      if _ : i.val < n / 2 then
        if j.val = i.val ∨ j.val = n - 1 - i.val then A i i else 0
      else if _ : (n + 1) / 2 ≤ i.val then
        if j.val = n - 1 - i.val ∨ j.val = i.val then
          -A ⟨n - 1 - i.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
        else 0
      else 0 :=
  rfl

private theorem outerPairSqZero_apply_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {i : Fin n} (hi : i.val < n / 2) (j : Fin n) :
    outerPairSqZero A i j = if j.val = i.val ∨ j.val = n - 1 - i.val then A i i else 0 := by
  rw [outerPairSqZero_def, Matrix.of_apply, dite_eq_left hi]

private theorem outerPairSqZero_apply_of_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {i : Fin n} (hi : (n + 1) / 2 ≤ i.val) (j : Fin n) :
    outerPairSqZero A i j =
      if j.val = n - 1 - i.val ∨ j.val = i.val then
        -A ⟨n - 1 - i.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
      else 0 := by
  have hnot : ¬ i.val < n / 2 := by omega
  rw [outerPairSqZero_def, Matrix.of_apply, dite_eq_right hnot, dite_eq_left hi]

private theorem outerPairSqZero_apply_of_mid {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    {i : Fin n} (hi₁ : ¬ i.val < n / 2) (hi₂ : ¬ (n + 1) / 2 ≤ i.val) (j : Fin n) :
    outerPairSqZero A i j = 0 := by
  rw [outerPairSqZero_def, Matrix.of_apply, dite_eq_right hi₁, dite_eq_right hi₂]

@[simp]
theorem outerPairSqZero_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    outerPairSqZero A ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.zero_apply]
  by_cases hi : i.val < n / 2
  · let i' : Fin n := ⟨n - 1 - i.val, by omega⟩
    have hne : i ≠ i' := fun h ↦ by have hv := congr_arg Fin.val h; simp [i'] at hv; omega
    have hi'_ge : (n + 1) / 2 ≤ i'.val := by simp [i']; omega
    have hi'_rev : (⟨n - 1 - i'.val, by omega⟩ : Fin n) = i := by ext; simp [i']; omega
    have hsum :
        ∑ ℓ : Fin n, outerPairSqZero A i ℓ * outerPairSqZero A ℓ j =
          ∑ ℓ ∈ ({i, i'} : Finset (Fin n)), outerPairSqZero A i ℓ * outerPairSqZero A ℓ j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
      have hne1 : ℓ.val ≠ i.val := fun hv ↦ hℓ.1 (Fin.ext hv)
      have hne2 : ℓ.val ≠ n - 1 - i.val := fun hv ↦ hℓ.2 (Fin.ext hv)
      simp [outerPairSqZero_apply_of_lt A hi, hne1, hne2]
    rw [hsum, Finset.sum_pair hne, outerPairSqZero_apply_of_lt A hi i,
      outerPairSqZero_apply_of_lt A hi i', outerPairSqZero_apply_of_lt A hi j,
      outerPairSqZero_apply_of_ge A hi'_ge j, hi'_rev]
    simp only [i', true_or, or_true, ↓reduceIte]
    have hj_iff : (j.val = n - 1 - (n - 1 - i.val) ∨ j.val = n - 1 - i.val) ↔
        (j.val = i.val ∨ j.val = n - 1 - i.val) := by omega
    by_cases hj : j.val = i.val ∨ j.val = n - 1 - i.val
    · rw [ite_eq_left hj, ite_eq_left (hj_iff.mpr hj), mul_neg, add_neg_cancel]
    · rw [ite_eq_right hj, ite_eq_right (mt hj_iff.mp hj), mul_zero, add_zero]
  · by_cases hi' : (n + 1) / 2 ≤ i.val
    · let p : Fin n := ⟨n - 1 - i.val, by omega⟩
      have hp_lt : p.val < n / 2 := by simp [p]; omega
      have hne : p ≠ i := fun h ↦ by have hv := congr_arg Fin.val h; simp [p] at hv; omega
      have hsum :
          ∑ ℓ : Fin n, outerPairSqZero A i ℓ * outerPairSqZero A ℓ j =
            ∑ ℓ ∈ ({p, i} : Finset (Fin n)), outerPairSqZero A i ℓ * outerPairSqZero A ℓ j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
        have hne1 : ℓ.val ≠ n - 1 - i.val := fun hv ↦ hℓ.1 (Fin.ext hv)
        have hne2 : ℓ.val ≠ i.val := fun hv ↦ hℓ.2 (Fin.ext hv)
        simp [outerPairSqZero_apply_of_ge A hi', hne1, hne2]
      rw [hsum, Finset.sum_pair hne, outerPairSqZero_apply_of_ge A hi' p,
        outerPairSqZero_apply_of_ge A hi' i, outerPairSqZero_apply_of_lt A hp_lt j,
        outerPairSqZero_apply_of_ge A hi' j]
      simp only [p, true_or, or_true, ↓reduceIte]
      have hj_iff : (j.val = n - 1 - i.val ∨ j.val = n - 1 - (n - 1 - i.val)) ↔
          (j.val = n - 1 - i.val ∨ j.val = i.val) := by omega
      by_cases hj : j.val = n - 1 - i.val ∨ j.val = i.val
      · rw [ite_eq_left (hj_iff.mpr hj), ite_eq_left hj, neg_mul, neg_mul_neg, neg_add_cancel]
      · rw [ite_eq_right (mt hj_iff.mp hj), ite_eq_right hj, mul_zero, add_zero]
    · exact Finset.sum_eq_zero fun ℓ _ ↦ by
        rw [outerPairSqZero_apply_of_mid A hi hi', zero_mul]

@[simp]
theorem trace_outerPairSqZero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (outerPairSqZero A).trace = 0 := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < n / 2
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (n + 1) / 2 ≤ i.val
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦ by omega
  have hsupp : (outerPairSqZero A).trace = ∑ i ∈ S₁ ∪ S₂, outerPairSqZero A i i := by
    rw [Matrix.trace]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hi
    exact outerPairSqZero_apply_of_mid A hi.1 hi.2 i
  rw [hsupp, Finset.sum_union hdisj]
  have hS₁ : ∑ i ∈ S₁, outerPairSqZero A i i = ∑ i ∈ S₁, A i i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [outerPairSqZero_apply_of_lt A hi]
  have hS₂ : ∑ j ∈ S₂, outerPairSqZero A j j = ∑ i ∈ S₁, -A i i := by
    symm
    refine Finset.sum_nbij'
      (fun i ↦ if h : i.val < n / 2 then ⟨n - 1 - i.val, by omega⟩ else i)
      (fun j ↦ if h : (n + 1) / 2 ≤ j.val then ⟨n - 1 - j.val, by omega⟩ else j)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [dite_eq_left hi]; simp; omega
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [dite_eq_left hj]; simp; omega
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [dite_eq_left hi, dite_eq_left (by simp; omega)]
      ext; simp; omega
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [dite_eq_left hj, dite_eq_left (by simp; omega)]
      ext; simp; omega
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [dite_eq_left hi]
      let j : Fin n := ⟨n - 1 - i.val, by omega⟩
      have hj_ge : (n + 1) / 2 ≤ j.val := by simp [j]; omega
      have hrev : (⟨n - 1 - j.val, by omega⟩ : Fin n) = i := by ext; simp [j]; omega
      change -A i i = outerPairSqZero A j j
      rw [outerPairSqZero_apply_of_ge A hj_ge j, hrev]
      simp
  rw [hS₁, hS₂, Finset.sum_neg_distrib, add_neg_cancel]

/-- Single-step outer-pair decomposition: every `A : Matrix (Fin n) (Fin n) R` decomposes as
`outerPairSqZero A + Tu + Tl + lowerRightBlock n _ A₁` where `Tu` is strictly upper triangular,
`Tl` is strictly lower triangular, and `A₁` has size `((n + 1) / 2) × ((n + 1) / 2)`. -/
theorem exists_outerPairSqZero_step {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ (Tu Tl : Matrix (Fin n) (Fin n) R)
      (A₁ : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) R),
      outerPairSqZero A ^ 2 = 0 ∧
      (outerPairSqZero A).trace = 0 ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = outerPairSqZero A + Tu + Tl + lowerRightBlock n (by omega) A₁ := by
  let v : ℕ := (n + 1) / 2
  have hv : v ≤ n := by omega
  let R' : Matrix (Fin n) (Fin n) R := A - outerPairSqZero A
  let Tu : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if ¬ (n - v ≤ i.val ∧ n - v ≤ j.val) ∧ i < j then R' i j else 0
  let Tl : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if ¬ (n - v ≤ i.val ∧ n - v ≤ j.val) ∧ j < i then R' i j else 0
  let A₁ : Matrix (Fin v) (Fin v) R :=
    Matrix.of fun p q ↦
      R' (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) p))
        (Fin.cast (Nat.sub_add_cancel hv) (Fin.natAdd (n - v) q))
  refine ⟨Tu, Tl, A₁, outerPairSqZero_sq A, trace_outerPairSqZero A,
    fun i j (hij : j < i) ↦ ?_, ?_, fun i j (hij : i < j) ↦ ?_, ?_, ?_⟩
  · simp [Tu, asymm hij]
  · ext i; simp [Tu]
  · simp [Tl, asymm hij]
  · ext i; simp [Tl]
  · ext i j
    by_cases hblk : n - v ≤ i.val ∧ n - v ≤ j.val
    · have hTu0 : Tu i j = 0 := ite_eq_right fun h ↦ h.1 hblk
      have hTl0 : Tl i j = 0 := ite_eq_right fun h ↦ h.1 hblk
      have hLR : lowerRightBlock n hv A₁ i j = R' i j := by
        rw [lowerRightBlock_apply_of_le n hv A₁ hblk.1 hblk.2]
        simp only [A₁, Matrix.of_apply]
        congr 1 <;> ext <;> simp <;> omega
      simp only [Matrix.add_apply, hTu0, hTl0, hLR, R', Matrix.sub_apply]
      abel_nf
    · have hLR0 : lowerRightBlock n hv A₁ i j = 0 := by
        rcases not_and_or.mp hblk with hi | hj
        · exact lowerRightBlock_apply_of_lt_left n hv A₁ (by omega)
        · exact lowerRightBlock_apply_of_lt_right n hv A₁ (by omega)
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hTu_eq : Tu i j = R' i j := ite_eq_left ⟨hblk, hij⟩
        have hTl_eq : Tl i j = 0 := ite_eq_right fun h ↦ absurd h.2 (asymm hij)
        simp only [Matrix.add_apply, hTu_eq, hTl_eq, hLR0, R', Matrix.sub_apply]
        abel_nf
      · have hilt : i.val < n / 2 := by omega
        have hNii : outerPairSqZero A i i = A i i := by
          simp [outerPairSqZero_apply_of_lt A hilt]
        have hTu0 : Tu i i = 0 := by simp [Tu]
        have hTl0 : Tl i i = 0 := by simp [Tl]
        simp [hTu0, hTl0, hLR0, hNii]
      · have hTu_eq : Tu i j = 0 := ite_eq_right fun h ↦ absurd h.2 (asymm hji)
        have hTl_eq : Tl i j = R' i j := ite_eq_left ⟨hblk, hji⟩
        simp only [Matrix.add_apply, hTu_eq, hTl_eq, hLR0, R', Matrix.sub_apply]
        abel_nf

private theorem exists_halveCeilSeq_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ,
      ∃ (M : Fin k → Matrix (Fin n) (Fin n) R)
        (Tu Tl : Matrix (Fin n) (Fin n) R)
        (D : Matrix (Fin (halveCeilSeq n k)) (Fin (halveCeilSeq n k)) R),
        (∀ i, M i ^ 2 = 0 ∧ (M i).trace = 0) ∧
        Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
        Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
        A = (∑ i, M i) + Tu + Tl + lowerRightBlock n (halveCeilSeq_le_self n k) D
  | 0 => by
    refine ⟨Fin.elim0, 0, 0, A, fun i ↦ Fin.elim0 i, Matrix.blockTriangular_zero,
      Matrix.diag_zero, Matrix.blockTriangular_zero, Matrix.diag_zero, ?_⟩
    simp only [Fintype.sum_empty, zero_add]
    exact (lowerRightBlock_self n _ A).symm
  | k + 1 => by
    rcases exists_halveCeilSeq_decomp A k with
      ⟨M, Tu, Tl, D, hM, hTu, hTud, hTl, hTld, hA⟩
    have hk : halveCeilSeq n k ≤ n := halveCeilSeq_le_self n k
    rcases exists_outerPairSqZero_step D with
      ⟨Tu_D, Tl_D, D', hND_sq, hND_tr, hTu_D, hTu_Dd, hTl_D, hTl_Dd, hD⟩
    let M_last : Matrix (Fin n) (Fin n) R := lowerRightBlock n hk (outerPairSqZero D)
    have hM_last_sq : M_last ^ 2 = 0 := by
      rw [lowerRightBlock_pow_succ n hk _ (by omega), hND_sq, lowerRightBlock_zero]
    have hM_last_tr : M_last.trace = 0 := by rw [trace_lowerRightBlock, hND_tr]
    refine ⟨Fin.snoc M M_last,
      Tu + lowerRightBlock n hk Tu_D,
      Tl + lowerRightBlock n hk Tl_D,
      D', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa using ⟨hM_last_sq, hM_last_tr⟩) (fun j ↦ ?_) i
      simpa using hM j
    · exact hTu.add ((isUpperTriangular_lowerRightBlock_iff n hk).mpr hTu_D)
    · rw [Matrix.diag_add, hTud, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hk).mpr hTu_Dd
    · exact hTl.add ((isLowerTriangular_lowerRightBlock_iff n hk).mpr hTl_D)
    · rw [Matrix.diag_add, hTld, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hk).mpr hTl_Dd
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hD_emb := congr_arg (lowerRightBlock n hk) hD
      rw [lowerRightBlock_add, lowerRightBlock_add, lowerRightBlock_add,
        lowerRightBlock_lowerRightBlock] at hD_emb
      rw [hA, hD_emb]
      dsimp only [M_last]
      abel

/-- Every `n × n` matrix (`2 ≤ n`) over a unital associative ring `R` decomposes into a sum of
`Nat.log 2 n` square-zero trace-zero matrices, an upper triangular matrix with zero diagonal, a
lower triangular matrix with zero diagonal, and a lower-right `v × v` block with `v ∈ {1, 2}`. -/
theorem exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    ∃ (v : ℕ) (hv : v = 1 ∨ v = 2)
      (M : Fin (Nat.log 2 n) → Matrix (Fin n) (Fin n) R)
      (Tu Tl : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin v) (Fin v) R),
      (∀ i, M i ^ 2 = 0 ∧ (M i).trace = 0) ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = (∑ i, M i) + Tu + Tl +
        lowerRightBlock n (by rcases hv with rfl | rfl <;> omega) D := by
  rcases exists_halveCeilSeq_decomp A (Nat.log 2 n) with
    ⟨M, Tu, Tl, D, hM, hTu, hTud, hTl, hTld, hA⟩
  have hv : halveCeilSeq n (Nat.log 2 n) = 1 ∨
      halveCeilSeq n (Nat.log 2 n) = 2 := by
    rw [halveCeilSeq_log_two (by omega)]
    split_ifs <;> simp
  exact ⟨halveCeilSeq n (Nat.log 2 n), hv, M, Tu, Tl, D, hM, hTu, hTud, hTl, hTld, hA⟩

/-- Aggregated-`B` form of
`Papers.arxiv_2209_03195.exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp`: for
`2 ≤ n`, every `A : Matrix (Fin n) (Fin n) R` decomposes as `B + Tu + Tl + lowerRightBlock … D`
where `B` is a sum of `Nat.log 2 n` square-zero trace-zero matrices, `Tu` and `Tl` are strictly
upper and strictly lower triangular, and `D` is `v × v` with `v ∈ {1, 2}`. -/
theorem exists_sum_sq_zero_trace_zero_add_triangular_add_lowerRightBlock
    {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    ∃ (v : ℕ) (hv : v = 1 ∨ v = 2)
      (B Tu Tl : Matrix (Fin n) (Fin n) R) (D : Matrix (Fin v) (Fin v) R),
      (∃ M : Fin (Nat.log 2 n) → Matrix (Fin n) (Fin n) R,
        (∀ i, M i ^ 2 = 0 ∧ (M i).trace = 0) ∧ B = ∑ i, M i) ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = B + Tu + Tl +
        lowerRightBlock n (by rcases hv with rfl | rfl <;> omega) D := by
  rcases exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp hn A with
    ⟨v, hv, M, Tu, Tl, D, hM, hTu, hTud, hTl, hTld, hA⟩
  exact ⟨v, hv, ∑ i, M i, Tu, Tl, D, ⟨M, hM, rfl⟩, hTu, hTud, hTl, hTld, hA⟩

end OuterPairReduction

/-! ### Nilpotent and square-zero decompositions for matrices with commutator-sum trace -/

section CommutatorTraceDecompositions

variable {R : Type*} [Ring R]

private theorem trace_eq_zero_of_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hd : M.diag = 0) : M.trace = 0 := by
  rw [Matrix.trace, hd]; simp

private theorem trace_sum_fin {ι : Type*} (s : Finset ι) {n : ℕ}
    (f : ι → Matrix (Fin n) (Fin n) R) :
    (∑ r ∈ s, f r).trace = ∑ r ∈ s, (f r).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private theorem isUpperTriangular_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    {f : ι → Matrix (Fin n) (Fin n) R} (hf : ∀ r ∈ s, (f r).IsUpperTriangular) :
    (∑ r ∈ s, f r).IsUpperTriangular := fun i j hij ↦ by
  simp only [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r hr ↦ hf r hr hij

private theorem isLowerTriangular_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    {f : ι → Matrix (Fin n) (Fin n) R} (hf : ∀ r ∈ s, (f r).IsLowerTriangular) :
    (∑ r ∈ s, f r).IsLowerTriangular := fun i j (hij : i < j) ↦ by
  simp only [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r hr ↦ hf r hr hij

private theorem diag_sum_eq_zero {ι : Type*} (s : Finset ι) {n : ℕ}
    {f : ι → Matrix (Fin n) (Fin n) R} (hf : ∀ r ∈ s, (f r).diag = 0) :
    (∑ r ∈ s, f r).diag = 0 := by
  ext i
  simp only [Matrix.diag_apply, Matrix.sum_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r hr ↦ congr_fun (hf r hr) i

private theorem exists_diag_eq_zero_triangular_split {n : ℕ} {Z : Matrix (Fin n) (Fin n) R}
    (hd : Z.diag = 0) :
    ∃ Tu Tl : Matrix (Fin n) (Fin n) R,
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      Z = Tu + Tl := by
  let Tu : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i < j then Z i j else 0
  let Tl : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if j < i then Z i j else 0
  refine ⟨Tu, Tl, fun i j (hij : j < i) ↦ by simp [Tu, asymm hij], by ext i; simp [Tu],
    fun i j (hij : i < j) ↦ by simp [Tl, asymm hij], by ext i; simp [Tl], ?_⟩
  ext i j
  simp only [Matrix.add_apply, Tu, Tl, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, asymm hij]
  · simpa using congr_fun hd i
  · simp [hji, asymm hji]

private theorem exists_sq_zero_trace_zero_of_trace_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hTr : A.trace = 0) :
    ∃ B₀ Tu Tl : Matrix (Fin n) (Fin n) R,
      B₀ ^ 2 = 0 ∧ B₀.trace = 0 ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = B₀ + Tu + Tl := by
  let B₀ : Matrix (Fin n) (Fin n) R := Matrix.of fun i _ ↦ A i i
  have hB₀_sq : B₀ ^ 2 = 0 := by
    ext i j
    rw [sq, Matrix.mul_apply, Matrix.zero_apply]
    simp only [B₀, Matrix.of_apply]
    rw [← Finset.mul_sum]
    change A i i * A.trace = 0
    rw [hTr, mul_zero]
  have hd : (A - B₀).diag = 0 := by ext i; simp [B₀]
  rcases exists_diag_eq_zero_triangular_split hd with ⟨Tu, Tl, hTu, hTud, hTl, hTld, hZ⟩
  refine ⟨B₀, Tu, Tl, hB₀_sq, hTr, hTu, hTud, hTl, hTld, ?_⟩
  calc
    A = B₀ + (A - B₀) := by abel
    _ = B₀ + Tu + Tl := by rw [hZ]; abel

private theorem exists_fin_three_cube_zero_of_isCommutator_trace
    (B : Matrix (Fin 3) (Fin 3) R) (hB : IsCommutator B.trace) :
    ∃ N K L : Matrix (Fin 3) (Fin 3) R,
      N ^ 3 = 0 ∧
      K.IsUpperTriangular ∧ K.diag = 0 ∧
      L.IsLowerTriangular ∧ L.diag = 0 ∧
      B = N + K + L := by
  have hB' : IsCommutator (B.trace - ∑ _ : Fin 3, ((0 : R) + 0 + 0)) := by simpa using hB
  rcases exists_triangular_add_decomp_of_trace B 0 0 0 hB' with
    ⟨U, T₁, T₂, L₃, hT₁, hd₁, hT₂, hd₂, hL₃, hd₃, hdecomp⟩
  let N : Matrix (Fin 3) (Fin 3) R :=
    (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)
  have hN3 : N ^ 3 = 0 := by
    have hcub := conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular U hT₁ hd₁
      (Subring.zero_mem _) (Subring.zero_mem _) (Subring.zero_mem _)
    simp only [Pi.zero_apply, map_zero, sub_zero] at hcub
    simpa [N, pow_three, mul_assoc] using hcub
  have hz : (![(0 : R), 0, 0] : Fin 3 → R) = 0 := by ext i; fin_cases i <;> rfl
  rw [Pi.zero_apply, hz] at hd₂ hd₃
  exact ⟨N, T₂, L₃, hN3, hT₂, hd₂, hL₃, hd₃, hdecomp⟩

private theorem exists_fin_sum_matrix_of_isSumOfCommutators_trace {v : ℕ} (hv : 1 ≤ v) {m : ℕ}
    (C : Matrix (Fin v) (Fin v) R) (hC : IsSumOfCommutators (m + 1) C.trace) :
    ∃ P : Fin (m + 1) → Matrix (Fin v) (Fin v) R,
      (∀ r, IsCommutator (P r).trace) ∧ C = ∑ r, P r := by
  rcases isSumOfCommutators_iff.mp hC with ⟨c, hc, htr⟩
  let i₀ : Fin v := ⟨0, hv⟩
  let P : Fin (m + 1) → Matrix (Fin v) (Fin v) R :=
    Fin.cons (C - ∑ r : Fin m, Matrix.single i₀ i₀ (c r.succ))
      fun r ↦ Matrix.single i₀ i₀ (c r.succ)
  refine ⟨P, fun r ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun r ↦ ?_) r
    · have hP0 : (P 0).trace = c 0 := by
        simp only [P, Fin.cons_zero, Matrix.trace_sub]
        rw [trace_sum_fin]
        simp only [Matrix.trace_single_eq_same]
        rw [htr, Fin.sum_univ_succ]
        abel
      exact hP0 ▸ hc 0
    · have hPs : (P r.succ).trace = c r.succ := by simp [P]
      exact hPs ▸ hc r.succ
  · rw [Fin.sum_univ_succ]
    simp only [P, Fin.cons_zero, Fin.cons_succ]
    abel

/-- Nilpotency-index refinement for `n × n` matrices (`3 ≤ n`) over a unital associative ring `R`
whose trace is a sum of `k` commutators: `A` decomposes into `Nat.log 2 n` square-zero trace-zero
matrices, `k` matrices of cube zero, an upper triangular matrix with zero diagonal, and a lower
triangular matrix with zero diagonal. -/
theorem exists_cube_zero_triangular_sum_of_isSumOfCommutators_trace
    {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hTr : IsSumOfCommutators k A.trace) :
    ∃ (M : Fin (Nat.log 2 n) → Matrix (Fin n) (Fin n) R)
      (N : Fin k → Matrix (Fin n) (Fin n) R)
      (Tu Tl : Matrix (Fin n) (Fin n) R),
      (∀ i, M i ^ 2 = 0 ∧ (M i).trace = 0) ∧
      (∀ j, N j ^ 3 = 0) ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = (∑ i, M i) + (∑ j, N j) + Tu + Tl := by
  rcases k with _ | m
  · have hTr0 : A.trace = 0 := isSumOfCommutators_zero_iff.mp hTr
    rcases exists_sq_zero_trace_zero_of_trace_eq_zero A hTr0 with
      ⟨B₀, Tu, Tl, hB₀_sq, hB₀_tr, hTu, hTud, hTl, hTld, hA⟩
    let i₀ : Fin (Nat.log 2 n) := ⟨0, Nat.log_pos (by decide) (by omega)⟩
    let M : Fin (Nat.log 2 n) → Matrix (Fin n) (Fin n) R := fun i ↦ if i = i₀ then B₀ else 0
    refine ⟨M, Fin.elim0, Tu, Tl, fun i ↦ ?_, fun j ↦ Fin.elim0 j, hTu, hTud, hTl, hTld, ?_⟩
    · by_cases hi : i = i₀ <;> simp [M, hi, hB₀_sq, hB₀_tr]
    · simp [M, hA]
  · rcases exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp (by omega) A with
      ⟨v, hv, M, Tu₀, Tl₀, D, hM, hTu₀, hTu₀d, hTl₀, hTl₀d, hA⟩
    have hv3 : v ≤ 3 := by rcases hv with rfl | rfl <;> omega
    let C : Matrix (Fin 3) (Fin 3) R := lowerRightBlock 3 hv3 D
    have hCD : lowerRightBlock n hn C =
        lowerRightBlock n (by rcases hv with rfl | rfl <;> omega) D :=
      lowerRightBlock_lowerRightBlock n hv3 hn D
    have hCtr : C.trace = A.trace := by
      have htrA := congr_arg Matrix.trace hA
      rw [← hCD, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_sum_fin,
        Finset.sum_eq_zero fun i _ ↦ (hM i).2, trace_eq_zero_of_diag_eq_zero hTu₀d,
        trace_eq_zero_of_diag_eq_zero hTl₀d, trace_lowerRightBlock] at htrA
      simpa using htrA.symm
    rcases exists_fin_sum_matrix_of_isSumOfCommutators_trace (by omega) C (hCtr ▸ hTr) with
      ⟨P, hP_comm, hC_sum⟩
    choose N₃ K₃ L₃ hN₃ hK₃ hK₃d hL₃ hL₃d hP_eq using
      fun r ↦ exists_fin_three_cube_zero_of_isCommutator_trace (P r) (hP_comm r)
    let N : Fin (m + 1) → Matrix (Fin n) (Fin n) R := fun r ↦ lowerRightBlock n hn (N₃ r)
    let K_all : Matrix (Fin 3) (Fin 3) R := ∑ r, K₃ r
    let L_all : Matrix (Fin 3) (Fin 3) R := ∑ r, L₃ r
    refine ⟨M, N, Tu₀ + lowerRightBlock n hn K_all, Tl₀ + lowerRightBlock n hn L_all,
      hM, fun r ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lowerRightBlock_pow_succ n hn _ (by omega), hN₃ r, lowerRightBlock_zero]
    · exact hTu₀.add ((isUpperTriangular_lowerRightBlock_iff n hn).mpr
        (isUpperTriangular_sum _ fun r _ ↦ hK₃ r))
    · rw [Matrix.diag_add, hTu₀d, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hn).mpr (diag_sum_eq_zero _ fun r _ ↦ hK₃d r)
    · exact hTl₀.add ((isLowerTriangular_lowerRightBlock_iff n hn).mpr
        (isLowerTriangular_sum _ fun r _ ↦ hL₃ r))
    · rw [Matrix.diag_add, hTl₀d, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hn).mpr (diag_sum_eq_zero _ fun r _ ↦ hL₃d r)
    · have hC_decomp : C = (∑ r, N₃ r) + K_all + L_all := by
        rw [hC_sum]
        calc
          ∑ r, P r = ∑ r, (N₃ r + K₃ r + L₃ r) := Finset.sum_congr rfl fun r _ ↦ hP_eq r
          _ = (∑ r, N₃ r) + K_all + L_all := by
            simp [K_all, L_all, Finset.sum_add_distrib, add_assoc]
      have hC_emb :
          lowerRightBlock n hn C =
            (∑ r, N r) + lowerRightBlock n hn K_all + lowerRightBlock n hn L_all := by
        rw [hC_decomp, lowerRightBlock_add, lowerRightBlock_add, lowerRightBlock_sum]
      rw [hA, ← hCD, hC_emb]
      abel

/-- Every `n × n` matrix (`3 ≤ n`) over a unital associative ring `R` whose trace is a sum of `k`
commutators can be written as a sum of `Nat.log 2 n + k + 2` nilpotent matrices. -/
theorem exists_isNilpotent_sum_of_isSumOfCommutators_trace
    {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hTr : IsSumOfCommutators k A.trace) :
    ∃ N : Fin (Nat.log 2 n + k + 2) → Matrix (Fin n) (Fin n) R,
      (∀ i, IsNilpotent (N i)) ∧ A = ∑ i, N i := by
  rcases exists_cube_zero_triangular_sum_of_isSumOfCommutators_trace hn A hTr with
    ⟨M, N₃, Tu, Tl, hM, hN₃, hTu, hTud, hTl, hTld, hA⟩
  let F : Fin ((Nat.log 2 n + k) + 2) → Matrix (Fin n) (Fin n) R :=
    Fin.addCases (Fin.addCases M N₃) ![Tu, Tl]
  refine ⟨F, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · dsimp only [F]
      rw [Fin.addCases_left]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · rw [Fin.addCases_left]; exact ⟨2, (hM a).1⟩
      · rw [Fin.addCases_right]; exact ⟨3, hN₃ b⟩
    · dsimp only [F]
      rw [Fin.addCases_right]
      fin_cases j
      · exact isNilpotent_of_isUpperTriangular_diag_eq_zero hTu hTud
      · exact isNilpotent_of_isLowerTriangular_diag_eq_zero hTl hTld
  · have hF : ∑ i, F i = ((∑ i, M i) + (∑ j, N₃ j)) + (Tu + Tl) := by
      simp [F, Fin.sum_univ_add, Fin.sum_univ_two]
    rw [hF, hA]
    abel

/-- Every `2 × 2` matrix over a unital associative ring `R` whose trace is a commutator decomposes
as `M₁ + M₂ + Z` where `M₁ ^ 2 = 0`, `M₂ ^ 2 = 0`, and `Z` has zero diagonal. -/
theorem exists_sq_zero_add_diag_eq_zero_of_isCommutator_trace
    (A : Matrix (Fin 2) (Fin 2) R) (hTr : IsCommutator A.trace) :
    ∃ M₁ M₂ Z : Matrix (Fin 2) (Fin 2) R,
      M₁ ^ 2 = 0 ∧ M₂ ^ 2 = 0 ∧ Z.diag = 0 ∧ A = M₁ + M₂ + Z := by
  rcases isCommutator_iff.mp hTr with ⟨x, y, hxy⟩
  have htr2 : A 0 0 + A 1 1 = x * y - y * x := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hxy
  let d : R := A 0 0 + y * x
  let M₁ : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => -(y * x)     | 0, 1 => y
      | 1, 0 => -(x * y * x) | 1, 1 => x * y
  let M₂ : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => d  | 0, 1 => d
      | 1, 0 => -d | 1, 1 => -d
  let Z : Matrix (Fin 2) (Fin 2) R := A - (M₁ + M₂)
  refine ⟨M₁, M₂, Z, ?_, ?_, ?_, by simp [Z]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        dsimp [M₁]
        noncomm_ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        dsimp [M₂]
        noncomm_ring
  · ext i
    fin_cases i
    · simp only [Z, Matrix.diag_apply, Matrix.sub_apply, Matrix.add_apply, Pi.zero_apply]
      dsimp [M₁, M₂, d]
      noncomm_ring
    · simp only [Z, Matrix.diag_apply, Matrix.sub_apply, Matrix.add_apply, Pi.zero_apply]
      dsimp [M₁, M₂, d]
      calc
        A 1 1 - (x * y + -(A 0 0 + y * x))
          = (A 0 0 + A 1 1) - (x * y - y * x) := by noncomm_ring
        _ = 0 := by rw [htr2, sub_self]

/-- Every `n × n` matrix (`2 ≤ n`) over a unital associative ring `R` whose trace is a sum of `k`
commutators decomposes into a sum of `Nat.log 2 n + 2 * k` square-zero matrices, an upper
triangular matrix with zero diagonal, and a lower triangular matrix with zero diagonal. -/
theorem exists_sq_zero_triangular_sum_of_isSumOfCommutators_trace
    {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hTr : IsSumOfCommutators k A.trace) :
    ∃ (M : Fin (Nat.log 2 n + 2 * k) → Matrix (Fin n) (Fin n) R)
      (Tu Tl : Matrix (Fin n) (Fin n) R),
      (∀ i, M i ^ 2 = 0) ∧
      Tu.IsUpperTriangular ∧ Tu.diag = 0 ∧
      Tl.IsLowerTriangular ∧ Tl.diag = 0 ∧
      A = (∑ i, M i) + Tu + Tl := by
  rcases k with _ | m
  · have hTr0 : A.trace = 0 := isSumOfCommutators_zero_iff.mp hTr
    rcases exists_sq_zero_trace_zero_of_trace_eq_zero A hTr0 with
      ⟨B₀, Tu, Tl, hB₀_sq, _, hTu, hTud, hTl, hTld, hA⟩
    let i₀ : Fin (Nat.log 2 n + 2 * 0) := ⟨0, by simp [Nat.log_pos (by decide) hn]⟩
    let M : Fin (Nat.log 2 n + 2 * 0) → Matrix (Fin n) (Fin n) R :=
      fun i ↦ if i = i₀ then B₀ else 0
    refine ⟨M, Tu, Tl, fun i ↦ ?_, hTu, hTud, hTl, hTld, ?_⟩
    · by_cases hi : i = i₀ <;> simp [M, hi, hB₀_sq]
    · simp [M, hA]
  · rcases exists_sq_zero_trace_zero_triangular_lowerRightBlock_decomp hn A with
      ⟨v, hv, M₀, Tu₀, Tl₀, D, hM₀, hTu₀, hTu₀d, hTl₀, hTl₀d, hA⟩
    have hv2 : v ≤ 2 := by rcases hv with rfl | rfl <;> omega
    let C : Matrix (Fin 2) (Fin 2) R := lowerRightBlock 2 hv2 D
    have hCD : lowerRightBlock n hn C =
        lowerRightBlock n (by rcases hv with rfl | rfl <;> omega) D :=
      lowerRightBlock_lowerRightBlock n hv2 hn D
    have hCtr : C.trace = A.trace := by
      have htrA := congr_arg Matrix.trace hA
      rw [← hCD, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_sum_fin,
        Finset.sum_eq_zero fun i _ ↦ (hM₀ i).2, trace_eq_zero_of_diag_eq_zero hTu₀d,
        trace_eq_zero_of_diag_eq_zero hTl₀d, trace_lowerRightBlock] at htrA
      simpa using htrA.symm
    rcases exists_fin_sum_matrix_of_isSumOfCommutators_trace (by omega) C (hCtr ▸ hTr) with
      ⟨P, hP_comm, hC_sum⟩
    choose Q₁ Q₂ Z₂ hQ₁ hQ₂ hZ₂d hP_eq using
      fun r ↦ exists_sq_zero_add_diag_eq_zero_of_isCommutator_trace (P r) (hP_comm r)
    let Z_all : Matrix (Fin 2) (Fin 2) R := ∑ r, Z₂ r
    have hZ_all_d : Z_all.diag = 0 := diag_sum_eq_zero Finset.univ fun r _ ↦ hZ₂d r
    rcases exists_diag_eq_zero_triangular_split hZ_all_d with
      ⟨Zu, Zl, hZu, hZud, hZl, hZld, hZ_split⟩
    let Q_pair : Fin ((m + 1) + (m + 1)) → Matrix (Fin n) (Fin n) R :=
      Fin.addCases (fun r ↦ lowerRightBlock n hn (Q₁ r)) (fun r ↦ lowerRightBlock n hn (Q₂ r))
    let Q_cast : Fin (2 * (m + 1)) → Matrix (Fin n) (Fin n) R :=
      fun j ↦ Q_pair (Fin.cast (Nat.two_mul (m + 1)) j)
    let M : Fin (Nat.log 2 n + 2 * (m + 1)) → Matrix (Fin n) (Fin n) R :=
      Fin.addCases M₀ Q_cast
    refine ⟨M, Tu₀ + lowerRightBlock n hn Zu, Tl₀ + lowerRightBlock n hn Zl,
      fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · dsimp only [M]; rw [Fin.addCases_left]; exact (hM₀ a).1
      · dsimp only [M, Q_cast]
        rw [Fin.addCases_right]
        refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) (Fin.cast (Nat.two_mul (m + 1)) b)
        · dsimp only [Q_pair]
          rw [Fin.addCases_left, lowerRightBlock_pow_succ n hn _ (by omega), hQ₁ r,
            lowerRightBlock_zero]
        · dsimp only [Q_pair]
          rw [Fin.addCases_right, lowerRightBlock_pow_succ n hn _ (by omega), hQ₂ r,
            lowerRightBlock_zero]
    · exact hTu₀.add ((isUpperTriangular_lowerRightBlock_iff n hn).mpr hZu)
    · rw [Matrix.diag_add, hTu₀d, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hn).mpr hZud
    · exact hTl₀.add ((isLowerTriangular_lowerRightBlock_iff n hn).mpr hZl)
    · rw [Matrix.diag_add, hTl₀d, zero_add]
      exact (diag_lowerRightBlock_eq_zero_iff n hn).mpr hZld
    · have hsumQ : ∑ j, Q_cast j =
          (∑ r, lowerRightBlock n hn (Q₁ r)) + (∑ r, lowerRightBlock n hn (Q₂ r)) := by
        have heq : ∑ j, Q_cast j = ∑ j, Q_pair j :=
          Equiv.sum_comp (Fin.castOrderIso (Nat.two_mul (m + 1))).toEquiv Q_pair
        rw [heq, Fin.sum_univ_add]
        simp only [Q_pair, Fin.addCases_left, Fin.addCases_right]
      have hC_decomp : C = (∑ r, Q₁ r) + (∑ r, Q₂ r) + Zu + Zl := by
        rw [hC_sum]
        calc
          ∑ r, P r = ∑ r, (Q₁ r + Q₂ r + Z₂ r) := Finset.sum_congr rfl fun r _ ↦ hP_eq r
          _ = (∑ r, Q₁ r) + (∑ r, Q₂ r) + Z_all := by
            simp [Z_all, Finset.sum_add_distrib, add_assoc]
          _ = (∑ r, Q₁ r) + (∑ r, Q₂ r) + Zu + Zl := by rw [hZ_split]; abel
      have hC_emb :
          lowerRightBlock n hn C =
            (∑ j, Q_cast j) + lowerRightBlock n hn Zu + lowerRightBlock n hn Zl := by
        rw [hC_decomp, lowerRightBlock_add, lowerRightBlock_add, lowerRightBlock_add,
          lowerRightBlock_sum, lowerRightBlock_sum, hsumQ]
      have hsumM : ∑ i, M i = (∑ i, M₀ i) + (∑ j, Q_cast j) := by
        simp [M, Fin.sum_univ_add]
      rw [hsumM, hA, ← hCD, hC_emb]
      abel

/-- Every `n × n` matrix (`2 ≤ n`) over a unital associative ring `R` whose trace is a sum of `k`
commutators can be written as a sum of `Nat.log 2 n + 2 * k + 2 * (n - 1)` square-zero matrices. -/
theorem exists_sq_zero_sum_of_isSumOfCommutators_trace
    {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hTr : IsSumOfCommutators k A.trace) :
    ∃ M : Fin (Nat.log 2 n + 2 * k + 2 * (n - 1)) → Matrix (Fin n) (Fin n) R,
      (∀ i, M i ^ 2 = 0) ∧ A = ∑ i, M i := by
  rcases exists_sq_zero_triangular_sum_of_isSumOfCommutators_trace hn A hTr with
    ⟨M₀, Tu, Tl, hM₀, hTu, hTud, hTl, hTld, hA⟩
  rcases exists_sq_zero_sum_of_isUpperTriangular_diag_eq_zero (by omega) hTu hTud with
    ⟨Su, hSu, hTu_sum⟩
  rcases exists_sq_zero_sum_of_isLowerTriangular_diag_eq_zero (by omega) hTl hTld with
    ⟨Sl, hSl, hTl_sum⟩
  let S_pair : Fin ((n - 1) + (n - 1)) → Matrix (Fin n) (Fin n) R := Fin.addCases Su Sl
  let S_cast : Fin (2 * (n - 1)) → Matrix (Fin n) (Fin n) R :=
    fun j ↦ S_pair (Fin.cast (Nat.two_mul (n - 1)) j)
  let M : Fin ((Nat.log 2 n + 2 * k) + 2 * (n - 1)) → Matrix (Fin n) (Fin n) R :=
    Fin.addCases M₀ S_cast
  refine ⟨M, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · dsimp only [M]; rw [Fin.addCases_left]; exact hM₀ a
    · dsimp only [M, S_cast]
      rw [Fin.addCases_right]
      refine Fin.addCases (fun c ↦ ?_) (fun r ↦ ?_) (Fin.cast (Nat.two_mul (n - 1)) b)
      · dsimp only [S_pair]; rw [Fin.addCases_left]; exact hSu c
      · dsimp only [S_pair]; rw [Fin.addCases_right]; exact hSl r
  · have hsumS : ∑ j, S_cast j = Tu + Tl := by
      have heq : ∑ j, S_cast j = ∑ j, S_pair j :=
        Equiv.sum_comp (Fin.castOrderIso (Nat.two_mul (n - 1))).toEquiv S_pair
      rw [heq, Fin.sum_univ_add, hTu_sum, hTl_sum]
      simp only [S_pair, Fin.addCases_left, Fin.addCases_right]
    have hsumM : ∑ i, M i = (∑ i, M₀ i) + (∑ j, S_cast j) := by
      simp [M, Fin.sum_univ_add]
    rw [hsumM, hsumS, hA]
    abel

end CommutatorTraceDecompositions

/-! ### Non-commutative intended-domain witness -/

section NonVacuity

/-- Concrete `4 × 4` matrix over the non-commutative coefficient ring `Matrix (Fin 2) (Fin 2) ℤ`
with non-commuting off-diagonal entries, a non-commutator `(0, 0)` diagonal entry, and a nonzero
commutator trace, jointly witnessing the hypotheses and conclusions of both
`Papers.arxiv_2209_03195.exists_isNilpotent_sum_of_isSumOfCommutators_trace` (`5` nilpotent
summands) and `Papers.arxiv_2209_03195.exists_sq_zero_sum_of_isSumOfCommutators_trace` (`10`
square-zero summands). -/
theorem exists_noncomm_fin_four_nilpotent_and_sq_zero_decomp :
    ∃ A : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℤ),
      A 0 1 * A 1 0 ≠ A 1 0 * A 0 1 ∧
      ¬ IsCommutator (A 0 0) ∧
      A.trace ≠ 0 ∧
      IsSumOfCommutators 1 A.trace ∧
      (∃ N : Fin (Nat.log 2 4 + 1 + 2) → Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℤ),
        (∀ i, IsNilpotent (N i)) ∧ A = ∑ i, N i) ∧
      (∃ M : Fin (Nat.log 2 4 + 2 * 1 + 2 * (4 - 1)) →
          Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℤ),
        (∀ i, M i ^ 2 = 0) ∧ A = ∑ i, M i) := by
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let A : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℤ) :=
    Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => 1   | 0, 1 => e₀₁
      | 1, 0 => e₁₀ | 1, 1 => e₀₁
      | 2, 2 => e₁₀
      | 3, 3 => -1 - e₁₀
      | _, _ => 0
  have htr : A.trace = e₀₁ := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (1 : Matrix (Fin 2) (Fin 2) ℤ) + (e₀₁ + (e₁₀ + (-1 - e₁₀ + 0))) = e₀₁
    abel
  have hsum : IsSumOfCommutators 1 A.trace := by
    rw [isSumOfCommutators_one_iff, htr]
    exact isCommutator_single_zero_one_int.2
  refine ⟨A, ?_, ?_, ?_, hsum,
    exists_isNilpotent_sum_of_isSumOfCommutators_trace (by decide) A hsum,
    exists_sq_zero_sum_of_isSumOfCommutators_trace (by decide) A hsum⟩
  · intro heq
    have h00 : (e₀₁ * e₁₀) 0 0 = (e₁₀ * e₀₁) 0 0 := congr_fun (congr_fun heq 0) 0
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h00
    simp at h00
  · simpa [A] using not_isCommutator_one_fin_two_int
  · rw [htr]
    exact isCommutator_single_zero_one_int.1

end NonVacuity

end

end Papers.arxiv_2209_03195
