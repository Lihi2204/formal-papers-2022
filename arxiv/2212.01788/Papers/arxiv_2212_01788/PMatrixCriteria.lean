module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Pieter Jacob Storm, "On the
   class of matrices with rows that weakly decrease cyclicly from the diagonal",
   arXiv:2212.01788 (v1), https://arxiv.org/abs/2212.01788, DOI:
   https://doi.org/10.1016/j.laa.2023.05.013. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01788.MainDeterminant

/-!
# P-Matrix Criteria for Cyclically Row-Decreasing Matrices

This module formalizes Section 3 ("Conditions for being a $P$-matrix") of Wouter Kager and Pieter
Jacob Storm, *On the class of matrices with rows that weakly decrease cyclicly from the diagonal*
(`LinAlg2.tex`, arXiv:2212.01788v1):

1. **Condition `(C2)` and strict Motzkin**:
   `Papers.arxiv_2212_01788.IsStrongMotzkin` requires `(C1)` together with
   `A i (finRotate n i) < A i i` for every row `i`, which is hereditary on principal submatrices of
   size at least `2` and yields
   `Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_isStrongMotzkin` (witnessed on `Fin 2` by
   `Papers.arxiv_2212_01788.exists_isStrongMotzkin_nonneg_isPMatrix_witness`) and the strict
   Motzkin `P`-matrix criterion
   `Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_isStrictlyCyclicRowDecreasing` for `2 ≤ n`.
2. **Condition `(C3)` and the weakened `P`-matrix theorem**:
   `Papers.arxiv_2212_01788.HasPreKGaps` asserts an index `k` with `A r k < A r r` for all
   `r ≠ k`. Under `(C1)`, `(C3)` guarantees a unique closed SCC
   (`Papers.arxiv_2212_01788.HasPreKGaps.existsUnique_isSink`) and is hereditary on nonempty
   principal submatrices (`Papers.arxiv_2212_01788.HasPreKGaps.submatrixOrder`). Together with
   `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`, `(C1)` and `(C3)` imply `Matrix.IsPMatrix`
   (`Papers.arxiv_2212_01788.isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps`), specializing
   to
   (`Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps`) and witnessed
   by a nontrivial `2 × 2` negative-entry matrix.
3. **Strictly negative matrices and sign remark**:
   replacing `A ≥ 0` and `Ae > 0` by strict entrywise negativity (`∀ i j, A i j < 0`) under `(C1)`
   and `(C3)` yields `A.principalMinor s < 0` for every nonempty `s`
   (`Papers.arxiv_2212_01788.principalMinor_neg_of_strictNeg_of_hasPreKGaps`). As noted below,
   the remark's parenthetical conclusion `"i.e., that the matrix -A is a P-matrix"` fails whenever
   `2 ≤ n`, since `(-A).principalMinor s` equals `A.principalMinor s < 0` on `2`-element sets
   (`Papers.arxiv_2212_01788.strictNeg_neg_not_isPMatrix_counterexample`).
4. **Constant-row equivalence, `3 ≤ n` non-necessity, `(C4)`, and `5 × 5` counterexample**:
   when a matrix has a constant row `k`, `(C3)` is necessary and sufficient for `A.IsPMatrix`
   (`Papers.arxiv_2212_01788.isPMatrix_iff_hasPreKGaps_of_rowConst`). For `3 ≤ n`, `(C3)` is not
   necessary in general
   (`Papers.arxiv_2212_01788.not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate`, witnessed on
   `Fin 3`). The diagonal run length `Papers.arxiv_2212_01788.diagRunLength` defines condition
   `(C4)` (`Papers.arxiv_2212_01788.HasNecessaryPMatrixCond`), proved necessary for `(C1)`
   `P`-matrices (`Papers.arxiv_2212_01788.hasNecessaryPMatrixCond_of_isPMatrix`), while
   `Papers.arxiv_2212_01788.cFourCounterexample` shows `(C4)` is not sufficient even for
   nonnegative `(C1)` matrices with positive row sums.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `IsStrongMotzkin`, `isStrongMotzkin_def`, `isStrongMotzkin_iff`,
  `isStrongMotzkin_iff_forall_ne`, `IsStrictlyCyclicRowDecreasing.isStrongMotzkin`,
  `IsStrongMotzkin.submatrixOrder`, `isPMatrix_of_nonneg_of_isStrongMotzkin`,
  `exists_isStrongMotzkin_nonneg_isPMatrix_witness`,
  `isPMatrix_of_nonneg_of_isStrictlyCyclicRowDecreasing`.
- `HasPreKGaps`, `hasPreKGaps_def`, `hasPreKGaps_iff`,
  `HasPositiveDiagSubNegSum`, `hasPositiveDiagSubNegSum_def`,
  `hasPositiveDiagSubNegSum_iff`, `hasPositiveDiagSubNegSum_iff_ite`,
  `HasPositiveDiagSubNegSum.diag_pos`, `HasPositiveDiagSubNegSum.mulVec_one_pos`,
  `HasPositiveDiagSubNegSum.submatrixOrder`,
  `hasPositiveDiagSubNegSum_of_nonneg_of_mulVec_one_pos_of_isCyclicRowDecreasing`,
  `IsStrongMotzkin.hasPreKGaps`, `HasPreKGaps.existsUnique_isSink`,
  `HasPreKGaps.submatrixOrder`,
  `isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps`,
  `isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps`,
  `exists_isPMatrix_hasPositiveDiagSubNegSum_not_nonneg`.
- `principalMinor_neg_of_strictNeg_of_hasPreKGaps`,
  `principalMinor_neg_eq_neg_one_pow_mul`,
  `not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg`,
  `strictNeg_neg_not_isPMatrix_counterexample`.
- `lt_diag_of_isPMatrix_of_rowConst`, `HasPreKGaps.of_isPMatrix_of_rowConst`,
  `isPMatrix_iff_hasPreKGaps_of_rowConst`,
  `not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate`,
  `exists_threeByThree_isPMatrix_not_hasPreKGaps`,
  `diagRunLength`, `diagRunLength_lt`, `diagRunLength_spec`,
  `le_diagRunLength`, `eq_diag_of_le_diagRunLength`,
  `HasNecessaryPMatrixCond`, `hasNecessaryPMatrixCond_def`,
  `hasNecessaryPMatrixCond_iff`, `hasNecessaryPMatrixCond_iff_add`,
  `hasNecessaryPMatrixCond_of_isPMatrix`, `cFourCounterexample`,
  `isEntrywiseNonneg_cFourCounterexample`, `mulVec_one_pos_cFourCounterexample`,
  `isCyclicRowDecreasing_cFourCounterexample`,
  `hasNecessaryPMatrixCond_cFourCounterexample`,
  `principalMinor_cFourCounterexample_eq_zero`,
  `not_isPMatrix_cFourCounterexample`.

## Source correspondence

- `LinAlg2.tex` (Section 3, lines 932--1095):
  - Lines 946--951:
    `Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_isStrictlyCyclicRowDecreasing`.
  -  (lines 952--963): `Papers.arxiv_2212_01788.IsStrongMotzkin`,
    `Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_isStrongMotzkin`,
    `Papers.arxiv_2212_01788.exists_isStrongMotzkin_nonneg_isPMatrix_witness`.
  -  &  (lines 968--1025):
    `Papers.arxiv_2212_01788.HasPreKGaps`,
    `Papers.arxiv_2212_01788.HasPreKGaps.existsUnique_isSink`,
    `Papers.arxiv_2212_01788.HasPreKGaps.submatrixOrder`,
    `Papers.arxiv_2212_01788.isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps`.
  - Lines 1026--1030: `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`,
    `Papers.arxiv_2212_01788.isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps`,
    `Papers.arxiv_2212_01788.exists_isPMatrix_hasPositiveDiagSubNegSum_not_nonneg`.
  - Lines 1030--1036:
    `Papers.arxiv_2212_01788.principalMinor_neg_of_strictNeg_of_hasPreKGaps`,
    `Papers.arxiv_2212_01788.not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg`,
    `Papers.arxiv_2212_01788.strictNeg_neg_not_isPMatrix_counterexample`.
  - Lines 1038--1048: `Papers.arxiv_2212_01788.lt_diag_of_isPMatrix_of_rowConst`,
    `Papers.arxiv_2212_01788.HasPreKGaps.of_isPMatrix_of_rowConst`,
    `Papers.arxiv_2212_01788.isPMatrix_iff_hasPreKGaps_of_rowConst`.
  - Lines 1049--1062:
    `Papers.arxiv_2212_01788.not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate`,
    `Papers.arxiv_2212_01788.exists_threeByThree_isPMatrix_not_hasPreKGaps`.
  -  (lines 1063--1077): `Papers.arxiv_2212_01788.diagRunLength`,
    `Papers.arxiv_2212_01788.HasNecessaryPMatrixCond`,
    `Papers.arxiv_2212_01788.hasNecessaryPMatrixCond_of_isPMatrix`.
  - Lines 1078--1094: `Papers.arxiv_2212_01788.cFourCounterexample` and its properties.

## Formalization Notes

- `LinAlg2.tex` (Section 3, lines 1030--1036, `arXiv:2212.01788v1`):
  the remark notes that when `A` is strictly entrywise negative and satisfies `(C1)` and `(C3)`,
  all principal minors of `A` are strictly negative, and concludes `"i.e., that the matrix -A is a
  P-matrix"`. While every nonempty principal minor of `A` is indeed strictly negative
  (`Papers.arxiv_2212_01788.principalMinor_neg_of_strictNeg_of_hasPreKGaps`), negating `A` scales
  each order-`k` principal minor by `(-1) ^ k`
  (`Papers.arxiv_2212_01788.principalMinor_neg_eq_neg_one_pow_mul`), so even-order principal
  minors of `-A` remain negative and `-A` is not a `P`-matrix whenever `2 ≤ n`
  (`Papers.arxiv_2212_01788.not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg`, witnessed
  on `Fin 2` by `Papers.arxiv_2212_01788.strictNeg_neg_not_isPMatrix_counterexample`).
-/

public section

namespace Papers.arxiv_2212_01788

open Matrix
open Fin.NatCast

/-! ### Private helpers -/

section Helpers

private lemma neZero_of_fin {n : ℕ} (i : Fin n) : NeZero n := ⟨i.pos.ne'⟩

private lemma two_le_of_ne {n : ℕ} {i j : Fin n} (hne : i ≠ j) : 2 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hsub : Subsingleton (Fin n) :=
    ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact hne (Subsingleton.elim i j)

private lemma existsUnique_isSink_of_isStronglyConnected {n : ℕ} [NeZero n]
    {D : Digraph (Fin n)} (hSC : D.IsStronglyConnected) :
    ∃! C : D.SCC, C.IsSink := by
  let C₀ : D.SCC := D.toSCC 0
  have hmem : ∀ v : Fin n, v ∈ C₀.carrier := fun v ↦
    (Digraph.SCC.mem_carrier).mpr (Digraph.toSCC_eq_iff.mpr ⟨hSC v 0, hSC 0 v⟩)
  have hsink : C₀.IsSink := Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ hmem v
  refine ⟨C₀, hsink, fun C _ ↦ ?_⟩
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  have hvC : D.toSCC v = C := hv
  exact hvC.symm.trans ((Digraph.SCC.mem_carrier).mp (hmem v))

private lemma existsUnique_isSink_of_forall_adj_finRotate {n : ℕ} [NeZero n]
    {D : Digraph (Fin n)} (hadj : ∀ i : Fin n, D.Adj i (finRotate n i)) :
    ∃! C : D.SCC, C.IsSink := by
  have hstep : ∀ (u : Fin n) (k : ℕ), Relation.ReflTransGen D.Adj u (u + (k : Fin n)) := by
    intro u k
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      have hcast : u + ((k + 1 : ℕ) : Fin n) = finRotate n (u + (k : Fin n)) := by
        rw [finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hcast]
      exact ih.tail (hadj (u + (k : Fin n)))
  have hSC : D.IsStronglyConnected := fun u v ↦ by
    have h := hstep u (cyclicStepDist u v)
    have hcast : ((cyclicStepDist u v : ℕ) : Fin n) = v - u := by
      apply Fin.ext
      rw [Fin.val_natCast, cyclicStepDist_def, Nat.mod_eq_of_lt (v - u).isLt]
    rwa [hcast, add_sub_cancel] at h
  exact existsUnique_isSink_of_isStronglyConnected hSC

private lemma principalMinor_pair {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {r s : Fin n} (hrs : r ≠ s) :
    A.principalMinor {r, s} = A r r * A s s - A r s * A s r := by
  let emb : Fin 2 ↪ Fin n :=
    ⟨![r, s], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have himg : (Finset.univ : Finset (Fin 2)).map emb = {r, s} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by
        dsimp only [emb] at h
        rcases h with h0 | h1
        · exact Or.inl h0.symm
        · exact Or.inr h1.symm,
      fun h ↦ by
        dsimp only [emb]
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl⟩
  have hdet : A.principalMinor {r, s} = (A.submatrix emb emb).det := by
    rw [← himg, ← principalMinor_submatrix A emb Finset.univ, principalMinor_univ]
  rw [hdet, det_fin_two]
  rfl

private lemma cyclicStepDist_sub_add_right {n : ℕ} [NeZero n] {r s k : Fin n}
    (hks : k ≠ s) (hlt : cyclicStepDist k s < cyclicStepDist k r) :
    cyclicStepDist r k < cyclicStepDist r s := by
  have hkr : k ≠ r := fun heq ↦ by
    rw [heq, cyclicStepDist_self] at hlt
    exact (Nat.not_lt_zero _ hlt).elim
  have hsym := cyclicStepDist_add_symm hkr
  have hsum_lt : cyclicStepDist r k + cyclicStepDist k s < n := by omega
  have hpos : 0 < cyclicStepDist k s :=
    Nat.pos_of_ne_zero fun hz ↦ hks ((cyclicStepDist_eq_zero_iff k s).mp hz)
  have hmod : ((k - r).val + (s - k).val) % n = (s - r).val := by
    rw [← Fin.val_add, show (k - r) + (s - k) = s - r by abel]
  have heq : cyclicStepDist r k + cyclicStepDist k s = cyclicStepDist r s := by
    rw [cyclicStepDist_def, cyclicStepDist_def, cyclicStepDist_def, ← hmod]
    rw [cyclicStepDist_def, cyclicStepDist_def] at hsum_lt
    exact (Nat.mod_eq_of_lt hsum_lt).symm
  omega

private lemma cyclicStepDist_eq_of_add_natCast {n : ℕ} [NeZero n] (r : Fin n) {k : ℕ}
    (hk : k < n) : cyclicStepDist r (r + (k : Fin n)) = k := by
  rw [cyclicStepDist_add_right, Fin.val_natCast, Nat.mod_eq_of_lt hk]

private lemma add_natCast_cyclicStepDist {n : ℕ} [NeZero n] (r s : Fin n) :
    r + ((cyclicStepDist r s : ℕ) : Fin n) = s := by
  have hcast : ((cyclicStepDist r s : ℕ) : Fin n) = s - r := by
    apply Fin.ext
    rw [Fin.val_natCast, cyclicStepDist_def, Nat.mod_eq_of_lt (s - r).isLt]
  rw [hcast, add_sub_cancel]

end Helpers

/-! ### 1. Condition `(C2)` and strict Motzkin -/

section StrongMotzkin

/-- Condition `(C2)`: `A` satisfies `(C1)` and every row strictly
decreases at the first step `A i (finRotate n i) < A i i`. -/
def IsStrongMotzkin {n : ℕ} {R : Type*} [LE R] [LT R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsCyclicRowDecreasing A ∧ ∀ i : Fin n, A i (finRotate n i) < A i i

/-- Definitional expansion of `Papers.arxiv_2212_01788.IsStrongMotzkin`. -/
theorem isStrongMotzkin_def {n : ℕ} {R : Type*} [LE R] [LT R] (A : Matrix (Fin n) (Fin n) R) :
    IsStrongMotzkin A ↔ IsCyclicRowDecreasing A ∧ ∀ i : Fin n, A i (finRotate n i) < A i i :=
  Iff.rfl

/-- `IsStrongMotzkin A` holds iff `IsCyclicRowDecreasing A` and every row strictly drops from the
diagonal to its cyclic successor. -/
@[simp, grind =]
theorem isStrongMotzkin_iff {n : ℕ} {R : Type*} [LE R] [LT R] {A : Matrix (Fin n) (Fin n) R} :
    IsStrongMotzkin A ↔ IsCyclicRowDecreasing A ∧ ∀ i : Fin n, A i (finRotate n i) < A i i :=
  Iff.rfl

/-- For `2 ≤ n` over a preorder, condition `(C2)` holds iff `A` satisfies `(C1)` and every
off-diagonal entry is strictly smaller than the diagonal entry in its row. -/
theorem isStrongMotzkin_iff_forall_ne {n : ℕ} (hn : 2 ≤ n) {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsStrongMotzkin A ↔ IsCyclicRowDecreasing A ∧ ∀ i j : Fin n, j ≠ i → A i j < A i i := by
  rw [isStrongMotzkin_iff]
  refine and_congr_right fun hC1 ↦ ⟨fun h i j hij ↦ ?_, fun h i ↦ ?_⟩
  · have hpos : 0 < cyclicStepDist i j :=
      Nat.pos_of_ne_zero fun hz ↦ hij ((cyclicStepDist_eq_zero_iff i j).mp hz).symm
    have hle : cyclicStepDist i (finRotate n i) ≤ cyclicStepDist i j := by
      rw [cyclicStepDist_finRotate i hn]
      exact hpos
    exact lt_of_le_of_lt (hC1 i (finRotate n i) j hle) (h i)
  · have hne : finRotate n i ≠ i := fun heq ↦ by
      have h1 := cyclicStepDist_finRotate i hn
      rw [heq, cyclicStepDist_self] at h1
      exact one_ne_zero h1.symm
    exact h i (finRotate n i) hne

/-- For `2 ≤ n` over a preorder, strict cyclic row decrease implies `(C2)`. -/
theorem IsStrictlyCyclicRowDecreasing.isStrongMotzkin {n : ℕ} (hn : 2 ≤ n) {R : Type*}
    [Preorder R] {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictlyCyclicRowDecreasing A) :
    IsStrongMotzkin A := by
  refine ⟨hA.isCyclicRowDecreasing, fun i ↦ ?_⟩
  refine hA i i (finRotate n i) ?_
  rw [cyclicStepDist_self, cyclicStepDist_finRotate i hn]
  exact zero_lt_one

/-- Condition `(C2)` passes to ordered principal submatrices of size at least `2`. -/
theorem IsStrongMotzkin.submatrixOrder {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrongMotzkin A) {s : Finset (Fin n)}
    (hs : 2 ≤ s.card) : IsStrongMotzkin (submatrixOrder A s) := by
  have hn : 2 ≤ n := hs.trans (s.card_le_univ.trans_eq (Fintype.card_fin n))
  rw [isStrongMotzkin_iff_forall_ne hs]
  refine ⟨hA.1.submatrixOrder s, fun i j hij ↦ ?_⟩
  rw [submatrixOrder_apply, submatrixOrder_apply]
  have heij : s.orderEmbOfFin rfl j ≠ s.orderEmbOfFin rfl i :=
    fun heq ↦ hij ((s.orderEmbOfFin rfl).injective heq)
  exact ((isStrongMotzkin_iff_forall_ne hn).mp hA).2 _ _ heij

private lemma det_pos_of_nonneg_of_isStrongMotzkin {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (h0 : A.IsEntrywiseNonneg) (hA : IsStrongMotzkin A) :
    0 < A.det := by
  have : NeZero n := ⟨by omega⟩
  have hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i := fun i ↦ by
    have hdiag : 0 < A i i := lt_of_le_of_lt (h0.apply i (finRotate n i)) (hA.2 i)
    have hle : A i i ≤ ∑ j : Fin n, A i j :=
      Finset.single_le_sum (fun j _ ↦ h0.apply i j) (Finset.mem_univ i)
    simpa [mulVec, dotProduct] using lt_of_lt_of_le hdiag hle
  have hU : ∃! C : (cyclicGapDigraph A).SCC, C.IsSink :=
    existsUnique_isSink_of_forall_adj_finRotate fun i ↦ by
      rw [cyclicGapDigraph_adj, Equiv.symm_apply_apply]
      exact hA.2 i
  exact det_pos_of_mulVec_one_pos_of_unique_isSink hA.1 hAe hU

/-- Every entrywise nonnegative real matrix satisfying `(C2)` is a `P`-matrix. -/
theorem isPMatrix_of_nonneg_of_isStrongMotzkin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : A.IsEntrywiseNonneg) (hA : IsStrongMotzkin A) : A.IsPMatrix := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · intro s hs
      obtain ⟨i, _⟩ := hs
      exact i.elim0
    · exfalso
      have hlt : A 0 (finRotate 1 0) < A 0 0 := hA.2 0
      rw [Subsingleton.elim (finRotate 1 0) 0] at hlt
      exact lt_irrefl _ hlt
  · intro s hs
    rcases Nat.lt_or_ge s.card 2 with hs1 | hs2
    · have hcard : s.card = 1 := by have := hs.card_pos; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [principalMinor_singleton]
      exact lt_of_le_of_lt (h0.apply i (finRotate n i)) (hA.2 i)
    · rw [← det_submatrixOrder_eq_principalMinor]
      refine det_pos_of_nonneg_of_isStrongMotzkin hs2 (fun i j ↦ h0.apply _ _)
        (hA.submatrixOrder hs2)

/-- Non-vacuity witness for condition `(C2)`: the `2 × 2` real matrix with rows `![2, 1]` and
`![1, 2]` is entrywise nonnegative, satisfies `Papers.arxiv_2212_01788.IsStrongMotzkin`, and is a
`P`-matrix. -/
theorem exists_isStrongMotzkin_nonneg_isPMatrix_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsEntrywiseNonneg ∧ IsStrongMotzkin A ∧ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val with | 0 => ![(2 : ℝ), 1] j | _ => ![1, 2] j
  have h0 : A.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> (dsimp [A]; norm_num)
  have hC1 : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | (dsimp [A]; norm_num))
  have hC2 : IsStrongMotzkin A := by
    refine ⟨hC1, fun i ↦ ?_⟩
    rw [finRotate_apply]
    fin_cases i <;> (dsimp [A]; norm_num)
  exact ⟨A, h0, hC2, isPMatrix_of_nonneg_of_isStrongMotzkin h0 hC2⟩

/-- For `2 ≤ n`, every entrywise nonnegative strictly cyclically row-decreasing real matrix is a
`P`-matrix. -/
theorem isPMatrix_of_nonneg_of_isStrictlyCyclicRowDecreasing {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (h0 : A.IsEntrywiseNonneg)
    (hA : IsStrictlyCyclicRowDecreasing A) : A.IsPMatrix :=
  isPMatrix_of_nonneg_of_isStrongMotzkin h0 (hA.isStrongMotzkin hn)

end StrongMotzkin

/-! ### 2. Condition `(C3)` and  -/

section PreKGapsAndPMatrix

/-- Condition `(C3)`: there is a column index `k` such that
`A r k < A r r` for every row `r ≠ k`. -/
def HasPreKGaps {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ k : Fin n, ∀ r : Fin n, r ≠ k → A r k < A r r

/-- Definitional expansion of `Papers.arxiv_2212_01788.HasPreKGaps`. -/
theorem hasPreKGaps_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) :
    HasPreKGaps A ↔ ∃ k : Fin n, ∀ r : Fin n, r ≠ k → A r k < A r r :=
  Iff.rfl

/-- `HasPreKGaps A` holds iff some column `k` lies strictly below the diagonal in every row
`r ≠ k`. -/
@[simp, grind =]
theorem hasPreKGaps_iff {n : ℕ} {R : Type*} [LT R] {A : Matrix (Fin n) (Fin n) R} :
    HasPreKGaps A ↔ ∃ k : Fin n, ∀ r : Fin n, r ≠ k → A r k < A r r :=
  Iff.rfl

/-- Weakened positivity condition: in every row `i`, the diagonal entry plus the sum of all
negative off-diagonal entries is strictly positive. -/
def HasPositiveDiagSubNegSum {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i : Fin n, 0 < A i i + ∑ j ∈ Finset.univ.erase i, min (A i j) 0

/-- Definitional expansion of `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`. -/
theorem hasPositiveDiagSubNegSum_def {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    HasPositiveDiagSubNegSum A ↔
      ∀ i : Fin n, 0 < A i i + ∑ j ∈ Finset.univ.erase i, min (A i j) 0 :=
  Iff.rfl

/-- `HasPositiveDiagSubNegSum A` holds iff
`0 < A i i + ∑ j ∈ Finset.univ.erase i, min (A i j) 0` for every row `i`. -/
@[simp, grind =]
theorem hasPositiveDiagSubNegSum_iff {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {A : Matrix (Fin n) (Fin n) R} :
    HasPositiveDiagSubNegSum A ↔
      ∀ i : Fin n, 0 < A i i + ∑ j ∈ Finset.univ.erase i, min (A i j) 0 :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum` using
`if A i j < 0 then A i j else 0`. -/
theorem hasPositiveDiagSubNegSum_iff_ite {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    {A : Matrix (Fin n) (Fin n) R} :
    HasPositiveDiagSubNegSum A ↔
      ∀ i : Fin n,
        0 < A i i + ∑ j ∈ Finset.univ.erase i, if A i j < 0 then A i j else 0 := by
  rw [hasPositiveDiagSubNegSum_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j ∈ Finset.univ.erase i, min (A i j) 0) =
      ∑ j ∈ Finset.univ.erase i, if A i j < 0 then A i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : A i j < 0
    · simp [hij, min_eq_left hij.le]
    · simp [hij, min_eq_right (not_lt.mp hij)]
  rw [hsum]

/-- `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum` implies strict positivity of every
diagonal entry. -/
theorem HasPositiveDiagSubNegSum.diag_pos {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [AddLeftMono R] {A : Matrix (Fin n) (Fin n) R} (h : HasPositiveDiagSubNegSum A) (i : Fin n) :
    0 < A i i := by
  have hsum_nonpos : ∑ j ∈ Finset.univ.erase i, min (A i j) 0 ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ min_le_right _ 0
  have hle : A i i + ∑ j ∈ Finset.univ.erase i, min (A i j) 0 ≤ A i i := by
    simpa using add_le_add_right hsum_nonpos (A i i)
  exact lt_of_lt_of_le (h i) hle

/-- `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum` implies strictly positive row sums
(`∀ i, 0 < (A *ᵥ 1) i`). -/
theorem HasPositiveDiagSubNegSum.mulVec_one_pos {n : ℕ} {R : Type*} [NonAssocSemiring R]
    [LinearOrder R] [AddLeftMono R] {A : Matrix (Fin n) (Fin n) R}
    (h : HasPositiveDiagSubNegSum A) (i : Fin n) : 0 < (A *ᵥ 1) i := by
  have hrow : (A *ᵥ 1) i = A i i + ∑ j ∈ Finset.univ.erase i, A i j := by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)).symm
  have hsum_le : ∑ j ∈ Finset.univ.erase i, min (A i j) 0 ≤ ∑ j ∈ Finset.univ.erase i, A i j :=
    Finset.sum_le_sum fun j _ ↦ min_le_left _ _
  rw [hrow]
  exact lt_of_lt_of_le (h i) (add_le_add_right hsum_le (A i i))

/-- `Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum` is inherited by every ordered principal
submatrix. -/
theorem HasPositiveDiagSubNegSum.submatrixOrder {n : ℕ} {R : Type*} [AddCommMonoid R]
    [LinearOrder R] [AddLeftMono R] {A : Matrix (Fin n) (Fin n) R}
    (h : HasPositiveDiagSubNegSum A) (s : Finset (Fin n)) :
    HasPositiveDiagSubNegSum (submatrixOrder A s) := by
  intro i
  let e : Fin s.card ↪ Fin n := (s.orderEmbOfFin rfl).toEmbedding
  have hsub :
      (Finset.univ.erase i).map e ⊆ Finset.univ.erase (e i) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun heq ↦ hj.1 (e.injective heq), Finset.mem_univ _⟩
  have hsum_le :
      ∑ x ∈ Finset.univ.erase (e i), min (A (e i) x) 0 ≤
        ∑ j ∈ Finset.univ.erase i,
          min ((Papers.arxiv_2212_01788.submatrixOrder A s) i j) 0 := by
    calc ∑ x ∈ Finset.univ.erase (e i), min (A (e i) x) 0
        ≤ ∑ x ∈ (Finset.univ.erase i).map e, min (A (e i) x) 0 :=
          Finset.sum_le_sum_of_subset_of_nonpos hsub fun x _ _ ↦ min_le_right _ 0
      _ = ∑ j ∈ Finset.univ.erase i,
            min ((Papers.arxiv_2212_01788.submatrixOrder A s) i j) 0 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [submatrixOrder_apply]
          rfl
  rw [submatrixOrder_apply]
  exact lt_of_lt_of_le (h (e i)) (add_le_add_right hsum_le (A (e i) (e i)))

/-- An entrywise nonnegative matrix satisfying `(C1)` with strictly positive row sums satisfies
`Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`. -/
theorem hasPositiveDiagSubNegSum_of_nonneg_of_mulVec_one_pos_of_isCyclicRowDecreasing {n : ℕ}
    {R : Type*} [NonAssocSemiring R] [LinearOrder R] [AddLeftMono R]
    {A : Matrix (Fin n) (Fin n) R} (h0 : A.IsEntrywiseNonneg)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) (hC1 : IsCyclicRowDecreasing A) :
    HasPositiveDiagSubNegSum A := by
  intro i
  have hdiag_pos : 0 < A i i := by
    by_contra hle
    have hdiag_le : A i i ≤ 0 := not_lt.mp hle
    have hrow_le : (A *ᵥ 1) i ≤ 0 := by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hle_diag : A i j ≤ A i i := hC1 i i j (by rw [cyclicStepDist_self]; exact Nat.zero_le _)
      exact hle_diag.trans hdiag_le
    exact (not_le_of_gt (hAe i)) hrow_le
  have hsum_zero : ∑ j ∈ Finset.univ.erase i, min (A i j) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ min_eq_right (h0.apply i j)
  rw [hsum_zero, add_zero]
  exact hdiag_pos

/-- Under `[NeZero n]` and `[Preorder R]`, `(C2)` implies `(C3)`. -/
theorem IsStrongMotzkin.hasPreKGaps {n : ℕ} [NeZero n] {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrongMotzkin A) : HasPreKGaps A := by
  refine ⟨0, fun r hr ↦ ?_⟩
  have hn : 2 ≤ n := two_le_of_ne hr
  exact ((isStrongMotzkin_iff_forall_ne hn).mp hA).2 r 0 hr.symm

/-- Under `(C1)` and `(C3)`, `cyclicGapDigraph A` has a unique closed (sink) SCC. -/
theorem HasPreKGaps.existsUnique_isSink {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hC1 : IsCyclicRowDecreasing A) (hC3 : HasPreKGaps A) :
    ∃! C : (cyclicGapDigraph A).SCC, C.IsSink := by
  obtain ⟨k, hk⟩ := hC3
  have : NeZero n := neZero_of_fin k
  have hreach : ∀ r : Fin n, Relation.ReflTransGen (cyclicGapDigraph A).Adj r k := by
    have hind : ∀ (d : ℕ) (r : Fin n), cyclicStepDist r k = d →
        Relation.ReflTransGen (cyclicGapDigraph A).Adj r k := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro r hd
        by_cases hrk : r = k
        · subst hrk; exact .refl
        · have hd_pos : 0 < d := by
            rw [← hd]
            exact Nat.pos_of_ne_zero fun hz ↦ hrk ((cyclicStepDist_eq_zero_iff r k).mp hz)
          have hlt_kk : A r k < A r r := hk r hrk
          have hgap : ∃ t ∈ Finset.Icc 1 d,
              (cyclicGapDigraph A).Adj r (r + (t : Fin n)) := by
            by_contra hno
            push Not at hno
            have hle_step : ∀ t : ℕ, t ≤ d → A r r ≤ A r (r + (t : Fin n)) := by
              intro t
              induction t with
              | zero => intro _; simp
              | succ t iht =>
                intro ht_le
                have ht1 : t + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, ht_le⟩
                have hnot_adj := hno (t + 1) ht1
                rw [cyclicGapDigraph_adj_sub_one] at hnot_adj
                have hlt_n : t + 1 < n := by
                  have hlt_d : d < n := by rw [← hd]; exact cyclicStepDist_lt r k
                  omega
                have hstep_le : A r (r + ((t + 1 : ℕ) : Fin n)) ≤ A r (r + (t : Fin n)) := by
                  rw [isCyclicRowDecreasing_iff_step_le] at hC1
                  have hne_r : r + ((t + 1 : ℕ) : Fin n) ≠ r := by
                    intro heq
                    have hdist := congrArg (cyclicStepDist r) heq
                    rw [cyclicStepDist_eq_of_add_natCast r hlt_n, cyclicStepDist_self] at hdist
                    omega
                  have hle' := hC1 r (r + ((t + 1 : ℕ) : Fin n)) hne_r
                  have hsub : r + ((t + 1 : ℕ) : Fin n) - 1 = r + (t : Fin n) := by
                    rw [Nat.cast_add, Nat.cast_one]
                    abel
                  rwa [hsub] at hle'
                have hsub : r + ((t + 1 : ℕ) : Fin n) - 1 = r + (t : Fin n) := by
                  rw [Nat.cast_add, Nat.cast_one]
                  abel
                rw [hsub] at hnot_adj
                have hle_prev : A r (r + (t : Fin n)) ≤ A r (r + ((t + 1 : ℕ) : Fin n)) := by
                  by_contra hnot
                  exact hnot_adj (lt_of_le_not_ge hstep_le hnot)
                exact (iht (by omega)).trans hle_prev
            have hle_k := hle_step d le_rfl
            rw [← hd, add_natCast_cyclicStepDist] at hle_k
            exact (not_le_of_gt hlt_kk) hle_k
          obtain ⟨t, ht, hadj⟩ := hgap
          rw [Finset.mem_Icc] at ht
          let i : Fin n := r + (t : Fin n)
          have hd_lt : d < n := by rw [← hd]; exact cyclicStepDist_lt r k
          have hdist_ri : cyclicStepDist r i = t := cyclicStepDist_eq_of_add_natCast r (by omega)
          have hlt_ik : cyclicStepDist i k < d := by
            have hcast_t : (t : Fin n) ≤ k - r := by
              rw [Fin.le_def, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), ← cyclicStepDist_def]
              omega
            have hsub_eq : k - i = (k - r) - (t : Fin n) := by
              dsimp only [i]; abel
            rw [cyclicStepDist_def, hsub_eq, Fin.coe_sub_iff_le.mpr hcast_t,
              Fin.val_natCast, Nat.mod_eq_of_lt (by omega), ← cyclicStepDist_def, hd]
            omega
          exact .head hadj (ih (cyclicStepDist i k) hlt_ik i rfl)
    exact fun r ↦ hind (cyclicStepDist r k) r rfl
  obtain ⟨C, hC_sink, _⟩ := (cyclicGapDigraph A).exists_isSink_le ((cyclicGapDigraph A).toSCC k)
  refine ⟨C, hC_sink, fun C' hC'_sink ↦ ?_⟩
  obtain ⟨u, hu⟩ := C'.carrier_nonempty
  have hk_mem' : k ∈ C'.carrier := hC'_sink.mem_carrier_of_reflTransGen hu (hreach u)
  obtain ⟨w, hw⟩ := C.carrier_nonempty
  have hk_mem : k ∈ C.carrier := hC_sink.mem_carrier_of_reflTransGen hw (hreach w)
  have h1 : (cyclicGapDigraph A).toSCC k = C' := hk_mem'
  have h2 : (cyclicGapDigraph A).toSCC k = C := hk_mem
  exact h1.symm.trans h2

/-- Under `(C1)`, condition `(C3)` is inherited by every nonempty ordered principal submatrix. -/
theorem HasPreKGaps.submatrixOrder {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hC3 : HasPreKGaps A) (hC1 : IsCyclicRowDecreasing A)
    {s : Finset (Fin n)} (hs : s.Nonempty) : HasPreKGaps (submatrixOrder A s) := by
  obtain ⟨k, hk⟩ := hC3
  have : NeZero n := neZero_of_fin k
  let e : Fin s.card ↪ Fin n := (s.orderEmbOfFin rfl).toEmbedding
  by_cases hks : k ∈ s
  · have hmem : k ∈ Set.range (s.orderEmbOfFin rfl) := by
      simpa [Finset.range_orderEmbOfFin] using hks
    obtain ⟨k₀, hk₀⟩ := hmem
    refine ⟨k₀, fun r₀ hr₀ ↦ ?_⟩
    rw [submatrixOrder_apply, submatrixOrder_apply]
    have hne : s.orderEmbOfFin rfl r₀ ≠ k := by
      rw [← hk₀]
      exact fun heq ↦ hr₀ ((s.orderEmbOfFin rfl).injective heq)
    simpa [hk₀] using hk (s.orderEmbOfFin rfl r₀) hne
  · have hne_univ : (Finset.univ : Finset (Fin s.card)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.mp hs.card_pos
    obtain ⟨k₀, _, hk₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin s.card))
        (fun j ↦ cyclicStepDist k (e j)) hne_univ
    refine ⟨k₀, fun r₀ hr₀ ↦ ?_⟩
    rw [submatrixOrder_apply, submatrixOrder_apply]
    have hle_dist : cyclicStepDist k (e k₀) ≤ cyclicStepDist k (e r₀) :=
      hk₀_min r₀ (Finset.mem_univ r₀)
    have he_ne : e k₀ ≠ e r₀ := fun heq ↦ hr₀ (e.injective heq).symm
    have hlt_dist : cyclicStepDist k (e k₀) < cyclicStepDist k (e r₀) :=
      lt_of_le_of_ne hle_dist fun heq ↦ he_ne (cyclicStepDist_inj_right.mp heq)
    have hne_kk₀ : k ≠ e k₀ :=
      fun heq ↦ hks (heq ▸ Finset.orderEmbOfFin_mem s rfl k₀)
    have hne_kr₀ : k ≠ e r₀ :=
      fun heq ↦ hks (heq ▸ Finset.orderEmbOfFin_mem s rfl r₀)
    have hlt_rk : cyclicStepDist (e r₀) k < cyclicStepDist (e r₀) (e k₀) :=
      cyclicStepDist_sub_add_right hne_kk₀ hlt_dist
    have hle_row : A (e r₀) (e k₀) ≤ A (e r₀) k := hC1 (e r₀) k (e k₀) hlt_rk.le
    exact lt_of_le_of_lt hle_row (hk (e r₀) hne_kr₀.symm)

/-- Strengthened `P`-matrix criterion: every real matrix satisfying
`Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`, `(C1)`, and `(C3)` is a `P`-matrix. -/
theorem isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hpos : HasPositiveDiagSubNegSum A)
    (hC1 : IsCyclicRowDecreasing A) (hC3 : HasPreKGaps A) : A.IsPMatrix := by
  intro s hs
  rw [← det_submatrixOrder_eq_principalMinor]
  let B : Matrix (Fin s.card) (Fin s.card) ℝ := submatrixOrder A s
  have hB_C1 : IsCyclicRowDecreasing B := hC1.submatrixOrder s
  have hB_row : ∀ i : Fin s.card, 0 < (B *ᵥ 1) i := (hpos.submatrixOrder s).mulVec_one_pos
  have hB_U : ∃! C : (cyclicGapDigraph B).SCC, C.IsSink :=
    (hC3.submatrixOrder hC1 hs).existsUnique_isSink hB_C1
  exact det_pos_of_mulVec_one_pos_of_unique_isSink hB_C1 hB_row hB_U

/-- ****: every entrywise nonnegative real matrix with strictly positive row
sums satisfying `(C1)` and `(C3)` is a `P`-matrix. -/
theorem isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h0 : A.IsEntrywiseNonneg)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) (hC1 : IsCyclicRowDecreasing A)
    (hC3 : HasPreKGaps A) : A.IsPMatrix :=
  isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps
    (hasPositiveDiagSubNegSum_of_nonneg_of_mulVec_one_pos_of_isCyclicRowDecreasing h0 hAe hC1)
    hC1 hC3

/-- Witness for the weakened positivity criterion: a `2 × 2` real matrix with a negative
off-diagonal entry that satisfies `(C1)`, `(C3)`, and
`Papers.arxiv_2212_01788.HasPositiveDiagSubNegSum`, and is therefore a `P`-matrix despite not
being entrywise nonnegative. -/
theorem exists_isPMatrix_hasPositiveDiagSubNegSum_not_nonneg :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsCyclicRowDecreasing A ∧ HasPreKGaps A ∧ HasPositiveDiagSubNegSum A ∧
        ¬ A.IsEntrywiseNonneg ∧ A.IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val with | 0 => ![(2 : ℝ), 1] j | _ => ![-1, 2] j
  have hC1 : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | (dsimp [A]; norm_num))
  have hC3 : HasPreKGaps A := by
    refine ⟨0, fun r hr ↦ ?_⟩
    fin_cases r
    · exact absurd rfl hr
    · dsimp [A]; norm_num
  have hpos : HasPositiveDiagSubNegSum A := by
    rw [hasPositiveDiagSubNegSum_iff_ite]
    intro i
    fin_cases i
    · simp [A, Fin.sum_univ_two]; norm_num
    · simp [A, Fin.sum_univ_two]
  have hnot0 : ¬ A.IsEntrywiseNonneg := by
    intro h0
    have h10 : 0 ≤ A 1 0 := h0.apply 1 0
    dsimp [A] at h10
    norm_num at h10
  exact ⟨A, hC1, hC3, hpos, hnot0,
    isPMatrix_of_hasPositiveDiagSubNegSum_of_hasPreKGaps hpos hC1 hC3⟩

end PreKGapsAndPMatrix

/-! ### 3. Strictly negative matrices and sign remark analysis -/

section StrictlyNegativeAndSignRemark

/-- Under `(C1)` and `(C3)`, every nonempty principal minor of a strictly negative real matrix is
strictly negative. -/
theorem principalMinor_neg_of_strictNeg_of_hasPreKGaps {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hneg : ∀ i j : Fin n, A i j < 0)
    (hC1 : IsCyclicRowDecreasing A) (hC3 : HasPreKGaps A) {s : Finset (Fin n)}
    (hs : s.Nonempty) : A.principalMinor s < 0 := by
  rw [← det_submatrixOrder_eq_principalMinor]
  let B : Matrix (Fin s.card) (Fin s.card) ℝ := submatrixOrder A s
  have hB_C1 : IsCyclicRowDecreasing B := hC1.submatrixOrder s
  have hB_row : ∀ i : Fin s.card, (B *ᵥ 1) i < 0 := fun i ↦ by
    have hne : (Finset.univ : Finset (Fin s.card)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.mp hs.card_pos
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_neg (fun j _ ↦ hneg _ _) hne
  have hB_U : ∃! C : (cyclicGapDigraph B).SCC, C.IsSink :=
    (hC3.submatrixOrder hC1 hs).existsUnique_isSink hB_C1
  exact det_neg_of_mulVec_one_neg_of_unique_isSink hB_C1 hB_row hB_U

/-- Negating a square matrix scales its order-`s.card` principal minor by `(-1) ^ s.card`. -/
theorem principalMinor_neg_eq_neg_one_pow_mul {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) :
    (-A).principalMinor s = (-1 : R) ^ s.card * A.principalMinor s := by
  rw [← neg_one_smul R A, principalMinor_smul]

/-- For `2 ≤ n`, if every nonempty principal minor of `A` is strictly negative, then `-A` cannot
be a `P`-matrix (since `(-A).principalMinor {0, 1} = A.principalMinor {0, 1} < 0`). -/
theorem not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hneg : ∀ s : Finset (Fin n), s.Nonempty → A.principalMinor s < 0) :
    ¬ (-A).IsPMatrix := by
  have : NeZero n := ⟨by omega⟩
  have h01 : (0 : Fin n) ≠ 1 := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [Nat.mod_eq_of_lt hn] at hv
  intro hP
  have hpos := hP.principalMinor_pos (s := ({0, 1} : Finset (Fin n))) (Finset.insert_nonempty _ _)
  have hcard : ({0, 1} : Finset (Fin n)).card = 2 := Finset.card_pair h01
  rw [principalMinor_neg_eq_neg_one_pow_mul, hcard, neg_one_sq, one_mul] at hpos
  exact lt_asymm hpos (hneg {0, 1} (Finset.insert_nonempty _ _))

/-- Concrete `2 × 2` counterexample to the negation remark: `A = !![-1, -2; -2, -1]` is strictly
entrywise negative and satisfies `(C1)` and `(C3)`, so every nonempty principal minor of `A` is
strictly negative, yet `(-A).det = -3 < 0` and `-A` is not a `P`-matrix. -/
theorem strictNeg_neg_not_isPMatrix_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i.val with | 0 => ![(-1 : ℝ), -2] j | _ => ![-2, -1] j
    (∀ i j : Fin 2, A i j < 0) ∧
    IsCyclicRowDecreasing A ∧
    HasPreKGaps A ∧
    (∀ s : Finset (Fin 2), s.Nonempty → A.principalMinor s < 0) ∧
    (-A).det = -3 ∧ (-A).det < 0 ∧ ¬ (-A).IsPMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val with | 0 => ![(-1 : ℝ), -2] j | _ => ![-2, -1] j
  have hneg : ∀ i j : Fin 2, A i j < 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> (dsimp [A]; norm_num)
  have hC1 : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | (dsimp [A]; norm_num))
  have hC3 : HasPreKGaps A := by
    refine ⟨0, fun r hr ↦ ?_⟩
    fin_cases r
    · exact absurd rfl hr
    · dsimp [A]; norm_num
  have hminors : ∀ s : Finset (Fin 2), s.Nonempty → A.principalMinor s < 0 :=
    fun s hs ↦ principalMinor_neg_of_strictNeg_of_hasPreKGaps hneg hC1 hC3 hs
  have hdet : (-A).det = -3 := by
    rw [det_fin_two]
    dsimp [A]
    norm_num
  have hnotP : ¬ (-A).IsPMatrix :=
    not_isPMatrix_neg_of_two_le_of_forall_principalMinor_neg (le_rfl) hminors
  exact ⟨hneg, hC1, hC3, hminors, hdet, by linarith, hnotP⟩

end StrictlyNegativeAndSignRemark

/-! ### 4. Constant-row equivalence, `3 ≤ n` non-necessity, `(C4)`, and `5 × 5` witness -/

section ConstantRowAndNecessaryCondition

/-- If `A` is a `P`-matrix with a constant row `k`, then `A r k < A r r` for every `r ≠ k`. -/
theorem lt_diag_of_isPMatrix_of_rowConst {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsPMatrix) {k : Fin n}
    (hk : ∀ j : Fin n, A k j = A k k) : ∀ r : Fin n, r ≠ k → A r k < A r r := by
  intro r hrk
  have hk_pos : 0 < A k k := hA.diag_pos k
  have hpair : 0 < A.principalMinor {r, k} := hA.principalMinor_pos (Finset.insert_nonempty r {k})
  rw [principalMinor_pair A hrk, hk r, ← sub_mul, mul_comm] at hpair
  exact sub_pos.mp (pos_of_mul_pos_right hpair hk_pos.le)

/-- Every `P`-matrix having a constant row satisfies `(C3)`. -/
theorem HasPreKGaps.of_isPMatrix_of_rowConst {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsPMatrix)
    (hconst : ∃ k : Fin n, ∀ j : Fin n, A k j = A k k) : HasPreKGaps A := by
  obtain ⟨k, hk⟩ := hconst
  exact ⟨k, lt_diag_of_isPMatrix_of_rowConst hA hk⟩

/-- When an entrywise nonnegative real matrix with strictly positive row sums satisfies `(C1)` and
has a constant row, `A` is a `P`-matrix if and only if it satisfies `(C3)`. -/
theorem isPMatrix_iff_hasPreKGaps_of_rowConst {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h0 : A.IsEntrywiseNonneg) (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i)
    (hC1 : IsCyclicRowDecreasing A) (hconst : ∃ k : Fin n, ∀ j : Fin n, A k j = A k k) :
    A.IsPMatrix ↔ HasPreKGaps A :=
  ⟨fun hP ↦ HasPreKGaps.of_isPMatrix_of_rowConst hP hconst,
    fun hC3 ↦ isPMatrix_of_nonneg_of_mulVec_one_pos_of_hasPreKGaps h0 hAe hC1 hC3⟩

/-- For `3 ≤ n`, any entrywise nonnegative matrix satisfying `A i i = A i (finRotate n i)` and
strict cyclic decrease from step `1` onward fails `(C3)` yet is a `P`-matrix. -/
theorem not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (h0 : A.IsEntrywiseNonneg)
    (hdiag : ∀ i : Fin n, A i i = A i (finRotate n i))
    (hstrict : ∀ i j k : Fin n,
      1 ≤ cyclicStepDist i j → cyclicStepDist i j < cyclicStepDist i k → A i k < A i j) :
    ¬ HasPreKGaps A ∧ A.IsPMatrix := by
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hnotC3 : ¬ HasPreKGaps A := by
    rintro ⟨k, hk⟩
    let r : Fin n := (finRotate n).symm k
    have hrk_rot : finRotate n r = k := (finRotate n).apply_symm_apply k
    have hdist1 : cyclicStepDist r k = 1 := by
      rw [← hrk_rot, cyclicStepDist_finRotate r hn2]
    have hrk : r ≠ k := fun heq ↦ by
      rw [heq, cyclicStepDist_self] at hdist1
      exact one_ne_zero hdist1.symm
    have hlt := hk r hrk
    rw [← hrk_rot, ← hdiag r] at hlt
    exact lt_irrefl _ hlt
  have hC1 : IsCyclicRowDecreasing A := by
    intro i j k hjk
    rcases eq_or_lt_of_le hjk with heq | hlt
    · rw [cyclicStepDist_inj_right.mp heq]
    · by_cases hj0 : cyclicStepDist i j = 0
      · have hij : i = j := (cyclicStepDist_eq_zero_iff i j).mp hj0
        subst hij
        rw [cyclicStepDist_self] at hlt
        have h1_rot : cyclicStepDist i (finRotate n i) = 1 := cyclicStepDist_finRotate i hn2
        rcases Nat.lt_or_eq_of_le hlt with h1lt | h1eq
        · have hlt' := hstrict i (finRotate n i) k (by omega) (by omega)
          rw [← hdiag i] at hlt'
          exact hlt'.le
        · have hk_rot : k = finRotate n i :=
            cyclicStepDist_inj_right.mp (h1eq.symm.trans h1_rot.symm)
          rw [hk_rot, ← hdiag i]
      · exact (hstrict i j k (Nat.pos_of_ne_zero hj0) hlt).le
  have hdiag_pos : ∀ i : Fin n, 0 < A i i := fun i ↦ by
    have h1 : cyclicStepDist i (finRotate n i) = 1 := cyclicStepDist_finRotate i hn2
    have h2 : cyclicStepDist i (i + 2) = 2 := by
      rw [cyclicStepDist_add_right]
      change ((2 : ℕ) : Fin n).val = 2
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hn]
    have hlt := hstrict i (finRotate n i) (i + 2) (by omega) (by omega)
    rw [← hdiag i] at hlt
    exact lt_of_le_of_lt (h0.apply i (i + 2)) hlt
  have hP : A.IsPMatrix := by
    intro s hs
    have hcard_pos := hs.card_pos
    rcases lt_trichotomy s.card 2 with hs1 | hs2 | hs3
    · have hc1 : s.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
      rw [principalMinor_singleton]
      exact hdiag_pos i
    · let e := s.orderEmbOfFin rfl
      let i₀ : Fin n := e ⟨0, by omega⟩
      let i₁ : Fin n := e ⟨1, by omega⟩
      have hne01 : i₀ ≠ i₁ := fun heq ↦ by
        have h := congrArg Fin.val (e.injective heq)
        simp at h
      have hpair_sub : {i₀, i₁} ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.orderEmbOfFin_mem s rfl _
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.orderEmbOfFin_mem s rfl _
      have hs_eq : s = {i₀, i₁} := (Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [Finset.card_pair hne01, hs2])).symm
      rw [hs_eq, principalMinor_pair A hne01]
      have hle0 : A i₀ i₁ ≤ A i₀ i₀ :=
        hC1 i₀ i₀ i₁ (by rw [cyclicStepDist_self]; exact Nat.zero_le _)
      have hle1 : A i₁ i₀ ≤ A i₁ i₁ :=
        hC1 i₁ i₁ i₀ (by rw [cyclicStepDist_self]; exact Nat.zero_le _)
      have hnot_both : A i₀ i₁ < A i₀ i₀ ∨ A i₁ i₀ < A i₁ i₁ := by
        by_contra hboth
        push Not at hboth
        have heq0 : A i₀ i₁ = A i₀ i₀ := le_antisymm hle0 hboth.1
        have heq1 : A i₁ i₀ = A i₁ i₁ := le_antisymm hle1 hboth.2
        have hdist_le1 : ∀ a b : Fin n, a ≠ b → A a b = A a a → cyclicStepDist a b = 1 := by
          intro a b hab heqa
          have hpos_ab : 1 ≤ cyclicStepDist a b :=
            Nat.pos_of_ne_zero fun hz ↦ hab ((cyclicStepDist_eq_zero_iff a b).mp hz)
          by_contra hne1
          have hgt1 : 1 < cyclicStepDist a b := by omega
          have hlt' := hstrict a (finRotate n a) b (by rw [cyclicStepDist_finRotate a hn2])
            (by rw [cyclicStepDist_finRotate a hn2]; exact hgt1)
          rw [← hdiag a, heqa] at hlt'
          exact lt_irrefl _ hlt'
        have hd01 := hdist_le1 i₀ i₁ hne01 heq0
        have hd10 := hdist_le1 i₁ i₀ hne01.symm heq1
        have hsym := cyclicStepDist_add_symm hne01
        omega
      have h00 := hdiag_pos i₀
      have h11 := hdiag_pos i₁
      have h01 := h0.apply i₀ i₁
      have h10 := h0.apply i₁ i₀
      rcases hnot_both with hlt0 | hlt1
      · nlinarith
      · nlinarith
    · rw [← det_submatrixOrder_eq_principalMinor]
      have hm3 : 3 ≤ s.card := hs3
      have : NeZero s.card := ⟨by omega⟩
      let B : Matrix (Fin s.card) (Fin s.card) ℝ := submatrixOrder A s
      have hB_C1 : IsCyclicRowDecreasing B := hC1.submatrixOrder s
      have hB_row : ∀ i : Fin s.card, 0 < (B *ᵥ 1) i := fun i ↦ by
        have hdiag_B : 0 < B i i := by
          dsimp only [B]
          rw [submatrixOrder_apply]
          exact hdiag_pos _
        have hle_B : B i i ≤ ∑ j : Fin s.card, B i j :=
          Finset.single_le_sum (fun j _ ↦ by
            dsimp only [B]; rw [submatrixOrder_apply]; exact h0.apply _ _) (Finset.mem_univ i)
        simpa [mulVec, dotProduct] using lt_of_lt_of_le hdiag_B hle_B
      have hadj_ge2 : ∀ i j : Fin s.card, 2 ≤ cyclicStepDist i j →
          (cyclicGapDigraph B).Adj i j := by
        intro i j hij
        dsimp only [B]
        rw [cyclicGapDigraph_adj_sub_one, submatrixOrder_apply, submatrixOrder_apply]
        let j' : Fin s.card := j - 1
        have hij_ne : i ≠ j := fun heq ↦ by
          rw [heq, cyclicStepDist_self] at hij; omega
        have hj'_dist : cyclicStepDist i j' = cyclicStepDist i j - 1 := by
          have h1_val : (1 : Fin s.card).val = 1 := by
            change ((1 : ℕ) : Fin s.card).val = 1
            rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have h1 : (1 : Fin s.card) ≤ j - i := by
            rw [Fin.le_def, h1_val, ← cyclicStepDist_def]
            omega
          have hsub : j' - i = (j - i) - 1 := by dsimp only [j']; abel
          rw [cyclicStepDist_def, hsub, Fin.coe_sub_iff_le.mpr h1, h1_val, ← cyclicStepDist_def]
        have he_strict : StrictMono (s.orderEmbOfFin rfl) := (s.orderEmbOfFin rfl).strictMono
        have hne_ej' : s.orderEmbOfFin rfl j' ≠ s.orderEmbOfFin rfl i := fun heq ↦ by
          have heqi := (s.orderEmbOfFin rfl).injective heq
          rw [heqi, cyclicStepDist_self] at hj'_dist
          omega
        have h1_le : 1 ≤ cyclicStepDist (s.orderEmbOfFin rfl i) (s.orderEmbOfFin rfl j') :=
          Nat.pos_of_ne_zero fun hz ↦
            hne_ej' ((cyclicStepDist_eq_zero_iff _ _).mp hz).symm
        have hlt_e :
            cyclicStepDist (s.orderEmbOfFin rfl i) (s.orderEmbOfFin rfl j') <
              cyclicStepDist (s.orderEmbOfFin rfl i) (s.orderEmbOfFin rfl j) :=
          (cyclicStepDist_submatrix_lt_iff he_strict i j' j).mpr (by omega)
        exact hstrict _ _ _ h1_le hlt_e
      have hSC : (cyclicGapDigraph B).IsStronglyConnected := fun u v ↦ by
        rcases eq_or_ne (cyclicStepDist u v) 0 with hd0 | hd_ne
        · rw [(cyclicStepDist_eq_zero_iff u v).mp hd0]
        · by_cases hd2 : 2 ≤ cyclicStepDist u v
          · exact .single (hadj_ge2 u v hd2)
          · have hd1 : cyclicStepDist u v = 1 := by omega
            have hv_eq : v = u + 1 := by
              rw [← add_natCast_cyclicStepDist u v, hd1, Nat.cast_one]
            let w : Fin s.card := u + 2
            have huw : cyclicStepDist u w = 2 := by
              dsimp only [w]
              rw [cyclicStepDist_add_right]
              change ((2 : ℕ) : Fin s.card).val = 2
              rw [Fin.val_natCast, Nat.mod_eq_of_lt hm3]
            have hwv : cyclicStepDist w v = s.card - 1 := by
              have hsub : v - w = -1 := by
                rw [hv_eq]
                dsimp only [w]
                rw [show (2 : Fin s.card) = 1 + 1 from Fin.ext (by
                  rw [Fin.val_add]
                  simp [Nat.mod_eq_of_lt (by omega : 1 < s.card),
                    Nat.mod_eq_of_lt (by omega : 2 < s.card)])]
                abel
              rw [cyclicStepDist_def, hsub, Fin.val_neg]
              have h1_val : (1 : Fin s.card).val = 1 := by
                change ((1 : ℕ) : Fin s.card).val = 1
                rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
              have h1_ne : (1 : Fin s.card) ≠ 0 := by
                intro heq
                have := congrArg Fin.val heq
                rw [h1_val, Fin.val_zero] at this
                omega
              simp [h1_ne, Nat.mod_eq_of_lt (by omega : 1 < s.card)]
            exact .head (hadj_ge2 u w (by omega)) (.single (hadj_ge2 w v (by omega)))
      exact det_pos_of_mulVec_one_pos_of_unique_isSink hB_C1 hB_row
        (existsUnique_isSink_of_isStronglyConnected hSC)
  exact ⟨hnotC3, hP⟩

/-- Concrete `3 × 3` witness showing that `(C3)` is not necessary for an entrywise nonnegative
`(C1)` matrix to be a `P`-matrix. -/
theorem exists_threeByThree_isPMatrix_not_hasPreKGaps :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsEntrywiseNonneg ∧ IsCyclicRowDecreasing A ∧ A.IsPMatrix ∧ ¬ HasPreKGaps A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i.val with
      | 0 => ![(2 : ℝ), 2, 1] j
      | 1 => ![1, 2, 2] j
      | _ => ![2, 1, 2] j
  have h0 : A.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> (dsimp [A]; norm_num)
  have hdiag : ∀ i : Fin 3, A i i = A i (finRotate 3 i) := by
    intro i
    rw [finRotate_apply]
    fin_cases i <;> (dsimp [A]; norm_num)
  have hstrict : ∀ i j k : Fin 3,
      1 ≤ cyclicStepDist i j → cyclicStepDist i j < cyclicStepDist i k → A i k < A i j := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (first
        | exact absurd hij (by decide)
        | exact absurd hjk (by decide)
        | (dsimp [A]; norm_num))
  have hC1 : IsCyclicRowDecreasing A := by
    rw [isCyclicRowDecreasing_iff_step_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact absurd rfl hij | (dsimp [A]; norm_num))
  obtain ⟨hnotC3, hP⟩ := not_hasPreKGaps_and_isPMatrix_of_diag_eq_finRotate le_rfl h0 hdiag hstrict
  exact ⟨A, h0, hC1, hP, hnotC3⟩

/-- The diagonal run length `k_r`: the largest `k ∈ {0, ..., n - 1}` such that
`A r [r + k] = A r r`. -/
noncomputable def diagRunLength {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) : ℕ := by
  classical
  exact ((Finset.range n).filter fun k ↦
    A r (r + ⟨k % n, Nat.mod_lt k r.pos⟩) = A r r).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.pos, by
        have h0 : r + ⟨0 % n, Nat.mod_lt 0 r.pos⟩ = r :=
          Fin.ext (by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt r.isLt])
        rw [h0]⟩⟩

/-- `diagRunLength A r` is strictly less than `n`. -/
theorem diagRunLength_lt {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    diagRunLength A r < n := by
  classical
  have hmem : diagRunLength A r ∈ (Finset.range n).filter fun k ↦
      A r (r + ⟨k % n, Nat.mod_lt k r.pos⟩) = A r r :=
    Finset.max'_mem _ _
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

/-- `A r (r + diagRunLength A r) = A r r`. -/
theorem diagRunLength_spec {n : ℕ} [NeZero n] {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    A r (r + (diagRunLength A r : Fin n)) = A r r := by
  classical
  have hmem : diagRunLength A r ∈ (Finset.range n).filter fun k ↦
      A r (r + ⟨k % n, Nat.mod_lt k r.pos⟩) = A r r :=
    Finset.max'_mem _ _
  have heq := (Finset.mem_filter.mp hmem).2
  have hcast : (⟨diagRunLength A r % n, Nat.mod_lt _ r.pos⟩ : Fin n) =
      (diagRunLength A r : Fin n) := Fin.ext (by simp)
  rwa [← hcast]

/-- Any `k < n` satisfying `A r (r + k) = A r r` is at most `diagRunLength A r`. -/
theorem le_diagRunLength {n : ℕ} [NeZero n] {R : Type*} (A : Matrix (Fin n) (Fin n) R) (r : Fin n)
    {k : ℕ} (hk : k < n) (heq : A r (r + (k : Fin n)) = A r r) :
    k ≤ diagRunLength A r := by
  classical
  refine Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩)
  have hcast : (⟨k % n, Nat.mod_lt k r.pos⟩ : Fin n) = (k : Fin n) := Fin.ext (by simp)
  rwa [hcast]

/-- Under `(C1)`, every step `k ≤ diagRunLength A r` satisfies `A r (r + k) = A r r`. -/
theorem eq_diag_of_le_diagRunLength {n : ℕ} [NeZero n] {R : Type*} [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hC1 : IsCyclicRowDecreasing A) (r : Fin n)
    {k : ℕ} (hk : k ≤ diagRunLength A r) : A r (r + (k : Fin n)) = A r r := by
  have hk_lt : k < n := lt_of_le_of_lt hk (diagRunLength_lt A r)
  have hrun_lt : diagRunLength A r < n := diagRunLength_lt A r
  have hle1 : A r (r + (k : Fin n)) ≤ A r r := by
    refine hC1 r r (r + (k : Fin n)) ?_
    rw [cyclicStepDist_self]
    exact Nat.zero_le _
  have hle2 : A r r ≤ A r (r + (k : Fin n)) := by
    rw [← diagRunLength_spec A r]
    refine hC1 r (r + (k : Fin n)) (r + (diagRunLength A r : Fin n)) ?_
    rw [cyclicStepDist_eq_of_add_natCast r hk_lt, cyclicStepDist_eq_of_add_natCast r hrun_lt]
    exact hk
  exact le_antisymm hle1 hle2

/-- Condition `(C4)`: for every row `r` and every vertex `s` within the
diagonal run `1 ≤ cyclicStepDist r s ≤ diagRunLength A r`, `A s r < A s s`. -/
def HasNecessaryPMatrixCond {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ r s : Fin n, 1 ≤ cyclicStepDist r s → cyclicStepDist r s ≤ diagRunLength A r → A s r < A s s

/-- Definitional expansion of `Papers.arxiv_2212_01788.HasNecessaryPMatrixCond`. -/
theorem hasNecessaryPMatrixCond_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) :
    HasNecessaryPMatrixCond A ↔
      ∀ r s : Fin n, 1 ≤ cyclicStepDist r s → cyclicStepDist r s ≤ diagRunLength A r →
        A s r < A s s :=
  Iff.rfl

/-- `HasNecessaryPMatrixCond A` holds iff `A s r < A s s` whenever
`1 ≤ cyclicStepDist r s ≤ diagRunLength A r`. -/
@[simp, grind =]
theorem hasNecessaryPMatrixCond_iff {n : ℕ} {R : Type*} [LT R] {A : Matrix (Fin n) (Fin n) R} :
    HasNecessaryPMatrixCond A ↔
      ∀ r s : Fin n, 1 ≤ cyclicStepDist r s → cyclicStepDist r s ≤ diagRunLength A r →
        A s r < A s s :=
  Iff.rfl

/-- Additive reformulation of `(C4)`: for every row `r` with `0 < diagRunLength A r` and every
`1 ≤ k ≤ diagRunLength A r`, `A (r + k) r < A (r + k) (r + k)`. -/
theorem hasNecessaryPMatrixCond_iff_add {n : ℕ} [NeZero n] {R : Type*} [LT R]
    {A : Matrix (Fin n) (Fin n) R} :
    HasNecessaryPMatrixCond A ↔
      ∀ r : Fin n, 0 < diagRunLength A r → ∀ k : ℕ, 1 ≤ k → k ≤ diagRunLength A r →
        A (r + (k : Fin n)) r < A (r + (k : Fin n)) (r + (k : Fin n)) := by
  rw [hasNecessaryPMatrixCond_iff]
  constructor
  · intro h r _ k hk1 hk2
    have hkn : k < n := lt_of_le_of_lt hk2 (diagRunLength_lt A r)
    refine h r (r + (k : Fin n)) ?_ ?_
    · rw [cyclicStepDist_eq_of_add_natCast r hkn]; exact hk1
    · rw [cyclicStepDist_eq_of_add_natCast r hkn]; exact hk2
  · intro h r s h1 h2
    have hrun_pos : 0 < diagRunLength A r := lt_of_lt_of_le h1 h2
    have hs_eq := h r hrun_pos (cyclicStepDist r s) h1 h2
    rwa [add_natCast_cyclicStepDist r s] at hs_eq

/-- Under `(C1)`, every `P`-matrix satisfies condition `(C4)`. -/
theorem hasNecessaryPMatrixCond_of_isPMatrix {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix (Fin n) (Fin n) R} (hP : A.IsPMatrix) (hC1 : IsCyclicRowDecreasing A) :
    HasNecessaryPMatrixCond A := by
  intro r s h1 h2
  have : NeZero n := neZero_of_fin r
  have hrs : r ≠ s := fun heq ↦ by rw [heq, cyclicStepDist_self] at h1; omega
  have heq_diag : A r s = A r r := by
    have heq := eq_diag_of_le_diagRunLength hC1 r h2
    rwa [add_natCast_cyclicStepDist r s] at heq
  let S : Finset (Fin n) := {r, s}
  let B : Matrix (Fin S.card) (Fin S.card) R := submatrixOrder A S
  have hB_P : B.IsPMatrix := hP.submatrix_injective (S.orderEmbOfFin rfl).injective
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin S.card, S.orderEmbOfFin rfl r₀ = r := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_self r {s}
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin S.card, S.orderEmbOfFin rfl s₀ = s := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hne₀ : s₀ ≠ r₀ := fun heq ↦ hrs.symm (by rw [← hr₀, ← hs₀, heq])
  have hconst_r₀ : ∀ j : Fin S.card, B r₀ j = B r₀ r₀ := fun j ↦ by
    dsimp only [B]
    rw [submatrixOrder_apply, submatrixOrder_apply, hr₀]
    have hj_mem : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    rcases Finset.mem_insert.mp hj_mem with hjr | hjs
    · rw [hjr]
    · rw [Finset.mem_singleton.mp hjs, heq_diag]
  simpa [B, submatrixOrder_apply, hr₀, hs₀] using
    lt_diag_of_isPMatrix_of_rowConst hB_P hconst_r₀ s₀ hne₀

/-- Explicit `5 × 5` matrix demonstrating that condition `(C4)` is not sufficient for a nonnegative
`(C1)` matrix with strictly positive row sums to be a `P`-matrix. -/
def cFourCounterexample : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.val with
    | 0 => ![2, 2, 1, 1, 0] j
    | 1 => ![0, 1, 1, 0, 0] j
    | 2 => ![0, 0, 1, 1, 1] j
    | 3 => ![1, 0, 0, 1, 1] j
    | _ => ![1, 0, 0, 0, 1] j

private def cFourNat (i j : Fin 5) : ℕ :=
  match i.val with
  | 0 => ![2, 2, 1, 1, 0] j
  | 1 => ![0, 1, 1, 0, 0] j
  | 2 => ![0, 0, 1, 1, 1] j
  | 3 => ![1, 0, 0, 1, 1] j
  | _ => ![1, 0, 0, 0, 1] j

private lemma cFourCounterexample_apply (i j : Fin 5) :
    cFourCounterexample i j = (cFourNat i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> (dsimp [cFourCounterexample, cFourNat]; norm_num)

/-- `Papers.arxiv_2212_01788.cFourCounterexample` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_cFourCounterexample : cFourCounterexample.IsEntrywiseNonneg := by
  intro i j
  rw [cFourCounterexample_apply]
  exact Nat.cast_nonneg _

/-- Every row sum of `Papers.arxiv_2212_01788.cFourCounterexample` is strictly positive. -/
theorem mulVec_one_pos_cFourCounterexample :
    ∀ i : Fin 5, 0 < (cFourCounterexample *ᵥ 1) i := by
  intro i
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, cFourCounterexample_apply]
  exact_mod_cast (by revert i; decide : 0 < ∑ j : Fin 5, cFourNat i j)

/-- `Papers.arxiv_2212_01788.cFourCounterexample` satisfies condition `(C1)`. -/
theorem isCyclicRowDecreasing_cFourCounterexample :
    IsCyclicRowDecreasing cFourCounterexample := by
  rw [isCyclicRowDecreasing_iff_step_le]
  intro i j hij
  rw [cFourCounterexample_apply, cFourCounterexample_apply, Nat.cast_le]
  revert i j hij
  decide

/-- `Papers.arxiv_2212_01788.cFourCounterexample` satisfies condition `(C4)`. -/
theorem hasNecessaryPMatrixCond_cFourCounterexample :
    HasNecessaryPMatrixCond cFourCounterexample := by
  intro r s h1 h2
  have hrs : r ≠ s := fun heq ↦ by rw [heq, cyclicStepDist_self] at h1; omega
  have heq : cFourCounterexample r s = cFourCounterexample r r := by
    have heq' := eq_diag_of_le_diagRunLength isCyclicRowDecreasing_cFourCounterexample r h2
    rwa [add_natCast_cyclicStepDist r s] at heq'
  rw [cFourCounterexample_apply, cFourCounterexample_apply, Nat.cast_inj] at heq
  rw [cFourCounterexample_apply, cFourCounterexample_apply, Nat.cast_lt]
  clear h1 h2
  revert r s hrs heq
  decide

/-- The leading `4 × 4` principal minor of `Papers.arxiv_2212_01788.cFourCounterexample` on
`{0, 1, 2, 3}` vanishes. -/
theorem principalMinor_cFourCounterexample_eq_zero :
    cFourCounterexample.principalMinor {0, 1, 2, 3} = 0 := by
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  let v : S → ℝ := fun x ↦ if x.1.val % 2 = 0 then 1 else -1
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by decide⟩
    simp [v] at hval
  have hv_mul : (cFourCounterexample.submatrix (Subtype.val : S → Fin 5) Subtype.val) *ᵥ v = 0 := by
    ext ⟨i, hi⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
    change ∑ j ∈ S.attach, cFourCounterexample i j.1 * v j = 0
    have hsum : ∑ j ∈ S.attach, cFourCounterexample i j.1 * v j =
        ∑ j ∈ S, cFourCounterexample i j * (if j.val % 2 = 0 then (1 : ℝ) else -1) := by
      refine Finset.sum_attach S fun j ↦
        cFourCounterexample i j * (if j.val % 2 = 0 then (1 : ℝ) else -1)
    rw [hsum]
    have hexp : ∑ j ∈ S, cFourCounterexample i j * (if j.val % 2 = 0 then (1 : ℝ) else -1) =
        cFourCounterexample i 0 - cFourCounterexample i 1 + cFourCounterexample i 2 -
          cFourCounterexample i 3 := by
      dsimp only [S]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
      ring
    rw [hexp]
    fin_cases i
    · dsimp [cFourCounterexample]; norm_num
    · dsimp [cFourCounterexample]; norm_num
    · dsimp [cFourCounterexample]; norm_num
    · dsimp [cFourCounterexample]; norm_num
    · simp [S] at hi
  rw [principalMinor_def]
  exact exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩

/-- `Papers.arxiv_2212_01788.cFourCounterexample` is not a `P`-matrix. -/
theorem not_isPMatrix_cFourCounterexample : ¬ cFourCounterexample.IsPMatrix := by
  intro hP
  have hpos := hP.principalMinor_pos (s := ({0, 1, 2, 3} : Finset (Fin 5)))
    (Finset.insert_nonempty _ _)
  rw [principalMinor_cFourCounterexample_eq_zero] at hpos
  exact lt_irrefl _ hpos

end ConstantRowAndNecessaryCondition

end Papers.arxiv_2212_01788
