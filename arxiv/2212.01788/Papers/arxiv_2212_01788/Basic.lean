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

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.LinearAlgebra.Matrix.MMatrix

/-!
# Cyclic Step Distance, Condition (C1), Gap Digraph, and Semi-Positivity

Foundational infrastructure for Wouter Kager and Pieter Jacob Storm,
*On the class of matrices with rows that weakly decrease cyclicly from the diagonal*
(`LinAlg2.tex`, arXiv:2212.01788v1):

1. **Cyclic step distance on `Fin n`**:
   `Papers.arxiv_2212_01788.cyclicStepDist i j = (j - i).val`, together with boundary identities,
   cyclic additivity, symmetry, and invariance under strictly monotone index embeddings.
2. **Ordered principal submatrices and subvectors**: `Papers.arxiv_2212_01788.submatrixOrder` and
   `Papers.arxiv_2212_01788.subvecOrder` via `Finset.orderEmbOfFin`, algebraic preservation rules,
   determinant identification with `Matrix.principalMinor`, and zero-outside-support matrix-vector
   restriction identities.
3. **Cyclic row-decreasing matrices (`(C1)`)**: `Papers.arxiv_2212_01788.IsCyclicRowDecreasing`
   and its strict variant `Papers.arxiv_2212_01788.IsStrictlyCyclicRowDecreasing`, step-difference
   characterization, ordered principal submatrix inheritance, row-constant shift invariance, and
   closure under nonnegative scaling, addition, and the identity matrix.
4. **Gap matrix and gap digraph**: `Papers.arxiv_2212_01788.cyclicGapMatrix` ($K$) and
   `Papers.arxiv_2212_01788.cyclicGapDigraph` ($\mathscr{G}(A)$), looplessness under `(C1)`,
   invariance under row-constant shifts, convex-combination supremum law, identity cycle structure,
   step constancy on gap-free intervals, and strong connectivity of $\mathscr{G}([A]_{CC})$ on any
   closed SCC.
5. **Semi-positive matrices and Plemmons' Condition K33**:
   `Papers.arxiv_2212_01788.IsSemiPositive` and the criterion
   `Papers.arxiv_2212_01788.isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive` showing every
   semi-positive real Z-matrix is a nonsingular M-matrix.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `cyclicStepDist`, `cyclicStepDist_def`, `cyclicStepDist_self`, `cyclicStepDist_lt`,
  `cyclicStepDist_eq_zero_iff`, `cyclicStepDist_add_right`, `cyclicStepDist_finRotate`,
  `cyclicStepDist_succ`, `cyclicStepDist_finRotate_symm_add_one`,
  `cyclicStepDist_sub_one_add_one`, `cyclicStepDist_add_eq_of_le`, `cyclicStepDist_add_symm`,
  `cyclicStepDist_inj_right`, `cyclicStepDist_submatrix_le_iff`, `cyclicStepDist_submatrix_lt_iff`.
- `submatrixOrder`, `submatrixOrder_def`, `submatrixOrder_apply`, `subvecOrder`, `subvecOrder_def`,
  `subvecOrder_apply`, `subvecOrder_const`, `submatrixOrder_transpose`, `submatrixOrder_add`,
  `submatrixOrder_neg`, `submatrixOrder_smul`, `det_submatrixOrder_eq_principalMinor`,
  `mulVec_submatrixOrder_subvecOrder`, `transpose_mulVec_submatrixOrder_subvecOrder`.
- `IsCyclicRowDecreasing`, `isCyclicRowDecreasing_def`, `isCyclicRowDecreasing_iff`,
  `IsStrictlyCyclicRowDecreasing`, `isStrictlyCyclicRowDecreasing_def`,
  `isStrictlyCyclicRowDecreasing_iff`, `IsStrictlyCyclicRowDecreasing.isCyclicRowDecreasing`,
  `IsCyclicRowDecreasing.submatrixOrder`, `IsStrictlyCyclicRowDecreasing.submatrixOrder`,
  `IsCyclicRowDecreasing.add_rowConst`, `IsCyclicRowDecreasing.smul`, `IsCyclicRowDecreasing.add`,
  `isCyclicRowDecreasing_one`, `isCyclicRowDecreasing_iff_finRotate_symm_le`,
  `isCyclicRowDecreasing_iff_step_le`.
- `cyclicGapMatrix`, `cyclicGapMatrix_def`, `cyclicGapMatrix_apply`, `cyclicGapMatrix_eq_one_iff`,
  `cyclicGapMatrix_eq_one_iff_sub_one`, `cyclicGapDigraph`, `cyclicGapDigraph_def`,
  `cyclicGapDigraph_adj`, `cyclicGapDigraph_adj_sub_one`,
  `cyclicGapDigraph_adj_iff_cyclicGapMatrix_eq_one`,
  `IsCyclicRowDecreasing.cyclicGapDigraph_isLoopless`, `cyclicGapDigraph_add_rowConst`,
  `cyclicGapDigraph_convex_combo`, `cyclicGapDigraph_one_adj_finRotate`,
  `cyclicGapDigraph_one_adj`, `eq_of_not_adj_step`, `closedSCC_submatrixOrder_isStronglyConnected`.
- `IsSemiPositive`, `isSemiPositive_def`, `isSemiPositive_iff`,
  `isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive`.

## Source correspondence

- `LinAlg2.tex`:
  -  (Eq. (C1)): `Papers.arxiv_2212_01788.IsCyclicRowDecreasing`,
    `Papers.arxiv_2212_01788.isCyclicRowDecreasing_iff_step_le`.
  - : `Papers.arxiv_2212_01788.cyclicGapMatrix`,
    `Papers.arxiv_2212_01788.cyclicGapDigraph`,
    `Papers.arxiv_2212_01788.cyclicGapMatrix_eq_one_iff`,
    `Papers.arxiv_2212_01788.cyclicGapMatrix_eq_one_iff_sub_one`,
    `Papers.arxiv_2212_01788.IsCyclicRowDecreasing.cyclicGapDigraph_isLoopless`.
  - : `Papers.arxiv_2212_01788.cyclicStepDist`,
    `Papers.arxiv_2212_01788.submatrixOrder`, `Papers.arxiv_2212_01788.subvecOrder`,
    `Papers.arxiv_2212_01788.IsSemiPositive`,
    `Papers.arxiv_2212_01788.isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive`.
  - Section 2.3 (lines 739--743):
    `Papers.arxiv_2212_01788.closedSCC_submatrixOrder_isStronglyConnected`.
  - Section 2.4 & Appendix (lines 862--867, 1273--1278):
    `Papers.arxiv_2212_01788.cyclicGapDigraph_convex_combo`,
    `Papers.arxiv_2212_01788.cyclicGapDigraph_one_adj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01788

open Matrix

/-! ### 1. Cyclic step distance on `Fin n` -/

section CyclicStepDist

/-- The forward cyclic step distance $d(i, j)$ from `i` to `j` in `Fin n`, defined as
`(j - i).val`. -/
def cyclicStepDist {n : ℕ} (i j : Fin n) : ℕ := (j - i).val

/-- Definitional expansion of `cyclicStepDist`. -/
theorem cyclicStepDist_def {n : ℕ} (i j : Fin n) : cyclicStepDist i j = (j - i).val := rfl

/-- The cyclic step distance from any index `i : Fin n` to itself is `0`. -/
@[simp, grind =]
theorem cyclicStepDist_self {n : ℕ} (i : Fin n) : cyclicStepDist i i = 0 := by
  have : NeZero n := ⟨i.pos.ne'⟩
  simp [cyclicStepDist_def]

/-- The cyclic step distance between any two indices in `Fin n` is strictly less than `n`. -/
theorem cyclicStepDist_lt {n : ℕ} (i j : Fin n) : cyclicStepDist i j < n :=
  (j - i).isLt

/-- The cyclic step distance from `i` to `j` vanishes if and only if `i = j`. -/
@[simp]
theorem cyclicStepDist_eq_zero_iff {n : ℕ} (i j : Fin n) : cyclicStepDist i j = 0 ↔ i = j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  simp [cyclicStepDist_def, Fin.ext_iff, sub_eq_zero, eq_comm]

/-- Stepping forward by `k : Fin n` from `i` has cyclic step distance `k.val`. -/
theorem cyclicStepDist_add_right {n : ℕ} (i k : Fin n) : cyclicStepDist i (i + k) = k.val := by
  have : NeZero n := ⟨i.pos.ne'⟩
  simp [cyclicStepDist_def, add_sub_cancel_left]

/-- In `Fin n` with `2 ≤ n`, stepping forward by `finRotate n` has cyclic step distance `1`. -/
theorem cyclicStepDist_finRotate {n : ℕ} (i : Fin n) (hn : 2 ≤ n) :
    cyclicStepDist i (finRotate n i) = 1 := by
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [finRotate_apply, cyclicStepDist_add_right, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- In `Fin n` with `2 ≤ n`, stepping forward by `1` from `i` has cyclic step distance `1`. -/
theorem cyclicStepDist_succ {n : ℕ} [NeZero n] (i : Fin n) (hn : 2 ≤ n) :
    cyclicStepDist i (i + 1) = 1 := by
  rw [← finRotate_apply i]
  exact cyclicStepDist_finRotate i hn

/-- If `i ≠ j` in `Fin n`, stepping to `(finRotate n).symm j` precedes `j` by `1` step. -/
theorem cyclicStepDist_finRotate_symm_add_one {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    cyclicStepDist i ((finRotate n).symm j) + 1 = cyclicStepDist i j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hn : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hsub : Subsingleton (Fin n) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact h (Subsingleton.elim i j)
  have hpos : 0 < (j - i).val := Nat.pos_of_ne_zero fun hz ↦
    h ((cyclicStepDist_eq_zero_iff i j).mp hz)
  have hrot : (finRotate n).symm j = j - 1 := finRotate_symm_apply j
  have hsub : j - 1 - i = (j - i) - 1 := sub_right_comm j 1 i
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hval : ((j - i) - (1 : Fin n)).val = (j - i).val - 1 := by
    rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_iff_val_le_val, h1]; exact hpos), h1]
  rw [hrot, cyclicStepDist_def, cyclicStepDist_def, hsub, hval]
  omega

/-- If `i ≠ j` in `Fin n`, then stepping to `j - 1` precedes `j` by exactly `1` cyclic step. -/
theorem cyclicStepDist_sub_one_add_one {n : ℕ} [NeZero n] {i j : Fin n} (h : i ≠ j) :
    cyclicStepDist i (j - 1) + 1 = cyclicStepDist i j := by
  rw [← finRotate_symm_apply j]
  exact cyclicStepDist_finRotate_symm_add_one h

/-- Cyclic step distance is additive along intermediate indices whose distance to `j` does not
exceed `cyclicStepDist i j`. -/
theorem cyclicStepDist_add_eq_of_le {n : ℕ} (i j k : Fin n)
    (h : cyclicStepDist k j ≤ cyclicStepDist i j) :
    cyclicStepDist i k + cyclicStepDist k j = cyclicStepDist i j := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have hsum : (k - i) + (j - k) = j - i := by abel
  have hmod : ((k - i).val + (j - k).val) % n = (j - i).val := by
    rw [← Fin.val_add, hsum]
  have hlt1 : (k - i).val < n := (k - i).isLt
  have hlt2 : (j - k).val < n := (j - k).isLt
  rcases Nat.lt_or_ge ((k - i).val + (j - k).val) n with hlt | hge
  · rw [cyclicStepDist_def, cyclicStepDist_def, cyclicStepDist_def, ← hmod,
      Nat.mod_eq_of_lt hlt]
  · have hlt_sub : (k - i).val + (j - k).val - n < n := by omega
    have hdecomp : (k - i).val + (j - k).val = n + ((k - i).val + (j - k).val - n) := by omega
    have hmod' : ((k - i).val + (j - k).val) % n = (k - i).val + (j - k).val - n := by
      conv_lhs => rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub]
    exfalso
    rw [cyclicStepDist_def, cyclicStepDist_def] at h
    omega

/-- Complementary cyclic step distances between distinct `i ≠ j` in `Fin n` sum to `n`. -/
theorem cyclicStepDist_add_symm {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    cyclicStepDist i j + cyclicStepDist j i = n := by
  have hsum : (j - i) + (i - j) = 0 := by abel
  have hmod : ((j - i).val + (i - j).val) % n = 0 := by
    have hval := congrArg Fin.val hsum
    rwa [Fin.val_add, Fin.val_zero] at hval
  have hpos1 : 0 < (j - i).val := Nat.pos_of_ne_zero fun h ↦
    hij ((cyclicStepDist_eq_zero_iff i j).mp h)
  have hpos2 : 0 < (i - j).val := Nat.pos_of_ne_zero fun h ↦
    hij.symm ((cyclicStepDist_eq_zero_iff j i).mp h)
  have hlt1 : (j - i).val < n := (j - i).isLt
  have hlt2 : (i - j).val < n := (i - j).isLt
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hq1 : q = 1 := by nlinarith
  rw [cyclicStepDist_def, cyclicStepDist_def, hq, hq1, mul_one]

/-- Cyclic step distance from a fixed starting index `i` is injective in the target index. -/
@[simp]
theorem cyclicStepDist_inj_right {n : ℕ} {i j k : Fin n} :
    cyclicStepDist i j = cyclicStepDist i k ↔ j = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have : NeZero n := ⟨i.pos.ne'⟩
  calc j = (j - i) + i := (sub_add_cancel j i).symm
    _ = (k - i) + i := by rw [Fin.ext h]
    _ = k := sub_add_cancel k i

private lemma cyclicStepDist_le_iff_cases {n : ℕ} (i j k : Fin n) :
    cyclicStepDist i j ≤ cyclicStepDist i k ↔
      (i ≤ j ∧ i ≤ k ∧ j ≤ k) ∨ (i ≤ j ∧ k < i) ∨ (j < i ∧ k < i ∧ j ≤ k) := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have h_le : ∀ {a b : Fin n}, a ≤ b → cyclicStepDist a b = b.val - a.val := fun {a b} hab ↦ by
    rw [cyclicStepDist_def, Fin.coe_sub_iff_le.mpr hab]
  have h_lt : ∀ {a b : Fin n}, b < a → cyclicStepDist a b = n - a.val + b.val :=
    fun {a b} hba ↦ by
      rw [cyclicStepDist_def, Fin.coe_sub_iff_lt.mpr hba]; omega
  by_cases hij : i ≤ j <;> by_cases hik : i ≤ k
  · have hij' : i.val ≤ j.val := hij
    have hik' : i.val ≤ k.val := hik
    simp only [h_le hij, h_le hik, hij, hik, not_lt_of_ge hik, not_lt_of_ge hij,
      Fin.le_def, true_and, and_false, false_and, or_false]
    omega
  · have hki : k < i := lt_of_not_ge hik
    have hij' : i.val ≤ j.val := hij
    have hki' : k.val < i.val := hki
    simp only [h_le hij, h_lt hki, hij, hki, not_le_of_gt hki, not_lt_of_ge hij,
      and_true, and_false, false_and, false_or, or_false, iff_true]
    omega
  · have hji : j < i := lt_of_not_ge hij
    have hji' : j.val < i.val := hji
    have hik' : i.val ≤ k.val := hik
    simp only [h_lt hji, h_le hik, hij, hik, hji, not_lt_of_ge hik,
      true_and, false_and, or_self, iff_false, not_le]
    omega
  · have hji : j < i := lt_of_not_ge hij
    have hki : k < i := lt_of_not_ge hik
    have hji' : j.val < i.val := hji
    have hki' : k.val < i.val := hki
    simp only [h_lt hji, h_lt hki, hij, hik, hji, hki, Fin.le_def,
      false_and, true_and, false_or]
    omega

/-- Strictly monotone maps between finite ordinals preserve and reflect cyclic step order. -/
theorem cyclicStepDist_submatrix_le_iff {m n : ℕ} {e : Fin m → Fin n} (he : StrictMono e)
    (i j k : Fin m) :
    cyclicStepDist (e i) (e j) ≤ cyclicStepDist (e i) (e k) ↔
      cyclicStepDist i j ≤ cyclicStepDist i k := by
  simp only [cyclicStepDist_le_iff_cases, he.le_iff_le, he.lt_iff_lt]

/-- Strictly monotone maps between finite ordinals preserve and reflect strict cyclic step order.
-/
theorem cyclicStepDist_submatrix_lt_iff {m n : ℕ} {e : Fin m → Fin n} (he : StrictMono e)
    (i j k : Fin m) :
    cyclicStepDist (e i) (e j) < cyclicStepDist (e i) (e k) ↔
      cyclicStepDist i j < cyclicStepDist i k := by
  simp only [lt_iff_not_ge, cyclicStepDist_submatrix_le_iff he]

end CyclicStepDist

/-! ### 2. Ordered principal submatrices and subvectors -/

section SubmatrixOrder

/-- The ordered principal submatrix `[A]_{ss}` obtained by restricting rows and columns to
`s : Finset (Fin n)` via `Finset.orderEmbOfFin`. -/
def submatrixOrder {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) : Matrix (Fin s.card) (Fin s.card) R :=
  A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)

/-- Definitional expansion of `submatrixOrder`. -/
theorem submatrixOrder_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) :
    submatrixOrder A s = A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) := rfl

/-- Entrywise evaluation of `submatrixOrder`. -/
@[simp, grind =]
theorem submatrixOrder_apply {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) (i j : Fin s.card) :
    submatrixOrder A s i j = A (s.orderEmbOfFin rfl i) (s.orderEmbOfFin rfl j) := rfl

/-- The ordered subvector `[x]_s` obtained by restricting `x : Fin n → R` to `s : Finset (Fin n)`
via `Finset.orderEmbOfFin`. -/
def subvecOrder {n : ℕ} {R : Type*} (x : Fin n → R) (s : Finset (Fin n)) : Fin s.card → R :=
  x ∘ s.orderEmbOfFin rfl

/-- Definitional expansion of `subvecOrder`. -/
theorem subvecOrder_def {n : ℕ} {R : Type*} (x : Fin n → R) (s : Finset (Fin n)) :
    subvecOrder x s = x ∘ s.orderEmbOfFin rfl := rfl

/-- Coordinatewise evaluation of `subvecOrder`. -/
@[simp, grind =]
theorem subvecOrder_apply {n : ℕ} {R : Type*} (x : Fin n → R) (s : Finset (Fin n))
    (i : Fin s.card) : subvecOrder x s i = x (s.orderEmbOfFin rfl i) := rfl

/-- Restricting a constant vector yields a constant vector on the subset indices. -/
@[simp]
theorem subvecOrder_const {n : ℕ} {R : Type*} (c : R) (s : Finset (Fin n)) :
    subvecOrder (fun _ : Fin n ↦ c) s = fun _ ↦ c := rfl

/-- Transposition commutes with `submatrixOrder`. -/
@[simp]
theorem submatrixOrder_transpose {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) : submatrixOrder Aᵀ s = (submatrixOrder A s)ᵀ := rfl

/-- Addition commutes with `submatrixOrder`. -/
@[simp]
theorem submatrixOrder_add {n : ℕ} {R : Type*} [Add R] (A B : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) :
    submatrixOrder (A + B) s = submatrixOrder A s + submatrixOrder B s := rfl

/-- Negation commutes with `submatrixOrder`. -/
@[simp]
theorem submatrixOrder_neg {n : ℕ} {R : Type*} [Neg R] (A : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) : submatrixOrder (-A) s = -(submatrixOrder A s) := rfl

/-- Scalar multiplication commutes with `submatrixOrder`. -/
@[simp]
theorem submatrixOrder_smul {n : ℕ} {α R : Type*} [SMul α R] (c : α)
    (A : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    submatrixOrder (c • A) s = c • submatrixOrder A s := rfl

/-- The determinant of `submatrixOrder A s` equals `A.principalMinor s`. -/
theorem det_submatrixOrder_eq_principalMinor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    (submatrixOrder A s).det = A.principalMinor s := by
  let emb : Fin s.card ↪ Fin n := (s.orderEmbOfFin rfl).toEmbedding
  rw [submatrixOrder_def, ← principalMinor_univ]
  change (A.submatrix emb emb).principalMinor Finset.univ = A.principalMinor s
  rw [principalMinor_submatrix A emb Finset.univ, Finset.map_orderEmbOfFin_univ]

/-- Restricting a vector `x` supported on `s` commutes with multiplying by `submatrixOrder A s`. -/
theorem mulVec_submatrixOrder_subvecOrder {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) {x : Fin n → R}
    (hx : ∀ i ∉ s, x i = 0) :
    submatrixOrder A s *ᵥ subvecOrder x s = subvecOrder (A *ᵥ x) s := by
  ext i
  simp only [mulVec, dotProduct, submatrixOrder_apply, subvecOrder_apply]
  let e : Fin s.card ↪ Fin n := (s.orderEmbOfFin rfl).toEmbedding
  change (∑ j : Fin s.card, A (e i) (e j) * x (e j)) = ∑ k : Fin n, A (e i) k * x k
  rw [← Finset.sum_map (Finset.univ : Finset (Fin s.card)) e (fun k ↦ A (e i) k * x k),
    show Finset.univ.map e = s from Finset.map_orderEmbOfFin_univ s rfl]
  exact Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [hx k hk]

/-- Restricting a vector `x` supported on `s` commutes with multiplying by
`(submatrixOrder A s)ᵀ`. -/
theorem transpose_mulVec_submatrixOrder_subvecOrder {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) {x : Fin n → R}
    (hx : ∀ i ∉ s, x i = 0) :
    (submatrixOrder A s)ᵀ *ᵥ subvecOrder x s = subvecOrder (Aᵀ *ᵥ x) s := by
  rw [← submatrixOrder_transpose]
  exact mulVec_submatrixOrder_subvecOrder Aᵀ s hx

end SubmatrixOrder

/-! ### 3. Cyclic row-decreasing condition `(C1)` and strict `(C1)` -/

section CyclicRowDecreasing

/-- A finite square matrix `A : Matrix (Fin n) (Fin n) R` satisfies the **cyclic row-decreasing
condition `(C1)`** if every row weakly decreases in the forward cyclic order starting from the
diagonal: `cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j`. -/
def IsCyclicRowDecreasing {n : ℕ} {R : Type*} [LE R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j

/-- Definitional expansion of `IsCyclicRowDecreasing`. -/
theorem isCyclicRowDecreasing_def {n : ℕ} {R : Type*} [LE R] (A : Matrix (Fin n) (Fin n) R) :
    IsCyclicRowDecreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j := Iff.rfl

/-- Characterization of `IsCyclicRowDecreasing`. -/
@[grind =]
theorem isCyclicRowDecreasing_iff {n : ℕ} {R : Type*} [LE R] {A : Matrix (Fin n) (Fin n) R} :
    IsCyclicRowDecreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j ≤ cyclicStepDist i k → A i k ≤ A i j := Iff.rfl

/-- A finite square matrix `A : Matrix (Fin n) (Fin n) R` satisfies the **strict cyclic
row-decreasing condition** if every row strictly decreases in the forward cyclic order starting
from the diagonal: `cyclicStepDist i j < cyclicStepDist i k → A i k < A i j`. -/
def IsStrictlyCyclicRowDecreasing {n : ℕ} {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k : Fin n, cyclicStepDist i j < cyclicStepDist i k → A i k < A i j

/-- Definitional expansion of `IsStrictlyCyclicRowDecreasing`. -/
theorem isStrictlyCyclicRowDecreasing_def {n : ℕ} {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) :
    IsStrictlyCyclicRowDecreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j < cyclicStepDist i k → A i k < A i j := Iff.rfl

/-- Characterization of `IsStrictlyCyclicRowDecreasing`. -/
@[grind =]
theorem isStrictlyCyclicRowDecreasing_iff {n : ℕ} {R : Type*} [LT R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsStrictlyCyclicRowDecreasing A ↔
      ∀ i j k : Fin n, cyclicStepDist i j < cyclicStepDist i k → A i k < A i j := Iff.rfl

/-- Every strictly cyclic row-decreasing matrix over a preorder satisfies `(C1)`. -/
theorem IsStrictlyCyclicRowDecreasing.isCyclicRowDecreasing {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStrictlyCyclicRowDecreasing A) :
    IsCyclicRowDecreasing A := by
  intro i j k hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [cyclicStepDist_inj_right.mp heq]
  · exact (h i j k hlt).le

/-- Ordered principal submatrices inherit `IsCyclicRowDecreasing`. -/
theorem IsCyclicRowDecreasing.submatrixOrder {n : ℕ} {R : Type*} [LE R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsCyclicRowDecreasing A) (s : Finset (Fin n)) :
    IsCyclicRowDecreasing (submatrixOrder A s) := fun i j k hle ↦
  h _ _ _ ((cyclicStepDist_submatrix_le_iff (s.orderEmbOfFin rfl).strictMono i j k).mpr hle)

/-- Ordered principal submatrices inherit `IsStrictlyCyclicRowDecreasing`. -/
theorem IsStrictlyCyclicRowDecreasing.submatrixOrder {n : ℕ} {R : Type*} [LT R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStrictlyCyclicRowDecreasing A) (s : Finset (Fin n)) :
    IsStrictlyCyclicRowDecreasing (submatrixOrder A s) := fun i j k hlt ↦
  h _ _ _ ((cyclicStepDist_submatrix_lt_iff (s.orderEmbOfFin rfl).strictMono i j k).mpr hlt)

/-- Adding a row-constant matrix preserves `IsCyclicRowDecreasing`. -/
theorem IsCyclicRowDecreasing.add_rowConst {n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    [AddLeftMono R] {A : Matrix (Fin n) (Fin n) R} (h : IsCyclicRowDecreasing A) (c : Fin n → R) :
    IsCyclicRowDecreasing (A + Matrix.of fun i _ ↦ c i) := fun i j k hle ↦ by
  simpa [add_comm] using add_le_add_left (h i j k hle) (c i)

/-- Nonnegative scalar multiplication preserves `IsCyclicRowDecreasing` over `ℝ`. -/
theorem IsCyclicRowDecreasing.smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsCyclicRowDecreasing A) {c : ℝ} (hc : 0 ≤ c) : IsCyclicRowDecreasing (c • A) :=
  fun i j k hle ↦ mul_le_mul_of_nonneg_left (h i j k hle) hc

/-- Addition preserves `IsCyclicRowDecreasing`. -/
theorem IsCyclicRowDecreasing.add {n : ℕ} {R : Type*} [Add R] [Preorder R] [AddLeftMono R]
    [AddRightMono R] {A B : Matrix (Fin n) (Fin n) R} (hA : IsCyclicRowDecreasing A)
    (hB : IsCyclicRowDecreasing B) : IsCyclicRowDecreasing (A + B) :=
  fun i j k hle ↦ add_le_add (hA i j k hle) (hB i j k hle)

/-- The identity matrix over `ℝ` satisfies `IsCyclicRowDecreasing`. -/
theorem isCyclicRowDecreasing_one {n : ℕ} :
    IsCyclicRowDecreasing (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j k hle
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik; simp
    · simp [one_apply_ne hik]
  · have hpos : 0 < cyclicStepDist i k := by
      have h0 : 0 < cyclicStepDist i j := Nat.pos_of_ne_zero fun hz ↦
        hij ((cyclicStepDist_eq_zero_iff i j).mp hz)
      exact h0.trans_le hle
    have hik : i ≠ k := fun h ↦ hpos.ne' (h ▸ cyclicStepDist_self i)
    simp [one_apply_ne hij, one_apply_ne hik]

/-- A matrix over a preorder satisfies `(C1)` if and only if each entry away from the diagonal
is at most the preceding entry `(finRotate n).symm j` in the same row. -/
theorem isCyclicRowDecreasing_iff_finRotate_symm_le {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsCyclicRowDecreasing A ↔ ∀ i j : Fin n, j ≠ i → A i j ≤ A i ((finRotate n).symm j) := by
  constructor
  · intro h i j hji
    refine h i ((finRotate n).symm j) j ?_
    rw [← cyclicStepDist_finRotate_symm_add_one hji.symm]
    exact Nat.le_succ _
  · intro h i j k hle
    have haux : ∀ d : ℕ, ∀ k' : Fin n, cyclicStepDist i k' - cyclicStepDist i j = d →
        cyclicStepDist i j ≤ cyclicStepDist i k' → A i k' ≤ A i j := by
      intro d
      induction d with
      | zero =>
        intro k' hd hle'
        have heq : cyclicStepDist i j = cyclicStepDist i k' := by omega
        rw [cyclicStepDist_inj_right.mp heq]
      | succ d ih =>
        intro k' hd hle'
        have hlt : cyclicStepDist i j < cyclicStepDist i k' := by omega
        have hik' : k' ≠ i := fun h0 ↦ by
          rw [h0, cyclicStepDist_self] at hlt
          exact Nat.not_lt_zero _ hlt
        have hstep := cyclicStepDist_finRotate_symm_add_one hik'.symm
        have h1 : A i k' ≤ A i ((finRotate n).symm k') := h i k' hik'
        have h2 : A i ((finRotate n).symm k') ≤ A i j :=
          ih ((finRotate n).symm k') (by omega) (by omega)
        exact h1.trans h2
    exact haux (cyclicStepDist i k - cyclicStepDist i j) k rfl hle

/-- A matrix over a preorder satisfies `(C1)` if and only if each entry away from the diagonal
is at most the preceding entry `A i (j - 1)` in the same row. -/
theorem isCyclicRowDecreasing_iff_step_le {n : ℕ} [NeZero n] {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsCyclicRowDecreasing A ↔ ∀ i j : Fin n, j ≠ i → A i j ≤ A i (j - 1) := by
  simpa only [finRotate_symm_apply] using
    (isCyclicRowDecreasing_iff_finRotate_symm_le (A := A))

end CyclicRowDecreasing

/-! ### 4. Gap matrix, gap digraph, and closed-SCC induced strong connectivity -/

section GapMatrixAndDigraph

/-- The 0-1 gap matrix $K$ of `A : Matrix (Fin n) (Fin n) R`, with entry `1` at `(i, j)`
whenever `A i j < A i ((finRotate n).symm j)` and `0` otherwise. -/
noncomputable def cyclicGapMatrix {n : ℕ} {R : Type*} [LT R] [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := by
  classical exact Matrix.of fun i j ↦ if A i j < A i ((finRotate n).symm j) then 1 else 0

/-- Definitional expansion of `cyclicGapMatrix`. -/
theorem cyclicGapMatrix_def {n : ℕ} {R : Type*} [LT R] [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) :
    cyclicGapMatrix A = by
      classical exact Matrix.of fun i j ↦ if A i j < A i ((finRotate n).symm j) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `cyclicGapMatrix`. -/
@[simp, grind =]
theorem cyclicGapMatrix_apply {n : ℕ} {R : Type*} [LT R] [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cyclicGapMatrix A i j =
      (by classical exact if A i j < A i ((finRotate n).symm j) then 1 else 0) := rfl

/-- Entry `(i, j)` of `cyclicGapMatrix A` equals `1` if and only if
`A i j < A i ((finRotate n).symm j)`. -/
theorem cyclicGapMatrix_eq_one_iff {n : ℕ} {R : Type*} [LT R] [Zero R] [One R] [NeZero (1 : R)]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cyclicGapMatrix A i j = 1 ↔ A i j < A i ((finRotate n).symm j) := by
  classical
  rw [cyclicGapMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (NeZero.ne 1).symm h

/-- When `n` is nonzero, entry `(i, j)` of `cyclicGapMatrix A` equals `1` if and only if
`A i j < A i (j - 1)`. -/
theorem cyclicGapMatrix_eq_one_iff_sub_one {n : ℕ} [NeZero n] {R : Type*} [LT R] [Zero R] [One R]
    [NeZero (1 : R)] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    cyclicGapMatrix A i j = 1 ↔ A i j < A i (j - 1) := by
  simpa only [finRotate_symm_apply] using cyclicGapMatrix_eq_one_iff A i j

/-- The directed gap graph $\mathscr{G}(A)$ on `Fin n`, having a directed edge `i → j` iff
`A i j < A i ((finRotate n).symm j)`. -/
def cyclicGapDigraph {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) :
    Digraph (Fin n) where
  Adj i j := A i j < A i ((finRotate n).symm j)

/-- Definitional expansion of `cyclicGapDigraph`. -/
theorem cyclicGapDigraph_def {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R) :
    cyclicGapDigraph A = ⟨fun i j ↦ A i j < A i ((finRotate n).symm j)⟩ := rfl

/-- Adjacency characterization of `cyclicGapDigraph`. -/
@[simp, grind =]
theorem cyclicGapDigraph_adj {n : ℕ} {R : Type*} [LT R] (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : (cyclicGapDigraph A).Adj i j ↔ A i j < A i ((finRotate n).symm j) := Iff.rfl

/-- When `n` is nonzero, `(cyclicGapDigraph A).Adj i j` holds iff `A i j < A i (j - 1)`. -/
theorem cyclicGapDigraph_adj_sub_one {n : ℕ} [NeZero n] {R : Type*} [LT R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (cyclicGapDigraph A).Adj i j ↔ A i j < A i (j - 1) := by
  simpa only [finRotate_symm_apply] using cyclicGapDigraph_adj A i j

/-- Adjacency in `cyclicGapDigraph A` corresponds to `1`-entries in `cyclicGapMatrix A`. -/
theorem cyclicGapDigraph_adj_iff_cyclicGapMatrix_eq_one {n : ℕ} {R : Type*} [LT R] [Zero R] [One R]
    [NeZero (1 : R)] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (cyclicGapDigraph A).Adj i j ↔ cyclicGapMatrix A i j = 1 :=
  (cyclicGapDigraph_adj A i j).trans (cyclicGapMatrix_eq_one_iff A i j).symm

/-- If `A` satisfies `(C1)` over a preorder, its gap digraph $\mathscr{G}(A)$ is loopless. -/
theorem IsCyclicRowDecreasing.cyclicGapDigraph_isLoopless {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsCyclicRowDecreasing A) :
    (cyclicGapDigraph A).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro i
  have : NeZero n := ⟨i.pos.ne'⟩
  rw [cyclicGapDigraph_adj, finRotate_symm_apply]
  exact not_lt_of_ge (h i i (i - 1) (by simp))

/-- Adding a row-constant matrix leaves the gap digraph $\mathscr{G}(A)$ unchanged. -/
theorem cyclicGapDigraph_add_rowConst {n : ℕ} {R : Type*} [AddCommGroup R] [LT R]
    [AddLeftStrictMono R] (A : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    cyclicGapDigraph (A + Matrix.of fun i _ ↦ c i) = cyclicGapDigraph A := by
  ext i j
  simp only [cyclicGapDigraph_adj]
  constructor
  · intro h
    have h' : c i + A i j < c i + A i ((finRotate n).symm j) := by simpa [add_comm] using h
    simpa [neg_add_cancel_left] using add_lt_add_left h' (-c i)
  · intro h
    simpa [add_comm] using add_lt_add_left h (c i)

/-- For matrices `A, B` satisfying `(C1)` and `t ∈ (0, 1)`, the gap digraph of `(1 - t) • A + t • B`
is the join `cyclicGapDigraph A ⊔ cyclicGapDigraph B`. -/
theorem cyclicGapDigraph_convex_combo {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hB : IsCyclicRowDecreasing B) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) :
    cyclicGapDigraph ((1 - t) • A + t • B) = cyclicGapDigraph A ⊔ cyclicGapDigraph B := by
  ext i j
  have : NeZero n := ⟨i.pos.ne'⟩
  simp only [cyclicGapDigraph_adj_sub_one, Digraph.sup_adj]
  have hL : ∀ k, ((1 - t) • A + t • B) i k = (1 - t) * A i k + t * B i k := fun _ ↦ rfl
  rw [hL j, hL (j - 1)]
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  by_cases hji : j = i
  · rw [hji]
    have hA0 : A i (i - 1) ≤ A i i := hA i i (i - 1) (by simp)
    have hB0 : B i (i - 1) ≤ B i i := hB i i (i - 1) (by simp)
    have hL0 : (1 - t) * A i (i - 1) + t * B i (i - 1) ≤ (1 - t) * A i i + t * B i i := by
      nlinarith [mul_le_mul_of_nonneg_left hA0 ht1'.le, mul_le_mul_of_nonneg_left hB0 ht0.le]
    simp only [not_lt_of_ge hA0, not_lt_of_ge hB0, not_lt_of_ge hL0, or_self]
  · have hAle : A i j ≤ A i (j - 1) := isCyclicRowDecreasing_iff_step_le.mp hA i j hji
    have hBle : B i j ≤ B i (j - 1) := isCyclicRowDecreasing_iff_step_le.mp hB i j hji
    constructor
    · intro hlt
      by_contra hno
      push Not at hno
      nlinarith [mul_le_mul_of_nonneg_left hno.1 ht1'.le, mul_le_mul_of_nonneg_left hno.2 ht0.le]
    · rintro (h1 | h2)
      · nlinarith [mul_lt_mul_of_pos_left h1 ht1', mul_le_mul_of_nonneg_left hBle ht0.le]
      · nlinarith [mul_le_mul_of_nonneg_left hAle ht1'.le, mul_lt_mul_of_pos_left h2 ht0]

/-- For `2 ≤ n`, the gap digraph of the `n × n` identity matrix has edges `i → finRotate n i`. -/
theorem cyclicGapDigraph_one_adj_finRotate {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (cyclicGapDigraph (1 : Matrix (Fin n) (Fin n) ℝ)).Adj i j ↔ j = finRotate n i := by
  have : NeZero n := ⟨i.pos.ne'⟩
  have h1ne0 : (1 : Fin n) ≠ 0 := by
    intro h0
    have hval := congrArg Fin.val h0
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  rw [cyclicGapDigraph_adj_sub_one, finRotate_apply]
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ i + 1 := fun h ↦
      h1ne0 ((add_left_cancel (a := i) (b := 0) (c := 1) (by simpa using h)).symm)
    have hne' : i ≠ i - 1 := fun h ↦ hne (eq_add_of_sub_eq h.symm)
    simp [one_apply_ne hne', hne]
  · by_cases hstep : j = i + 1
    · subst hstep
      have hij' : i ≠ i + 1 := hij
      rw [add_sub_cancel_right]
      simp [one_apply_ne hij']
    · have hij' : i ≠ j - 1 := fun h ↦ hstep (eq_add_of_sub_eq h.symm)
      simp [one_apply_ne hij, one_apply_ne hij', hstep]

/-- For `2 ≤ n`, the gap digraph of the `n × n` identity matrix is the forward cyclic shift
`j = i + 1`. -/
theorem cyclicGapDigraph_one_adj {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (cyclicGapDigraph (1 : Matrix (Fin n) (Fin n) ℝ)).Adj i j ↔ j = i + 1 := by
  simpa only [finRotate_apply] using cyclicGapDigraph_one_adj_finRotate hn i j

section StepConstancy

open Fin.NatCast

private lemma le_and_le_of_not_adj_step {n : ℕ} [NeZero n] {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicRowDecreasing A) (j a : Fin n) (s : ℕ)
    (hs : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      a + (t : Fin n) ≠ j ∧ ¬ (cyclicGapDigraph A).Adj j (a + (t : Fin n))) :
    A j (a + (s : Fin n)) ≤ A j a ∧ A j a ≤ A j (a + (s : Fin n)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t ht1 hts ↦ hs t ht1 (Nat.le_succ_of_le hts)
    obtain ⟨hne, hnadj⟩ := hs (s + 1) (Nat.succ_pos s) le_rfl
    have hpred : a + ((s + 1 : ℕ) : Fin n) - 1 = a + (s : Fin n) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
    have hle1 : A j (a + ((s + 1 : ℕ) : Fin n)) ≤ A j (a + (s : Fin n)) := by
      have hsub := isCyclicRowDecreasing_iff_step_le.mp hA j (a + ((s + 1 : ℕ) : Fin n)) hne
      rwa [hpred] at hsub
    have hle2 : A j (a + (s : Fin n)) ≤ A j (a + ((s + 1 : ℕ) : Fin n)) := by
      rw [cyclicGapDigraph_adj_sub_one, hpred, lt_iff_le_not_ge] at hnadj
      by_contra hnot
      exact hnadj ⟨hle1, hnot⟩
    exact ⟨hle1.trans ih1, ih2.trans hle2⟩

/-- Along any gap-free cyclic run avoiding the row index `j`, the entries of row `j` are constant.
-/
theorem eq_of_not_adj_step {n : ℕ} [NeZero n] {R : Type*} [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicRowDecreasing A) (j a : Fin n) (s : ℕ)
    (hs : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      a + (t : Fin n) ≠ j ∧ ¬ (cyclicGapDigraph A).Adj j (a + (t : Fin n))) :
    A j (a + (s : Fin n)) = A j a :=
  let ⟨h1, h2⟩ := le_and_le_of_not_adj_step hA j a s hs
  le_antisymm h1 h2

/-- If `C` is a closed (sink) SCC of $\mathscr{G}(A)$, then the gap digraph of the ordered
principal submatrix $[A]_{CC}$ is strongly connected. -/
theorem closedSCC_submatrixOrder_isStronglyConnected {n : ℕ} {R : Type*} [Preorder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsCyclicRowDecreasing A)
    (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink) :
    (cyclicGapDigraph (submatrixOrder A C.finset)).IsStronglyConnected := by
  have hpos : 0 < C.finset.card := C.card_finset_pos
  rcases Nat.lt_or_ge C.finset.card 2 with hcard1 | hcard2
  · have : Subsingleton (Fin C.finset.card) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact Digraph.isStronglyConnected_of_subsingleton _
  · let e := C.finset.orderEmbOfFin rfl
    let φ : ↥C.carrier ≃ Fin C.finset.card :=
      (Equiv.subtypeEquivRight fun v ↦ by
        rw [Digraph.SCC.mem_carrier, Digraph.SCC.mem_finset]).symm.trans
        (C.finset.orderIsoOfFin rfl).symm.toEquiv
    have hφ : ∀ u : Fin C.finset.card, (φ.symm u : Fin n) = e u := fun u ↦ by
      simp [φ, e]
    have hsub : (((cyclicGapDigraph A).induce C.carrier).mapEquiv φ) ≤
        cyclicGapDigraph (submatrixOrder A C.finset) := by
      intro u v huv
      have hcard_nz : NeZero C.finset.card := ⟨by omega⟩
      rw [Digraph.mapEquiv_adj, Digraph.induce_adj, hφ u, hφ v] at huv
      let j := e u
      let a := e (v - 1)
      let i := e v
      have hn : NeZero n := ⟨i.pos.ne'⟩
      rw [cyclicGapDigraph_adj_sub_one] at huv
      rw [cyclicGapDigraph_adj_sub_one, submatrixOrder_apply, submatrixOrder_apply]
      have hjC : j ∈ C.carrier := by
        rw [Digraph.SCC.mem_carrier, ← Digraph.SCC.mem_finset]; simp [j, e]
      have hai : a ≠ i := by
        intro heq
        have hv1 : v - 1 = v := e.injective heq
        have h10 : (1 : Fin C.finset.card) = 0 := by
          have hv_add : (v - 1) + 1 = v + 1 := congrArg (· + 1) hv1
          rw [sub_add_cancel] at hv_add
          have hv0 : v + 0 = v + 1 := by simpa using hv_add.symm
          exact (add_left_cancel hv0).symm
        have hval := congrArg Fin.val h10
        rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hcard2] at hval
        omega
      have hd_pos : 0 < cyclicStepDist a i :=
        Nat.pos_of_ne_zero fun hz ↦ hai ((cyclicStepDist_eq_zero_iff a i).mp hz)
      let s : ℕ := cyclicStepDist a i - 1
      have hnot_mem : ∀ t : ℕ, 1 ≤ t → t ≤ s → a + (t : Fin n) ∉ C.carrier := by
        intro t ht1 hts htC
        have ht_lt_d : t < cyclicStepDist a i := by omega
        have ht_lt_n : t < n := ht_lt_d.trans (cyclicStepDist_lt a i)
        have ht_fin : a + (t : Fin n) ∈ (C.finset : Set (Fin n)) := by
          rw [Finset.mem_coe, Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier]
          exact htC
        rw [← Finset.range_orderEmbOfFin C.finset rfl] at ht_fin
        obtain ⟨x, hx⟩ := Set.mem_range.mp ht_fin
        have hd_ax : cyclicStepDist a (e x) = t := by
          rw [hx, cyclicStepDist_add_right, Fin.val_natCast, Nat.mod_eq_of_lt ht_lt_n]
        have hlt_sub : cyclicStepDist (e (v - 1)) (e x) < cyclicStepDist (e (v - 1)) (e v) := by
          change cyclicStepDist a (e x) < cyclicStepDist a i
          omega
        have hpos_sub : 0 < cyclicStepDist (e (v - 1)) (e x) := by
          change 0 < cyclicStepDist a (e x)
          omega
        have hv_lt : cyclicStepDist (v - 1) x < cyclicStepDist (v - 1) v :=
          (cyclicStepDist_submatrix_lt_iff e.strictMono (v - 1) x v).mp hlt_sub
        have hv_pos : 0 < cyclicStepDist (v - 1) x := by
          rw [← cyclicStepDist_self (e (v - 1))] at hpos_sub
          have hv' := (cyclicStepDist_submatrix_lt_iff e.strictMono (v - 1) (v - 1) x).mp hpos_sub
          rwa [cyclicStepDist_self] at hv'
        have hv_one : cyclicStepDist (v - 1) v = 1 := by
          have hsucc := cyclicStepDist_succ (v - 1) hcard2
          rwa [sub_add_cancel] at hsucc
        omega
      have hs_hyp : ∀ t : ℕ, 1 ≤ t → t ≤ s →
          a + (t : Fin n) ≠ j ∧ ¬ (cyclicGapDigraph A).Adj j (a + (t : Fin n)) := by
        intro t ht1 hts
        have hnc := hnot_mem t ht1 hts
        exact ⟨fun heq ↦ hnc (heq ▸ hjC), fun hadj ↦ hnc (hC.mem_carrier_of_adj hjC hadj)⟩
      have ha_s : a + (s : Fin n) = i - 1 := by
        have h_cast_d : ((cyclicStepDist a i : ℕ) : Fin n) = i - a := by
          apply Fin.ext
          rw [Fin.val_natCast, Nat.mod_eq_of_lt (cyclicStepDist_lt a i), cyclicStepDist_def]
        have hs1 : (s : Fin n) + 1 = i - a := by
          rw [← h_cast_d]
          norm_cast
          congr 1
          omega
        calc a + (s : Fin n) = a + ((i - a) - 1) := by rw [← hs1, add_sub_cancel_right]
          _ = (a + (i - a)) - 1 := by abel
          _ = i - 1 := by rw [add_sub_cancel]
      have hle_a : A j (i - 1) ≤ A j a := by
        rw [← ha_s]
        exact (le_and_le_of_not_adj_step hA j a s hs_hyp).1
      exact huv.trans_le hle_a
    have hisc : (((cyclicGapDigraph A).induce C.carrier).mapEquiv φ).IsStronglyConnected :=
      (Digraph.isStronglyConnected_mapEquiv_iff).mpr (Digraph.isStronglyConnected_induce_scc C)
    exact hisc.mono hsub

end StepConstancy

end GapMatrixAndDigraph

/-! ### 5. Semi-positive matrices and Plemmons' Condition K33 -/

section SemiPositive

/-- A finite square matrix `A : Matrix ι ι R` is **semi-positive** if there exists a strictly
positive vector `x` (`∀ i, 0 < x i`) such that `A *ᵥ x` is strictly positive
(`∀ i, 0 < (A *ᵥ x) i`). -/
def IsSemiPositive {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R] [LT R]
    (A : Matrix ι ι R) : Prop :=
  ∃ x : ι → R, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i

/-- Definitional expansion of `IsSemiPositive`. -/
theorem isSemiPositive_def {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R] [LT R]
    (A : Matrix ι ι R) :
    IsSemiPositive A ↔ ∃ x : ι → R, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i := Iff.rfl

/-- Characterization of `IsSemiPositive`. -/
@[grind =]
theorem isSemiPositive_iff {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R] [LT R]
    {A : Matrix ι ι R} :
    IsSemiPositive A ↔ ∃ x : ι → R, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i := Iff.rfl

/-- **Plemmons' Condition K33**: every semi-positive real Z-matrix is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_isSemiPositive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hSP : IsSemiPositive A) :
    A.IsNonsingularMMatrix := by
  obtain ⟨x, hx, hAx⟩ := hSP
  let B : Matrix ι ι ℝ := A * diagonal x
  have hB_off : ∀ i j : ι, j ≠ i → B i j ≤ 0 := fun i j hji ↦ by
    change (A * diagonal x) i j ≤ 0
    rw [mul_diagonal x A]
    exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hji.symm) (hx j).le
  have hB_row : ∀ i : ι, B i i + ∑ j ∈ Finset.univ.erase i, B i j = (A *ᵥ x) i := fun i ↦ by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (A * diagonal x) i j = A i j * x j
    rw [mul_diagonal x A]
  have hB_diag_pos : ∀ i : ι, 0 < B i i := fun i ↦ by
    have hsum_le : ∑ j ∈ Finset.univ.erase i, B i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hB_off i j (Finset.mem_erase.mp hj).1
    linarith [hB_row i, hAx i]
  have hB_dom : B.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    have hsum_off : B.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, B i j := by
      rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (hB_off i j (Finset.mem_erase.mp hj).1)]
    rw [hsum_off, Real.norm_eq_abs, abs_of_pos (hB_diag_pos i)]
    linarith [hB_row i, hAx i]
  have hBP : B.IsPMatrix := isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hB_dom hB_diag_pos
  have hAP : A.IsPMatrix := (isPMatrix_mul_diagonal_iff hx).mp hBP
  exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hAP⟩

end SemiPositive

end Papers.arxiv_2212_01788
