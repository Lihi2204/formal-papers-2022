module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Pieter Jacob Storm, "On the
   class of matrices with rows that weakly decrease cyclicly from the diagonal",
   arXiv:2212.01788 (v2), https://arxiv.org/abs/2212.01788, DOI:
   https://doi.org/10.1016/j.laa.2023.05.013. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01788.SupportAndDecomposition

import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Existence and Uniqueness of Fundamental Solutions

This module formalizes Section 2.3 ("Existence and uniqueness") and the unconditional version of
the fundamental solution decomposition theorem from Wouter Kager and
Pieter Jacob Storm, *On the class of matrices with rows that weakly decrease cyclicly from the
diagonal* (`LinAlg2.tex`, arXiv:2212.01788v2):

1. **Farkas' lemma**: `Papers.arxiv_2212_01788.xor_exists_nonneg_transpose_mulVec_eq_one`
   specializing nonnegative standard-form Farkas duality to `Aᵀ *ᵥ x = fun _ ↦ 1` versus
   `0 ≤ A *ᵥ z` with `∑ i : Fin n, z i < 0`.
2. **Motzkin's summation-by-parts identity and **:
   `Papers.arxiv_2212_01788.mulVec_add_one_eq_sum_diff` expressing `(A *ᵥ y) (r + 1)` by Abel
   summation-by-parts along cyclic column steps, together with sign-certificate and existence
   theorems for matrices satisfying `(C1)` with strictly positive or strictly negative row sums
   (`Ae > 0` or `Ae < 0`).
3. **Closed-SCC fundamental solution existence**: existence of nonnegative or nonpositive
   fundamental solutions for any closed (sink) SCC `C` whose principal submatrix `[A]_{CC}` has
   strictly positive or strictly negative row sums.
4. **Single-class uniqueness and strict sign**: when
   `cyclicGapDigraph A` is strongly connected under `(C1)`, `Aᵀ *ᵥ x = fun _ ↦ 1` has at most one
   solution, and any solution has strictly negative or strictly positive components everywhere.
5. **Closed-SCC uniqueness, sign, and unconditional **: uniqueness and
   uniform sign of fundamental solutions on any closed SCC, unique existence on any fundamental
   closed SCC, and the unconditional decomposition theorem removing the sign assumption from
   `Papers.arxiv_2212_01788.transpose_mulVec_eq_const_iff_fundamental_add_null`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_01788`:

- `xor_exists_nonneg_transpose_mulVec_eq_one`.
- `mulVec_add_one_eq_sum_diff`,
  `exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos`,
  `sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_pos`,
  `exists_nonneg_transpose_mulVec_eq_one`,
  `exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg`,
  `sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_neg`,
  `exists_nonpos_transpose_mulVec_eq_one`.
- `exists_fundamentalSolution_nonneg_of_isSink_rowSum_pos`,
  `exists_fundamentalSolution_nonneg_of_isSink_sum_pos`,
  `exists_fundamentalSolution_nonpos_of_isSink_rowSum_neg`,
  `exists_fundamentalSolution_nonpos_of_isSink_sum_neg`.
- `eq_of_transpose_mulVec_eq_one_of_isStronglyConnected`,
  `forall_neg_or_forall_pos_of_transpose_mulVec_eq_one_of_isStronglyConnected`.
- `IsFundamentalSolution.eq_of_isFundamentalSolution`,
  `IsFundamentalSolution.forall_neg_or_pos`,
  `IsFundamentalSolution.nonpos_or_nonneg`,
  `IsFundamentalClosedSCC.existsUnique_fundamentalSolution`,
  `transpose_mulVec_eq_const_iff_fundamental_add_null_unconditional`.

## Source correspondence

- `LinAlg2.tex`:
  - Section 2.3 (lines 656--665):
    `Papers.arxiv_2212_01788.xor_exists_nonneg_transpose_mulVec_eq_one`.
  -  &  (lines 673--728) and Appendix Eq. (5)
     (lines 1176--1182):
    `Papers.arxiv_2212_01788.mulVec_add_one_eq_sum_diff`,
    `Papers.arxiv_2212_01788.exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos`,
    `Papers.arxiv_2212_01788.sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_pos`,
    `Papers.arxiv_2212_01788.exists_nonneg_transpose_mulVec_eq_one`,
    `Papers.arxiv_2212_01788.exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg`,
    `Papers.arxiv_2212_01788.sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_neg`,
    `Papers.arxiv_2212_01788.exists_nonpos_transpose_mulVec_eq_one`.
  - Section 2.3 (lines 730--737):
    `Papers.arxiv_2212_01788.exists_fundamentalSolution_nonneg_of_isSink_rowSum_pos`,
    `Papers.arxiv_2212_01788.exists_fundamentalSolution_nonneg_of_isSink_sum_pos`,
    `Papers.arxiv_2212_01788.exists_fundamentalSolution_nonpos_of_isSink_rowSum_neg`,
    `Papers.arxiv_2212_01788.exists_fundamentalSolution_nonpos_of_isSink_sum_neg`.
  -  (lines 748--776):
    `Papers.arxiv_2212_01788.eq_of_transpose_mulVec_eq_one_of_isStronglyConnected` and
    `forall_neg_or_forall_pos_of_transpose_mulVec_eq_one_of_isStronglyConnected`
    (in `namespace Papers.arxiv_2212_01788`).
  - Section 2.3 (lines 739--746) &  (lines 582--641):
    `Papers.arxiv_2212_01788.IsFundamentalSolution.eq_of_isFundamentalSolution`,
    `Papers.arxiv_2212_01788.IsFundamentalSolution.forall_neg_or_pos`,
    `Papers.arxiv_2212_01788.IsFundamentalSolution.nonpos_or_nonneg`,
    `Papers.arxiv_2212_01788.IsFundamentalClosedSCC.existsUnique_fundamentalSolution`,
    `Papers.arxiv_2212_01788.transpose_mulVec_eq_const_iff_fundamental_add_null_unconditional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_01788

open Matrix

/-! ### Private helpers for zero-extension -/

section Helpers

private noncomputable def extendByZero {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ) :
    Fin n → ℝ := by
  classical
  exact fun i ↦ if hi : i ∈ s then v ((s.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0

private lemma subvecOrder_extendByZero {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ) :
    subvecOrder (extendByZero s v) s = v := by
  classical
  ext a
  rw [subvecOrder_apply, extendByZero]
  have ha : s.orderEmbOfFin rfl a ∈ s := Finset.orderEmbOfFin_mem s rfl a
  split_ifs
  have hiso : (⟨s.orderEmbOfFin rfl a, ha⟩ : s) = s.orderIsoOfFin rfl a := rfl
  rw [hiso, OrderIso.symm_apply_apply]

private lemma extendByZero_eq_zero_of_notMem {n : ℕ} (s : Finset (Fin n)) (v : Fin s.card → ℝ)
    {i : Fin n} (hi : i ∉ s) : extendByZero s v i = 0 := by
  classical
  simp [extendByZero, hi]

private lemma extendByZero_nonneg {n : ℕ} (s : Finset (Fin n)) {v : Fin s.card → ℝ}
    (hv : 0 ≤ v) : 0 ≤ extendByZero s v := by
  classical
  intro i
  dsimp only [extendByZero]
  split_ifs
  · exact hv _
  · exact le_rfl

private lemma extendByZero_nonpos {n : ℕ} (s : Finset (Fin n)) {v : Fin s.card → ℝ}
    (hv : v ≤ 0) : extendByZero s v ≤ 0 := by
  classical
  intro i
  dsimp only [extendByZero]
  split_ifs
  · exact hv _
  · exact le_rfl

end Helpers

/-! ### 1. Farkas' Lemma -/

section Farkas

/-- **Farkas' Lemma** for `Aᵀ *ᵥ x = fun _ ↦ 1`: for any `n × n` real matrix `A`, either there
exists a nonnegative vector `x` solving `Aᵀ *ᵥ x = fun _ ↦ 1`, or there exists a vector `z`
satisfying `0 ≤ A *ᵥ z` and `∑ i : Fin n, z i < 0`, and never both. -/
theorem xor_exists_nonneg_transpose_mulVec_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Xor (∃ x : Fin n → ℝ, 0 ≤ x ∧ Aᵀ *ᵥ x = fun _ ↦ 1)
      (∃ z : Fin n → ℝ, 0 ≤ A *ᵥ z ∧ ∑ i : Fin n, z i < 0) := by
  have h := Aᵀ.xor_exists_nonneg_mulVec_eq (fun _ : Fin n ↦ (1 : ℝ))
  simpa [transpose_transpose, dotProduct] using h

end Farkas

/-! ### 2. Motzkin's summation-by-parts identity and  -/

section Motzkin

open Fin.NatCast

private lemma sum_Icc_mul_eq_sum_diff (a y' : ℕ → ℝ) :
    ∀ k : ℕ,
      ∑ i ∈ Finset.Icc 1 (k + 1), a i * y' i =
        (∑ m ∈ Finset.Ico 1 (k + 1), (a m - a (m + 1)) * ∑ i ∈ Finset.Icc 1 m, y' i) +
          a (k + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), y' i
  | 0 => by simp
  | k + 1 => by
    have ih := sum_Icc_mul_eq_sum_diff a y' k
    have h_lhs :
        ∑ i ∈ Finset.Icc 1 (k + 2), a i * y' i =
          (∑ i ∈ Finset.Icc 1 (k + 1), a i * y' i) + a (k + 2) * y' (k + 2) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have h_ico :
        ∑ m ∈ Finset.Ico 1 (k + 2), (a m - a (m + 1)) * ∑ i ∈ Finset.Icc 1 m, y' i =
          (∑ m ∈ Finset.Ico 1 (k + 1), (a m - a (m + 1)) * ∑ i ∈ Finset.Icc 1 m, y' i) +
            (a (k + 1) - a (k + 2)) * ∑ i ∈ Finset.Icc 1 (k + 1), y' i := by
      rw [Finset.sum_Ico_succ_top (by omega)]
    have h_icc :
        ∑ i ∈ Finset.Icc 1 (k + 2), y' i =
          (∑ i ∈ Finset.Icc 1 (k + 1), y' i) + y' (k + 2) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [h_lhs, ih, h_ico, h_icc]
    ring

private lemma sum_Icc_add_eq_univ {n : ℕ} [NeZero n] (r : Fin n) (g : Fin n → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, g (r + (i : Fin n)) = ∑ i : Fin n, g i := by
  have hn : 0 < n := NeZero.pos n
  have h_icc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := (Finset.insert_right_Ico hn).symm
  have h1 :
      ∑ i ∈ Finset.Icc 1 n, g (r + (i : Fin n)) =
        (∑ i ∈ Finset.Ico 1 n, g (r + (i : Fin n))) + g (r + (n : Fin n)) := by
    rw [h_icc, Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  have h2 : g (r + (n : Fin n)) = g (r + ((0 : ℕ) : Fin n)) := by
    rw [Fin.natCast_self, Fin.natCast_zero]
  have h3 :
      g (r + ((0 : ℕ) : Fin n)) + ∑ i ∈ Finset.Ico 1 n, g (r + (i : Fin n)) =
        ∑ i ∈ Finset.range n, g (r + (i : Fin n)) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
  have h4 : ∑ i ∈ Finset.range n, g (r + (i : Fin n)) = ∑ x : Fin n, g (r + x) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ g (r + (i : Fin n))) n]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.cast_val_eq_self]
  rw [h1, h2, add_comm, h3, h4]
  exact Equiv.sum_comp (Equiv.addLeft r) g

/-- **Abel summation-by-parts identity along cyclic column steps**: for any `n × n` real matrix
`A` (`n ≠ 0`), row anchor `r : Fin n`, and vector `y : Fin n → ℝ`, `(A *ᵥ y) (r + 1)` expands as
forward cyclic differences of row `r + 1` against cyclic prefix sums of `y`, plus `A (r + 1) r`
times the total sum `∑ i, y i`. -/
theorem mulVec_add_one_eq_sum_diff {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n) (y : Fin n → ℝ) :
    (A *ᵥ y) (r + 1) =
      (∑ m ∈ Finset.Ico 1 n,
          (A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1)) *
            ∑ i ∈ Finset.Icc 1 m, y (r + (i : Fin n))) +
        A (r + 1) r * ∑ i : Fin n, y i := by
  have hn : 0 < n := NeZero.pos n
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h_abel := sum_Icc_mul_eq_sum_diff (fun m ↦ A (r + 1) (r + (m : Fin n)))
    (fun i ↦ y (r + (i : Fin n))) k
  rw [← hk] at h_abel
  have h_lhs :
      ∑ i ∈ Finset.Icc 1 n, A (r + 1) (r + (i : Fin n)) * y (r + (i : Fin n)) =
        (A *ᵥ y) (r + 1) := by
    have h_univ := sum_Icc_add_eq_univ r (fun x ↦ A (r + 1) x * y x)
    simpa [mulVec, dotProduct] using h_univ
  have h_total : ∑ i ∈ Finset.Icc 1 n, y (r + (i : Fin n)) = ∑ i : Fin n, y i :=
    sum_Icc_add_eq_univ r y
  have h_end : A (r + 1) (r + (n : Fin n)) = A (r + 1) r := by
    rw [Fin.natCast_self, add_zero]
  rw [h_lhs, h_total, h_end] at h_abel
  rw [h_abel]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

private lemma sub_add_one_nonneg_of_isCyclicRowDecreasing {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A) (r : Fin n)
    {m : ℕ} (hm : m ∈ Finset.Ico 1 n) :
    0 ≤ A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1) := by
  rw [Finset.mem_Ico] at hm
  rw [sub_nonneg]
  refine hA (r + 1) (r + (m : Fin n)) (r + (m : Fin n) + 1) ?_
  have hm_decomp : r + (m : Fin n) = (r + 1) + ((m - 1 : ℕ) : Fin n) := by
    have h_nat : m = 1 + (m - 1) := by omega
    conv_lhs => rw [h_nat, Nat.cast_add, Nat.cast_one, ← add_assoc]
  have hm1_decomp : r + (m : Fin n) + 1 = (r + 1) + (m : Fin n) := add_right_comm r (m : Fin n) 1
  conv_lhs => rw [hm_decomp]
  conv_rhs => rw [hm1_decomp]
  rw [cyclicStepDist_add_right, cyclicStepDist_add_right,
    Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hm.2]
  omega

private lemma sum_Iic_add_one_sub {n : ℕ} [NeZero n] (y : Fin n → ℝ)
    (hy : ∑ i : Fin n, y i = 0) (x : Fin n) :
    (∑ j ∈ Finset.Iic (x + 1), y j) - ∑ j ∈ Finset.Iic x, y j = y (x + 1) := by
  by_cases hlt : x.val + 1 < n
  · have hn1 : 1 < n := by omega
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hn1]
    have hx_val_add : (x + 1).val = x.val + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    have hx_lt : x < x + 1 := by
      rw [Fin.lt_def, hx_val_add]
      omega
    have h_ins : Finset.Iic (x + 1) = insert (x + 1) (Finset.Iic x) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, hx_val_add, Fin.ext_iff]
      omega
    have h_not : x + 1 ∉ Finset.Iic x := by
      simp only [Finset.mem_Iic, not_le]
      exact hx_lt
    rw [h_ins, Finset.sum_insert h_not, add_sub_cancel_right]
  · have hx_val : x.val + 1 = n := by have := x.isLt; omega
    have hx_add : x + 1 = 0 := by
      rcases Nat.eq_or_lt_of_le (NeZero.pos n) with hn1 | hn1
      · have : Subsingleton (Fin n) :=
          ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
        exact Subsingleton.elim (x + 1) 0
      · apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn1, hx_val, Nat.mod_self, Fin.val_zero]
    have h_univ : Finset.Iic x = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
      have hj := j.isLt
      omega
    have h_zero : Finset.Iic (0 : Fin n) = {0} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.val_zero, Fin.ext_iff]
      omega
    rw [h_univ, hy, sub_zero, hx_add, h_zero, Finset.sum_singleton]

private lemma sum_Icc_add_eq_sub_Iic {n : ℕ} [NeZero n] (y : Fin n → ℝ)
    (hy : ∑ i : Fin n, y i = 0) (r : Fin n) :
    ∀ m : ℕ,
      ∑ i ∈ Finset.Icc 1 m, y (r + (i : Fin n)) =
        (∑ j ∈ Finset.Iic (r + (m : Fin n)), y j) - ∑ j ∈ Finset.Iic r, y j
  | 0 => by simp
  | m + 1 => by
    have ih := sum_Icc_add_eq_sub_Iic y hy r m
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h_step := sum_Iic_add_one_sub y hy (r + (m : Fin n))
    have h_cast : r + ((m + 1 : ℕ) : Fin n) = (r + (m : Fin n)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [h_cast]
    linarith

private lemma mulVec_centered_add_one {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n) (z : Fin n → ℝ) :
    let zbar : ℝ := (∑ i : Fin n, z i) / n
    let y : Fin n → ℝ := fun i ↦ z i - zbar
    (A *ᵥ z) (r + 1) =
      (∑ m ∈ Finset.Ico 1 n,
          (A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1)) *
            ((∑ j ∈ Finset.Iic (r + (m : Fin n)), y j) - ∑ j ∈ Finset.Iic r, y j)) +
        zbar * (A *ᵥ 1) (r + 1) := by
  intro zbar y
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, zbar]
    field_simp [hn_ne]
    ring
  have hz_eq : z = y + zbar • (1 : Fin n → ℝ) := by
    ext i
    simp [y]
  have h_mul : (A *ᵥ z) (r + 1) = (A *ᵥ y) (r + 1) + zbar * (A *ᵥ 1) (r + 1) := by
    rw [hz_eq, mulVec_add, mulVec_smul]
    rfl
  rw [h_mul, mulVec_add_one_eq_sum_diff A r y, hy_sum, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_Icc_add_eq_sub_Iic y hy_sum r m]

/-- **Motzkin's sign lemma (`Ae > 0` case)**: if `A` satisfies `(C1)` and has strictly positive row
sums, then any vector `z` with `∑ i, z i < 0` produces some strictly negative coordinate
`(A *ᵥ z) r < 0`. -/
theorem exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) {z : Fin n → ℝ} (hz : ∑ i : Fin n, z i < 0) :
    ∃ r : Fin n, (A *ᵥ z) r < 0 := by
  have : NeZero n := ⟨fun hn ↦ by subst hn; simp at hz⟩
  let zbar : ℝ := (∑ i : Fin n, z i) / n
  let y : Fin n → ℝ := fun i ↦ z i - zbar
  let pref : Fin n → ℝ := fun j ↦ ∑ i ∈ Finset.Iic j, y i
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image Finset.univ pref Finset.univ_nonempty
  refine ⟨r + 1, ?_⟩
  rw [mulVec_centered_add_one A r z]
  have h_sum_nonpos :
      ∑ m ∈ Finset.Ico 1 n,
          (A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1)) *
            ((∑ j ∈ Finset.Iic (r + (m : Fin n)), y j) - ∑ j ∈ Finset.Iic r, y j) ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ mul_nonpos_of_nonneg_of_nonpos
      (sub_add_one_nonneg_of_isCyclicRowDecreasing hA r hm) ?_
    exact sub_nonpos.mpr (hr_max (r + (m : Fin n)) (Finset.mem_univ _))
  have hz_neg : zbar < 0 := div_neg_of_neg_of_pos hz (Nat.cast_pos.mpr (NeZero.pos n))
  have h_prod_neg : zbar * (A *ᵥ 1) (r + 1) < 0 := mul_neg_of_neg_of_pos hz_neg (hAe (r + 1))
  linarith

/-- If `A` satisfies `(C1)` and has strictly positive row sums, then `A *ᵥ z = 0` implies
`∑ i, z i = 0`. -/
theorem sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) {z : Fin n → ℝ} (hz : A *ᵥ z = 0) :
    ∑ i : Fin n, z i = 0 := by
  rcases lt_trichotomy (∑ i : Fin n, z i) 0 with hlt | heq | hgt
  · obtain ⟨r, hr⟩ := exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos hA hAe hlt
    rw [hz, Pi.zero_apply] at hr
    exact (lt_irrefl 0 hr).elim
  · exact heq
  · have hlt : ∑ i : Fin n, (-z) i < 0 := by simp [Finset.sum_neg_distrib, hgt]
    obtain ⟨r, hr⟩ := exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos hA hAe hlt
    rw [mulVec_neg, hz, Pi.neg_apply, Pi.zero_apply, neg_zero] at hr
    exact (lt_irrefl 0 hr).elim

/-- If `A` satisfies `(C1)` and has strictly positive row sums, then `Aᵀ *ᵥ x = fun _ ↦ 1` admits
a nonnegative solution `0 ≤ x`. -/
theorem exists_nonneg_transpose_mulVec_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hAe : ∀ i : Fin n, 0 < (A *ᵥ 1) i) :
    ∃ x : Fin n → ℝ, 0 ≤ x ∧ Aᵀ *ᵥ x = fun _ ↦ 1 := by
  rcases xor_exists_nonneg_transpose_mulVec_eq_one A with ⟨hx, -⟩ | ⟨⟨z, hz0, hzsum⟩, -⟩
  · exact hx
  · obtain ⟨r, hr⟩ := exists_mulVec_lt_zero_of_sum_lt_zero_of_mulVec_one_pos hA hAe hzsum
    exact absurd (hz0 r) (not_le_of_gt hr)

/-- **Motzkin's sign lemma (`Ae < 0` case)**: if `A` satisfies `(C1)` and has strictly negative row
sums, then any vector `z` with `∑ i, z i < 0` produces some strictly positive coordinate
`0 < (A *ᵥ z) r`. -/
theorem exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0) {z : Fin n → ℝ} (hz : ∑ i : Fin n, z i < 0) :
    ∃ r : Fin n, 0 < (A *ᵥ z) r := by
  have : NeZero n := ⟨fun hn ↦ by subst hn; simp at hz⟩
  let zbar : ℝ := (∑ i : Fin n, z i) / n
  let y : Fin n → ℝ := fun i ↦ z i - zbar
  let pref : Fin n → ℝ := fun j ↦ ∑ i ∈ Finset.Iic j, y i
  obtain ⟨r, -, hr_min⟩ := Finset.exists_min_image Finset.univ pref Finset.univ_nonempty
  refine ⟨r + 1, ?_⟩
  rw [mulVec_centered_add_one A r z]
  have h_sum_nonneg :
      0 ≤ ∑ m ∈ Finset.Ico 1 n,
          (A (r + 1) (r + (m : Fin n)) - A (r + 1) (r + (m : Fin n) + 1)) *
            ((∑ j ∈ Finset.Iic (r + (m : Fin n)), y j) - ∑ j ∈ Finset.Iic r, y j) := by
    refine Finset.sum_nonneg fun m hm ↦ mul_nonneg
      (sub_add_one_nonneg_of_isCyclicRowDecreasing hA r hm) ?_
    exact sub_nonneg.mpr (hr_min (r + (m : Fin n)) (Finset.mem_univ _))
  have hz_neg : zbar < 0 := div_neg_of_neg_of_pos hz (Nat.cast_pos.mpr (NeZero.pos n))
  have h_prod_pos : 0 < zbar * (A *ᵥ 1) (r + 1) := mul_pos_of_neg_of_neg hz_neg (hAe (r + 1))
  linarith

/-- If `A` satisfies `(C1)` and has strictly negative row sums, then `A *ᵥ z = 0` implies
`∑ i, z i = 0`. -/
theorem sum_eq_zero_of_mulVec_eq_zero_of_mulVec_one_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0) {z : Fin n → ℝ} (hz : A *ᵥ z = 0) :
    ∑ i : Fin n, z i = 0 := by
  rcases lt_trichotomy (∑ i : Fin n, z i) 0 with hlt | heq | hgt
  · obtain ⟨r, hr⟩ := exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg hA hAe hlt
    rw [hz, Pi.zero_apply] at hr
    exact (lt_irrefl 0 hr).elim
  · exact heq
  · have hlt : ∑ i : Fin n, (-z) i < 0 := by simp [Finset.sum_neg_distrib, hgt]
    obtain ⟨r, hr⟩ := exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg hA hAe hlt
    rw [mulVec_neg, hz, Pi.neg_apply, Pi.zero_apply, neg_zero] at hr
    exact (lt_irrefl 0 hr).elim

/-- If `A` satisfies `(C1)` and has strictly negative row sums, then `Aᵀ *ᵥ x = fun _ ↦ 1` admits
a nonpositive solution `x ≤ 0`. -/
theorem exists_nonpos_transpose_mulVec_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsCyclicRowDecreasing A) (hAe : ∀ i : Fin n, (A *ᵥ 1) i < 0) :
    ∃ x : Fin n → ℝ, x ≤ 0 ∧ Aᵀ *ᵥ x = fun _ ↦ 1 := by
  rcases xor_exists_nonneg_transpose_mulVec_eq_one (-A) with ⟨⟨w, hw0, hw⟩, -⟩ |
      ⟨⟨z, hz0, hzsum⟩, -⟩
  · refine ⟨-w, fun i ↦ neg_nonpos.mpr (hw0 i), ?_⟩
    simpa [transpose_neg, neg_mulVec, mulVec_neg] using hw
  · obtain ⟨r, hr⟩ := exists_mulVec_pos_of_sum_lt_zero_of_mulVec_one_neg hA hAe hzsum
    have h_le : (A *ᵥ z) r ≤ 0 := by
      have h0 : 0 ≤ (-A *ᵥ z) r := hz0 r
      rw [neg_mulVec, Pi.neg_apply, neg_nonneg] at h0
      exact h0
    exact (not_le_of_gt hr h_le).elim

end Motzkin

/-! ### 3. Closed-SCC fundamental solution existence -/

section FundamentalExistence

private lemma submatrixOrder_mulVec_one_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) (a : Fin s.card) :
    (submatrixOrder A s *ᵥ 1) a = ∑ j ∈ s, A (s.orderEmbOfFin rfl a) j := by
  simp only [mulVec, dotProduct, submatrixOrder_apply, Pi.one_apply, mul_one]
  let e : Fin s.card ↪ Fin n := (s.orderEmbOfFin rfl).toEmbedding
  change (∑ b : Fin s.card, A (e a) (e b)) = ∑ j ∈ s, A (e a) j
  rw [← Finset.sum_map (Finset.univ : Finset (Fin s.card)) e (fun j ↦ A (e a) j),
    Finset.map_orderEmbOfFin_univ s rfl]

/-- If `C` is a closed (sink) SCC of `cyclicGapDigraph A` under `(C1)` and the submatrix
`submatrixOrder A C.finset` has strictly positive row sums, then `C` admits a nonnegative
fundamental solution. -/
theorem exists_fundamentalSolution_nonneg_of_isSink_rowSum_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    (hrow : ∀ i : Fin C.finset.card, 0 < (submatrixOrder A C.finset *ᵥ 1) i) :
    ∃ x : Fin n → ℝ, IsFundamentalSolution A C x ∧ 0 ≤ x := by
  obtain ⟨y, hy0, hy⟩ := exists_nonneg_transpose_mulVec_eq_one (hA.submatrixOrder C.finset) hrow
  refine ⟨extendByZero C.finset y, ?_, extendByZero_nonneg C.finset hy0⟩
  rw [isFundamentalSolution_iff]
  refine ⟨hC, ?_, fun i hi ↦ ?_⟩
  · rwa [subvecOrder_extendByZero]
  · exact extendByZero_eq_zero_of_notMem C.finset y (by rwa [Digraph.SCC.mem_finset])

/-- If `C` is a closed (sink) SCC of `cyclicGapDigraph A` under `(C1)` and `0 < ∑ j ∈ C.finset,
A i j` for every `i ∈ C.carrier`, then `C` admits a nonnegative fundamental solution. -/
theorem exists_fundamentalSolution_nonneg_of_isSink_sum_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    (hsum : ∀ i ∈ C.carrier, 0 < ∑ j ∈ C.finset, A i j) :
    ∃ x : Fin n → ℝ, IsFundamentalSolution A C x ∧ 0 ≤ x := by
  refine exists_fundamentalSolution_nonneg_of_isSink_rowSum_pos hA C hC fun a ↦ ?_
  rw [submatrixOrder_mulVec_one_eq_sum]
  refine hsum _ ?_
  rw [Digraph.SCC.mem_carrier, ← Digraph.SCC.mem_finset]
  exact Finset.orderEmbOfFin_mem C.finset rfl a

/-- If `C` is a closed (sink) SCC of `cyclicGapDigraph A` under `(C1)` and the submatrix
`submatrixOrder A C.finset` has strictly negative row sums, then `C` admits a nonpositive
fundamental solution. -/
theorem exists_fundamentalSolution_nonpos_of_isSink_rowSum_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    (hrow : ∀ i : Fin C.finset.card, (submatrixOrder A C.finset *ᵥ 1) i < 0) :
    ∃ x : Fin n → ℝ, IsFundamentalSolution A C x ∧ x ≤ 0 := by
  obtain ⟨y, hy0, hy⟩ := exists_nonpos_transpose_mulVec_eq_one (hA.submatrixOrder C.finset) hrow
  refine ⟨extendByZero C.finset y, ?_, extendByZero_nonpos C.finset hy0⟩
  rw [isFundamentalSolution_iff]
  refine ⟨hC, ?_, fun i hi ↦ ?_⟩
  · rwa [subvecOrder_extendByZero]
  · exact extendByZero_eq_zero_of_notMem C.finset y (by rwa [Digraph.SCC.mem_finset])

/-- If `C` is a closed (sink) SCC of `cyclicGapDigraph A` under `(C1)` and `∑ j ∈ C.finset,
A i j < 0` for every `i ∈ C.carrier`, then `C` admits a nonpositive fundamental solution. -/
theorem exists_fundamentalSolution_nonpos_of_isSink_sum_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (C : (cyclicGapDigraph A).SCC) (hC : C.IsSink)
    (hsum : ∀ i ∈ C.carrier, ∑ j ∈ C.finset, A i j < 0) :
    ∃ x : Fin n → ℝ, IsFundamentalSolution A C x ∧ x ≤ 0 := by
  refine exists_fundamentalSolution_nonpos_of_isSink_rowSum_neg hA C hC fun a ↦ ?_
  rw [submatrixOrder_mulVec_one_eq_sum]
  refine hsum _ ?_
  rw [Digraph.SCC.mem_carrier, ← Digraph.SCC.mem_finset]
  exact Finset.orderEmbOfFin_mem C.finset rfl a

end FundamentalExistence

/-! ### 4. Single-class uniqueness and strict sign -/

section SingleClassSolution

private lemma exists_pos_smul_pair_of_transpose_mulVec_eq_one_of_isStronglyConnected
    {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hSC : (cyclicGapDigraph A).IsStronglyConnected) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : Aᵀ *ᵥ x₁ = fun _ ↦ 1) (hx₂ : Aᵀ *ᵥ x₂ = fun _ ↦ 1) :
    ∃ y : Fin n → ℝ, (∀ i : Fin n, 0 < y i) ∧
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧ x₁ = μ₁ • y ∧ x₂ = μ₂ • y := by
  classical
  let s₁ : ℝ := ∑ i : Fin n, x₁ i
  let s₂ : ℝ := ∑ i : Fin n, x₂ i
  let m0 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -(A *ᵥ 1) i
  let lam : ℝ := 1 + max 0 m0 + |s₁⁻¹| + |s₂⁻¹|
  have hlam_pos : 0 < lam := by
    have h0 : 0 ≤ max 0 m0 := le_max_left 0 m0
    have h1 : 0 ≤ |s₁⁻¹| := abs_nonneg _
    have h2 : 0 ≤ |s₂⁻¹| := abs_nonneg _
    dsimp only [lam]
    linarith
  let B : Matrix (Fin n) (Fin n) ℝ := A + Matrix.of fun _ _ ↦ lam
  have hB : IsCyclicRowDecreasing B := hA.add_rowConst (fun _ ↦ lam)
  have hB_graph : cyclicGapDigraph B = cyclicGapDigraph A :=
    cyclicGapDigraph_add_rowConst A (fun _ ↦ lam)
  have hB_SC : (cyclicGapDigraph B).IsStronglyConnected := by
    rw [hB_graph]
    exact hSC
  have hBe : ∀ i : Fin n, 0 < (B *ᵥ 1) i := fun i ↦ by
    have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
    have hBi : (B *ᵥ 1) i = (A *ᵥ 1) i + (n : ℝ) * lam := by
      simp [B, mulVec, dotProduct, Finset.sum_add_distrib]
    have hm0_le : -(A *ᵥ 1) i ≤ m0 :=
      Finset.le_sup' (fun i ↦ -(A *ᵥ 1) i) (Finset.mem_univ i)
    have hlam_gt : -(A *ᵥ 1) i < lam := by
      have h0 : 0 ≤ |s₁⁻¹| := abs_nonneg _
      have h1 : 0 ≤ |s₂⁻¹| := abs_nonneg _
      have hmax : m0 ≤ max 0 m0 := le_max_right 0 m0
      dsimp only [lam]
      linarith
    have hn_mul : lam ≤ (n : ℝ) * lam := le_mul_of_one_le_left hlam_pos.le hn_ge
    linarith
  obtain ⟨y, hy0, hBy⟩ := exists_nonneg_transpose_mulVec_eq_one hB hBe
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hval := congrFun hBy (0 : Fin n)
    rw [h0, mulVec_zero, Pi.zero_apply] at hval
    exact zero_ne_one hval
  obtain ⟨C, _, hC_pos⟩ := exists_isSink_forall_pos_of_nonneg_ne_zero hB hBy hy0 hy_ne
  have hy_pos : ∀ i : Fin n, 0 < y i := fun i ↦ by
    obtain ⟨i₀, hi₀⟩ := C.carrier_nonempty
    have hi₀_scc : (cyclicGapDigraph B).toSCC i₀ = C := hi₀
    have hi_scc : (cyclicGapDigraph B).toSCC i = (cyclicGapDigraph B).toSCC i₀ :=
      Digraph.toSCC_eq_iff.mpr ⟨hB_SC i i₀, hB_SC i₀ i⟩
    have hiC : i ∈ C.carrier := hi_scc.trans hi₀_scc
    exact hC_pos i hiC
  let C₀ : (cyclicGapDigraph B).SCC := (cyclicGapDigraph B).toSCC 0
  have hC₀_mem : ∀ i : Fin n, i ∈ C₀.carrier := fun i ↦ by
    rw [Digraph.SCC.mem_carrier]
    exact Digraph.toSCC_eq_iff.mpr ⟨hB_SC i 0, hB_SC 0 i⟩
  have hC₀_finset : C₀.finset = Finset.univ := by
    ext i
    simp only [Digraph.SCC.mem_finset, Finset.mem_univ, iff_true]
    exact hC₀_mem i
  have hC₀_sink : C₀.IsSink :=
    Digraph.SCC.isSink_iff_forall_adj.mpr fun _ _ v _ ↦ hC₀_mem v
  have hC₀_unique : ∀ S : (cyclicGapDigraph B).SCC, S = C₀ := fun S ↦ by
    obtain ⟨v, hv⟩ := S.carrier_nonempty
    have hvS : (cyclicGapDigraph B).toSCC v = S := hv
    exact hvS.symm.trans (hC₀_mem v)
  let e : Fin 1 ⊕ Fin 0 ≃ {S : (cyclicGapDigraph B).SCC // S.IsSink} :=
    { toFun := Sum.elim (fun _ ↦ ⟨C₀, hC₀_sink⟩) Fin.elim0
      invFun := fun _ ↦ Sum.inl 0
      left_inv := fun q ↦ by
        cases q with
        | inl i => exact congrArg Sum.inl (Fin.eq_zero i).symm
        | inr j => exact Fin.elim0 j
      right_inv := fun ⟨S, _⟩ ↦ Subtype.ext (hC₀_unique S).symm }
  have hNull : ∀ j : Fin 0, IsNullClosedSCC B (e (Sum.inr j)).1 := fun j ↦ Fin.elim0 j
  have hBy_fund : IsFundamentalSolution B C₀ y := by
    rw [isFundamentalSolution_iff]
    refine ⟨hC₀_sink, ?_, fun i hi ↦ (hi (hC₀_mem i)).elim⟩
    have h_sub := transpose_mulVec_submatrixOrder_subvecOrder B C₀.finset (x := y)
      fun i hi ↦ by simp [hC₀_finset] at hi
    rw [h_sub, hBy, subvecOrder_const]
  have h_unique_B : ∀ w : Fin n → ℝ, Bᵀ *ᵥ w = (fun _ ↦ 1) → w = y := fun w hw ↦ by
    obtain ⟨α, _, hsum, _, hw_eq⟩ :=
      (transpose_mulVec_eq_const_iff_fundamental_add_null hB e hNull (fun _ ↦ y)
        (fun _ ↦ ⟨hBy_fund, Or.inr hy0⟩) 1 w).mp hw
    rw [Fin.sum_univ_one] at hsum
    rw [hw_eq, Fin.sum_univ_one, hsum, one_smul, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h_mul_B : ∀ (x : Fin n → ℝ) (hx : Aᵀ *ᵥ x = fun _ ↦ 1),
      1 + lam * ∑ i : Fin n, x i ≠ 0 → x = (1 + lam * ∑ i : Fin n, x i) • y :=
    fun x hx hne ↦ by
      let μ : ℝ := 1 + lam * ∑ i : Fin n, x i
      have hB_entry : ∀ i j : Fin n, B i j = A i j + lam := fun _ _ ↦ rfl
      have hBx : Bᵀ *ᵥ x = fun _ ↦ μ := by
        ext j
        simp only [mulVec, dotProduct, transpose_apply]
        have h_row : ∑ i : Fin n, B i j * x i =
            (∑ i : Fin n, A i j * x i) + lam * ∑ i : Fin n, x i := by
          simp_rw [hB_entry, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        have hAx : ∑ i : Fin n, A i j * x i = 1 := congrFun hx j
        rw [h_row, hAx]
      have hB_inv : Bᵀ *ᵥ (μ⁻¹ • x) = fun _ ↦ 1 := by
        ext j
        rw [mulVec_smul, hBx, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hne
      have h_eq : μ⁻¹ • x = y := h_unique_B (μ⁻¹ • x) hB_inv
      calc x = μ • (μ⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
        _ = μ • y := by rw [h_eq]
  have hne_one : ∀ s : ℝ, |s⁻¹| ≤ lam - 1 → 1 + lam * s ≠ 0 := fun s hs h0 ↦ by
    by_cases hs0 : s = 0
    · rw [hs0, mul_zero, add_zero] at h0
      exact one_ne_zero h0
    · have h_eq : lam = -s⁻¹ := by
        have h_mul : lam * s = -1 := eq_neg_of_add_eq_zero_right h0
        field_simp [hs0]
        linarith
      have h_abs : lam = |s⁻¹| := by
        have h_abs' : |lam| = |-s⁻¹| := congrArg abs h_eq
        rwa [abs_of_pos hlam_pos, abs_neg] at h_abs'
      linarith
  have hne₁ : 1 + lam * s₁ ≠ 0 := hne_one s₁ (by
    have h0 : 0 ≤ max 0 m0 := le_max_left 0 m0
    have h1 : 0 ≤ |s₂⁻¹| := abs_nonneg _
    dsimp only [lam]
    linarith)
  have hne₂ : 1 + lam * s₂ ≠ 0 := hne_one s₂ (by
    have h0 : 0 ≤ max 0 m0 := le_max_left 0 m0
    have h1 : 0 ≤ |s₁⁻¹| := abs_nonneg _
    dsimp only [lam]
    linarith)
  exact ⟨y, hy_pos, 1 + lam * s₁, 1 + lam * s₂, hne₁, hne₂,
    h_mul_B x₁ hx₁ hne₁, h_mul_B x₂ hx₂ hne₂⟩

/-- **Single-class uniqueness**: if `A` satisfies `(C1)` and `cyclicGapDigraph A` is strongly
connected, then `Aᵀ *ᵥ x = fun _ ↦ 1` has at most one solution. -/
theorem eq_of_transpose_mulVec_eq_one_of_isStronglyConnected {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hSC : (cyclicGapDigraph A).IsStronglyConnected) {x₁ x₂ : Fin n → ℝ}
    (hx₁ : Aᵀ *ᵥ x₁ = fun _ ↦ 1) (hx₂ : Aᵀ *ᵥ x₂ = fun _ ↦ 1) : x₁ = x₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim x₁ x₂
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨y, _, μ₁, μ₂, _, _, rfl, rfl⟩ :=
      exists_pos_smul_pair_of_transpose_mulVec_eq_one_of_isStronglyConnected hA hSC hx₁ hx₂
    have h1 : μ₁ * (Aᵀ *ᵥ y) 0 = 1 := by simpa [mulVec_smul] using congrFun hx₁ 0
    have h2 : μ₂ * (Aᵀ *ᵥ y) 0 = 1 := by simpa [mulVec_smul] using congrFun hx₂ 0
    have hy0 : (Aᵀ *ᵥ y) 0 ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have hμ : μ₁ = μ₂ := mul_right_cancel₀ hy0 (h1.trans h2.symm)
    rw [hμ]

/-- **Single-class strict sign**: if `A` satisfies `(C1)` and `cyclicGapDigraph A` is strongly
connected, then every solution `x` to `Aᵀ *ᵥ x = fun _ ↦ 1` has either all components strictly
negative or all components strictly positive. -/
theorem forall_neg_or_forall_pos_of_transpose_mulVec_eq_one_of_isStronglyConnected {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (hSC : (cyclicGapDigraph A).IsStronglyConnected) {x : Fin n → ℝ}
    (hx : Aᵀ *ᵥ x = fun _ ↦ 1) : (∀ i : Fin n, x i < 0) ∨ (∀ i : Fin n, 0 < x i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun i ↦ i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨y, hy_pos, μ, _, hμ_ne, _, rfl, _⟩ :=
      exists_pos_smul_pair_of_transpose_mulVec_eq_one_of_isStronglyConnected hA hSC hx hx
    rcases lt_or_gt_of_ne hμ_ne with hlt | hgt
    · exact Or.inl fun i ↦ mul_neg_of_neg_of_pos hlt (hy_pos i)
    · exact Or.inr fun i ↦ mul_pos hgt (hy_pos i)

end SingleClassSolution

/-! ### 5. Closed-SCC uniqueness, sign, and unconditional  -/

section UnconditionalSolutions

private lemma exists_orderEmbOfFin_eq_of_mem_carrier {n : ℕ} {D : Digraph (Fin n)} {C : D.SCC}
    {i : Fin n} (hi : i ∈ C.carrier) :
    ∃ a : Fin C.finset.card, C.finset.orderEmbOfFin rfl a = i := by
  have hi_fin : i ∈ C.finset := by rwa [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier]
  rw [← Set.mem_range, Finset.range_orderEmbOfFin]
  exact hi_fin

/-- Under `(C1)`, a fundamental solution for a closed (sink) SCC `C` is unique. -/
theorem IsFundamentalSolution.eq_of_isFundamentalSolution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    {C : (cyclicGapDigraph A).SCC} {x₁ x₂ : Fin n → ℝ}
    (hx₁ : IsFundamentalSolution A C x₁) (hx₂ : IsFundamentalSolution A C x₂) : x₁ = x₂ := by
  have hsub_eq : subvecOrder x₁ C.finset = subvecOrder x₂ C.finset :=
    eq_of_transpose_mulVec_eq_one_of_isStronglyConnected (hA.submatrixOrder C.finset)
      (closedSCC_submatrixOrder_isStronglyConnected hA C hx₁.1) hx₁.2.1 hx₂.2.1
  ext i
  by_cases hi : i ∈ C.carrier
  · obtain ⟨a, ha⟩ := exists_orderEmbOfFin_eq_of_mem_carrier hi
    simpa [subvecOrder_apply, ha] using congrFun hsub_eq a
  · rw [hx₁.2.2 i hi, hx₂.2.2 i hi]

/-- Under `(C1)`, every fundamental solution `x` for a closed (sink) SCC `C` is either strictly
negative everywhere on `C.carrier` or strictly positive everywhere on `C.carrier`. -/
theorem IsFundamentalSolution.forall_neg_or_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ} (hx : IsFundamentalSolution A C x) :
    (∀ i ∈ C.carrier, x i < 0) ∨ (∀ i ∈ C.carrier, 0 < x i) := by
  have hsub := forall_neg_or_forall_pos_of_transpose_mulVec_eq_one_of_isStronglyConnected
    (hA.submatrixOrder C.finset) (closedSCC_submatrixOrder_isStronglyConnected hA C hx.1) hx.2.1
  rcases hsub with hneg | hpos
  · left
    intro i hi
    obtain ⟨a, ha⟩ := exists_orderEmbOfFin_eq_of_mem_carrier hi
    simpa [subvecOrder_apply, ha] using hneg a
  · right
    intro i hi
    obtain ⟨a, ha⟩ := exists_orderEmbOfFin_eq_of_mem_carrier hi
    simpa [subvecOrder_apply, ha] using hpos a

/-- Under `(C1)`, every fundamental solution `x` for a closed (sink) SCC `C` satisfies
`x ≤ 0 ∨ 0 ≤ x`. -/
theorem IsFundamentalSolution.nonpos_or_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    {C : (cyclicGapDigraph A).SCC} {x : Fin n → ℝ} (hx : IsFundamentalSolution A C x) :
    x ≤ 0 ∨ 0 ≤ x := by
  rcases hx.forall_neg_or_pos hA with hneg | hpos
  · left
    intro i
    by_cases hi : i ∈ C.carrier
    · exact (hneg i hi).le
    · exact (hx.2.2 i hi).le
  · right
    intro i
    by_cases hi : i ∈ C.carrier
    · exact (hpos i hi).le
    · exact (hx.2.2 i hi).symm.le

/-- Under `(C1)`, every fundamental closed SCC `C` admits a unique fundamental solution. -/
theorem IsFundamentalClosedSCC.existsUnique_fundamentalSolution {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    {C : (cyclicGapDigraph A).SCC} (hC : IsFundamentalClosedSCC A C) :
    ∃! x : Fin n → ℝ, IsFundamentalSolution A C x := by
  obtain ⟨x, hx⟩ := hC.exists_fundamentalSolution
  exact ⟨x, hx, fun y hy ↦ hy.eq_of_isFundamentalSolution hA hx⟩

/-- **Unconditional fundamental solution decomposition theorem**: suppose `A` satisfies `(C1)`
and the closed (sink) SCCs of `cyclicGapDigraph A` are partitioned via `e` into `k` fundamental
closed SCCs (with chosen fundamental solutions `x₀ i`) and `l` null closed SCCs. Then
`Aᵀ *ᵥ x = fun _ ↦ lam` if and only if `x` is a sum `(∑ i, α i • x₀ i) + ∑ j, y j` where
`∑ i, α i = lam` and each `y j` is a null vector for the `j`-th null closed SCC. -/
theorem transpose_mulVec_eq_const_iff_fundamental_add_null_unconditional {n k l : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCyclicRowDecreasing A)
    (e : Fin k ⊕ Fin l ≃ {C : (cyclicGapDigraph A).SCC // C.IsSink})
    (hNull : ∀ j : Fin l, IsNullClosedSCC A (e (Sum.inr j)).1)
    (x₀ : Fin k → Fin n → ℝ)
    (hx₀ : ∀ i : Fin k, IsFundamentalSolution A (e (Sum.inl i)).1 (x₀ i))
    (lam : ℝ) (x : Fin n → ℝ) :
    Aᵀ *ᵥ x = (fun _ ↦ lam) ↔
      ∃ (α : Fin k → ℝ) (y : Fin l → Fin n → ℝ),
        (∑ i : Fin k, α i = lam) ∧
        (∀ j : Fin l, IsNullVectorFor A (e (Sum.inr j)).1 (y j)) ∧
        x = (∑ i : Fin k, α i • x₀ i) + ∑ j : Fin l, y j :=
  transpose_mulVec_eq_const_iff_fundamental_add_null hA e hNull x₀
    (fun i ↦ ⟨hx₀ i, (hx₀ i).nonpos_or_nonneg hA⟩) lam x

end UnconditionalSolutions

end Papers.arxiv_2212_01788
