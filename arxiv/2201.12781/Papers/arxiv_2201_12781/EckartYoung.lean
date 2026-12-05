module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12781.DualRanks

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Quaternion.EckartYoung

/-!
# Dual Complex Eckart–Young Theorem and Truncated SVD Approximation

This module formalizes Section 7 and the truncated-SVD approximation analysis in Section 8.1 of
Qi, Alexander, Chen, Ling, and Luo (arXiv:2201.12781v1) for dual complex matrices
`A : Matrix (Fin m) (Fin n) ℂ[ε]`:

1. **Frobenius norm via dual singular values**: `dualFrobNorm (rectDiagonal m n f) =
   dualVecNorm f` (`t ≤ min m n`), yielding `dualFrobNorm A = dualVecNorm
   (ofReal ∘ dualSingularValues A)` and its restriction to `Fin (dualRank A)`.
2. **Variational singular-value characterizations**: `dualSingularValues C j` is the greatest value
   of `dualVecNorm (C *ᵥ z)` over unit dual vectors `z` orthogonal to the first `j` right singular
   vectors of `C` (and for `j = 0`, over all unit dual vectors).
3. **Kernel unit vectors and singular-value interlacing**: right-kernel unit-vector existence when
   `dualRank M < q`, yielding `dualSingularValues A ⟨k + j, h⟩ ≤ dualSingularValues (A - B) ⟨j, _⟩`
   whenever `dualRank B ≤ k`.
4. **Dual complex Eckart–Young theorem**: Frobenius-norm optimality of rank-`k` approximations in
   matrix-slice (`dualSvdTruncSub`), totalized (`dualSvdTrunc`), and outer-product SVD forms.
5. **Subset-indexed truncated SVD and non-uniqueness**: `dualSvdTruncFinset`, equivalence with
   outer-product sums on rectangular diagonals, non-uniqueness under tied positive singular values
   `σ_{k-1} = σ_k > 0`, and a non-diagonal `Fin 3 × Fin 3` witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `dualFrobNorm_rectDiagonal_of_le`, `dualFrobNorm_rectDiagonal`,
  `dualFrobNorm_eq_dualVecNorm_dualSingularValues`,
  `dualFrobNorm_eq_dualVecNorm_dualSingularValues_dualRank`.
* `dualVecNorm_mulVec_le_of_orth_cols`, `dualVecNorm_mulVec_col_eq_dualSingularValues`,
  `isGreatest_dualVecNorm_mulVec_unit`, `isGreatest_dualVecNorm_mulVec_unit_orth`.
* `exists_isUnitDualVec_mulVec_eq_zero_of_dualRank_lt`, `dualSingularValues_le_sub_of_dualRank_le`,
  `dualVecNorm_tail_dualSingularValues_le_dualFrobNorm_sub`.
* `dualSvdTruncSub`, `dualSvdTruncSub_def`, `dualSvdTrunc`, `dualSvdTrunc_def`,
  `dualSvdTruncSub_eq_dualSvdTrunc`, `dualSvdTrunc_zero`, `dualSvdTruncSub_rectDiagonal`,
  `dualSvdTruncSub_rectDiagonal_eq_sum_vecMulVec`, `dualSvdTrunc_rectDiagonal`,
  `dualSingularValues_dualSvdTrunc`, `dualRank_dualSvdTrunc`, `dualRank_dualSvdTrunc_le`,
  `dualFrobNorm_sub_dualSvdTrunc`, `dualFrobNorm_sub_dualSvdTrunc_le_of_dualRank_le`,
  `dualRank_dualSvdTruncSub`, `dualRank_dualSvdTruncSub_le`, `dualFrobNorm_sub_dualSvdTruncSub`,
  `dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le`.
* `dualRank_sum_vecMulVec_le`, `dualFrobNorm_sub_sum_vecMulVec_eq`,
  `dualFrobNorm_sub_sum_vecMulVec_le_of_dualRank_le`, `eckartYoung_sum_vecMulVec`.
* `dualSvdTruncFinset`, `dualSvdTruncFinset_def`, `dualSvdTruncFinset_rectDiagonal`,
  `dualSvdTruncFinset_rectDiagonal_eq_sum_vecMulVec`, `dualRank_dualSvdTruncFinset_le`,
  `dualRank_dualSvdTruncFinset_swap_eq`, `dualFrobNorm_sub_dualSvdTruncFinset_swap_eq`,
  `dualFrobNorm_sub_dualSvdTruncFinset_swap_le_of_dualRank_le`,
  `dualSvdTruncFinset_swap_ne_dualSvdTruncSub`, `eckartYoung_nonunique_of_singularValue_tie`,
  `exists_fin_three_eckartYoung_nonunique_witness`.

## Source correspondence

* Section 7 Frobenius norm via singular values (`DCMbrain.tex`, lines 938–953):
  `dualFrobNorm_rectDiagonal_of_le`, `dualFrobNorm_rectDiagonal`,
  `dualFrobNorm_eq_dualVecNorm_dualSingularValues`,
  `dualFrobNorm_eq_dualVecNorm_dualSingularValues_dualRank`.
* ,  (`DCMbrain.tex`, lines 955–992):
  `dualVecNorm_mulVec_le_of_orth_cols`, `isGreatest_dualVecNorm_mulVec_unit`,
  `isGreatest_dualVecNorm_mulVec_unit_orth`.
* ,  (`DCMbrain.tex`, lines 993–1029):
  `exists_isUnitDualVec_mulVec_eq_zero_of_dualRank_lt`,
  `dualSingularValues_le_sub_of_dualRank_le`.
*  (`DCMbrain.tex`, lines 929–935, 1029–1054):
  `dualRank_sum_vecMulVec_le`, `dualFrobNorm_sub_sum_vecMulVec_eq`,
  `dualFrobNorm_sub_sum_vecMulVec_le_of_dualRank_le`, `eckartYoung_sum_vecMulVec`.
* Section 8.1  (`DCMbrain.tex`, lines 1181–1185):
  `dualSvdTruncSub`, `dualSvdTrunc`, `dualRank_dualSvdTrunc`,
  `dualFrobNorm_sub_dualSvdTrunc`, `dualFrobNorm_sub_dualSvdTrunc_le_of_dualRank_le`,
  `dualRank_dualSvdTruncSub`, `dualFrobNorm_sub_dualSvdTruncSub`,
  `dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le`.
* Section 8.1 ,  (`DCMbrain.tex`, lines 1186–1187):
  `dualSvdTruncFinset`, `dualSvdTruncFinset_rectDiagonal_eq_sum_vecMulVec`,
  `dualRank_dualSvdTruncFinset_le`, `dualFrobNorm_sub_dualSvdTruncFinset_swap_eq`,
  `dualFrobNorm_sub_dualSvdTruncFinset_swap_le_of_dualRank_le`,
  `dualSvdTruncFinset_swap_ne_dualSvdTruncSub`,
  `eckartYoung_nonunique_of_singularValue_tie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix ComplexOrder Papers.arxiv_2201_12781

/-! ### 1. Dual vector norm helpers and Frobenius norm via singular values -/

section FrobeniusSingularValues

private lemma card_fin_lt {p k : ℕ} (hk : k ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < k).card = k :=
  Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, lt_of_lt_of_le hj hk⟩)
    (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, Fin.ext rfl⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)

private lemma sum_eq_of_emb_zero_outside {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : β ↪ α) (f : α → ℂ[ε]) (g : β → ℂ[ε]) (φ : ℂ[ε] → M) (hφ0 : φ 0 = 0)
    (he : ∀ b, f (e b) = g b) (hzero : ∀ a, (∀ b, e b ≠ a) → f a = 0) :
    ∑ a : α, φ (f a) = ∑ b : β, φ (g b) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun b _ ↦ by rw [he]
  · intro a _ ha
    rw [hzero a fun b hb ↦ ha (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, hb⟩), hφ0]

private lemma dualVecNorm_eq_of_emb_zero_outside {α β : Type*} [Fintype α] [Fintype β]
    (e : β ↪ α) (f : α → ℂ[ε]) (g : β → ℂ[ε])
    (he : ∀ b, f (e b) = g b) (hzero : ∀ a, (∀ b, e b ≠ a) → f a = 0) :
    dualVecNorm f = dualVecNorm g := by
  have hcond : ((fun a : α ↦ (f a).fst) ≠ 0) ↔ ((fun b : β ↦ (g b).fst) ≠ 0) := by
    simp only [Function.ne_iff, Pi.zero_apply]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨e b, by rwa [he]⟩⟩
    by_contra hnot; push Not at hnot
    exact ha (by rw [hzero a fun b hb ↦ ha (by rw [← hb, he]; exact hnot b), fst_zero])
  rw [dualVecNorm_def, dualVecNorm_def]
  by_cases hg : (fun b : β ↦ (g b).fst) ≠ 0
  · rw [ite_eq_left (hcond.mpr hg), ite_eq_left hg]
    exact congrArg dualSqrt
      (sum_eq_of_emb_zero_outside e f g (fun q ↦ dualAbs q ^ 2) (by simp) he hzero)
  · rw [ite_eq_right (mt hcond.mp hg), ite_eq_right hg]
    exact congrArg (fun r : ℝ ↦ inr √r)
      (sum_eq_of_emb_zero_outside e f g (fun q ↦ ‖q.snd‖ ^ 2) (by simp) he hzero)

private lemma dualVecNorm_tail_eq {p r k : ℕ} (hk : k ≤ r) (hr : r ≤ p) (f : Fin p → ℂ[ε])
    (hf : ∀ i : Fin p, r ≤ (i : ℕ) → f i = 0) :
    dualVecNorm (fun i : Fin p ↦ if (i : ℕ) < k then 0 else f i) =
      dualVecNorm (fun j : Fin (r - k) ↦ f ⟨k + j, by omega⟩) := by
  let e : Fin (r - k) ↪ Fin p :=
    ⟨fun j ↦ ⟨k + j, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have he_val : ∀ j : Fin (r - k), (e j : ℕ) = k + j := fun _ ↦ rfl
  refine dualVecNorm_eq_of_emb_zero_outside e _ _
    (fun j ↦ by rw [ite_eq_right (by rw [he_val]; omega)]; exact congrArg f (Fin.ext (he_val j)))
    (fun i hi ↦ ?_)
  by_cases hik : (i : ℕ) < k
  · exact ite_eq_left hik
  · rw [ite_eq_right hik]; exact hf i (by
      by_contra hir; exact hi ⟨(i : ℕ) - k, by omega⟩ (Fin.ext (by rw [he_val]; dsimp; omega)))

private lemma dualVecNorm_ofReal_dualAbs {α : Type*} [Fintype α] (x : α → ℂ[ε]) :
    dualVecNorm (fun i ↦ ofReal (dualAbs (x i))) =
      dualVecNorm x := by
  rw [dualVecNorm_def, dualVecNorm_def]
  have hcond : ((fun i ↦ (ofReal (dualAbs (x i))).fst) ≠ 0) ↔
      ((fun i ↦ (x i).fst) ≠ 0) := by simp [funext_iff]
  by_cases hx : (fun i ↦ (x i).fst) ≠ 0
  · rw [ite_eq_left (hcond.mpr hx), ite_eq_left hx]
    exact congrArg dualSqrt (Finset.sum_congr rfl fun i _ ↦ by
      rw [dualAbs_ofReal_of_nonneg (dualAbs_nonneg _)])
  · rw [ite_eq_right (mt hcond.mp hx), ite_eq_right hx]
    push Not at hx; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [snd_ofReal, dualAbs_of_isInfinitesimal
      ((isInfinitesimal_iff (x i)).mpr (congrFun hx i))]
    simp

private lemma dualVecNorm_le_of_dualAbs_le {α : Type*} [Fintype α] {x y : α → ℂ[ε]}
    (hxy : ∀ i, dualAbs (x i) ≤ dualAbs (y i)) :
    dualVecNorm x ≤ dualVecNorm y := by
  rw [← dualVecNorm_ofReal_dualAbs x, ← dualVecNorm_ofReal_dualAbs y]
  exact dualVecNorm_ofReal_mono (fun i ↦ dualAbs_nonneg (x i)) hxy

private lemma dualVecNorm_comp_castLE_le {p q : ℕ} (hpq : p ≤ q) (x : Fin q → ℂ[ε]) :
    dualVecNorm (fun i : Fin p ↦ x (Fin.castLE hpq i)) ≤ dualVecNorm x := by
  let x_pad : Fin q → ℂ[ε] := fun j ↦ if (j : ℕ) < p then x j else 0
  rw [← dualVecNorm_eq_of_emb_zero_outside ⟨Fin.castLE hpq, Fin.castLE_injective hpq⟩ x_pad _
      (fun i ↦ by simp [x_pad, i.2])
      (fun j hj ↦ by simp [x_pad, show ¬(j : ℕ) < p from fun hlt ↦ hj ⟨j, hlt⟩ (Fin.ext rfl)])]
  refine dualVecNorm_le_of_dualAbs_le fun j ↦ ?_
  dsimp only [x_pad]; split_ifs
  · exact le_rfl
  · rw [dualAbs_zero]; exact dualAbs_nonneg _

private lemma mul_eq_mul_of_conjTranspose_mul {m n : ℕ} {A S : Matrix (Fin m) (Fin n) ℂ[ε]}
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hrect : Vᴴ * A * U = S) : A * U = V * S := by
  rw [← hrect, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.mul_conjTranspose_self, Matrix.one_mul]

private lemma eq_mul_mul_conjTranspose_of_conjTranspose_mul_mul {m n : ℕ}
    {A S : Matrix (Fin m) (Fin n) ℂ[ε]} {V : Matrix (Fin m) (Fin m) ℂ[ε]}
    {U : Matrix (Fin n) (Fin n) ℂ[ε]} (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hrect : Vᴴ * A * U = S) : A = V * S * Uᴴ := by
  rw [← mul_eq_mul_of_conjTranspose_mul hV hrect, Matrix.mul_assoc, hU.mul_conjTranspose_self,
    Matrix.mul_one]

private lemma conjTranspose_mul_mul_eq_of_eq_mul_mul_conjTranspose {m n : ℕ}
    {A S : Matrix (Fin m) (Fin n) ℂ[ε]} {V : Matrix (Fin m) (Fin m) ℂ[ε]}
    {U : Matrix (Fin n) (Fin n) ℂ[ε]} (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * S * Uᴴ) : Vᴴ * A * U = S := by
  rw [hA]
  calc Vᴴ * (V * S * Uᴴ) * U = (Vᴴ * V) * S * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = S := by rw [hV, hU, Matrix.one_mul, Matrix.mul_one]

/-- The Frobenius norm of a rectangular diagonal dual complex matrix `rectDiagonal m n f` with
`t ≤ min m n` equals the dual vector `2`-norm `dualVecNorm f`. -/
theorem dualFrobNorm_rectDiagonal_of_le {m n t : ℕ} (ht : t ≤ min m n) (f : Fin t → ℂ[ε]) :
    dualFrobNorm (rectDiagonal m n f) = dualVecNorm f := by
  rw [dualFrobNorm_eq_dualVecNorm_uncurry]
  let e : Fin t ↪ Fin m × Fin n :=
    ⟨fun k ↦ (Fin.castLE (ht.trans (min_le_left m n)) k,
      Fin.castLE (ht.trans (min_le_right m n)) k),
      fun _ _ h ↦ Fin.ext (by simpa using congrArg (fun p : Fin m × Fin n ↦ (p.1 : ℕ)) h)⟩
  refine dualVecNorm_eq_of_emb_zero_outside e (Function.uncurry (rectDiagonal m n f)) f
    (fun k ↦ by
      change rectDiagonal m n f _ _ = f k
      rw [rectDiagonal_apply_same m n f _ _ rfl k.2]; exact congrArg f (Fin.ext rfl))
    (fun ⟨i, j⟩ hne ↦ ?_)
  change rectDiagonal m n f i j = 0
  by_cases hij : (i : ℕ) = (j : ℕ)
  · by_cases hi : (i : ℕ) < t
    · exact False.elim (hne ⟨i, hi⟩ (Prod.ext (Fin.ext rfl) (Fin.ext hij)))
    · exact rectDiagonal_apply_of_ge m n f (not_lt.mp hi)
  · exact rectDiagonal_apply_ne m n f hij

/-- The Frobenius norm of `rectDiagonal m n f` (`f : Fin (min m n) → ℂ[ε]`) equals
`dualVecNorm f`. -/
@[simp, grind =]
theorem dualFrobNorm_rectDiagonal {m n : ℕ} (f : Fin (min m n) → ℂ[ε]) :
    dualFrobNorm (rectDiagonal m n f) = dualVecNorm f :=
  dualFrobNorm_rectDiagonal_of_le le_rfl f

/-- The dual Frobenius norm of any `A : Matrix (Fin m) (Fin n) ℂ[ε]` equals the dual vector
`2`-norm of its dual singular values `dualSingularValues A`. -/
theorem dualFrobNorm_eq_dualVecNorm_dualSingularValues {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualFrobNorm A = dualVecNorm (ofReal ∘ dualSingularValues A) := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal A
  rw [← dualFrobNorm_unitary_mul_mul_unitary hVhat.conjTranspose hUhat A, hrect,
    dualFrobNorm_rectDiagonal]

/-- Restricted to the `dualRank A` strictly positive singular values, `dualFrobNorm A` equals the
dual vector `2`-norm of `dualSingularValues A` on `Fin (dualRank A)`. -/
theorem dualFrobNorm_eq_dualVecNorm_dualSingularValues_dualRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualFrobNorm A = dualVecNorm (fun j : Fin (dualRank A) ↦
      ofReal (dualSingularValues A ⟨j, lt_of_lt_of_le j.2 (dualRank_le_min A)⟩)) := by
  obtain ⟨Vhat, Uhat, mu, hVhat, hUhat, _, _, _, hrect, hmu⟩ := exists_dualSVD_dualARank_dualRank A
  rw [← dualFrobNorm_unitary_mul_mul_unitary hVhat.conjTranspose hUhat A, hrect,
    dualFrobNorm_rectDiagonal_of_le (dualRank_le_min A)]
  exact congrArg dualVecNorm (funext fun j ↦ by simp [hmu j])

end FrobeniusSingularValues

/-! ### 2. Variational singular-value characterizations -/

section VariationalCharacterization

variable {m n : ℕ}

private lemma dualVecNorm_mulVec_eq_of_svd {C : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hrect : Vhatᴴ * C * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues C))
    (z : Fin n → ℂ[ε]) :
    dualVecNorm (C *ᵥ z) =
      dualVecNorm (fun i : Fin (min m n) ↦
        ofReal (dualSingularValues C i) *
          (Uhatᴴ *ᵥ z) (Fin.castLE (min_le_right m n) i)) := by
  have hC := eq_mul_mul_conjTranspose_of_conjTranspose_mul_mul hVhat hUhat hrect
  conv_lhs => rw [hC]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ((isDualUnitary_iff_isPartiallyDualUnitary Vhat).mp hVhat).dualVecNorm_mulVec]
  refine dualVecNorm_eq_of_emb_zero_outside
    ⟨Fin.castLE (min_le_left m n), Fin.castLE_injective (min_le_left m n)⟩ _ _
    (fun i ↦ by
      rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨i.2, lt_of_lt_of_le i.2 (min_le_right m n)⟩]
      rfl)
    (fun i hi ↦ by
      rw [rectDiagonal_mulVec_apply]; exact dite_eq_right fun h ↦ hi ⟨i, h.1⟩ (Fin.ext rfl))

/-- Variational upper bound on `dualVecNorm (C *ᵥ z)`: if `Vhatᴴ * C * Uhat =
rectDiagonal m n (ofReal ∘ dualSingularValues C)` and `z` is a unit dual vector
orthogonal to the first `j` columns of `Uhat`, then
`dualVecNorm (C *ᵥ z) ≤ dualSingularValues C j`. -/
theorem dualVecNorm_mulVec_le_of_orth_cols {C : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hrect : Vhatᴴ * C * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues C))
    (j : Fin (min m n)) {z : Fin n → ℂ[ε]} (hz : IsUnitDualVec z)
    (horth : ∀ i : Fin n, (i : ℕ) < (j : ℕ) → star (fun r ↦ Uhat r i) ⬝ᵥ z = 0) :
    dualVecNorm (C *ᵥ z) ≤ dualSingularValues C j := by
  let a : Fin n → ℂ[ε] := Uhatᴴ *ᵥ z
  have ha_unit : dualVecNorm a = 1 := by
    rw [((isDualUnitary_iff_isPartiallyDualUnitary Uhatᴴ).mp
      hUhat.conjTranspose).dualVecNorm_mulVec]
    exact (isUnitDualVec_iff z).mp hz
  have ha_zero : ∀ i : Fin n, (i : ℕ) < (j : ℕ) → a i = 0 := fun i hi ↦ by
    simpa [a, mulVec, dotProduct, conjTranspose_apply] using horth i hi
  rw [dualVecNorm_mulVec_eq_of_svd hVhat hUhat hrect z]
  calc dualVecNorm (fun i : Fin (min m n) ↦
          ofReal (dualSingularValues C i) * a (Fin.castLE (min_le_right m n) i))
      ≤ dualVecNorm (ofReal (dualSingularValues C j) •
          fun i : Fin (min m n) ↦ a (Fin.castLE (min_le_right m n) i)) := by
          refine dualVecNorm_le_of_dualAbs_le fun i ↦ ?_
          by_cases hij : (i : ℕ) < (j : ℕ)
          · simp [ha_zero (Fin.castLE (min_le_right m n) i) hij]
          · rw [Pi.smul_apply, smul_eq_mul, dualAbs_mul, dualAbs_mul,
              dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg C i),
              dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg C j)]
            exact dualMul_le_mul_of_nonneg_right
              (antitone_dualSingularValues C (Fin.le_iff_val_le_val.mpr (not_lt.mp hij)))
              (dualAbs_nonneg _)
    _ = dualSingularValues C j *
          dualVecNorm (fun i : Fin (min m n) ↦ a (Fin.castLE (min_le_right m n) i)) := by
          rw [dualVecNorm_smul,
            dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg C j)]
    _ ≤ dualSingularValues C j * dualVecNorm a :=
          dualMul_le_mul_of_nonneg_left
            (dualVecNorm_comp_castLE_le (min_le_right m n) a) (dualSingularValues_nonneg C j)
    _ = dualSingularValues C j := by rw [ha_unit, mul_one]

/-- Applying `C` to the `j`-th right singular column of `Uhat` in a dual SVD attains
`dualSingularValues C j`. -/
theorem dualVecNorm_mulVec_col_eq_dualSingularValues {C : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hVhat : IsDualUnitary Vhat)
    (hrect : Vhatᴴ * C * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues C))
    (j : Fin (min m n)) :
    dualVecNorm (C *ᵥ fun r ↦ Uhat r (Fin.castLE (min_le_right m n) j)) =
      dualSingularValues C j := by
  have hcol : C *ᵥ (fun r ↦ Uhat r (Fin.castLE (min_le_right m n) j)) =
      ofReal (dualSingularValues C j) •
        fun r ↦ Vhat r (Fin.castLE (min_le_left m n) j) := funext fun r ↦ by
    have hmul := congr_fun₂ (mul_eq_mul_of_conjTranspose_mul hVhat hrect) r
      (Fin.castLE (min_le_right m n) j)
    rw [mul_rectDiagonal_apply,
      dite_eq_left ⟨lt_of_lt_of_le j.2 (min_le_left m n), j.2⟩] at hmul
    change (C * Uhat) r (Fin.castLE (min_le_right m n) j) = _
    rw [hmul, Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_comm]; rfl
  rw [hcol, dualVecNorm_smul,
    dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg C j),
    (isUnitDualVec_iff _).mp
      (((isDualUnitary_iff_isPartiallyDualUnitary Vhat).mp hVhat).isUnitDualVec_col _), mul_one]

/-- Variational characterization of `dualSingularValues C j` as the maximum of
`dualVecNorm (C *ᵥ z)` over unit dual vectors `z` orthogonal to the first `j` columns
of `Uhat`. -/
theorem isGreatest_dualVecNorm_mulVec_unit_orth {C : Matrix (Fin m) (Fin n) ℂ[ε]}
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hVhat : IsDualUnitary Vhat) (hUhat : IsDualUnitary Uhat)
    (hrect : Vhatᴴ * C * Uhat = rectDiagonal m n (ofReal ∘ dualSingularValues C))
    (j : Fin (min m n)) :
    IsGreatest
      ((fun z : Fin n → ℂ[ε] ↦ dualVecNorm (C *ᵥ z)) ''
        {z : Fin n → ℂ[ε] | IsUnitDualVec z ∧
          ∀ i : Fin n, (i : ℕ) < (j : ℕ) → star (fun r ↦ Uhat r i) ⬝ᵥ z = 0})
      (dualSingularValues C j) := by
  have hU_pu := (isDualUnitary_iff_isPartiallyDualUnitary Uhat).mp hUhat
  refine ⟨⟨fun r ↦ Uhat r (Fin.castLE (min_le_right m n) j),
      ⟨hU_pu.isUnitDualVec_col _, fun i hi ↦ hU_pu.2 i _ (fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega)⟩,
      dualVecNorm_mulVec_col_eq_dualSingularValues hVhat hrect j⟩, ?_⟩
  rintro _ ⟨z, ⟨hz, horth⟩, rfl⟩
  exact dualVecNorm_mulVec_le_of_orth_cols hVhat hUhat hrect j hz horth

/-- Variational characterization of the largest dual singular value `dualSingularValues C ⟨0, hmn⟩`
as the maximum of `dualVecNorm (C *ᵥ z)` over all unit dual vectors `z`. -/
theorem isGreatest_dualVecNorm_mulVec_unit (C : Matrix (Fin m) (Fin n) ℂ[ε]) (hmn : 0 < min m n) :
    IsGreatest
      ((fun z : Fin n → ℂ[ε] ↦ dualVecNorm (C *ᵥ z)) ''
        {z : Fin n → ℂ[ε] | IsUnitDualVec z})
      (dualSingularValues C ⟨0, hmn⟩) := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal C
  have h0 := isGreatest_dualVecNorm_mulVec_unit_orth hVhat hUhat hrect ⟨0, hmn⟩
  rwa [show {z : Fin n → ℂ[ε] | IsUnitDualVec z ∧
        ∀ i : Fin n, (i : ℕ) < (⟨0, hmn⟩ : Fin (min m n)).1 →
          star (fun r ↦ Uhat r i) ⬝ᵥ z = 0} =
      {z : Fin n → ℂ[ε] | IsUnitDualVec z} by ext z; simp] at h0

end VariationalCharacterization

/-! ### 3. Kernel unit vectors and singular-value interlacing -/

section SingularValueInterlacing

private lemma isPartiallyDualUnitary_submatrix_of_injective {n : ℕ} {α : Type*}
    {U : Matrix (Fin n) (Fin n) ℂ[ε]} (hU : IsDualUnitary U) {f : α → Fin n}
    (hf : Function.Injective f) :
    IsPartiallyDualUnitary (U.submatrix id f) := by
  classical
  rw [isPartiallyDualUnitary_iff]; refine Matrix.ext fun a b ↦ ?_
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hf.eq_iff] using
    congr_fun₂ ((isDualUnitary_def U).mp hU) (f a) (f b)

/-- Every rank-deficient dual complex matrix `M : Matrix (Fin p) (Fin q) ℂ[ε]` (`dualRank M < q`)
admits a unit dual complex vector `w : Fin q → ℂ[ε]` in its right kernel (`M *ᵥ w = 0`). -/
theorem exists_isUnitDualVec_mulVec_eq_zero_of_dualRank_lt {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℂ[ε]) (hr : dualRank M < q) :
    ∃ w : Fin q → ℂ[ε], IsUnitDualVec w ∧ M *ᵥ w = 0 := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal M
  let idx : Fin q := ⟨q - 1, by omega⟩
  refine ⟨fun r ↦ Uhat r idx,
    ((isDualUnitary_iff_isPartiallyDualUnitary Uhat).mp hUhat).isUnitDualVec_col idx, ?_⟩
  funext i; change (M * Uhat) i idx = 0
  rw [mul_eq_mul_of_conjTranspose_mul hVhat hrect, mul_rectDiagonal_apply]; split_ifs with h
  · rw [Function.comp_apply,
      (dualSingularValues_eq_zero_iff_dualRank_le M ⟨idx, h.2⟩).mpr (by dsimp [idx]; omega),
      map_zero, mul_zero]
  · rfl

/-- Singular-value interlacing for low-rank perturbations: if `dualRank B ≤ k` and
`k + j < min m n`, then
`dualSingularValues A ⟨k + j, h⟩ ≤ dualSingularValues (A - B) ⟨j, _⟩`. -/
theorem dualSingularValues_le_sub_of_dualRank_le {m n k j : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℂ[ε]) (hB : dualRank B ≤ k) (h : k + j < min m n) :
    dualSingularValues A ⟨k + j, h⟩ ≤
      dualSingularValues (A - B) ⟨j, lt_of_le_of_lt (Nat.le_add_left j k) h⟩ := by
  set C : Matrix (Fin m) (Fin n) ℂ[ε] := A - B
  have hj_min : j < min m n := lt_of_le_of_lt (Nat.le_add_left j k) h
  have hp_min : k + j + 1 ≤ min m n := h
  have hp_n : k + j + 1 ≤ n := hp_min.trans (min_le_right m n)
  obtain ⟨V_A, U_A, hV_A, hU_A, hrect_A⟩ := exists_dualSVD_rectDiagonal A
  obtain ⟨V_C, U_C, hV_C, hU_C, hrect_C⟩ := exists_dualSVD_rectDiagonal C
  let Y : Matrix (Fin j) (Fin n) ℂ[ε] :=
    Matrix.of fun s r ↦ star (U_C r (Fin.castLE (hj_min.le.trans (min_le_right m n)) s))
  let U_A_sub : Matrix (Fin n) (Fin (k + j + 1)) ℂ[ε] := U_A.submatrix id (Fin.castLE hp_n)
  have hU_A_sub : IsPartiallyDualUnitary U_A_sub :=
    isPartiallyDualUnitary_submatrix_of_injective hU_A (Fin.castLE_injective hp_n)
  have hr_Bj : dualRank (stackDualRows B Y * U_A_sub) < k + j + 1 := by
    have h1 := dualRank_mul_le_left (stackDualRows B Y) U_A_sub
    have h2 := dualRank_stackDualRows_le B Y
    have h3 := dualRank_le_left Y
    omega
  obtain ⟨w, hw_unit, hw_ker⟩ := exists_isUnitDualVec_mulVec_eq_zero_of_dualRank_lt _ hr_Bj
  let z : Fin n → ℂ[ε] := U_A_sub *ᵥ w
  have hz_unit : IsUnitDualVec z := by
    rw [isUnitDualVec_iff, hU_A_sub.dualVecNorm_mulVec w]
    exact (isUnitDualVec_iff w).mp hw_unit
  have hadd : (Fin.addCases (B *ᵥ z) (Y *ᵥ z) : Fin (m + j) → ℂ[ε]) = 0 := by
    rw [← stackDualRows_mulVec, Matrix.mulVec_mulVec]; exact hw_ker
  have hBz : B *ᵥ z = 0 := funext fun i ↦ by simpa using congrFun hadd (Fin.castAdd j i)
  have hz_orth : ∀ i : Fin n, (i : ℕ) < j → star (fun r ↦ U_C r i) ⬝ᵥ z = 0 := fun i hi ↦ by
    have hs := congrFun hadd (Fin.natAdd m ⟨i, hi⟩)
    rw [Fin.addCases_right] at hs
    simpa [Y, mulVec, dotProduct] using hs
  have hupper : dualVecNorm (A *ᵥ z) ≤ dualSingularValues C ⟨j, hj_min⟩ := by
    simpa [C, Matrix.sub_mulVec, hBz] using
      dualVecNorm_mulVec_le_of_orth_cols hV_C hU_C hrect_C ⟨j, hj_min⟩ hz_unit hz_orth
  have hUAH_z : U_Aᴴ *ᵥ z =
      fun i : Fin n ↦ if hi : (i : ℕ) < k + j + 1 then w ⟨i, hi⟩ else 0 := by
    funext i
    rw [show U_Aᴴ *ᵥ z = (U_Aᴴ * U_A_sub) *ᵥ w from Matrix.mulVec_mulVec w U_Aᴴ U_A_sub,
      mulVec, dotProduct]
    have hentry : ∀ a : Fin (k + j + 1),
        (U_Aᴴ * U_A_sub) i a = if i = Fin.castLE hp_n a then 1 else 0 := fun a ↦ by
      simpa [U_A_sub, Matrix.mul_apply, Matrix.one_apply] using
        congr_fun₂ ((isDualUnitary_def U_A).mp hU_A) i (Fin.castLE hp_n a)
    simp_rw [hentry]
    by_cases hi : (i : ℕ) < k + j + 1
    · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i, hi⟩ : Fin (k + j + 1))
        (fun a _ ha ↦ by
          simp [show i ≠ Fin.castLE hp_n a from fun heq ↦ ha (Fin.ext (congrArg Fin.val heq).symm)])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun a _ ↦ by
        simp [show i ≠ Fin.castLE hp_n a from fun heq ↦ hi (heq ▸ a.2)]
  have hAz_norm : dualVecNorm (A *ᵥ z) =
      dualVecNorm (fun i : Fin (k + j + 1) ↦
        ofReal (dualSingularValues A (Fin.castLE hp_min i)) * w i) := by
    rw [dualVecNorm_mulVec_eq_of_svd hV_A hU_A hrect_A z, hUAH_z]
    refine dualVecNorm_eq_of_emb_zero_outside ⟨Fin.castLE hp_min, Fin.castLE_injective hp_min⟩ _ _
      (fun i ↦ by simp [i.2])
      (fun i hi ↦ by simp [show ¬(i : ℕ) < k + j + 1 from fun hlt ↦ hi ⟨i, hlt⟩ (Fin.ext rfl)])
  have hlower : dualSingularValues A ⟨k + j, h⟩ ≤ dualVecNorm (A *ᵥ z) := by
    rw [hAz_norm]
    have hsmul : dualVecNorm (ofReal (dualSingularValues A ⟨k + j, h⟩) • w) =
        dualSingularValues A ⟨k + j, h⟩ := by
      rw [dualVecNorm_smul,
        dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg A _),
        (isUnitDualVec_iff w).mp hw_unit, mul_one]
    refine hsmul ▸ dualVecNorm_le_of_dualAbs_le fun i ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, dualAbs_mul, dualAbs_mul,
      dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg A _),
      dualAbs_ofReal_of_nonneg (dualSingularValues_nonneg A _)]
    exact dualMul_le_mul_of_nonneg_right
      (antitone_dualSingularValues A (Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_castLE]; omega)))
      (dualAbs_nonneg _)
  exact hlower.trans hupper

/-- Tail-singular-value lower bound for any low-rank approximation: whenever `dualRank B ≤ k`, the
dual `2`-norm of the trailing singular values `(dualSingularValues A i)_{i ≥ k}` is at most
`dualFrobNorm (A - B)`. -/
theorem dualVecNorm_tail_dualSingularValues_le_dualFrobNorm_sub {m n k : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℂ[ε]) (hB : dualRank B ≤ k) :
    dualVecNorm (fun i : Fin (min m n) ↦
        if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) ≤
      dualFrobNorm (A - B) := by
  by_cases hk : k ≤ min m n
  · rw [dualFrobNorm_eq_dualVecNorm_dualSingularValues (A - B),
      dualVecNorm_tail_eq hk le_rfl (fun i ↦ ofReal (dualSingularValues A i))
        (fun i hi ↦ (not_lt.mpr hi i.2).elim)]
    let u : Fin (min m n) → ℝ[ε] := fun j ↦
      if hj : (j : ℕ) < min m n - k then dualSingularValues A ⟨k + j, by omega⟩ else 0
    have hu_eq : dualVecNorm (ofReal ∘ u) =
        dualVecNorm (fun j : Fin (min m n - k) ↦
          ofReal (dualSingularValues A ⟨k + j, by omega⟩)) :=
      dualVecNorm_eq_of_emb_zero_outside
        ⟨Fin.castLE (Nat.sub_le (min m n) k), Fin.castLE_injective _⟩ _ _
        (fun j ↦ by simp [u, j.2])
        (fun i hi ↦ by
          simp [u, show ¬(i : ℕ) < min m n - k from fun hlt ↦ hi ⟨i, hlt⟩ (Fin.ext rfl)])
    rw [← hu_eq]
    refine dualVecNorm_ofReal_mono
      (fun j ↦ by dsimp only [u]; split_ifs; exacts [dualSingularValues_nonneg A _, le_rfl])
      (fun j ↦ by
        dsimp only [u]; split_ifs with hj
        · exact dualSingularValues_le_sub_of_dualRank_le A B hB (by omega)
        · exact dualSingularValues_nonneg (A - B) j)
  · have hzero : (fun i : Fin (min m n) ↦
        if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) = 0 :=
      funext fun i ↦ by rw [ite_eq_left (by omega : (i : ℕ) < k)]; rfl
    rw [hzero, dualVecNorm_zero]; exact dualFrobNorm_nonneg (A - B)

end SingularValueInterlacing

/-! ### 4. Matrix truncated SVD and dual complex Eckart–Young theorem -/

section MatrixTruncatedSVD

variable {m n k : ℕ}

private lemma submatrix_mul_rectDiagonal_mul_submatrix_conjTranspose {α : Type*} [Fintype α]
    (V : Matrix (Fin m) (Fin m) ℂ[ε]) (d : Fin (min m n) → ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) (f : α → Fin (min m n)) (hf : Function.Injective f) :
    let fV : α → Fin m := fun a ↦ Fin.castLE (min_le_left m n) (f a)
    let fU : α → Fin n := fun a ↦ Fin.castLE (min_le_right m n) (f a)
    (V.submatrix id fV * (rectDiagonal m n d).submatrix fV fU * (U.submatrix id fU)ᴴ =
      ∑ a : α, d (f a) • vecMulVec (fun i ↦ V i (fV a)) (star fun l ↦ U l (fU a))) ∧
    (∀ (P : Fin (min m n) → Prop) [DecidablePred P], (∀ j, P j ↔ ∃ a, f a = j) →
      V.submatrix id fV * (rectDiagonal m n d).submatrix fV fU * (U.submatrix id fU)ᴴ =
        V * rectDiagonal m n (fun j : Fin (min m n) ↦ if P j then d j else 0) * Uᴴ) := by
  classical
  intro fV fU
  have hsum :
      V.submatrix id fV * (rectDiagonal m n d).submatrix fV fU * (U.submatrix id fU)ᴴ =
        ∑ a : α, d (f a) • vecMulVec (fun i ↦ V i (fV a)) (star fun l ↦ U l (fU a)) :=
    Matrix.ext fun i l ↦ by
      rw [Matrix.mul_apply, Matrix.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp only [submatrix_apply, id_eq, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
          Pi.star_apply, smul_eq_mul]
        rw [rectDiagonal_apply_same m n d (fV b) (fU b) rfl (f b).2,
          show (⟨(fV b : ℕ), (f b).2⟩ : Fin (min m n)) = f b from Fin.ext rfl]; ring
      · intro a _ hab; simp only [submatrix_apply, id_eq]
        rw [rectDiagonal_apply_ne m n d (fun heq ↦ hab (hf (Fin.ext heq))), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
  refine ⟨hsum, fun P _ hP ↦ hsum.trans (Matrix.ext fun i l ↦ ?_)⟩
  rw [Matrix.sum_apply, Matrix.mul_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ ∃ a : α, (f a : ℕ) = c)]
  have htail : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬∃ a : α, (f a : ℕ) = c),
      (V * rectDiagonal m n (fun j : Fin (min m n) ↦ if P j then d j else 0)) i c * Uᴴ c l = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [mul_rectDiagonal_apply]
      by_cases h : (c : ℕ) < m ∧ (c : ℕ) < min m n
      · rw [dite_eq_left h, ite_eq_right (fun hp ↦ by
          obtain ⟨a, ha⟩ := (hP ⟨c, h.2⟩).mp hp
          exact (Finset.mem_filter.mp hc).2 ⟨a, congrArg Fin.val ha⟩), mul_zero, zero_mul]
      · rw [dite_eq_right h, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_bij (fun a _ ↦ fU a)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩)
    (fun _ _ _ _ h ↦ hf (Fin.ext (by simpa [fU] using congrArg Fin.val h)))
    (fun c hc ↦ by
      rcases (Finset.mem_filter.mp hc).2 with ⟨a, ha⟩; exact ⟨a, Finset.mem_univ _, Fin.ext ha⟩)
    (fun a _ ↦ ?_)
  rw [mul_rectDiagonal_apply, dite_eq_left ⟨lt_of_lt_of_le (f a).2 (min_le_left m n), (f a).2⟩,
    show (⟨(fU a : ℕ), (f a).2⟩ : Fin (min m n)) = f a from Fin.ext rfl,
    show (⟨(fU a : ℕ), lt_of_lt_of_le (f a).2 (min_le_left m n)⟩ : Fin m) = fV a from Fin.ext rfl,
    ite_eq_left ((hP (f a)).mpr ⟨a, rfl⟩), conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]; ring

/-- Matrix-slice rank-`k` truncated SVD `V_{:, 1:k} S_{1:k, 1:k} (U_{:, 1:k})ᴴ` for `k ≤ m` and
`k ≤ n`. -/
def dualSvdTruncSub (hk_m : k ≤ m) (hk_n : k ≤ n) (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (S : Matrix (Fin m) (Fin n) ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε]) :
    Matrix (Fin m) (Fin n) ℂ[ε] :=
  V.submatrix id (Fin.castLE hk_m) * S.submatrix (Fin.castLE hk_m) (Fin.castLE hk_n) *
    (U.submatrix id (Fin.castLE hk_n))ᴴ

/-- Definitional formula for `dualSvdTruncSub`. -/
theorem dualSvdTruncSub_def (hk_m : k ≤ m) (hk_n : k ≤ n) (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (S : Matrix (Fin m) (Fin n) ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε]) :
    dualSvdTruncSub hk_m hk_n V S U =
      V.submatrix id (Fin.castLE hk_m) * S.submatrix (Fin.castLE hk_m) (Fin.castLE hk_n) *
        (U.submatrix id (Fin.castLE hk_n))ᴴ := by rfl

/-- Totalized rank-`k` truncated SVD of `V * S * Uᴴ` for arbitrary `k : ℕ`, defined as
`dualSvdTruncSub` at `min k (min m n)`. -/
def dualSvdTrunc (V : Matrix (Fin m) (Fin m) ℂ[ε]) (S : Matrix (Fin m) (Fin n) ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) (k : ℕ) : Matrix (Fin m) (Fin n) ℂ[ε] :=
  dualSvdTruncSub ((min_le_right k (min m n)).trans (min_le_left m n))
    ((min_le_right k (min m n)).trans (min_le_right m n)) V S U

/-- Definitional formula for `dualSvdTrunc`. -/
theorem dualSvdTrunc_def (V : Matrix (Fin m) (Fin m) ℂ[ε]) (S : Matrix (Fin m) (Fin n) ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) (k : ℕ) :
    dualSvdTrunc V S U k =
      dualSvdTruncSub ((min_le_right k (min m n)).trans (min_le_left m n))
        ((min_le_right k (min m n)).trans (min_le_right m n)) V S U := by rfl

/-- Whenever `k ≤ m` and `k ≤ n`, `dualSvdTruncSub hk_m hk_n V S U` equals `dualSvdTrunc V S U k`.
-/
theorem dualSvdTruncSub_eq_dualSvdTrunc (hk_m : k ≤ m) (hk_n : k ≤ n)
    (V : Matrix (Fin m) (Fin m) ℂ[ε]) (S : Matrix (Fin m) (Fin n) ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) :
    dualSvdTruncSub hk_m hk_n V S U = dualSvdTrunc V S U k := by
  have hk_eq : min k (min m n) = k := min_eq_left (le_min hk_m hk_n)
  rw [dualSvdTrunc_def, dualSvdTruncSub_def, dualSvdTruncSub_def]
  refine Matrix.ext fun i l ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Equiv.sum_comp (finCongr hk_eq) _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  congr 1; rw [Matrix.mul_apply, Matrix.mul_apply]; exact (Equiv.sum_comp (finCongr hk_eq) _).symm

@[simp, grind =]
theorem dualSvdTrunc_zero (V : Matrix (Fin m) (Fin m) ℂ[ε]) (S : Matrix (Fin m) (Fin n) ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) : dualSvdTrunc V S U 0 = 0 := by
  rw [dualSvdTrunc_def, dualSvdTruncSub_def]; exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

/-- On `rectDiagonal m n d`, `dualSvdTruncSub hk_m hk_n` keeps the first `k` diagonal entries. -/
theorem dualSvdTruncSub_rectDiagonal (hk_m : k ≤ m) (hk_n : k ≤ n)
    (V : Matrix (Fin m) (Fin m) ℂ[ε]) (d : Fin (min m n) → ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) :
    dualSvdTruncSub hk_m hk_n V (rectDiagonal m n d) U =
      V * rectDiagonal m n (fun j : Fin (min m n) ↦ if (j : ℕ) < k then d j else 0) * Uᴴ := by
  rw [dualSvdTruncSub_def]
  exact (submatrix_mul_rectDiagonal_mul_submatrix_conjTranspose V d U
    (Fin.castLE (le_min hk_m hk_n)) (Fin.castLE_injective _)).2 (fun j ↦ (j : ℕ) < k)
    (fun j ↦ ⟨fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩)

/-- Outer-product sum expansion of `dualSvdTruncSub hk_m hk_n` on `rectDiagonal m n d`. -/
theorem dualSvdTruncSub_rectDiagonal_eq_sum_vecMulVec (hk_m : k ≤ m) (hk_n : k ≤ n)
    (V : Matrix (Fin m) (Fin m) ℂ[ε]) (d : Fin (min m n) → ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) :
    dualSvdTruncSub hk_m hk_n V (rectDiagonal m n d) U =
      ∑ j : Fin k, d (Fin.castLE (le_min hk_m hk_n) j) •
        vecMulVec (fun i ↦ V i (Fin.castLE hk_m j)) (star fun l ↦ U l (Fin.castLE hk_n j)) := by
  rw [dualSvdTruncSub_def]
  exact (submatrix_mul_rectDiagonal_mul_submatrix_conjTranspose V d U
    (Fin.castLE (le_min hk_m hk_n)) (Fin.castLE_injective _)).1

/-- On `rectDiagonal m n d`, `dualSvdTrunc` at arbitrary `k` keeps entries at index `< k`. -/
theorem dualSvdTrunc_rectDiagonal (V : Matrix (Fin m) (Fin m) ℂ[ε]) (d : Fin (min m n) → ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) (k : ℕ) :
    dualSvdTrunc V (rectDiagonal m n d) U k =
      V * rectDiagonal m n (fun j : Fin (min m n) ↦ if (j : ℕ) < k then d j else 0) * Uᴴ := by
  rw [dualSvdTrunc_def, dualSvdTruncSub_rectDiagonal]; congr 2; congr 1; funext j
  by_cases hj : (j : ℕ) < k
  · rw [ite_eq_left (lt_min hj j.2), ite_eq_left hj]
  · rw [ite_eq_right (fun h ↦ hj (lt_of_lt_of_le h (min_le_left _ _))), ite_eq_right hj]

/-- Dual singular values of `dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k`.
-/
theorem dualSingularValues_dualSvdTrunc (A : Matrix (Fin m) (Fin n) ℂ[ε])
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U) (k : ℕ) :
    dualSingularValues (dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A))
        U k) = fun i : Fin (min m n) ↦ if (i : ℕ) < k then dualSingularValues A i else 0 := by
  let μ_k : Fin (min m n) → ℝ[ε] := fun i ↦ if (i : ℕ) < k then dualSingularValues A i else 0
  have hμ_nn : ∀ i, 0 ≤ μ_k i := fun i ↦ by
    dsimp only [μ_k]; split_ifs; exacts [dualSingularValues_nonneg A i, le_rfl]
  have hμ_anti : Antitone μ_k := fun i₁ i₂ hij ↦ by
    dsimp only [μ_k]
    by_cases h₁ : (i₁ : ℕ) < k <;> by_cases h₂ : (i₂ : ℕ) < k
    · rw [ite_eq_left h₁, ite_eq_left h₂]; exact antitone_dualSingularValues A hij
    · rw [ite_eq_left h₁, ite_eq_right h₂]; exact dualSingularValues_nonneg A i₁
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) h₂) h₁
    · rw [ite_eq_right h₁, ite_eq_right h₂]
  have hfac : dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k =
      V * rectDiagonal m n (ofReal ∘ μ_k) * Uᴴ := by
    rw [dualSvdTrunc_rectDiagonal]; congr 2; congr 1; funext i
    dsimp only [Function.comp_apply, μ_k]; split_ifs <;> simp
  exact (dualSingularValues_eq_of_unitary_rectDiagonal hV hU hμ_anti hμ_nn
    (conjTranspose_mul_mul_eq_of_eq_mul_mul_conjTranspose hV hU hfac)).symm

/-- The dual rank of `dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k` equals
`min k (dualRank A)`. -/
theorem dualRank_dualSvdTrunc (A : Matrix (Fin m) (Fin n) ℂ[ε])
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U) (k : ℕ) :
    dualRank (dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k) =
      min k (dualRank A) := by
  rw [dualRank_def, dualSingularValues_dualSvdTrunc A hV hU k,
    ← card_fin_lt ((min_le_right k (dualRank A)).trans (dualRank_le_min A))]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, lt_dualRank_iff_pos]
  by_cases hi : (i : ℕ) < k <;> simp [hi]

/-- Upper bound `dualRank (dualSvdTrunc ...) ≤ k`. -/
theorem dualRank_dualSvdTrunc_le (A : Matrix (Fin m) (Fin n) ℂ[ε])
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U) (k : ℕ) :
    dualRank (dualSvdTrunc V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k) ≤
      k := (dualRank_dualSvdTrunc A hV hU k).le.trans (min_le_left k (dualRank A))

/-- Frobenius-norm residual of the totalized rank-`k` truncated SVD `dualSvdTrunc`. -/
theorem dualFrobNorm_sub_dualSvdTrunc {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) (k : ℕ) :
    dualFrobNorm (A - dualSvdTrunc V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k) =
      dualVecNorm (fun i : Fin (min m n) ↦
        if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) := by
  set σ := dualSingularValues A
  rw [dualSvdTrunc_rectDiagonal]
  conv_lhs => rw [hA]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, rectDiagonal_sub,
    dualFrobNorm_unitary_mul_mul_unitary hV hU.conjTranspose, dualFrobNorm_rectDiagonal]
  exact congrArg dualVecNorm (funext fun i ↦ by
    simp only [Pi.sub_apply, Function.comp_apply]; split_ifs <;> simp)

/-- **Dual complex Eckart–Young theorem (totalized truncated SVD form)**: for any SVD
`A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ` and any `k : ℕ`,
`dualSvdTrunc V _ U k` minimizes `dualFrobNorm (A - B)` over all `B` with `dualRank B ≤ k`. -/
theorem dualFrobNorm_sub_dualSvdTrunc_le_of_dualRank_le {A B : Matrix (Fin m) (Fin n) ℂ[ε]}
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (hB : dualRank B ≤ k) :
    dualFrobNorm (A - dualSvdTrunc V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U k) ≤
      dualFrobNorm (A - B) := by
  rw [dualFrobNorm_sub_dualSvdTrunc hV hU hA k]
  exact dualVecNorm_tail_dualSingularValues_le_dualFrobNorm_sub A B hB

/-- The dual rank of `dualSvdTruncSub hk_m hk_n` equals `min k (dualRank A)`. -/
theorem dualRank_dualSvdTruncSub (A : Matrix (Fin m) (Fin n) ℂ[ε]) (hk_m : k ≤ m) (hk_n : k ≤ n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U) :
    dualRank (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U) = min k (dualRank A) := by
  rw [dualSvdTruncSub_eq_dualSvdTrunc]; exact dualRank_dualSvdTrunc A hV hU k

/-- Upper bound `dualRank (dualSvdTruncSub ...) ≤ k`. -/
theorem dualRank_dualSvdTruncSub_le (A : Matrix (Fin m) (Fin n) ℂ[ε]) (hk_m : k ≤ m) (hk_n : k ≤ n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U) :
    dualRank (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U) ≤ k :=
  (dualRank_dualSvdTruncSub A hk_m hk_n hV hU).le.trans (min_le_left k (dualRank A))

/-- Frobenius-norm residual of the slice truncation `dualSvdTruncSub hk_m hk_n`. -/
theorem dualFrobNorm_sub_dualSvdTruncSub {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    (hk_m : k ≤ m) (hk_n : k ≤ n) {V : Matrix (Fin m) (Fin m) ℂ[ε]}
    {U : Matrix (Fin n) (Fin n) ℂ[ε]} (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (A - dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U) =
      dualVecNorm (fun i : Fin (min m n) ↦
        if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) := by
  rw [dualSvdTruncSub_eq_dualSvdTrunc]; exact dualFrobNorm_sub_dualSvdTrunc hV hU hA k

/-- **Dual complex Eckart–Young theorem (matrix-slice truncated SVD form)**: for `k ≤ m`, `k ≤ n`,
and any SVD `A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ`,
`dualSvdTruncSub hk_m hk_n V _ U` minimizes `dualFrobNorm (A - B)` over all `B` with
`dualRank B ≤ k`. -/
theorem dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le {A B : Matrix (Fin m) (Fin n) ℂ[ε]}
    (hk_m : k ≤ m) (hk_n : k ≤ n) {V : Matrix (Fin m) (Fin m) ℂ[ε]}
    {U : Matrix (Fin n) (Fin n) ℂ[ε]} (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (hB : dualRank B ≤ k) :
    dualFrobNorm (A - dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U) ≤
      dualFrobNorm (A - B) := by
  rw [dualSvdTruncSub_eq_dualSvdTrunc]
  exact dualFrobNorm_sub_dualSvdTrunc_le_of_dualRank_le hV hU hA hB

end MatrixTruncatedSVD

section OuterProductEckartYoung

variable {m n r k : ℕ}

private lemma sum_vecMulVec_eq_mul_conjTranspose {R : Type*} [CommSemiring R] [StarRing R]
    (u : Matrix (Fin m) (Fin r) R) (v : Matrix (Fin n) (Fin r) R) (c : Fin r → R) :
    (∑ j : Fin r, c j • vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j)) =
      (u * diagonal c) * vᴴ := Matrix.ext fun i l ↦ by
  rw [Matrix.sum_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_diagonal,
    conjTranspose_apply]; ring

private lemma outerProduct_svd_extend {u : Matrix (Fin m) (Fin r) ℂ[ε]}
    {v : Matrix (Fin n) (Fin r) ℂ[ε]} (hu : IsPartiallyDualUnitary u)
    (hv : IsPartiallyDualUnitary v) (μ : Fin r → ℝ[ε]) :
    ∃ (V : Matrix (Fin m) (Fin m) ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε]),
      IsDualUnitary V ∧ IsDualUnitary U ∧
      (∀ (hk : k ≤ r),
        (∑ j : Fin k, ofReal (μ (Fin.castLE hk j)) •
          vecMulVec (fun i ↦ u i (Fin.castLE hk j)) (star fun l ↦ v l (Fin.castLE hk j))) =
        dualSvdTrunc V (rectDiagonal m n (ofReal ∘ fun i : Fin (min m n) ↦
          if hi : (i : ℕ) < r then μ ⟨i, hi⟩ else 0)) U k) ∧
      (∑ j : Fin r, ofReal (μ j) •
          vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j)) =
        V * rectDiagonal m n (ofReal ∘ fun i : Fin (min m n) ↦
          if hi : (i : ℕ) < r then μ ⟨i, hi⟩ else 0) * Uᴴ := by
  have hr_min : r ≤ min m n := le_min hu.le hv.le
  obtain ⟨u₂, hV⟩ := hu.exists_extendDualCols_isDualUnitary hu.le
  obtain ⟨v₂, hU⟩ := hv.exists_extendDualCols_isDualUnitary hv.le
  let V := extendDualCols hu.le u u₂; let U := extendDualCols hv.le v v₂
  let μ_pad : Fin (min m n) → ℝ[ε] := fun i ↦ if hi : (i : ℕ) < r then μ ⟨i, hi⟩ else 0
  have htrunc : ∀ {t : ℕ} (ht : t ≤ r),
      (∑ j : Fin t, ofReal (μ (Fin.castLE ht j)) •
        vecMulVec (fun i ↦ u i (Fin.castLE ht j)) (star fun l ↦ v l (Fin.castLE ht j))) =
      dualSvdTrunc V (rectDiagonal m n (ofReal ∘ μ_pad)) U t := fun {t} ht ↦ by
    have ht_m : t ≤ m := ht.trans hu.le; have ht_n : t ≤ n := ht.trans hv.le
    rw [← dualSvdTruncSub_eq_dualSvdTrunc ht_m ht_n,
      dualSvdTruncSub_rectDiagonal_eq_sum_vecMulVec ht_m ht_n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjr : (j : ℕ) < r := lt_of_lt_of_le j.2 ht
    simp only [Function.comp_apply, μ_pad, Fin.val_castLE, dite_eq_left hjr, V, U]
    congr 1; exact congrArg₂ vecMulVec
      (funext fun i ↦ (extendDualCols_apply_of_lt hu.le u u₂ i (Fin.castLE ht_m j) hjr).symm)
      (congrArg star (funext fun l ↦
        (extendDualCols_apply_of_lt hv.le v v₂ l (Fin.castLE ht_n j) hjr).symm))
  refine ⟨V, U, hV, hU, fun hk ↦ htrunc hk, (htrunc le_rfl).trans ?_⟩
  rw [dualSvdTrunc_rectDiagonal]; congr 2; congr 1; funext i
  by_cases hi : (i : ℕ) < r
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]; simp [hi]

/-- A sum of `k` rank-one outer products `c j • vecMulVec (u · j) (star (v · j))` has `dualRank` at
most `k`. -/
theorem dualRank_sum_vecMulVec_le (u : Matrix (Fin m) (Fin k) ℂ[ε])
    (v : Matrix (Fin n) (Fin k) ℂ[ε]) (c : Fin k → ℂ[ε]) :
    dualRank (∑ j : Fin k, c j • vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j)) ≤ k := by
  rw [sum_vecMulVec_eq_mul_conjTranspose u v c]
  exact (dualRank_mul_le_left _ _).trans (dualRank_le_right _)

/-- Frobenius-norm residual of a `k`-term outer-product SVD truncation: if `u` and `v` are partially
unitary, `hk : k ≤ r`, and `A = ∑ j : Fin r, ofReal (μ j) • u_j v_j^*`, then the Frobenius norm of
`A - A_k` equals the dual `2`-norm of `(ofReal (μ (k + j)))_{j < r - k}`. -/
theorem dualFrobNorm_sub_sum_vecMulVec_eq {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    {u : Matrix (Fin m) (Fin r) ℂ[ε]} {v : Matrix (Fin n) (Fin r) ℂ[ε]} {μ : Fin r → ℝ[ε]}
    (hu : IsPartiallyDualUnitary u) (hv : IsPartiallyDualUnitary v) (hk : k ≤ r)
    (hA : A = ∑ j : Fin r,
      ofReal (μ j) • vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j)) :
    dualFrobNorm (A - ∑ j : Fin k,
        ofReal (μ (Fin.castLE hk j)) •
          vecMulVec (fun i ↦ u i (Fin.castLE hk j)) (star fun l ↦ v l (Fin.castLE hk j))) =
      dualVecNorm (fun j : Fin (r - k) ↦
        ofReal (μ ⟨k + j, by omega⟩)) := by
  obtain ⟨V, U, hV, hU, hAk, hAr⟩ := outerProduct_svd_extend (k := k) hu hv μ
  let μ_pad : Fin (min m n) → ℝ[ε] := fun i ↦ if hi : (i : ℕ) < r then μ ⟨i, hi⟩ else 0
  rw [hA, hAk hk, hAr, dualSvdTrunc_rectDiagonal, ← Matrix.sub_mul, ← Matrix.mul_sub,
    rectDiagonal_sub, dualFrobNorm_unitary_mul_mul_unitary hV hU.conjTranspose,
    dualFrobNorm_rectDiagonal]
  have hsub : ((ofReal ∘ μ_pad) -
      fun j : Fin (min m n) ↦ if (j : ℕ) < k then (ofReal ∘ μ_pad) j else 0) =
      fun j : Fin (min m n) ↦ if (j : ℕ) < k then 0 else ofReal (μ_pad j) :=
    funext fun j ↦ by simp only [Pi.sub_apply, Function.comp_apply]; split_ifs <;> simp
  rw [hsub, dualVecNorm_tail_eq hk (le_min hu.le hv.le) (fun i ↦ ofReal (μ_pad i))
    (fun i hi ↦ by simp [μ_pad, not_lt.mpr hi])]
  exact congrArg dualVecNorm (funext fun j ↦ by
    have hlt : k + (j : ℕ) < r := by omega
    simp [μ_pad, hlt])

/-- **Dual complex Eckart–Young theorem (outer-product SVD form)**: for any outer-product dual SVD
`A = ∑ j : Fin r, ofReal (μ j) • u_j v_j^*` with partially unitary `u, v`, antitone nonnegative
`μ : Fin r → ℝ[ε]`, and `k ≤ r`, the `k`-term truncation `A_k` minimizes `dualFrobNorm (A - B)`
among all dual complex matrices `B` with `dualRank B ≤ k`. -/
theorem dualFrobNorm_sub_sum_vecMulVec_le_of_dualRank_le {A B : Matrix (Fin m) (Fin n) ℂ[ε]}
    {u : Matrix (Fin m) (Fin r) ℂ[ε]} {v : Matrix (Fin n) (Fin r) ℂ[ε]} {μ : Fin r → ℝ[ε]}
    (hu : IsPartiallyDualUnitary u) (hv : IsPartiallyDualUnitary v)
    (hμ_anti : Antitone μ) (hμ_nn : ∀ j, 0 ≤ μ j) (hk : k ≤ r)
    (hA : A = ∑ j : Fin r,
      ofReal (μ j) • vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j))
    (hB : dualRank B ≤ k) :
    dualFrobNorm (A - ∑ j : Fin k,
        ofReal (μ (Fin.castLE hk j)) •
          vecMulVec (fun i ↦ u i (Fin.castLE hk j)) (star fun l ↦ v l (Fin.castLE hk j))) ≤
      dualFrobNorm (A - B) := by
  obtain ⟨V, U, hV, hU, hAk, hAr⟩ := outerProduct_svd_extend (k := k) hu hv μ
  set μ_pad : Fin (min m n) → ℝ[ε] := fun i ↦ if hi : (i : ℕ) < r then μ ⟨i, hi⟩ else 0
  have hμ_nn' : ∀ i, 0 ≤ μ_pad i := fun i ↦ by
    dsimp only [μ_pad]; split_ifs with hi; exacts [hμ_nn ⟨i, hi⟩, le_rfl]
  have hμ_anti' : Antitone μ_pad := fun i₁ i₂ hij ↦ by
    dsimp only [μ_pad]
    by_cases h₁ : (i₁ : ℕ) < r <;> by_cases h₂ : (i₂ : ℕ) < r
    · rw [dite_eq_left h₁, dite_eq_left h₂]; exact hμ_anti hij
    · rw [dite_eq_left h₁, dite_eq_right h₂]; exact hμ_nn ⟨i₁, h₁⟩
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) h₂) h₁
    · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hsv : dualSingularValues A = μ_pad :=
    (dualSingularValues_eq_of_unitary_rectDiagonal hV hU hμ_anti' hμ_nn'
      (conjTranspose_mul_mul_eq_of_eq_mul_mul_conjTranspose hV hU (hA.trans hAr))).symm
  rw [hAk hk, ← hsv]
  exact dualFrobNorm_sub_dualSvdTrunc_le_of_dualRank_le hV hU (hsv.symm ▸ hA.trans hAr) hB

/-- Bundled outer-product form of the dual complex Eckart–Young theorem. -/
theorem eckartYoung_sum_vecMulVec {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    {u : Matrix (Fin m) (Fin r) ℂ[ε]} {v : Matrix (Fin n) (Fin r) ℂ[ε]} {μ : Fin r → ℝ[ε]}
    (hu : IsPartiallyDualUnitary u) (hv : IsPartiallyDualUnitary v)
    (hμ_anti : Antitone μ) (hμ_nn : ∀ j, 0 ≤ μ j) (hk : k ≤ r)
    (hA : A = ∑ j : Fin r,
      ofReal (μ j) • vecMulVec (fun i ↦ u i j) (star fun l ↦ v l j)) :
    let A_k := ∑ j : Fin k,
      ofReal (μ (Fin.castLE hk j)) •
        vecMulVec (fun i ↦ u i (Fin.castLE hk j)) (star fun l ↦ v l (Fin.castLE hk j))
    dualRank A_k ≤ k ∧
      dualFrobNorm (A - A_k) = dualVecNorm (fun j : Fin (r - k) ↦
        ofReal (μ ⟨k + j, by omega⟩)) ∧
      ∀ B : Matrix (Fin m) (Fin n) ℂ[ε], dualRank B ≤ k →
        dualFrobNorm (A - A_k) ≤ dualFrobNorm (A - B) :=
  ⟨dualRank_sum_vecMulVec_le (u.submatrix id (Fin.castLE hk)) (v.submatrix id (Fin.castLE hk))
      (fun j ↦ ofReal (μ (Fin.castLE hk j))),
   dualFrobNorm_sub_sum_vecMulVec_eq hu hv hk hA,
   fun _ hB ↦ dualFrobNorm_sub_sum_vecMulVec_le_of_dualRank_le hu hv hμ_anti hμ_nn hk hA hB⟩

end OuterProductEckartYoung

/-! ### 5. Subset-indexed SVD truncation and non-uniqueness under tied singular values -/

section SubsetTruncatedSVD

variable {m n : ℕ}

/-- Subset-indexed truncated SVD `V_{:, Ω} S_{Ω, Ω} (U_{:, Ω})ᴴ` for `Ω : Finset (Fin (min m n))`.
-/
def dualSvdTruncFinset (V : Matrix (Fin m) (Fin m) ℂ[ε]) (S : Matrix (Fin m) (Fin n) ℂ[ε])
    (U : Matrix (Fin n) (Fin n) ℂ[ε]) (Ω : Finset (Fin (min m n))) :
    Matrix (Fin m) (Fin n) ℂ[ε] :=
  V.submatrix id (fun j : Ω ↦ Fin.castLE (min_le_left m n) j.1) *
    S.submatrix (fun j : Ω ↦ Fin.castLE (min_le_left m n) j.1)
      (fun j : Ω ↦ Fin.castLE (min_le_right m n) j.1) *
    (U.submatrix id (fun j : Ω ↦ Fin.castLE (min_le_right m n) j.1))ᴴ

/-- Definitional formula for `dualSvdTruncFinset`. -/
theorem dualSvdTruncFinset_def (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (S : Matrix (Fin m) (Fin n) ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε])
    (Ω : Finset (Fin (min m n))) :
    dualSvdTruncFinset V S U Ω =
      V.submatrix id (fun j : Ω ↦ Fin.castLE (min_le_left m n) j.1) *
        S.submatrix (fun j : Ω ↦ Fin.castLE (min_le_left m n) j.1)
          (fun j : Ω ↦ Fin.castLE (min_le_right m n) j.1) *
        (U.submatrix id (fun j : Ω ↦ Fin.castLE (min_le_right m n) j.1))ᴴ := by rfl

/-- On `rectDiagonal m n d`, `dualSvdTruncFinset V _ U Ω` keeps entries indexed by `Ω`. -/
theorem dualSvdTruncFinset_rectDiagonal (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (d : Fin (min m n) → ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε])
    (Ω : Finset (Fin (min m n))) :
    dualSvdTruncFinset V (rectDiagonal m n d) U Ω =
      V * rectDiagonal m n (fun j : Fin (min m n) ↦ if j ∈ Ω then d j else 0) * Uᴴ := by
  rw [dualSvdTruncFinset_def]
  exact (submatrix_mul_rectDiagonal_mul_submatrix_conjTranspose V d U
    (fun j : Ω ↦ j.1) Subtype.val_injective).2 (fun j ↦ j ∈ Ω)
    (fun j ↦ ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩)

/-- Equivalence between `dualSvdTruncFinset V (rectDiagonal m n d) U Ω` and the outer-product sum
`∑ j ∈ Ω, d j • vecMulVec (V · j) (star (U · j))`. -/
theorem dualSvdTruncFinset_rectDiagonal_eq_sum_vecMulVec (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (d : Fin (min m n) → ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε])
    (Ω : Finset (Fin (min m n))) :
    dualSvdTruncFinset V (rectDiagonal m n d) U Ω =
      ∑ j ∈ Ω, d j •
        vecMulVec (fun i ↦ V i (Fin.castLE (min_le_left m n) j))
          (star fun l ↦ U l (Fin.castLE (min_le_right m n) j)) := by
  rw [dualSvdTruncFinset_def,
    (submatrix_mul_rectDiagonal_mul_submatrix_conjTranspose V d U
      (fun j : Ω ↦ j.1) Subtype.val_injective).1]
  dsimp only
  exact Finset.sum_coe_sort Ω fun j ↦ d j •
    vecMulVec (fun i ↦ V i (Fin.castLE (min_le_left m n) j))
      (star fun l ↦ U l (Fin.castLE (min_le_right m n) j))

/-- For any `V`, `S`, `U`, and subset `Ω : Finset (Fin (min m n))`,
`dualRank (dualSvdTruncFinset V S U Ω) ≤ Ω.card`. -/
theorem dualRank_dualSvdTruncFinset_le (V : Matrix (Fin m) (Fin m) ℂ[ε])
    (S : Matrix (Fin m) (Fin n) ℂ[ε]) (U : Matrix (Fin n) (Fin n) ℂ[ε])
    (Ω : Finset (Fin (min m n))) :
    dualRank (dualSvdTruncFinset V S U Ω) ≤ Ω.card := by
  let e : Ω ≃ Fin Ω.card := Fintype.equivFinOfCardEq (Fintype.card_coe Ω)
  let fV : Ω → Fin m := fun j ↦ Fin.castLE (min_le_left m n) j.1
  let fU : Ω → Fin n := fun j ↦ Fin.castLE (min_le_right m n) j.1
  let B : Matrix (Fin m) (Fin Ω.card) ℂ[ε] := V.submatrix id (fV ∘ e.symm)
  let C : Matrix (Fin Ω.card) (Fin n) ℂ[ε] :=
    (S.submatrix fV fU * (U.submatrix id fU)ᴴ).submatrix e.symm id
  have hfac : dualSvdTruncFinset V S U Ω = B * C := by
    rw [dualSvdTruncFinset_def, Matrix.mul_assoc]
    exact Matrix.ext fun i l ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply]; exact (Equiv.sum_comp e.symm _).symm
  rw [hfac]; exact (dualRank_mul_le_left B C).trans (dualRank_le_right B)

private lemma swap_fin_val {p : ℕ} {a b : Fin p} (x : Fin p) (hab : (a : ℕ) ≠ (b : ℕ)) :
    (Equiv.swap a b x : ℕ) =
      if (x : ℕ) = (a : ℕ) then (b : ℕ) else if (x : ℕ) = (b : ℕ) then (a : ℕ) else (x : ℕ) := by
  by_cases h1 : x = a
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : x = b
    · subst h2; simp [Equiv.swap_apply_right, Ne.symm hab]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2,
        show (x : ℕ) ≠ (a : ℕ) from fun h ↦ h1 (Fin.ext h),
        show (x : ℕ) ≠ (b : ℕ) from fun h ↦ h2 (Fin.ext h)]

private lemma swap_mem_and_apply_of_tie {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {σ : Fin (min m n) → ℝ[ε]} (htie : σ ⟨k - 1, by omega⟩ = σ ⟨k, hk⟩) :
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    let τ : Equiv.Perm (Fin (min m n)) := Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hk⟩
    (∀ i : Fin (min m n), τ i ∈ Ω ↔ (i : ℕ) < k) ∧ (∀ i : Fin (min m n), σ (τ i) = σ i) := by
  intro Ω τ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hv := swap_fin_val (a := (⟨k - 1, by omega⟩ : Fin (min m n))) (b := ⟨k, hk⟩) i
      (by dsimp; omega)
    simp only [Ω, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, τ, hv]
    split_ifs <;> omega
  · by_cases h1 : i = ⟨k - 1, by omega⟩
    · subst h1; rw [show τ ⟨k - 1, by omega⟩ = ⟨k, hk⟩ from Equiv.swap_apply_left _ _, htie]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2; rw [show τ ⟨k, hk⟩ = ⟨k - 1, by omega⟩ from Equiv.swap_apply_right _ _, htie]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Under a singular-value tie `dualSingularValues A ⟨k - 1, _⟩ = dualSingularValues A ⟨k, hk⟩`
(`0 < k < min m n`), the swapped-index subset truncation has dual rank `min k (dualRank A)`. -/
theorem dualRank_dualSvdTruncFinset_swap_eq (A : Matrix (Fin m) (Fin n) ℂ[ε])
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (htie : dualSingularValues A ⟨k - 1, by omega⟩ = dualSingularValues A ⟨k, hk⟩) :
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    dualRank (dualSvdTruncFinset V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U Ω) =
      min k (dualRank A) := by
  intro Ω
  let τ : Equiv.Perm (Fin (min m n)) := Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hk⟩
  let τ_m : Equiv.Perm (Fin m) :=
    Equiv.swap ⟨k - 1, by omega⟩ ⟨k, lt_of_lt_of_le hk (min_le_left m n)⟩
  let τ_n : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨k - 1, by omega⟩ ⟨k, lt_of_lt_of_le hk (min_le_right m n)⟩
  have hV' : IsDualUnitary (V.submatrix id τ_m) := (isDualUnitary_iff_isPartiallyDualUnitary _).mpr
    (isPartiallyDualUnitary_submatrix_of_injective hV τ_m.injective)
  have hU' : IsDualUnitary (U.submatrix id τ_n) := (isDualUnitary_iff_isPartiallyDualUnitary _).mpr
    (isPartiallyDualUnitary_submatrix_of_injective hU τ_n.injective)
  obtain ⟨hmem, hval⟩ := swap_mem_and_apply_of_tie hk_pos hk htie
  have hk_m : k ≤ m := hk.le.trans (min_le_left m n)
  have hk_n : k ≤ n := hk.le.trans (min_le_right m n)
  have heq : dualSvdTruncFinset V
      (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U Ω =
      dualSvdTruncSub hk_m hk_n (V.submatrix id τ_m)
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) (U.submatrix id τ_n) := by
    rw [dualSvdTruncFinset_rectDiagonal_eq_sum_vecMulVec,
      dualSvdTruncSub_rectDiagonal_eq_sum_vecMulVec hk_m hk_n]
    symm
    refine Finset.sum_bij (fun a _ ↦ τ (Fin.castLE hk.le a))
      (fun a _ ↦ (hmem (Fin.castLE hk.le a)).mpr a.2)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hk.le (τ.injective h))
      (fun j hj ↦ ⟨⟨(τ j : ℕ),
        (hmem (τ j)).mp (by rwa [show τ (τ j) = j from Equiv.swap_apply_self _ _ _])⟩,
        Finset.mem_univ _, by simp [τ]⟩)
      (fun a _ ↦ ?_)
    have hτm : τ_m (Fin.castLE hk_m a) = Fin.castLE (min_le_left m n) (τ (Fin.castLE hk.le a)) :=
      Fin.ext (by
        rw [Fin.val_castLE, swap_fin_val _ (by dsimp; omega), swap_fin_val _ (by dsimp; omega)]
        rfl)
    have hτn : τ_n (Fin.castLE hk_n a) = Fin.castLE (min_le_right m n) (τ (Fin.castLE hk.le a)) :=
      Fin.ext (by
        rw [Fin.val_castLE, swap_fin_val _ (by dsimp; omega), swap_fin_val _ (by dsimp; omega)]
        rfl)
    simp only [Function.comp_apply, submatrix_apply, id_eq]
    exact congrArg₂ (· • ·)
      (congrArg ofReal (hval (Fin.castLE hk.le a)).symm)
      (congrArg₂ vecMulVec
        (funext fun i ↦ congrArg (V i) hτm)
        (congrArg star (funext fun l ↦ congrArg (U l) hτn)))
  rw [heq]; exact dualRank_dualSvdTruncSub A hk_m hk_n hV' hU'

/-- Equal Frobenius approximation error for the swapped-index subset truncation when
`dualSingularValues A ⟨k - 1, _⟩ = dualSingularValues A ⟨k, hk⟩` (`0 < k < min m n`). -/
theorem dualFrobNorm_sub_dualSvdTruncFinset_swap_eq {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (htie : dualSingularValues A ⟨k - 1, by omega⟩ = dualSingularValues A ⟨k, hk⟩) :
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    dualFrobNorm (A - dualSvdTruncSub (hk.le.trans (min_le_left m n))
        (hk.le.trans (min_le_right m n)) V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U) =
      dualFrobNorm (A - dualSvdTruncFinset V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U Ω) := by
  intro Ω
  rw [dualFrobNorm_sub_dualSvdTruncSub (hk.le.trans (min_le_left m n))
      (hk.le.trans (min_le_right m n)) hV hU hA]
  set σ := dualSingularValues A
  rw [dualSvdTruncFinset_rectDiagonal]
  conv_rhs => rw [hA]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, rectDiagonal_sub,
    dualFrobNorm_unitary_mul_mul_unitary hV hU.conjTranspose, dualFrobNorm_rectDiagonal]
  let τ : Equiv.Perm (Fin (min m n)) := Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hk⟩
  obtain ⟨hmem, hval⟩ := swap_mem_and_apply_of_tie hk_pos hk htie
  conv_rhs => rw [← dualVecNorm_reindex τ]
  refine congrArg dualVecNorm (funext fun i ↦ ?_)
  simp only [Function.comp_apply, Pi.sub_apply]
  have hvi : σ (τ i) = σ i := hval i
  by_cases hlt : (i : ℕ) < k
  · rw [ite_eq_left hlt, ite_eq_left ((hmem i).mpr hlt), sub_self]
  · rw [ite_eq_right hlt, ite_eq_right (mt (hmem i).mp hlt), sub_zero, hvi]

/-- Optimality of the swapped-index subset truncation `dualSvdTruncFinset V _ U Ω` under a tie
`dualSingularValues A ⟨k - 1, _⟩ = dualSingularValues A ⟨k, hk⟩` (`0 < k < min m n`). -/
theorem dualFrobNorm_sub_dualSvdTruncFinset_swap_le_of_dualRank_le
    {A B : Matrix (Fin m) (Fin n) ℂ[ε]} {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (htie : dualSingularValues A ⟨k - 1, by omega⟩ = dualSingularValues A ⟨k, hk⟩)
    (hB : dualRank B ≤ k) :
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    dualFrobNorm (A - dualSvdTruncFinset V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U Ω) ≤
      dualFrobNorm (A - B) := by
  intro Ω
  rw [← dualFrobNorm_sub_dualSvdTruncFinset_swap_eq hk_pos hk hV hU hA htie]
  exact dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le
    (hk.le.trans (min_le_left m n)) (hk.le.trans (min_le_right m n)) hV hU hA hB

/-- Distinctness of the standard rank-`k` truncation and the swapped-index subset truncation when
`0 < dualSingularValues A ⟨k - 1, _⟩` (`0 < k < min m n`). -/
theorem dualSvdTruncFinset_swap_ne_dualSvdTruncSub (A : Matrix (Fin m) (Fin n) ℂ[ε])
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hpos : 0 < dualSingularValues A ⟨k - 1, by omega⟩) :
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    dualSvdTruncFinset V (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U Ω ≠
      dualSvdTruncSub (hk.le.trans (min_le_left m n)) (hk.le.trans (min_le_right m n)) V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U := by
  intro Ω heq
  rw [dualSvdTruncFinset_rectDiagonal, dualSvdTruncSub_rectDiagonal] at heq
  have hdiag :
      rectDiagonal m n (fun j : Fin (min m n) ↦
          if j ∈ Ω then ofReal (dualSingularValues A j) else 0) =
        rectDiagonal m n (fun j : Fin (min m n) ↦
          if (j : ℕ) < k then ofReal (dualSingularValues A j) else 0) := by
    simpa [conjTranspose_mul_mul_eq_of_eq_mul_mul_conjTranspose hV hU rfl] using
      congrArg (fun X ↦ Vᴴ * X * U) heq
  let i_m : Fin m := ⟨k - 1, lt_of_lt_of_le (by omega) (min_le_left m n)⟩
  let i_n : Fin n := ⟨k - 1, lt_of_lt_of_le (by omega) (min_le_right m n)⟩
  have hentry := congr_fun₂ hdiag i_m i_n
  rw [rectDiagonal_apply_same m n _ i_m i_n rfl (by dsimp [i_m]; omega),
    rectDiagonal_apply_same m n _ i_m i_n rfl (by dsimp [i_m]; omega)] at hentry
  have hnot : (⟨k - 1, by omega⟩ : Fin (min m n)) ∉ Ω := by
    simp only [Ω, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [ite_eq_right hnot, ite_eq_left (by dsimp [i_m]; omega)] at hentry
  exact hpos.ne' (ofReal_injective (by simpa using hentry.symm))

/-- Bundled non-uniqueness of best rank-`k` dual complex Frobenius approximation when
`0 < dualSingularValues A ⟨k - 1, _⟩ = dualSingularValues A ⟨k, hk⟩` (`0 < k < min m n`). -/
theorem eckartYoung_nonunique_of_singularValue_tie {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    {k : ℕ} (hk_pos : 0 < k) (hk : k < min m n)
    {V : Matrix (Fin m) (Fin m) ℂ[ε]} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (htie : dualSingularValues A ⟨k - 1, by omega⟩ = dualSingularValues A ⟨k, hk⟩)
    (hpos : 0 < dualSingularValues A ⟨k - 1, by omega⟩) :
    let S := rectDiagonal m n (ofReal ∘ dualSingularValues A)
    let Ω : Finset (Fin (min m n)) :=
      (Finset.univ.filter fun j : Fin (min m n) ↦ (j : ℕ) < k - 1) ∪ {⟨k, hk⟩}
    let A_k := dualSvdTruncSub (hk.le.trans (min_le_left m n)) (hk.le.trans (min_le_right m n))
      V S U
    let A_tilde := dualSvdTruncFinset V S U Ω
    dualRank A_tilde ≤ k ∧ dualFrobNorm (A - A_k) = dualFrobNorm (A - A_tilde) ∧
      (∀ B : Matrix (Fin m) (Fin n) ℂ[ε], dualRank B ≤ k →
        dualFrobNorm (A - A_tilde) ≤ dualFrobNorm (A - B)) ∧ A_tilde ≠ A_k :=
  ⟨(dualRank_dualSvdTruncFinset_swap_eq A hk_pos hk hV hU htie).le.trans (min_le_left _ _),
   dualFrobNorm_sub_dualSvdTruncFinset_swap_eq hk_pos hk hV hU hA htie,
   fun _ hB ↦ dualFrobNorm_sub_dualSvdTruncFinset_swap_le_of_dualRank_le
     hk_pos hk hV hU hA htie hB,
   dualSvdTruncFinset_swap_ne_dualSvdTruncSub A hk_pos hk hV hU hpos⟩

end SubsetTruncatedSVD

/-! ### 6. Intended-domain benchmark witness -/

section BenchmarkWitness

private lemma isDualUnitary_map_inl_witness {p : ℕ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : Wᴴ * W = 1) : IsDualUnitary (W.map (inl : ℂ → ℂ[ε])) := by
  have hconj : (W.map (inl : ℂ → ℂ[ε]))ᴴ = Wᴴ.map inl := by
    ext i j : 2 <;> simp [conjTranspose_apply]
  have hone : (1 : Matrix (Fin p) (Fin p) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext i j : 2 <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [isDualUnitary_def, hconj, map_inl_mul_map_inl, hW, hone]

private lemma isDualUnitary_one_add_map_inr_witness {p : ℕ} {K : Matrix (Fin p) (Fin p) ℂ}
    (hK : Kᴴ = -K) : IsDualUnitary (1 + K.map inr) := by
  rw [isDualUnitary_def, conjTranspose_add, conjTranspose_one]
  have hconj : (K.map (inr : ℂ → ℂ[ε]))ᴴ = -(K.map inr) := Matrix.ext fun i j ↦ by
    ext
    · simp [conjTranspose_apply]
    · rw [conjTranspose_apply, map_apply, snd_star, snd_inr, ← conjTranspose_apply K, hK]; simp
  have hmul : (K.map (inr : ℂ → ℂ[ε])) * (K.map inr) = 0 := Matrix.ext fun i j ↦ by
    ext
    · rw [Matrix.mul_apply, fst_sum, Matrix.zero_apply, fst_zero]
      exact Finset.sum_eq_zero fun x _ ↦ by simp
    · rw [Matrix.mul_apply, snd_sum, Matrix.zero_apply, snd_zero]
      exact Finset.sum_eq_zero fun x _ ↦ by simp
  rw [hconj, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, hmul, neg_zero, add_zero, add_neg_cancel_right]

/-- Concrete non-diagonal `Fin 3 × Fin 3` dual complex matrix `A` with both appreciable and
infinitesimal singular values and tied leading singular values
`dualSingularValues A = ![⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩]`, exhibiting two distinct optimal rank-`1`
approximations `A₁ ≠ A₁_tilde` with `dualRank A₁ = 1`, `dualRank A₁_tilde = 1`, and equal minimal
Frobenius error. -/
theorem exists_fin_three_eckartYoung_nonunique_witness :
    ∃ A A₁ A₁_tilde : Matrix (Fin 3) (Fin 3) ℂ[ε],
      (A 1 0).fst ≠ 0 ∧ (A 2 0).snd ≠ 0 ∧
      dualSingularValues A = ![⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩] ∧
      A₁ ≠ A₁_tilde ∧ dualRank A₁ = 1 ∧ dualRank A₁_tilde = 1 ∧
      dualFrobNorm (A - A₁) = dualFrobNorm (A - A₁_tilde) ∧
      (∀ B : Matrix (Fin 3) (Fin 3) ℂ[ε], dualRank B ≤ 1 →
        dualFrobNorm (A - A₁) ≤ dualFrobNorm (A - B)) ∧
      (∀ B : Matrix (Fin 3) (Fin 3) ℂ[ε], dualRank B ≤ 1 →
        dualFrobNorm (A - A₁_tilde) ≤ dualFrobNorm (A - B)) := by
  let μ : Fin (min 3 3) → ℝ[ε] := ![inl 2 + inr 1, inl 2 + inr 1, inr 3]
  have hμ_mk : μ = ![⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 3⟩] := by
    have h1 : (inl 2 + inr 1 : ℝ[ε]) = ⟨2, 1⟩ := by ext <;> simp
    have h2 : (inr 3 : ℝ[ε]) = ⟨0, 3⟩ := by ext <;> simp
    simp only [μ, h1, h2]
  let D : Matrix (Fin 3) (Fin 3) ℂ[ε] := rectDiagonal 3 3 (ofReal ∘ μ)
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hP : IsDualUnitary (P.map (inl : ℂ → ℂ[ε])) := isDualUnitary_map_inl_witness (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three])
  let K : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 0, Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
  have hK : IsDualUnitary (1 + K.map inr) := isDualUnitary_one_add_map_inr_witness (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, conjTranspose_apply])
  let V : Matrix (Fin 3) (Fin 3) ℂ[ε] := P.map inl * (1 + K.map inr)
  let U : Matrix (Fin 3) (Fin 3) ℂ[ε] := 1 + K.map inr
  have hV : IsDualUnitary V := hP.mul hK
  let A : Matrix (Fin 3) (Fin 3) ℂ[ε] := V * D * Uᴴ
  have hrect : Vᴴ * A * U = D := conjTranspose_mul_mul_eq_of_eq_mul_mul_conjTranspose hV hK rfl
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [μ, le_iff]
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> simp [μ, le_iff]
  have hsv₀ : dualSingularValues A = μ :=
    (dualSingularValues_eq_of_unitary_rectDiagonal hV hK hμ_anti hμ_nn hrect).symm
  have hA_svd : A = V * rectDiagonal 3 3 (ofReal ∘ dualSingularValues A) * Uᴴ := by
    rw [hsv₀]
  have hrank_A : dualRank A = 3 := by
    rw [dualRank_def, hsv₀]
    have hflt : (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < μ i) = Finset.univ := by
      ext i; fin_cases i <;> simp [μ, lt_iff]
    rw [hflt, Finset.card_univ, Fintype.card_fin]; rfl
  have htie : dualSingularValues A ⟨1 - 1, by omega⟩ = dualSingularValues A ⟨1, by decide⟩ := by
    rw [hsv₀]; rfl
  have hpos : 0 < dualSingularValues A ⟨1 - 1, by omega⟩ := by
    rw [hsv₀]; change (0 : ℝ[ε]) < inl 2 + inr 1; rw [lt_iff]; left; norm_num
  let S := rectDiagonal 3 3 (ofReal ∘ dualSingularValues A)
  let Ω : Finset (Fin (min 3 3)) :=
    (Finset.univ.filter fun j : Fin (min 3 3) ↦ (j : ℕ) < 1 - 1) ∪ {⟨1, by decide⟩}
  let A₁ := dualSvdTruncSub (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) V S U
  let A₁_tilde := dualSvdTruncFinset V S U Ω
  have hA10 : (A 1 0).fst ≠ 0 := fun h0 ↦ by
    have hf := congrArg Complex.re h0
    simp [A, V, U, D, P, K, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply] at hf
  have hA20 : (A 2 0).snd ≠ 0 := fun h0 ↦ by
    have hs := congrArg Complex.im h0
    simp [A, V, U, D, P, K, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply] at hs
  refine ⟨A, A₁, A₁_tilde, hA10, hA20, hsv₀.trans hμ_mk,
    (dualSvdTruncFinset_swap_ne_dualSvdTruncSub A (by decide) (by decide) hV hK hpos).symm,
    by rw [dualRank_dualSvdTruncSub A (by decide) (by decide) hV hK, hrank_A]; decide,
    by
      rw [dualRank_dualSvdTruncFinset_swap_eq A (by decide) (by decide) hV hK htie, hrank_A]
      decide,
    dualFrobNorm_sub_dualSvdTruncFinset_swap_eq (by decide) (by decide) hV hK hA_svd htie,
    fun B hB ↦ dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le
      (by decide) (by decide) hV hK hA_svd hB,
    fun B hB ↦ dualFrobNorm_sub_dualSvdTruncFinset_swap_le_of_dualRank_le
      (by decide) (by decide) hV hK hA_svd htie hB⟩

end BenchmarkWitness

end Papers.arxiv_2201_12781
