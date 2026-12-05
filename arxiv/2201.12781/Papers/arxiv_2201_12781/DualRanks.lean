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

public import Papers.arxiv_2201_12781.SingularValueDecomposition
public import TauCeti.Analysis.Matrix.SingularValues

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
import PaperLib.LinearAlgebra.Quaternion.EckartYoung
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ranks of Dual Complex Matrices

This module formalizes Section 6 of Qi, Alexander, Chen, Ling, and Luo (arXiv:2201.12781v1) on the
rank (`dualRank`) and appreciable rank (`dualARank`) of dual complex matrices
`A : Matrix (Fin m) (Fin n) ℂ[ε]`:

1. **Definitions and basic properties**: `dualRank` (count of strictly positive dual singular
   values) and `dualARank` (count of dual singular values with strictly positive standard part),
   equivalence with nonzero and appreciable singular value counts, index-threshold
   characterizations, zero and negation laws, and identification with `(r, t)` in the dual SVD
   (`exists_dualSVD_dualARank_dualRank`).
2. **Unitary and adjoint invariance**: two-sided and one-sided unitary invariance of
   `dualSingularValues`, `dualRank`, and `dualARank`, plus invariance under `Aᴴ`, `Aᵀ`, and
   `A.map star`.
3. **Row-partitioned bounds and multiplicative rank inequalities**: row-vanishing bounds and block
   bounds on `triBlockRows`, yielding `dualRank (A * B) ≤ min (dualRank A) (dualRank B)` and
   `dualARank (A * B) ≤ min (dualARank A) (dualARank B)`.
4. **Rank factorization characterization, row stacking, and subadditivity**: `{r : ℕ | ∃ B C,
   A = B * C} = Set.Ici (dualRank A)` with `dualRank A` as its least element (plus a `Fin 2 × Fin 2`
   witness refuting the printed `\max`), vertical row-stacking subadditivity (`stackDualRows`), and
   two-sided `ℤ`-valued rank bounds for sums and differences.
5. **Standard-part singular value correspondence**: agreement between `(dualSingularValues A i).fst`
   and `(toEuclideanLin (A.map fst)).singularValues i`, yielding `dualARank A = (A.map fst).rank`,
   plus a non-diagonal `Fin 3 × Fin 3` witness with `dualARank A = 1 < dualRank A = 2 < 3`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* `dualRank`, `dualRank_def`, `dualARank`, `dualARank_def`, `dualRank_eq_card_ne_zero`,
  `dualARank_eq_card_fst_ne_zero`, `dualARank_eq_ncard_isAppreciable`, `dualARank_le_dualRank`,
  `dualRank_le_min`, `dualRank_le_left`, `dualRank_le_right`, `dualARank_le_min`,
  `lt_dualRank_iff_pos`, `lt_dualRank_iff_ne_zero`, `dualSingularValues_eq_zero_iff_dualRank_le`,
  `lt_dualARank_iff_fst_pos`, `lt_dualARank_iff_isAppreciable`, `dualRank_zero`, `dualARank_zero`,
  `dualRank_eq_zero_iff`, `dualARank_eq_zero_iff_map_fst_eq_zero`, `dualRank_neg`,
  `dualARank_neg`, `exists_dualSVD_dualARank_dualRank`.
* `dualSingularValues_unitary_mul_mul_unitary`, `dualRank_unitary_mul_mul_unitary`,
  `dualARank_unitary_mul_mul_unitary`, `dualRank_unitary_mul`, `dualRank_mul_unitary`,
  `dualARank_unitary_mul`, `dualARank_mul_unitary`.
* `dualRank_conjTranspose`, `dualRank_transpose`, `dualRank_map_star`, `dualARank_conjTranspose`,
  `dualARank_transpose`, `dualARank_map_star`, `dualRank_eq_conjTranspose_transpose_map_star`,
  `dualARank_eq_conjTranspose_transpose_map_star`.
* `triBlockRows`, `triBlockRows_def`, `dualRank_le_and_dualARank_le_of_row_vanishing`,
  `dualRank_triBlockRows_le_and_dualARank_le`.
* `dualRank_mul_le_left`, `dualRank_mul_le_right`, `dualRank_mul_le_min`, `dualARank_mul_le_left`,
  `dualARank_mul_le_right`, `dualARank_mul_le_min`.
* `setOf_exists_mul_eq_Ici_dualRank`, `isLeast_dualRank_factorization`,
  `dualRank_eq_sInf_factorization`, `not_isGreatest_dualRank_factorization_witness`.
* `stackDualRows`, `stackDualRows_def`, `stackDualRows_castAdd`, `stackDualRows_natAdd`,
  `stackDualRows_mulVec`, `dualRank_stackDualRows_le`, `dualARank_stackDualRows_le`.
* `dualRank_add_le`, `dualARank_add_le`, `dualRank_sub_le_add`, `dualARank_sub_le_add`,
  `dualRank_le_dualRank_sub_add`, `dualRank_add_bounds_int`, `dualARank_add_bounds_int`.
* `fst_dualSingularValues_eq_singularValues_map_fst`, `exists_snd_dualSingularValues_eq_iff`,
  `fst_comp_dualSingularValues_eq_iff`, `dualARank_eq_rank_map_fst`,
  `exists_fin_three_dualRank_witness`.

## Source correspondence

* Section 6 definitions (`DCMbrain.tex`, lines 778–779): `dualRank`, `dualARank`,
  `exists_dualSVD_dualARank_dualRank`.
* , ,  (`DCMbrain.tex`, lines 780–794):
  `dualSingularValues_unitary_mul_mul_unitary`, `dualRank_unitary_mul_mul_unitary`,
  `dualARank_unitary_mul_mul_unitary`, `dualRank_unitary_mul`, `dualRank_mul_unitary`,
  `dualARank_unitary_mul`, `dualARank_mul_unitary`.
* Proposition 6.2 (`DCMbrain.tex`, lines 798–801): `dualRank_conjTranspose`, `dualRank_transpose`,
  `dualRank_map_star`, `dualARank_conjTranspose`, `dualARank_transpose`, `dualARank_map_star`,
  `dualRank_eq_conjTranspose_transpose_map_star`, `dualARank_eq_conjTranspose_transpose_map_star`.
*  (`DCMbrain.tex`, lines 805–810): `triBlockRows`,
  `dualRank_le_and_dualARank_le_of_row_vanishing`, `dualRank_triBlockRows_le_and_dualARank_le`.
* , ,  (`DCMbrain.tex`, lines 814–850):
  `dualRank_mul_le_left`, `dualRank_mul_le_right`, `dualRank_mul_le_min`, `dualARank_mul_le_left`,
  `dualARank_mul_le_right`, `dualARank_mul_le_min`.
*  (`DCMbrain.tex`, lines 852–860): `setOf_exists_mul_eq_Ici_dualRank`,
  `isLeast_dualRank_factorization`, `dualRank_eq_sInf_factorization`,
  `not_isGreatest_dualRank_factorization_witness`.
* ,  (`DCMbrain.tex`, lines 863–888): `stackDualRows`,
  `dualRank_stackDualRows_le`, `dualARank_stackDualRows_le`.
* , ,  (`DCMbrain.tex`, lines 891–903):
  `dualRank_add_le`, `dualARank_add_le`, `dualRank_sub_le_add`, `dualARank_sub_le_add`,
  `dualRank_le_dualRank_sub_add`, `dualRank_add_bounds_int`, `dualARank_add_bounds_int`.
* Theorem 6.8,  (`DCMbrain.tex`, lines 909–923):
  `fst_dualSingularValues_eq_singularValues_map_fst`, `exists_snd_dualSingularValues_eq_iff`,
  `fst_comp_dualSingularValues_eq_iff`, `dualARank_eq_rank_map_fst`.

## Formalization Notes

* **Section 6, Corollary 6.5 (, `DCMbrain.tex` lines 852–860, arXiv:2201.12781v1)**:
  Equation `\eqref{eq20}` prints
  $\mathrm{Rank}(A) = \max \{ r : A = BC, B \in \mathbb{DC}^{m \times r},
  C \in \mathbb{DC}^{r \times n} \}$, whereas the accompanying proof on lines 858–860 establishes
  $\mathrm{Rank}(A) \le r$ for every factorization $A = BC$ through inner dimension $r$ and achieves
  equality at $r = \mathrm{Rank}(A)$ via the SVD, identifying $\mathrm{Rank}(A)$ as the *minimum*
  (`\min`) inner dimension. Padding $B$ with zero columns and $C$ with zero rows realizes every
  $r \ge \mathrm{Rank}(A)$, so the unconstrained factorization set equals `Set.Ici (dualRank A)`
  and has no greatest element (and if restricted to $r \le \min\{m, n\}$, its greatest element is
  $\min\{m, n\}$ rather than $\mathrm{Rank}(A)$ whenever $\mathrm{Rank}(A) < \min\{m, n\}$). This
  module proves `setOf_exists_mul_eq_Ici_dualRank`, `isLeast_dualRank_factorization`,
  `dualRank_eq_sInf_factorization`, and `not_isGreatest_dualRank_factorization_witness`.
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix ComplexOrder Papers.arxiv_2201_12781

/-! ### 1. Definitions and basic properties of `dualRank` and `dualARank` -/

section BasicAPI

private lemma card_fin_lt {p k : ℕ} (hk : k ≤ p) :
    (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < k).card = k :=
  Finset.card_eq_of_bijective (fun j hj ↦ ⟨j, lt_of_lt_of_le hj hk⟩)
    (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2, Fin.ext rfl⟩)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)

private lemma antitone_lt_iff_lt_card {α : Type*} [Preorder α] {p : ℕ} {f : Fin p → α}
    (hf : Antitone f) (c : α) [DecidablePred (fun i ↦ c < f i)] :
    ∀ j : Fin p, c < f j ↔ (j : ℕ) < (Finset.univ.filter fun i : Fin p ↦ c < f i).card := by
  let r := (Finset.univ.filter fun i : Fin p ↦ c < f i).card
  have hr_le : r ≤ p := (Finset.card_filter_le _ _).trans (by simp)
  have hsub : (Finset.univ.filter fun i : Fin p ↦ c < f i) =
      Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < r := by
    refine Finset.eq_of_subset_of_card_le
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) (by rw [card_fin_lt hr_le])
    have hle : (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < j.1 + 1).card ≤ r :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le (Finset.mem_filter.mp hj).2
          (hf (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2))⟩
    rw [card_fin_lt j.2] at hle; omega
  exact fun j ↦ by simpa using Finset.ext_iff.mp hsub j

private lemma isDualUnitary_map_inl {p : ℕ} {W : Matrix (Fin p) (Fin p) ℂ}
    (hW : W ∈ unitary (Matrix (Fin p) (Fin p) ℂ)) :
    IsDualUnitary (W.map (inl : ℂ → ℂ[ε])) := by
  have hWH_W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  have hconj : (W.map (inl : ℂ → ℂ[ε]))ᴴ = Wᴴ.map inl := by
    ext i j : 2 <;> simp [conjTranspose_apply]
  have hone : (1 : Matrix (Fin p) (Fin p) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext i j : 2 <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [isDualUnitary_def, hconj, map_inl_mul_map_inl, hWH_W, hone]

variable {m n : ℕ}

private lemma map_fst_rectDiagonal_ofReal {t : ℕ} (μ : Fin t → ℝ[ε]) :
    (rectDiagonal m n (ofReal ∘ μ)).map fst =
      rectDiagonal m n (fun i : Fin t ↦ ((μ i).fst : ℂ)) := by
  ext i j; simp only [map_apply, rectDiagonal_def, of_apply, Function.comp_apply]
  split_ifs <;> simp

private lemma fst_dualSingularValues_aux (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (dualSingularValues A i).fst = (toEuclideanLin (A.map fst)).singularValues i := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hA⟩ :=
    exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose A
  have hV₀ : Vhat.map fst ∈ unitary (Matrix (Fin m) (Fin m) ℂ) :=
    ((mem_unitary_dualNumber_iff Vhat).mp ((isDualUnitary_iff_mem_unitary Vhat).mp hVhat)).1
  have hU₀ : Uhat.map fst ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ((mem_unitary_dualNumber_iff Uhat).mp ((isDualUnitary_iff_mem_unitary Uhat).mp hUhat)).1
  have hanti : Antitone (fun k : Fin (min m n) ↦ (dualSingularValues A k).fst) :=
    fun _ _ hij ↦ fst_mono (antitone_dualSingularValues A hij)
  have hnn : ∀ k : Fin (min m n), 0 ≤ (dualSingularValues A k).fst :=
    fun k ↦ fst_nonneg_of_nonneg (dualSingularValues_nonneg A k)
  have hA_fst : A.map fst = Vhat.map fst *
      rectDiagonal m n (fun k : Fin (min m n) ↦ ((dualSingularValues A k).fst : ℂ)) *
      (Uhat.map fst)ᴴ := by
    simpa only [map_fst_mul, map_fst_conjTranspose, map_fst_rectDiagonal_ofReal] using
      congrArg (Matrix.map · fst) hA
  exact (singularValues_toEuclideanLin_of_ordered_svd hV₀ hU₀ hanti hnn hA_fst i).symm

private lemma dualSingularValues_map_inl (M : Matrix (Fin m) (Fin n) ℂ) :
    dualSingularValues (M.map (inl : ℂ → ℂ[ε])) =
      fun i : Fin (min m n) ↦ inl ((toEuclideanLin M).singularValues i) := by
  obtain ⟨U, V, hU, hV, hM⟩ := exists_ordered_svd_rclike M
  have hU_l : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
  have hV_l : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hV
  have hrect_c : Uᴴ * M * V =
      rectDiagonal m n (fun i : Fin (min m n) ↦ ((toEuclideanLin M).singularValues i : ℂ)) := by
    calc Uᴴ * M * V
        = Uᴴ * (U * rectDiagonal m n
            (fun i : Fin (min m n) ↦ ((toEuclideanLin M).singularValues i : ℂ)) * Vᴴ) * V :=
            congrArg (fun X ↦ Uᴴ * X * V) hM
      _ = (Uᴴ * U) * rectDiagonal m n
            (fun i : Fin (min m n) ↦ ((toEuclideanLin M).singularValues i : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU_l, hV_l, Matrix.one_mul, Matrix.mul_one]
  let μ : Fin (min m n) → ℝ[ε] := fun i ↦ inl ((toEuclideanLin M).singularValues i)
  have hμ_anti : Antitone μ := fun _ _ hij ↦
    inl_le_inl_iff.mpr ((toEuclideanLin M).singularValues_antitone hij)
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
    rw [← inl_zero (R := ℝ) (M := ℝ), inl_le_inl_iff]
    exact (toEuclideanLin M).singularValues_nonneg i
  have hrect_d : (U.map (inl : ℂ → ℂ[ε]))ᴴ * M.map inl * V.map inl =
      rectDiagonal m n (ofReal ∘ μ) := by
    have hconj : (U.map (inl : ℂ → ℂ[ε]))ᴴ = Uᴴ.map inl := by
      ext i j : 2 <;> simp [conjTranspose_apply]
    rw [hconj, map_inl_mul_map_inl, map_inl_mul_map_inl, hrect_c]
    refine Matrix.ext fun i j ↦ ?_
    simp only [map_apply, rectDiagonal_def, of_apply, Function.comp_apply, μ]; split_ifs <;> simp
  exact (dualSingularValues_eq_of_unitary_rectDiagonal
    (isDualUnitary_map_inl hU) (isDualUnitary_map_inl hV) hμ_anti hμ_nn hrect_d).symm

/-- The rank $\mathrm{Rank}(A)$ of a dual complex matrix `A : Matrix (Fin m) (Fin n) ℂ[ε]`, defined
as the number of strictly positive dual singular values of `A`. -/
noncomputable def dualRank (A : Matrix (Fin m) (Fin n) ℂ[ε]) : ℕ :=
  (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < dualSingularValues A i).card

/-- Definitional formula for `dualRank`. -/
theorem dualRank_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A = (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < dualSingularValues A i).card := by
  rfl

/-- The appreciable rank $\mathrm{ARank}(A)$ of a dual complex matrix
`A : Matrix (Fin m) (Fin n) ℂ[ε]`, defined as the number of dual singular values of `A` with
strictly positive standard part. -/
noncomputable def dualARank (A : Matrix (Fin m) (Fin n) ℂ[ε]) : ℕ :=
  (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < (dualSingularValues A i).fst).card

/-- Definitional formula for `dualARank`. -/
theorem dualARank_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A =
      (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < (dualSingularValues A i).fst).card := by rfl

/-- A dual singular value of `A` is strictly positive if and only if it is nonzero. -/
theorem dualSingularValues_pos_iff_ne_zero (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    0 < dualSingularValues A i ↔ dualSingularValues A i ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (dualSingularValues_nonneg A i), ne_comm]

/-- A dual singular value of `A` has strictly positive standard part iff it is appreciable. -/
theorem fst_dualSingularValues_pos_iff_isAppreciable (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (i : Fin (min m n)) :
    0 < (dualSingularValues A i).fst ↔ IsAppreciable (dualSingularValues A i) := by
  rw [isAppreciable_iff, lt_iff_le_and_ne,
    and_iff_right (fst_nonneg_of_nonneg (dualSingularValues_nonneg A i)), ne_comm]

/-- `dualRank A` equals the number of nonzero dual singular values of `A`. -/
theorem dualRank_eq_card_ne_zero (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A = (Finset.univ.filter fun i : Fin (min m n) ↦ dualSingularValues A i ≠ 0).card := by
  rw [dualRank_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, dualSingularValues_pos_iff_ne_zero]

/-- `dualARank A` equals the number of dual singular values of `A` with nonzero standard part. -/
theorem dualARank_eq_card_fst_ne_zero (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A =
      (Finset.univ.filter fun i : Fin (min m n) ↦ (dualSingularValues A i).fst ≠ 0).card := by
  rw [dualARank_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    fst_dualSingularValues_pos_iff_isAppreciable, isAppreciable_iff]

/-- `dualARank A` equals the cardinality of the set of appreciable dual singular value indices. -/
theorem dualARank_eq_ncard_isAppreciable (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A =
      {i : Fin (min m n) | IsAppreciable (dualSingularValues A i)}.ncard := by
  rw [dualARank_def, ← Set.ncard_coe_finset]; congr 1; ext i
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    fst_dualSingularValues_pos_iff_isAppreciable]

/-- The appreciable rank of any dual complex matrix is at most its rank. -/
theorem dualARank_le_dualRank (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualARank A ≤ dualRank A := by
  rw [dualARank_def, dualRank_def]
  exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, (lt_iff 0 _).mpr (Or.inl (Finset.mem_filter.mp hi).2)⟩

/-- For `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `dualRank A ≤ min m n`. -/
theorem dualRank_le_min (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualRank A ≤ min m n := by
  rw [dualRank_def]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- For `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `dualRank A ≤ m`. -/
theorem dualRank_le_left (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualRank A ≤ m :=
  (dualRank_le_min A).trans (min_le_left m n)

/-- For `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `dualRank A ≤ n`. -/
theorem dualRank_le_right (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualRank A ≤ n :=
  (dualRank_le_min A).trans (min_le_right m n)

/-- For `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `dualARank A ≤ min m n`. -/
theorem dualARank_le_min (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualARank A ≤ min m n :=
  (dualARank_le_dualRank A).trans (dualRank_le_min A)

/-- `(i : ℕ) < dualRank A` holds if and only if `0 < dualSingularValues A i`. -/
theorem lt_dualRank_iff_pos (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (i : ℕ) < dualRank A ↔ 0 < dualSingularValues A i := by
  rw [dualRank_def]; exact (antitone_lt_iff_lt_card (antitone_dualSingularValues A) 0 i).symm

/-- `(i : ℕ) < dualRank A` holds if and only if `dualSingularValues A i ≠ 0`. -/
theorem lt_dualRank_iff_ne_zero (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (i : ℕ) < dualRank A ↔ dualSingularValues A i ≠ 0 := by
  rw [lt_dualRank_iff_pos, dualSingularValues_pos_iff_ne_zero]

/-- `dualSingularValues A i = 0` holds if and only if `dualRank A ≤ (i : ℕ)`. -/
theorem dualSingularValues_eq_zero_iff_dualRank_le (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (i : Fin (min m n)) : dualSingularValues A i = 0 ↔ dualRank A ≤ (i : ℕ) := by
  rw [← not_iff_not, not_le, ← Ne, lt_dualRank_iff_ne_zero]

/-- `(i : ℕ) < dualARank A` holds if and only if `0 < (dualSingularValues A i).fst`. -/
theorem lt_dualARank_iff_fst_pos (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (i : ℕ) < dualARank A ↔ 0 < (dualSingularValues A i).fst := by
  rw [dualARank_def]
  exact (antitone_lt_iff_lt_card
    (fun _ _ hij ↦ fst_mono (antitone_dualSingularValues A hij)) 0 i).symm

/-- `(i : ℕ) < dualARank A` holds if and only if `dualSingularValues A i` is appreciable. -/
theorem lt_dualARank_iff_isAppreciable (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (i : ℕ) < dualARank A ↔ IsAppreciable (dualSingularValues A i) := by
  rw [lt_dualARank_iff_fst_pos, fst_dualSingularValues_pos_iff_isAppreciable]

/-- `(dualSingularValues A i).fst = 0` holds if and only if `dualARank A ≤ (i : ℕ)`. -/
theorem fst_dualSingularValues_eq_zero_iff_dualARank_le (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (i : Fin (min m n)) : (dualSingularValues A i).fst = 0 ↔ dualARank A ≤ (i : ℕ) := by
  rw [← not_iff_not, not_le, ← Ne, ← isAppreciable_iff, lt_dualARank_iff_isAppreciable]

/-- The rank of the pure standard-part dual matrix `(A.map fst).map inl` equals `dualARank A`. -/
@[grind =] theorem dualRank_map_fst_map_inl (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank ((A.map fst).map (inl : ℂ → ℂ[ε])) = dualARank A := by
  rw [dualRank_def, dualARank_def, dualSingularValues_map_inl]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fst_dualSingularValues_aux]
  rw [← inl_zero (R := ℝ) (M := ℝ), inl_lt_inl_iff]

@[simp, grind =] theorem dualRank_zero : dualRank (0 : Matrix (Fin m) (Fin n) ℂ[ε]) = 0 := by
  rw [dualRank_def, dualSingularValues_zero]; simp

@[simp, grind =] theorem dualARank_zero : dualARank (0 : Matrix (Fin m) (Fin n) ℂ[ε]) = 0 :=
  Nat.eq_zero_of_le_zero ((dualARank_le_dualRank 0).trans (by rw [dualRank_zero]))

@[simp, grind =] theorem dualRank_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA ↦ by rw [hA, dualRank_zero]⟩
  obtain ⟨Vhat, Uhat, _, _, hA⟩ := exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose A
  have hrect : rectDiagonal m n (ofReal ∘ dualSingularValues A) = 0 :=
    Matrix.ext fun i j ↦ by
      simp only [rectDiagonal_def, of_apply, Function.comp_apply, Matrix.zero_apply]
      split_ifs with h
      · rw [(dualSingularValues_eq_zero_iff_dualRank_le A ⟨i, h.2⟩).mpr (by omega), map_zero]
      · rfl
  rw [hA, hrect, Matrix.mul_zero, Matrix.zero_mul]

@[simp, grind =] theorem dualARank_eq_zero_iff_map_fst_eq_zero (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A = 0 ↔ A.map fst = 0 := by
  rw [← dualRank_map_fst_map_inl, dualRank_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrArg fst (congr_fun₂ h i j),
    fun h ↦ by rw [h]; ext i j : 2 <;> simp⟩

@[simp, grind =] theorem dualSingularValues_neg (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues (-A) = dualSingularValues A := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal A
  have hVneg : IsDualUnitary (-Vhat) := by
    rw [isDualUnitary_def, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hVhat
  have hrect_neg : (-Vhat)ᴴ * (-A) * Uhat =
      rectDiagonal m n (ofReal ∘ dualSingularValues A) := by
    rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hrect
  exact (dualSingularValues_eq_of_unitary_rectDiagonal hVneg hUhat
    (antitone_dualSingularValues A) (dualSingularValues_nonneg A) hrect_neg).symm

@[simp, grind =] theorem dualRank_neg (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank (-A) = dualRank A := by
  rw [dualRank_def, dualRank_def, dualSingularValues_neg]

@[simp, grind =] theorem dualARank_neg (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (-A) = dualARank A := by
  rw [dualARank_def, dualARank_def, dualSingularValues_neg]

/-- In any `(r, t, mu)` singular value decomposition of `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `r`
equals `dualARank A` and `t` equals `dualRank A`. -/
theorem dualARank_and_dualRank_eq_of_dualSVD {r t : ℕ} (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (hr : r ≤ t) (ht : t ≤ min m n)
    {Vhat : Matrix (Fin m) (Fin m) ℂ[ε]} {Uhat : Matrix (Fin n) (Fin n) ℂ[ε]} {mu : Fin t → ℝ[ε]}
    (hV : IsDualUnitary Vhat) (hU : IsDualUnitary Uhat) (hanti : Antitone mu)
    (happ : ∀ i : Fin t, (i : ℕ) < r → 0 < mu i ∧ IsAppreciable (mu i))
    (hinf : ∀ i : Fin t, r ≤ (i : ℕ) → 0 < mu i ∧ IsInfinitesimal (mu i))
    (hrect : Vhatᴴ * A * Uhat = rectDiagonal m n (ofReal ∘ mu)) :
    r = dualARank A ∧ t = dualRank A := by
  obtain ⟨_, _, hr_iff, ht_iff⟩ :=
    eq_dualSingularValues_of_dualSVD A hr ht hV hU hanti happ hinf hrect
  refine ⟨?_, ?_⟩
  · rw [dualARank_def, ← card_fin_lt (hr.trans ht)]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_iff j]
  · rw [dualRank_def, ← card_fin_lt ht]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht_iff j]

/-- Singular value decomposition of `A : Matrix (Fin m) (Fin n) ℂ[ε]` indexed directly by
`dualARank A` and `dualRank A`. -/
theorem exists_dualSVD_dualARank_dualRank (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (Vhat : Matrix (Fin m) (Fin m) ℂ[ε]) (Uhat : Matrix (Fin n) (Fin n) ℂ[ε])
      (mu : Fin (dualRank A) → ℝ[ε]),
      IsDualUnitary Vhat ∧ IsDualUnitary Uhat ∧ Antitone mu ∧
      (∀ i : Fin (dualRank A),
        (i : ℕ) < dualARank A → 0 < mu i ∧ IsAppreciable (mu i)) ∧
      (∀ i : Fin (dualRank A),
        dualARank A ≤ (i : ℕ) → 0 < mu i ∧ IsInfinitesimal (mu i)) ∧
      Vhatᴴ * A * Uhat = rectDiagonal m n (ofReal ∘ mu) ∧
      ∀ i : Fin (dualRank A),
        mu i = dualSingularValues A ⟨i, lt_of_lt_of_le i.2 (dualRank_le_min A)⟩ := by
  obtain ⟨r, t, ht, Vhat, Uhat, mu, hr, hV, hU, hanti, happ, hinf, hrect, hmu, _⟩ :=
    exists_dualSVD A
  obtain ⟨rfl, rfl⟩ := dualARank_and_dualRank_eq_of_dualSVD A hr ht hV hU hanti happ hinf hrect
  exact ⟨Vhat, Uhat, mu, hV, hU, hanti, happ, hinf, hrect, hmu⟩

end BasicAPI

/-! ### 2. Two-sided and one-sided unitary invariance -/

section UnitaryInvariance

variable {m n : ℕ}

/-- Two-sided unitary invariance of dual singular values: if `U` and `V` are dual unitary, then
`dualSingularValues (U * A * V) = dualSingularValues A`. -/
theorem dualSingularValues_unitary_mul_mul_unitary
    {U : Matrix (Fin m) (Fin m) ℂ[ε]} {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : IsDualUnitary U) (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues (U * A * V) = dualSingularValues A := by
  obtain ⟨V_A, U_A, hV_A, hU_A, hrect⟩ := exists_dualSVD_rectDiagonal A
  have hrect' : (U * V_A)ᴴ * (U * A * V) * (Vᴴ * U_A) =
      rectDiagonal m n (ofReal ∘ dualSingularValues A) := by
    calc (U * V_A)ᴴ * (U * A * V) * (Vᴴ * U_A)
        = V_Aᴴ * (Uᴴ * U) * A * (V * Vᴴ) * U_A := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = V_Aᴴ * A * U_A := by rw [hU, hV.mul_conjTranspose_self, Matrix.mul_one, Matrix.mul_one]
      _ = _ := hrect
  exact (dualSingularValues_eq_of_unitary_rectDiagonal (hU.mul hV_A) (hV.conjTranspose.mul hU_A)
    (antitone_dualSingularValues A) (dualSingularValues_nonneg A) hrect').symm

/-- Left unitary invariance of dual singular values. -/
theorem dualSingularValues_unitary_mul {U : Matrix (Fin m) (Fin m) ℂ[ε]}
    (hU : IsDualUnitary U) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues (U * A) = dualSingularValues A := by
  simpa using dualSingularValues_unitary_mul_mul_unitary hU isDualUnitary_one A

/-- Right unitary invariance of dual singular values. -/
theorem dualSingularValues_mul_unitary {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues (A * V) = dualSingularValues A := by
  simpa using dualSingularValues_unitary_mul_mul_unitary isDualUnitary_one hV A

/-- Two-sided unitary invariance of dual matrix rank: `dualRank (U * A * V) = dualRank A`. -/
theorem dualRank_unitary_mul_mul_unitary
    {U : Matrix (Fin m) (Fin m) ℂ[ε]} {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : IsDualUnitary U) (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank (U * A * V) = dualRank A := by
  rw [dualRank_def, dualRank_def, dualSingularValues_unitary_mul_mul_unitary hU hV A]

/-- Two-sided unitary invariance of appreciable rank: `dualARank (U * A * V) = dualARank A`. -/
theorem dualARank_unitary_mul_mul_unitary
    {U : Matrix (Fin m) (Fin m) ℂ[ε]} {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hU : IsDualUnitary U) (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (U * A * V) = dualARank A := by
  rw [dualARank_def, dualARank_def, dualSingularValues_unitary_mul_mul_unitary hU hV A]

/-- Left unitary invariance of `dualRank`. -/
theorem dualRank_unitary_mul {U : Matrix (Fin m) (Fin m) ℂ[ε]}
    (hU : IsDualUnitary U) (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualRank (U * A) = dualRank A := by
  simpa using dualRank_unitary_mul_mul_unitary hU isDualUnitary_one A

/-- Right unitary invariance of `dualRank`. -/
theorem dualRank_mul_unitary {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) : dualRank (A * V) = dualRank A := by
  simpa using dualRank_unitary_mul_mul_unitary isDualUnitary_one hV A

/-- Left unitary invariance of `dualARank`. -/
theorem dualARank_unitary_mul {U : Matrix (Fin m) (Fin m) ℂ[ε]}
    (hU : IsDualUnitary U) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (U * A) = dualARank A := by
  simpa using dualARank_unitary_mul_mul_unitary hU isDualUnitary_one A

/-- Right unitary invariance of `dualARank`. -/
theorem dualARank_mul_unitary {V : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hV : IsDualUnitary V) (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (A * V) = dualARank A := by
  simpa using dualARank_unitary_mul_mul_unitary isDualUnitary_one hV A

end UnitaryInvariance

/-! ### 3. Conjugate transpose, transpose, and entrywise conjugation symmetries -/

section AdjointSymmetries

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : β → Prop) [DecidablePred P] [DecidablePred (P ∘ e)] :
    (Finset.univ.filter (P ∘ e)).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun i _ ↦ e i)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change P (e (e.symm j)); rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
      e.apply_symm_apply j⟩)

variable {m n : ℕ}

/-- Entrywise conjugation preserves dual singular values. -/
@[simp, grind =] theorem dualSingularValues_map_star (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues (A.map star) = dualSingularValues A := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal A
  have hmul_star : ∀ {p q r : ℕ} (X : Matrix (Fin p) (Fin q) ℂ[ε])
      (Y : Matrix (Fin q) (Fin r) ℂ[ε]), (X * Y).map star = X.map star * Y.map star :=
    fun _ _ ↦ Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]
  have hconj_star : (Vhatᴴ).map star = (Vhat.map star)ᴴ := rfl
  have hrect_star : (Vhat.map star)ᴴ * A.map star * Uhat.map star =
      rectDiagonal m n (ofReal ∘ dualSingularValues A) := by
    have h := congrArg (Matrix.map · star) hrect
    rw [hmul_star, hmul_star, hconj_star] at h
    refine h.trans (Matrix.ext fun i j ↦ ?_)
    simp only [map_apply, rectDiagonal_def, of_apply, Function.comp_apply]; split_ifs <;> simp
  exact (dualSingularValues_eq_of_unitary_rectDiagonal hVhat.map_star hUhat.map_star
    (antitone_dualSingularValues A) (dualSingularValues_nonneg A) hrect_star).symm

/-- Dual singular values of `Aᴴ` agree with `dualSingularValues A` along `finCongr (min_comm n m)`.
-/
theorem dualSingularValues_conjTranspose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues Aᴴ = dualSingularValues A ∘ finCongr (Nat.min_comm n m) := by
  obtain ⟨Vhat, Uhat, hVhat, hUhat, hrect⟩ := exists_dualSVD_rectDiagonal A
  let μ' : Fin (min n m) → ℝ[ε] := dualSingularValues A ∘ finCongr (Nat.min_comm n m)
  have hμ'_anti : Antitone μ' := fun _ _ hij ↦
    antitone_dualSingularValues A (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij))
  have hμ'_nn : ∀ i, 0 ≤ μ' i := fun _ ↦ dualSingularValues_nonneg A _
  have hrect_H : Uhatᴴ * Aᴴ * Vhat = rectDiagonal n m (ofReal ∘ μ') := by
    have h := congrArg conjTranspose hrect
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, rectDiagonal_conjTranspose] at h
    refine h.trans (Matrix.ext fun i j ↦ ?_)
    simp only [rectDiagonal_def, of_apply, Pi.star_apply, Function.comp_apply,
      star_ofReal, μ', finCongr_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · by_cases hlt : (i : ℕ) < min m n
      · rw [dite_eq_left ⟨hij, hlt⟩, dite_eq_left ⟨hij, Nat.min_comm m n ▸ hlt⟩]; rfl
      · rw [dite_eq_right (fun hc ↦ hlt hc.2),
          dite_eq_right (fun hc ↦ (Nat.min_comm m n ▸ hlt) hc.2)]
    · rw [dite_eq_right (fun hc ↦ hij hc.1), dite_eq_right (fun hc ↦ hij hc.1)]
  exact (dualSingularValues_eq_of_unitary_rectDiagonal hUhat hVhat hμ'_anti hμ'_nn hrect_H).symm

/-- Dual singular values of `Aᵀ` agree with `dualSingularValues A` along `finCongr (min_comm n m)`.
-/
theorem dualSingularValues_transpose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualSingularValues Aᵀ = dualSingularValues A ∘ finCongr (Nat.min_comm n m) := by
  have htr : Aᵀ = (A.map star)ᴴ := Matrix.ext fun i j ↦ (star_star (A j i)).symm
  rw [htr, dualSingularValues_conjTranspose, dualSingularValues_map_star]

@[simp, grind =] theorem dualRank_map_star (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank (A.map star) = dualRank A := by
  rw [dualRank_def, dualRank_def, dualSingularValues_map_star]

@[simp, grind =] theorem dualARank_map_star (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (A.map star) = dualARank A := by
  rw [dualARank_def, dualARank_def, dualSingularValues_map_star]

@[simp, grind =] theorem dualRank_conjTranspose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank Aᴴ = dualRank A := by
  rw [dualRank_def, dualRank_def, dualSingularValues_conjTranspose]
  exact card_filter_equiv (finCongr (Nat.min_comm n m)) (fun i ↦ 0 < dualSingularValues A i)

@[simp, grind =] theorem dualARank_conjTranspose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank Aᴴ = dualARank A := by
  rw [dualARank_def, dualARank_def, dualSingularValues_conjTranspose]
  exact card_filter_equiv (finCongr (Nat.min_comm n m)) (fun i ↦ 0 < (dualSingularValues A i).fst)

@[simp, grind =] theorem dualRank_transpose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank Aᵀ = dualRank A := by
  have htr : Aᵀ = (A.map star)ᴴ := Matrix.ext fun i j ↦ (star_star (A j i)).symm
  rw [htr, dualRank_conjTranspose, dualRank_map_star]

@[simp, grind =] theorem dualARank_transpose (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank Aᵀ = dualARank A := by
  have htr : Aᵀ = (A.map star)ᴴ := Matrix.ext fun i j ↦ (star_star (A j i)).symm
  rw [htr, dualARank_conjTranspose, dualARank_map_star]

/-- For every `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `A`, `Aᴴ`, `Aᵀ`, and `A.map star` have equal
`dualRank`. -/
theorem dualRank_eq_conjTranspose_transpose_map_star (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A = dualRank Aᴴ ∧ dualRank A = dualRank Aᵀ ∧ dualRank A = dualRank (A.map star) :=
  ⟨(dualRank_conjTranspose A).symm, (dualRank_transpose A).symm, (dualRank_map_star A).symm⟩

/-- For every `A : Matrix (Fin m) (Fin n) ℂ[ε]`, `A`, `Aᴴ`, `Aᵀ`, and `A.map star` have equal
`dualARank`. -/
theorem dualARank_eq_conjTranspose_transpose_map_star (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A = dualARank Aᴴ ∧ dualARank A = dualARank Aᵀ ∧
      dualARank A = dualARank (A.map star) :=
  ⟨(dualARank_conjTranspose A).symm, (dualARank_transpose A).symm, (dualARank_map_star A).symm⟩

end AdjointSymmetries

/-! ### 4. Row-partitioned upper bounds (`triBlockRows`) -/

section RowPartitionedBounds

private def finSplitRowEquiv {p k : ℕ} (hk : k ≤ p) : Fin k ⊕ Fin (p - k) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private lemma finSplitRowEquiv_symm_of_lt {p k : ℕ} (hk : k ≤ p) (i : Fin p) (hi : (i : ℕ) < k) :
    (finSplitRowEquiv hk).symm i = Sum.inl ⟨i, hi⟩ :=
  (finSplitRowEquiv hk).injective (by rw [Equiv.apply_symm_apply]; ext; simp [finSplitRowEquiv])

private lemma finSplitRowEquiv_symm_of_le {p k : ℕ} (hk : k ≤ p) (i : Fin p) (hi : k ≤ (i : ℕ)) :
    (finSplitRowEquiv hk).symm i = Sum.inr ⟨(i : ℕ) - k, by omega⟩ :=
  (finSplitRowEquiv hk).injective (by
    rw [Equiv.apply_symm_apply]; ext; dsimp [finSplitRowEquiv]; omega)

variable {m n r s : ℕ}

/-- Three-block row-partitioned dual complex matrix
`[A_r; A_inf • ε; 0] : Matrix (Fin m) (Fin n) ℂ[ε]` for `r ≤ s` and `s ≤ m`, carrying `A_r` on
rows `< r`, `A_inf.map inr` on rows `r ≤ i < s`, and `0` on rows `s ≤ i < m`. -/
def triBlockRows (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ[ε] :=
  Matrix.submatrix
    (Sum.elim
      (Matrix.submatrix (Sum.elim A_r (A_inf.map inr))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrs))).symm id)
      0)
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))).symm id

/-- Definitional formula for `triBlockRows`. -/
theorem triBlockRows_def (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ) :
    triBlockRows hrs hsm A_r A_inf =
      Matrix.submatrix
        (Sum.elim
          (Matrix.submatrix (Sum.elim A_r (A_inf.map inr))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrs))).symm id)
          0)
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hsm))).symm id := by rfl

/-- Explicit row-index piecewise formula for `triBlockRows`. -/
theorem triBlockRows_apply (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) :
    triBlockRows hrs hsm A_r A_inf i j =
      if hi_r : (i : ℕ) < r then A_r ⟨i, hi_r⟩ j
      else if hi_s : (i : ℕ) < s then inr (A_inf ⟨(i : ℕ) - r, by omega⟩ j)
      else 0 := by
  let M_s : Matrix (Fin s) (Fin n) ℂ[ε] :=
    Matrix.submatrix (Sum.elim A_r (A_inf.map inr)) (finSplitRowEquiv hrs).symm id
  have h1 : triBlockRows hrs hsm A_r A_inf i j =
      (Sum.elim M_s 0 : Fin s ⊕ Fin (m - s) → Fin n → ℂ[ε])
        ((finSplitRowEquiv hsm).symm i) j := rfl
  rw [h1]
  by_cases hi_s : (i : ℕ) < s
  · rw [finSplitRowEquiv_symm_of_lt hsm i hi_s]
    have h2 : (Sum.elim M_s 0 : Fin s ⊕ Fin (m - s) → Fin n → ℂ[ε]) (Sum.inl ⟨i, hi_s⟩) j =
        (Sum.elim A_r (A_inf.map inr) : Fin r ⊕ Fin (s - r) → Fin n → ℂ[ε])
          ((finSplitRowEquiv hrs).symm ⟨i, hi_s⟩) j := rfl
    rw [h2]
    by_cases hi_r : (i : ℕ) < r
    · rw [finSplitRowEquiv_symm_of_lt hrs ⟨i, hi_s⟩ hi_r, dite_eq_left hi_r]; rfl
    · rw [finSplitRowEquiv_symm_of_le hrs ⟨i, hi_s⟩ (not_lt.mp hi_r), dite_eq_right hi_r,
        dite_eq_left hi_s]; rfl
  · rw [finSplitRowEquiv_symm_of_le hsm i (not_lt.mp hi_s), dite_eq_right (by omega),
      dite_eq_right hi_s]; rfl

@[simp, grind =] theorem triBlockRows_castLE_top (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ)
    (i : Fin r) (j : Fin n) :
    triBlockRows hrs hsm A_r A_inf (Fin.castLE (hrs.trans hsm) i) j = A_r i j := by
  have hi : ((Fin.castLE (hrs.trans hsm) i : Fin m) : ℕ) < r := i.2
  rw [triBlockRows_apply, dite_eq_left hi]; rfl

@[simp, grind =] theorem triBlockRows_mid (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ)
    (k : Fin (s - r)) (j : Fin n) :
    triBlockRows hrs hsm A_r A_inf ⟨r + k, by omega⟩ j = inr (A_inf k j) := by
  have hnr : ¬r + (k : ℕ) < r := by omega
  have hlt_s : r + (k : ℕ) < s := by omega
  rw [triBlockRows_apply, dite_eq_right hnr, dite_eq_left hlt_s]
  exact congrArg (fun idx ↦ inr (A_inf idx j)) (Fin.ext (by dsimp; omega))

@[simp, grind =] theorem triBlockRows_bot (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ)
    (k : Fin (m - s)) (j : Fin n) :
    triBlockRows hrs hsm A_r A_inf ⟨s + k, by omega⟩ j = 0 := by
  have hnr : ¬s + (k : ℕ) < r := by omega
  have hns : ¬s + (k : ℕ) < s := by omega
  rw [triBlockRows_apply, dite_eq_right hnr, dite_eq_right hns]

/-- If every row of `A : Matrix (Fin m) (Fin n) ℂ[ε]` at index `s ≤ i` vanishes identically, then
`dualRank A ≤ s`. -/
theorem dualRank_le_of_row_eq_zero {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    (hzero : ∀ i : Fin m, s ≤ (i : ℕ) → ∀ j, A i j = 0) : dualRank A ≤ s := by
  by_cases hsm : s ≤ m
  · let A_top : Matrix (Fin s) (Fin n) ℂ[ε] := Matrix.of fun i j ↦ A ⟨i, lt_of_lt_of_le i.2 hsm⟩ j
    obtain ⟨V_s, U_n, hV_s, hU_n, hrect_top⟩ := exists_dualSVD_rectDiagonal A_top
    let e_m : Fin s ⊕ Fin (m - s) ≃ Fin m := finSplitRowEquiv hsm
    let V_m : Matrix (Fin m) (Fin m) ℂ[ε] :=
      reindex e_m e_m (fromBlocks V_s 0 0 (1 : Matrix (Fin (m - s)) (Fin (m - s)) ℂ[ε]))
    have hV_m : IsDualUnitary V_m := by
      refine IsDualUnitary.reindex e_m ?_
      have hVs1 : V_sᴴ * V_s = 1 := (isDualUnitary_def V_s).mp hV_s
      rw [isDualUnitary_def, fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hVs1]
    let d : Fin (min m n) → ℝ[ε] := fun k ↦
      if hk : (k : ℕ) < min s n then dualSingularValues A_top ⟨k, hk⟩ else 0
    have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by
      dsimp only [d]; split_ifs with hk; exacts [dualSingularValues_nonneg A_top ⟨k, hk⟩, le_rfl]
    have hd_anti : Antitone d := fun k₁ k₂ hk ↦ by
      dsimp only [d]
      by_cases h₁ : (k₁ : ℕ) < min s n <;> by_cases h₂ : (k₂ : ℕ) < min s n
      · rw [dite_eq_left h₁, dite_eq_left h₂]; exact antitone_dualSingularValues A_top hk
      · rw [dite_eq_left h₁, dite_eq_right h₂]; exact dualSingularValues_nonneg A_top _
      · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hk) h₂) h₁
      · rw [dite_eq_right h₁, dite_eq_right h₂]
    have hVm_A : V_mᴴ * A = Matrix.of fun (i : Fin m) (l : Fin n) ↦
        if hi : (i : ℕ) < s then (V_sᴴ * A_top) ⟨i, hi⟩ l else 0 :=
      Matrix.ext fun i l ↦ by
        rw [Matrix.mul_apply, ← Equiv.sum_comp e_m, Fintype.sum_sum_type, of_apply]
        have h_inr : ∑ b : Fin (m - s), V_mᴴ i (e_m (Sum.inr b)) * A (e_m (Sum.inr b)) l = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            rw [hzero _ (by simp [e_m, finSplitRowEquiv]) l, mul_zero]
        rw [h_inr, add_zero]
        by_cases hi : (i : ℕ) < s
        · rw [dite_eq_left hi, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have he_i : e_m.symm i = Sum.inl ⟨i, hi⟩ := finSplitRowEquiv_symm_of_lt hsm i hi
          have hA_eq : A (e_m (Sum.inl a)) l = A_top a l :=
            congrArg (fun idx ↦ A idx l) (Fin.ext (by simp [e_m, finSplitRowEquiv]))
          simp [V_m, conjTranspose_apply, reindex_apply, he_i, hA_eq]
        · rw [dite_eq_right hi]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have he_i : e_m.symm i = Sum.inr ⟨(i : ℕ) - s, by omega⟩ :=
            finSplitRowEquiv_symm_of_le hsm i (not_lt.mp hi)
          simp [V_m, conjTranspose_apply, reindex_apply, he_i]
    have hrect_m : V_mᴴ * A * U_n = rectDiagonal m n (ofReal ∘ d) := by
      rw [hVm_A]; refine Matrix.ext fun i j ↦ ?_
      by_cases hi : (i : ℕ) < s
      · rw [show ((Matrix.of fun (i' : Fin m) (l : Fin n) ↦
            if hi' : (i' : ℕ) < s then (V_sᴴ * A_top) ⟨i', hi'⟩ l else 0) * U_n) i j =
            (V_sᴴ * A_top * U_n) ⟨i, hi⟩ j by simp [Matrix.mul_apply, hi], hrect_top]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hmin_s : (i : ℕ) < min s n := lt_min hi (hij ▸ j.2)
          rw [rectDiagonal_apply_same s n _ ⟨i, hi⟩ j hij hmin_s,
            rectDiagonal_apply_same m n _ i j hij (lt_min i.2 (hij ▸ j.2)),
            Function.comp_apply, Function.comp_apply]
          dsimp only [d]; rw [dite_eq_left hmin_s]
        · rw [rectDiagonal_apply_ne s n _ hij, rectDiagonal_apply_ne m n _ hij]
      · rw [show ((Matrix.of fun (i' : Fin m) (l : Fin n) ↦
            if hi' : (i' : ℕ) < s then (V_sᴴ * A_top) ⟨i', hi'⟩ l else 0) * U_n) i j = 0 by
            simp [Matrix.mul_apply, hi]]
        simp only [rectDiagonal_def, of_apply, Function.comp_apply, d]
        split_ifs with h1 h2
        · exact absurd (lt_of_lt_of_le h2 (min_le_left s n)) hi
        · simp
        · rfl
    have hd_eq := dualSingularValues_eq_of_unitary_rectDiagonal hV_m hU_n hd_anti hd_nn hrect_m
    by_cases hs_min : s < min m n
    · rw [← dualSingularValues_eq_zero_iff_dualRank_le A ⟨s, hs_min⟩, ← hd_eq]
      exact dite_eq_right (by omega : ¬s < min s n)
    · exact (dualRank_le_min A).trans (not_lt.mp hs_min)
  · exact (dualRank_le_left A).trans (by omega)

/-- If the standard part of every row of `A : Matrix (Fin m) (Fin n) ℂ[ε]` at index `r ≤ i`
vanishes, then `dualARank A ≤ r`. -/
theorem dualARank_le_of_fst_row_eq_zero {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    (hfst : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j, (A i j).fst = 0) : dualARank A ≤ r := by
  rw [← dualRank_map_fst_map_inl]
  exact dualRank_le_of_row_eq_zero fun i hi j ↦ by simp [hfst i hi j]

/-- Row-vanishing upper bounds on `dualRank` and `dualARank`: if `(A i j).fst = 0` for all `i ≥ r`
and `A i j = 0` for all `i ≥ s`, then `dualRank A ≤ s ∧ dualARank A ≤ r`. -/
theorem dualRank_le_and_dualARank_le_of_row_vanishing {A : Matrix (Fin m) (Fin n) ℂ[ε]}
    (hfst : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j, (A i j).fst = 0)
    (hzero : ∀ i : Fin m, s ≤ (i : ℕ) → ∀ j, A i j = 0) :
    dualRank A ≤ s ∧ dualARank A ≤ r :=
  ⟨dualRank_le_of_row_eq_zero hzero, dualARank_le_of_fst_row_eq_zero hfst⟩

/-- Upper bounds on the rank and appreciable rank of `triBlockRows hrs hsm A_r A_inf`. -/
theorem dualRank_triBlockRows_le_and_dualARank_le (hrs : r ≤ s) (hsm : s ≤ m)
    (A_r : Matrix (Fin r) (Fin n) ℂ[ε]) (A_inf : Matrix (Fin (s - r)) (Fin n) ℂ) :
    dualRank (triBlockRows hrs hsm A_r A_inf) ≤ s ∧
      dualARank (triBlockRows hrs hsm A_r A_inf) ≤ r :=
  dualRank_le_and_dualARank_le_of_row_vanishing
    (fun _ hi _ ↦ by rw [triBlockRows_apply, dite_eq_right (not_lt.mpr hi)]; split_ifs <;> simp)
    (fun _ hi _ ↦ by
      rw [triBlockRows_apply, dite_eq_right (by omega), dite_eq_right (not_lt.mpr hi)])

end RowPartitionedBounds

/-! ### 5. Multiplicative rank inequalities -/

section MultiplicativeRank

variable {m n p : ℕ}

/-- Left multiplicative rank bound: `dualRank (A * B) ≤ dualRank A`. -/
theorem dualRank_mul_le_left (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualRank (A * B) ≤ dualRank A := by
  obtain ⟨Vhat, Uhat, hVhat, _, hA⟩ :=
    exists_mul_rectDiagonal_dualSingularValues_mul_conjTranspose A
  let D : Matrix (Fin m) (Fin n) ℂ[ε] := rectDiagonal m n (ofReal ∘ dualSingularValues A)
  have hAB : A * B = Vhat * (D * (Uhatᴴ * B)) := by rw [hA]; simp only [D, Matrix.mul_assoc]
  rw [hAB, dualRank_unitary_mul hVhat]
  refine dualRank_le_of_row_eq_zero fun i hi k ↦ ?_
  rw [rectDiagonal_mul_apply]; split_ifs with h
  · rw [Function.comp_apply, (dualSingularValues_eq_zero_iff_dualRank_le A ⟨i, h.2⟩).mpr hi,
      map_zero, zero_mul]
  · rfl

/-- Right multiplicative rank bound: `dualRank (A * B) ≤ dualRank B`. -/
theorem dualRank_mul_le_right (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualRank (A * B) ≤ dualRank B := by
  rw [← dualRank_conjTranspose (A * B), conjTranspose_mul, ← dualRank_conjTranspose B]
  exact dualRank_mul_le_left Bᴴ Aᴴ

/-- Multiplicative rank inequality: `dualRank (A * B) ≤ min (dualRank A) (dualRank B)`. -/
theorem dualRank_mul_le_min (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualRank (A * B) ≤ min (dualRank A) (dualRank B) :=
  le_min (dualRank_mul_le_left A B) (dualRank_mul_le_right A B)

/-- Left multiplicative appreciable-rank bound: `dualARank (A * B) ≤ dualARank A`. -/
theorem dualARank_mul_le_left (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualARank (A * B) ≤ dualARank A := by
  rw [← dualRank_map_fst_map_inl (A * B), ← dualRank_map_fst_map_inl A, map_fst_mul,
    ← map_inl_mul_map_inl]
  exact dualRank_mul_le_left _ _

/-- Right multiplicative appreciable-rank bound: `dualARank (A * B) ≤ dualARank B`. -/
theorem dualARank_mul_le_right (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualARank (A * B) ≤ dualARank B := by
  rw [← dualARank_conjTranspose (A * B), conjTranspose_mul, ← dualARank_conjTranspose B]
  exact dualARank_mul_le_left Bᴴ Aᴴ

/-- Multiplicative appreciable-rank inequality:
`dualARank (A * B) ≤ min (dualARank A) (dualARank B)`. -/
theorem dualARank_mul_le_min (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin n) (Fin p) ℂ[ε]) : dualARank (A * B) ≤ min (dualARank A) (dualARank B) :=
  le_min (dualARank_mul_le_left A B) (dualARank_mul_le_right A B)

end MultiplicativeRank

/-! ### 6. Rank factorization characterization and counterexample to `\max` -/

section FactorizationCharacterization

private lemma sum_fin_lt_eq {M : Type*} [AddCommMonoid M] {p t : ℕ} (ht : t ≤ p)
    (f : Fin p → M) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ (k : ℕ) < t), f k) =
      ∑ c : Fin t, f ⟨c, lt_of_lt_of_le c.2 ht⟩ :=
  Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun c _ ↦ ⟨⟨c, lt_of_lt_of_le c.2 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩,
      Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

variable {m n : ℕ}

/-- Every dual complex matrix `A : Matrix (Fin m) (Fin n) ℂ[ε]` factors through inner dimension
`dualRank A`. -/
theorem exists_mul_eq_of_dualRank (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    ∃ (B : Matrix (Fin m) (Fin (dualRank A)) ℂ[ε])
      (C : Matrix (Fin (dualRank A)) (Fin n) ℂ[ε]), A = B * C := by
  obtain ⟨Vhat, Uhat, mu, hV, hU, _, _, _, hrect, _⟩ := exists_dualSVD_dualARank_dualRank A
  have hA : A = Vhat * rectDiagonal m n (ofReal ∘ mu) * Uhatᴴ := by
    rw [← hrect]; simp only [Matrix.mul_assoc]
    rw [hU.mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
      hV.mul_conjTranspose_self, Matrix.one_mul]
  have hsplit : rectDiagonal m n (ofReal ∘ mu) =
      rectDiagonal m (dualRank A) (ofReal ∘ mu) *
        rectDiagonal (dualRank A) n (fun _ : Fin (dualRank A) ↦ (1 : ℂ[ε])) := by
    rw [rectDiagonal_mul_rectDiagonal]
    exact congrArg (rectDiagonal m n) (funext fun _ ↦ (mul_one _).symm)
  refine ⟨Vhat * rectDiagonal m (dualRank A) (ofReal ∘ mu),
    rectDiagonal (dualRank A) n (fun _ : Fin (dualRank A) ↦ (1 : ℂ[ε])) * Uhatᴴ, ?_⟩
  conv_lhs => rw [hA, hsplit]
  simp only [Matrix.mul_assoc]

/-- The set of inner dimensions `r : ℕ` through which `A : Matrix (Fin m) (Fin n) ℂ[ε]` factors as
`A = B * C` (`B : m × r`, `C : r × n`) equals `Set.Ici (dualRank A)`. -/
theorem setOf_exists_mul_eq_Ici_dualRank (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    {r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℂ[ε]) (C : Matrix (Fin r) (Fin n) ℂ[ε]),
      A = B * C} = Set.Ici (dualRank A) := by
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun ⟨B, C, hBC⟩ ↦ hBC ▸ (dualRank_mul_le_left B C).trans (dualRank_le_right B),
    fun hr ↦ ?_⟩
  obtain ⟨B₀, C₀, hA⟩ := exists_mul_eq_of_dualRank A
  let B : Matrix (Fin m) (Fin r) ℂ[ε] :=
    Matrix.of fun i k ↦ if hk : (k : ℕ) < dualRank A then B₀ i ⟨k, hk⟩ else 0
  let C : Matrix (Fin r) (Fin n) ℂ[ε] :=
    Matrix.of fun k j ↦ if hk : (k : ℕ) < dualRank A then C₀ ⟨k, hk⟩ j else 0
  refine ⟨B, C, hA.trans (Matrix.ext fun i j ↦ ?_)⟩
  have htail : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬(k : ℕ) < dualRank A),
      B i k * C k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [B, (Finset.mem_filter.mp hk).2]
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ (k : ℕ) < dualRank A),
    htail, add_zero, sum_fin_lt_eq hr]
  exact (Finset.sum_congr rfl fun c _ ↦ by simp [B, C, c.2]).symm

/-- `dualRank A` is the least inner dimension `r : ℕ` for which `A = B * C`. -/
theorem isLeast_dualRank_factorization (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    IsLeast {r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℂ[ε]) (C : Matrix (Fin r) (Fin n) ℂ[ε]),
      A = B * C} (dualRank A) := by
  rw [setOf_exists_mul_eq_Ici_dualRank]; exact isLeast_Ici

/-- `dualRank A` equals the infimum of `{r : ℕ | ∃ B C, A = B * C}`. -/
theorem dualRank_eq_sInf_factorization (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A = sInf {r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℂ[ε])
      (C : Matrix (Fin r) (Fin n) ℂ[ε]), A = B * C} :=
  (isLeast_dualRank_factorization A).csInf_eq.symm

/-- Concrete `Fin 2 × Fin 2` counterexample witness refuting `\max` in place of `\min` for the
inner-dimension factorization set: `A = diagonal ![1, 0]` is nonzero with `dualRank A = 1`, yet
its unconstrained factorization set has no greatest element and its `r ≤ min 2 2`-bounded
factorization set has greatest element `2 ≠ 1`. -/
theorem not_isGreatest_dualRank_factorization_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ[ε],
      A ≠ 0 ∧ dualRank A = 1 ∧
      (¬ ∃ M, IsGreatest
        {r : ℕ | ∃ (B : Matrix (Fin 2) (Fin r) ℂ[ε]) (C : Matrix (Fin r) (Fin 2) ℂ[ε]),
          A = B * C} M) ∧
      IsGreatest
        {r : ℕ | r ≤ min 2 2 ∧
          ∃ (B : Matrix (Fin 2) (Fin r) ℂ[ε]) (C : Matrix (Fin r) (Fin 2) ℂ[ε]),
            A = B * C} 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ[ε] := diagonal ![1, 0]
  let μ : Fin (min 2 2) → ℝ[ε] := ![1, 0]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [μ]
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> simp [μ]
  have hrect : (1 : Matrix (Fin 2) (Fin 2) ℂ[ε])ᴴ * A * 1 =
      rectDiagonal 2 2 (ofReal ∘ μ) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, μ, rectDiagonal_def]
  have hsv : dualSingularValues A = μ := (dualSingularValues_eq_of_unitary_rectDiagonal
    isDualUnitary_one isDualUnitary_one hμ_anti hμ_nn hrect).symm
  have hrank : dualRank A = 1 := by
    rw [dualRank_def, hsv]
    have hflt : (Finset.univ.filter fun i : Fin (min 2 2) ↦ 0 < μ i) = {⟨0, by decide⟩} := by
      ext i; fin_cases i <;> simp [μ, zero_lt_one]
    rw [hflt, Finset.card_singleton]
  have hne : A ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℂ[ε])) (by simpa [A] using congr_fun₂ h0 0 0)
  refine ⟨A, hne, hrank, ?_, ⟨⟨by decide, ?_⟩, fun _ hr ↦ hr.1⟩⟩
  · rintro ⟨M, _, hM_ub⟩
    rw [setOf_exists_mul_eq_Ici_dualRank, hrank] at hM_ub
    have := hM_ub (by simp : 1 ≤ M + 1); omega
  · have hmem : (2 : ℕ) ∈ Set.Ici (dualRank A) := by rw [Set.mem_Ici, hrank]; decide
    rwa [← setOf_exists_mul_eq_Ici_dualRank] at hmem

end FactorizationCharacterization

/-! ### 7. Vertical row stacking (`stackDualRows`) -/

section RowStacking

variable {m q n : ℕ}

/-- Vertically stack `A : Matrix (Fin m) (Fin n) ℂ[ε]` above `B : Matrix (Fin q) (Fin n) ℂ[ε]`
into `[A; B] : Matrix (Fin (m + q)) (Fin n) ℂ[ε]`. -/
def stackDualRows (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) : Matrix (Fin (m + q)) (Fin n) ℂ[ε] :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i

/-- Definitional formula for `stackDualRows`. -/
theorem stackDualRows_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) (B : Matrix (Fin q) (Fin n) ℂ[ε]) :
    stackDualRows A B =
      Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) i := by rfl

@[simp, grind =] theorem stackDualRows_castAdd (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) (i₁ : Fin m) (j : Fin n) :
    stackDualRows A B (Fin.castAdd q i₁) j = A i₁ j := by simp [stackDualRows]

@[simp, grind =] theorem stackDualRows_natAdd (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) (i₂ : Fin q) (j : Fin n) :
    stackDualRows A B (Fin.natAdd m i₂) j = B i₂ j := by simp [stackDualRows]

@[simp, grind =] theorem stackDualRows_mulVec (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) (x : Fin n → ℂ[ε]) :
    stackDualRows A B *ᵥ x = Fin.addCases (A *ᵥ x) (B *ᵥ x) :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp [mulVec, dotProduct])
    (fun _ ↦ by simp [mulVec, dotProduct]) i

/-- Row-stacking subadditivity of dual rank:
`dualRank (stackDualRows A B) ≤ dualRank A + dualRank B`. -/
theorem dualRank_stackDualRows_le (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) :
    dualRank (stackDualRows A B) ≤ dualRank A + dualRank B := by
  obtain ⟨B₁, C₁, hA⟩ := exists_mul_eq_of_dualRank A
  obtain ⟨B₂, C₂, hB⟩ := exists_mul_eq_of_dualRank B
  let P : Matrix (Fin (m + q)) (Fin (dualRank A + dualRank B)) ℂ[ε] :=
    Matrix.of fun i k ↦
      Fin.addCases (fun i₁ ↦ Fin.addCases (fun k₁ ↦ B₁ i₁ k₁) (fun _ ↦ 0) k)
        (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun k₂ ↦ B₂ i₂ k₂) k) i
  have hPQ : stackDualRows A B = P * stackDualRows C₁ C₂ :=
    Matrix.ext fun i j ↦ Fin.addCases
      (fun i₁ ↦ by
        rw [stackDualRows_castAdd, congr_fun₂ hA i₁ j, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_add]
        simp only [P, of_apply, Fin.addCases_left, Fin.addCases_right, stackDualRows_castAdd,
          stackDualRows_natAdd, zero_mul, Finset.sum_const_zero, add_zero])
      (fun i₂ ↦ by
        rw [stackDualRows_natAdd, congr_fun₂ hB i₂ j, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_add]
        simp only [P, of_apply, Fin.addCases_left, Fin.addCases_right, stackDualRows_castAdd,
          stackDualRows_natAdd, zero_mul, Finset.sum_const_zero, zero_add]) i
  exact (isLeast_dualRank_factorization (stackDualRows A B)).2 ⟨P, stackDualRows C₁ C₂, hPQ⟩

/-- Row-stacking subadditivity of appreciable rank:
`dualARank (stackDualRows A B) ≤ dualARank A + dualARank B`. -/
theorem dualARank_stackDualRows_le (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (B : Matrix (Fin q) (Fin n) ℂ[ε]) :
    dualARank (stackDualRows A B) ≤ dualARank A + dualARank B := by
  have hmap : ((stackDualRows A B).map fst).map (inl : ℂ → ℂ[ε]) =
      stackDualRows ((A.map fst).map inl) ((B.map fst).map inl) :=
    Matrix.ext fun i j ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  rw [← dualRank_map_fst_map_inl, hmap, ← dualRank_map_fst_map_inl A, ← dualRank_map_fst_map_inl B]
  exact dualRank_stackDualRows_le _ _

end RowStacking

/-! ### 8. Subadditivity and two-sided rank bounds for sums and differences -/

section SumBounds

variable {m n : ℕ}

/-- Subadditivity of dual rank: `dualRank (A + B) ≤ dualRank A + dualRank B`. -/
theorem dualRank_add_le (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank (A + B) ≤ dualRank A + dualRank B := by
  let S : Matrix (Fin m) (Fin (m + m)) ℂ[ε] := Matrix.of fun i k ↦
    Fin.addCases (fun i₁ ↦ if i = i₁ then 1 else 0) (fun i₂ ↦ if i = i₂ then 1 else 0) k
  have hsum : A + B = S * stackDualRows A B := Matrix.ext fun i j ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_add]
    simp only [S, of_apply, Fin.addCases_left, Fin.addCases_right, stackDualRows_castAdd,
      stackDualRows_natAdd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hsum]
  exact (dualRank_mul_le_right S (stackDualRows A B)).trans (dualRank_stackDualRows_le A B)

/-- Subadditivity of appreciable rank: `dualARank (A + B) ≤ dualARank A + dualARank B`. -/
theorem dualARank_add_le (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (A + B) ≤ dualARank A + dualARank B := by
  have hmap : ((A + B).map fst).map (inl : ℂ → ℂ[ε]) =
      (A.map fst).map inl + (B.map fst).map inl := by ext i j : 2 <;> simp
  rw [← dualRank_map_fst_map_inl, hmap, ← dualRank_map_fst_map_inl A, ← dualRank_map_fst_map_inl B]
  exact dualRank_add_le _ _

/-- Rank bound for matrix differences: `dualRank (A - B) ≤ dualRank A + dualRank B`. -/
theorem dualRank_sub_le_add (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank (A - B) ≤ dualRank A + dualRank B := by
  rw [sub_eq_add_neg, ← dualRank_neg B]; exact dualRank_add_le A (-B)

/-- Appreciable-rank bound for matrix differences:
`dualARank (A - B) ≤ dualARank A + dualARank B`. -/
theorem dualARank_sub_le_add (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank (A - B) ≤ dualARank A + dualARank B := by
  rw [sub_eq_add_neg, ← dualARank_neg B]; exact dualARank_add_le A (-B)

/-- Triangle-difference inequality `dualRank A ≤ dualRank (A - B) + dualRank B`. -/
theorem dualRank_le_dualRank_sub_add (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualRank A ≤ dualRank (A - B) + dualRank B := by
  simpa only [sub_add_cancel] using dualRank_add_le (A - B) B

/-- Triangle-difference inequality `dualARank A ≤ dualARank (A - B) + dualARank B`. -/
theorem dualARank_le_dualARank_sub_add (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A ≤ dualARank (A - B) + dualARank B := by
  simpa only [sub_add_cancel] using dualARank_add_le (A - B) B

/-- Two-sided `ℤ`-valued rank bounds for `A + B`:
`dualRank A - dualRank B ≤ dualRank (A + B) ≤ dualRank A + dualRank B`. -/
theorem dualRank_add_bounds_int (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    (dualRank A : ℤ) - (dualRank B : ℤ) ≤ (dualRank (A + B) : ℤ) ∧
      (dualRank (A + B) : ℤ) ≤ (dualRank A : ℤ) + (dualRank B : ℤ) := by
  have h1 : dualRank A ≤ dualRank (A + B) + dualRank B := by
    simpa only [add_neg_cancel_right, dualRank_neg] using dualRank_add_le (A + B) (-B)
  have h2 := dualRank_add_le A B
  omega

/-- Two-sided `ℤ`-valued appreciable-rank bounds for `A + B`:
`dualARank A - dualARank B ≤ dualARank (A + B) ≤ dualARank A + dualARank B`. -/
theorem dualARank_add_bounds_int (A B : Matrix (Fin m) (Fin n) ℂ[ε]) :
    (dualARank A : ℤ) - (dualARank B : ℤ) ≤ (dualARank (A + B) : ℤ) ∧
      (dualARank (A + B) : ℤ) ≤ (dualARank A : ℤ) + (dualARank B : ℤ) := by
  have h1 : dualARank A ≤ dualARank (A + B) + dualARank B := by
    simpa only [add_neg_cancel_right, dualARank_neg] using dualARank_add_le (A + B) (-B)
  have h2 := dualARank_add_le A B
  omega

end SumBounds

/-! ### 9. Standard-part singular value correspondence and `dualARank = (A.map fst).rank` -/

section StandardPartCorrespondence

variable {m n : ℕ}

/-- The standard part of the `i`-th dual singular value of `A : Matrix (Fin m) (Fin n) ℂ[ε]`
equals the `i`-th singular value of the complex standard-part matrix `A.map fst`. -/
theorem fst_dualSingularValues_eq_singularValues_map_fst
    (A : Matrix (Fin m) (Fin n) ℂ[ε]) (i : Fin (min m n)) :
    (dualSingularValues A i).fst = (toEuclideanLin (A.map fst)).singularValues i :=
  fst_dualSingularValues_aux A i

/-- Standard-part equality equivalence: `(fun i ↦ (dualSingularValues A i).fst) = σ_st` holds iff
`(fun i : Fin (min m n) ↦ (toEuclideanLin (A.map fst)).singularValues i) = σ_st`. -/
theorem fst_comp_dualSingularValues_eq_iff (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (σ_st : Fin (min m n) → ℝ) :
    (fun i : Fin (min m n) ↦ (dualSingularValues A i).fst) = σ_st ↔
      (fun i : Fin (min m n) ↦ (toEuclideanLin (A.map fst)).singularValues i) = σ_st := by
  simp_rw [funext_iff, fst_dualSingularValues_eq_singularValues_map_fst]

/-- A dual complex matrix `A : Matrix (Fin m) (Fin n) ℂ[ε]` has dual singular values
`fun i ↦ ⟨σ_st i, σ_inf i⟩` for some `σ_inf : Fin (min m n) → ℝ` if and only if `A.map fst` has
singular values `σ_st`. -/
theorem exists_snd_dualSingularValues_eq_iff (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (σ_st : Fin (min m n) → ℝ) :
    (∃ σ_inf : Fin (min m n) → ℝ, dualSingularValues A = fun i ↦ ⟨σ_st i, σ_inf i⟩) ↔
      (fun i : Fin (min m n) ↦ (toEuclideanLin (A.map fst)).singularValues i) = σ_st := by
  rw [← fst_comp_dualSingularValues_eq_iff]
  exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ by simpa using congrArg fst (congrFun h i), fun h ↦
    ⟨fun i ↦ (dualSingularValues A i).snd, funext fun i ↦ TrivSqZeroExt.ext (congrFun h i) rfl⟩⟩

/-- The appreciable rank of any dual complex matrix `A : Matrix (Fin m) (Fin n) ℂ[ε]` equals the
rank of its complex standard-part matrix `A.map fst`. -/
theorem dualARank_eq_rank_map_fst (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    dualARank A = (A.map fst).rank := by
  have hrank_le : (A.map fst).rank ≤ min m n :=
    le_min (by simpa using rank_le_card_height (A.map fst))
      (by simpa using rank_le_card_width (A.map fst))
  have hiff : ∀ i : Fin (min m n),
      0 < (dualSingularValues A i).fst ↔ (i : ℕ) < (A.map fst).rank := fun i ↦ by
    rw [fst_dualSingularValues_eq_singularValues_map_fst,
      LinearMap.singularValues_pos_iff_lt_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
  rw [dualARank_def, ← card_fin_lt hrank_le]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff i]

end StandardPartCorrespondence

/-! ### 10. Intended-domain benchmark witness -/

section BenchmarkWitness

private lemma isDualUnitary_one_add_map_inr {p : ℕ} {K : Matrix (Fin p) (Fin p) ℂ}
    (hK : K ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℂ)) : IsDualUnitary (1 + K.map inr) := by
  rw [isDualUnitary_iff_mem_unitary, mem_unitary_dualNumber_iff_exists_skewAdjoint]
  refine ⟨1, one_mem _, K, hK, ?_⟩
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext i j : 2 <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1, Matrix.mul_one]

/-- Concrete non-diagonal `Fin 3 × Fin 3` dual complex matrix `A` satisfying `dualARank A = 1`,
`dualRank A = 2`, and `dualARank A < dualRank A ∧ dualRank A < 3`. -/
theorem exists_fin_three_dualRank_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ[ε],
      (A 1 0).fst ≠ 0 ∧ A 1 2 ≠ 0 ∧
      dualARank A = 1 ∧ dualRank A = 2 ∧
      dualARank A < dualRank A ∧ dualRank A < 3 := by
  let μ : Fin (min 3 3) → ℝ[ε] := ![inl 2 + inr 1, inr 3, 0]
  let D : Matrix (Fin 3) (Fin 3) ℂ[ε] := rectDiagonal 3 3 (ofReal ∘ μ)
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hP : P ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    have hPP : Pᴴ * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    exact ⟨hPP, mul_eq_one_comm.mp hPP⟩
  let K : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 0, Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]
  have hK : IsDualUnitary (1 + K.map inr) := isDualUnitary_one_add_map_inr (by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, conjTranspose_apply])
  let V : Matrix (Fin 3) (Fin 3) ℂ[ε] := P.map inl * (1 + K.map inr)
  let U : Matrix (Fin 3) (Fin 3) ℂ[ε] := 1 + K.map inr
  have hV : IsDualUnitary V := (isDualUnitary_map_inl hP).mul hK
  let A : Matrix (Fin 3) (Fin 3) ℂ[ε] := V * D * Uᴴ
  have hrect : Vᴴ * A * U = D := by
    dsimp only [A]
    calc Vᴴ * (V * D * Uᴴ) * U = (Vᴴ * V) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hV, hK, Matrix.one_mul, Matrix.mul_one]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [μ, le_iff]
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by fin_cases i <;> simp [μ, le_iff]
  have hsv : dualSingularValues A = μ :=
    (dualSingularValues_eq_of_unitary_rectDiagonal hV hK hμ_anti hμ_nn hrect).symm
  have harank : dualARank A = 1 := by
    rw [dualARank_def, hsv]
    have hflt : (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < (μ i).fst) = {⟨0, by decide⟩} := by
      ext i; fin_cases i <;> simp [μ, Fin.ext_iff]
    rw [hflt, Finset.card_singleton]
  have hrank : dualRank A = 2 := by
    rw [dualRank_def, hsv]
    have hflt : (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < μ i) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext i; fin_cases i <;> simp [μ, lt_iff, Fin.ext_iff]
    rw [hflt, Finset.card_pair (by decide)]
  have hA10 : (A 1 0).fst ≠ 0 := fun h0 ↦ by
    have hf := congrArg Complex.re h0
    simp [A, V, U, D, P, K, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply] at hf
  have hA12 : A 1 2 ≠ 0 := fun h0 ↦ by
    have hs := congrArg (Complex.im ∘ snd) h0
    simp [A, V, U, D, P, K, μ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
      conjTranspose_apply] at hs
  exact ⟨A, hA10, hA12, harank, hrank, by omega, by omega⟩

end BenchmarkWitness

end Papers.arxiv_2201_12781
