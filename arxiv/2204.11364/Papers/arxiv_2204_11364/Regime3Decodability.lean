module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.PolyUtil

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regime 3 Decodability Rank Lemma (`K - U + 1 < U < K - 1`)

User-block partition, polynomial matrix `regime3GPolyMat`, `Fin U`-indexed cofactor left-null
vectors `cofactorNullVecFin`, polynomial second-round decoding vectors `regime3SPoly`, and the
5-block specialization proof of Lemma 3 (`det_regime3DecPoly_ne_zero`) for Regime 3
(`K - U + 1 < U` and `U < K - 1`) of `arXiv:2204.11364`, Section IV.C and Appendix D.

## Main declarations

- User-block partition and `\mathcal{G}_2` column-user map:
  `regime3Block1`, `regime3Block2`, `regime3Block3`, `regime3G2User`,
  `regime3G2User_injective`, `regime3G2User_mem_block1_or_block3`,
  `mem_range_regime3G2User_iff`.
- `Fin U` column deletion and cofactor left-null vectors:
  `colDelete`, `cofactorNullVecFin`, `cofactorNullVecFin_dotProduct_col`,
  `vecMul_cofactorNullVecFin`, `map_cofactorNullVecFin`, `cofactorNullVecFin_totalDegree_le`,
  `cofactorNullVecFin_ne_zero_iff`, `exists_ne_zero_mul_eq_cofactorNullVecFin`,
  `rank_submatrix_colDelete_of_det_ne_zero`, `rank_eq_sub_one_of_vecMul_eq_zero`.
- Polynomial matrix `G` and Lemma 3 decodability determinant:
  `Regime3Var`, `regime3GPolyMat`, `regime3GPolyMat_totalDegree_le`,
  `det_regime3GPolyMat_totalDegree_le`, `det_regime3GPolyMat_ne_zero`,
  `regime3SPoly`, `regime3SPoly_totalDegree_le`, `regime3DecPolyMat`, `regime3DecPoly`,
  `regime3DecPoly_totalDegree_le`, `det_regime3DecPoly_ne_zero`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.C: second-round left-null vectors
    `\eqref{eq:unknown G2 matrix}`, `\eqref{eq:left null vector of user k-u+1}`, and Lemma 3.
  - Appendix D: polynomial matrix `G`
    (`\eqref{eq:U vectors matrix}`–`\eqref{eq:choice of G}`), explicit left-null vectors
    `\eqref{eq:sk of first set first group}`–`\eqref{eq:sk of second set first group}`, and full
    rank of the specialized `U × U` matrix (`det_regime3DecPoly_ne_zero`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

/-! ### 1. User-block partition and `\mathcal{G}_2` column-user map -/

section UserBlocks

/-- First block of users `[0, K - U)` in 0-based indexing (`[1 : K - U]` in the paper). -/
def regime3Block1 (K U : ℕ) : Finset (Fin K) := Finset.univ.filter fun k ↦ k.1 < K - U

/-- Unfolding formula for `regime3Block1`. -/
theorem regime3Block1_def (K U : ℕ) :
    regime3Block1 K U = Finset.univ.filter fun k ↦ k.1 < K - U := by rfl

@[simp, grind =]
theorem mem_regime3Block1 {K U : ℕ} {k : Fin K} :
    k ∈ regime3Block1 K U ↔ k.1 < K - U := by simp [regime3Block1_def]

/-- Cardinality of `regime3Block1 K U` when `U ≤ K`. -/
theorem card_regime3Block1 {K U : ℕ} (hUK : U ≤ K) : (regime3Block1 K U).card = K - U :=
  (Finset.card_bij (fun (k : Fin K) (hk : k ∈ regime3Block1 K U) ↦
      (⟨k.1, mem_regime3Block1.mp hk⟩ : Fin (K - U)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, by have := i.isLt; omega⟩, mem_regime3Block1.mpr i.isLt, rfl⟩)).trans
    (Fintype.card_fin _)

/-- Middle block of users `[K - U, 2 * (K - U))` (`[K - U + 1 : 2K - 2U]` in the paper). -/
def regime3Block2 (K U : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ K - U ≤ k.1 ∧ k.1 < 2 * (K - U)

/-- Unfolding formula for `regime3Block2`. -/
theorem regime3Block2_def (K U : ℕ) :
    regime3Block2 K U = Finset.univ.filter fun k ↦ K - U ≤ k.1 ∧ k.1 < 2 * (K - U) := by rfl

@[simp, grind =]
theorem mem_regime3Block2 {K U : ℕ} {k : Fin K} :
    k ∈ regime3Block2 K U ↔ K - U ≤ k.1 ∧ k.1 < 2 * (K - U) := by simp [regime3Block2_def]

/-- Cardinality of `regime3Block2 K U` when `2 * (K - U) ≤ K`. -/
theorem card_regime3Block2 {K U : ℕ} (h2 : 2 * (K - U) ≤ K) : (regime3Block2 K U).card = K - U :=
  (Finset.card_bij (fun (k : Fin K) (hk : k ∈ regime3Block2 K U) ↦
      (⟨k.1 - (K - U), by have := mem_regime3Block2.mp hk; omega⟩ : Fin (K - U)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha _ hb h ↦ by
      have := mem_regime3Block2.mp ha; have := mem_regime3Block2.mp hb
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun i _ ↦ ⟨⟨i.1 + (K - U), by have := i.isLt; omega⟩,
      mem_regime3Block2.mpr ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (Fintype.card_fin _)

/-- Third block of users `[2 * (K - U), K)` (`[2K - 2U + 1 : K]` in the paper). -/
def regime3Block3 (K U : ℕ) : Finset (Fin K) := Finset.univ.filter fun k ↦ 2 * (K - U) ≤ k.1

/-- Unfolding formula for `regime3Block3`. -/
theorem regime3Block3_def (K U : ℕ) :
    regime3Block3 K U = Finset.univ.filter fun k ↦ 2 * (K - U) ≤ k.1 := by rfl

@[simp, grind =]
theorem mem_regime3Block3 {K U : ℕ} {k : Fin K} :
    k ∈ regime3Block3 K U ↔ 2 * (K - U) ≤ k.1 := by simp [regime3Block3_def]

/-- Cardinality of `regime3Block3 K U` when `2 * (K - U) ≤ K`. -/
theorem card_regime3Block3 {K U : ℕ} (h2 : 2 * (K - U) ≤ K) :
    (regime3Block3 K U).card = K - 2 * (K - U) :=
  (Finset.card_bij (fun (k : Fin K) (hk : k ∈ regime3Block3 K U) ↦
      (⟨k.1 - 2 * (K - U), by have := k.isLt; have := mem_regime3Block3.mp hk; omega⟩ :
        Fin (K - 2 * (K - U))))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha _ hb h ↦ by
      have := mem_regime3Block3.mp ha; have := mem_regime3Block3.mp hb
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun i _ ↦ ⟨⟨i.1 + 2 * (K - U), by have := i.isLt; omega⟩,
      mem_regime3Block3.mpr (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)).trans
    (Fintype.card_fin _)

/-- Equivalent `2 * U - K` formula for `(regime3Block3 K U).card`. -/
theorem card_regime3Block3_eq_two_mul_sub {K U : ℕ} (h2 : 2 * (K - U) ≤ K) (hUK : U ≤ K) :
    (regime3Block3 K U).card = 2 * U - K := by rw [card_regime3Block3 h2]; omega

/-- `regime3Block1` and `regime3Block2` are disjoint. -/
theorem disjoint_regime3Block1_regime3Block2 (K U : ℕ) :
    Disjoint (regime3Block1 K U) (regime3Block2 K U) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_regime3Block1] at h1; rw [mem_regime3Block2] at h2; omega

/-- `regime3Block1` and `regime3Block3` are disjoint. -/
theorem disjoint_regime3Block1_regime3Block3 (K U : ℕ) :
    Disjoint (regime3Block1 K U) (regime3Block3 K U) :=
  Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
    rw [mem_regime3Block1] at h1; rw [mem_regime3Block3] at h3; omega

/-- `regime3Block2` and `regime3Block3` are disjoint. -/
theorem disjoint_regime3Block2_regime3Block3 (K U : ℕ) :
    Disjoint (regime3Block2 K U) (regime3Block3 K U) :=
  Finset.disjoint_left.mpr fun _ h2 h3 ↦ by
    rw [mem_regime3Block2] at h2; rw [mem_regime3Block3] at h3; omega

/-- The three user blocks partition `Fin K`. -/
theorem regime3Block1_union_regime3Block2_union_regime3Block3 (K U : ℕ) :
    regime3Block1 K U ∪ regime3Block2 K U ∪ regime3Block3 K U = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_regime3Block1, mem_regime3Block2, mem_regime3Block3,
    Finset.mem_univ, iff_true]
  omega

/-- Column-to-user map onto `[0, K - U) ∪ [2 * (K - U), K)` indexing `\mathcal{G}_2`. -/
@[expose] def regime3G2User {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (c : Fin U) :
    Fin K :=
  if c.1 < K - U then ⟨c.1, by omega⟩ else ⟨c.1 + (K - U), by omega⟩

/-- Unfolding formula for `regime3G2User`. -/
theorem regime3G2User_def {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (c : Fin U) :
    regime3G2User hU_gt hUK_lt c =
      if c.1 < K - U then ⟨c.1, by omega⟩ else ⟨c.1 + (K - U), by omega⟩ := rfl

/-- `regime3G2User` is injective. -/
theorem regime3G2User_injective {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    Function.Injective (regime3G2User hU_gt hUK_lt) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; dsimp only [regime3G2User] at hv
  split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))

/-- Every image of `regime3G2User` belongs to `regime3Block1 K U ∪ regime3Block3 K U`. -/
theorem regime3G2User_mem_block1_or_block3 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (c : Fin U) : regime3G2User hU_gt hUK_lt c ∈ regime3Block1 K U ∪ regime3Block3 K U := by
  rw [Finset.mem_union, mem_regime3Block1, mem_regime3Block3]; dsimp only [regime3G2User]
  split_ifs with hc
  · exact Or.inl hc
  · exact Or.inr (by dsimp; omega)

/-- No image of `regime3G2User` lies in `regime3Block2 K U`. -/
theorem notMem_regime3Block2_regime3G2User {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (c : Fin U) : regime3G2User hU_gt hUK_lt c ∉ regime3Block2 K U := by
  rw [mem_regime3Block2]; dsimp only [regime3G2User]; split_ifs <;> (dsimp; omega)

/-- Exact range characterization of `regime3G2User`. -/
theorem mem_range_regime3G2User_iff {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (k : Fin K) :
    (∃ c : Fin U, regime3G2User hU_gt hUK_lt c = k) ↔
      k ∈ regime3Block1 K U ∪ regime3Block3 K U := by
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ regime3G2User_mem_block1_or_block3 hU_gt hUK_lt c, fun hk ↦ ?_⟩
  rw [Finset.mem_union, mem_regime3Block1, mem_regime3Block3] at hk
  rcases hk with hk1 | hk3
  · exact ⟨⟨k.1, by omega⟩, Fin.ext (by simp [regime3G2User, hk1])⟩
  · refine ⟨⟨k.1 - (K - U), by have := k.isLt; omega⟩, Fin.ext ?_⟩
    have hge : ¬ k.1 - (K - U) < K - U := by omega
    simp only [regime3G2User, hge, ↓reduceIte]; omega

end UserBlocks

/-! ### 2. `Fin U` column deletion and cofactor left-null vectors -/

section CofactorNullVecFin

/-- Embedding `Fin (U - 1) ↪ Fin U` skipping column `c` when `1 ≤ U`. -/
@[expose] def colDelete {U : ℕ} (hU1 : 1 ≤ U) (c : Fin U) : Fin (U - 1) ↪ Fin U :=
  ⟨fun j ↦ finCongr (Nat.sub_add_cancel hU1)
      (((finCongr (Nat.sub_add_cancel hU1)).symm c).succAbove j),
    fun _ _ h ↦ Fin.succAbove_right_injective ((finCongr (Nat.sub_add_cancel hU1)).injective h)⟩

/-- Unfolding formula for `colDelete`. -/
theorem colDelete_def {U : ℕ} (hU1 : 1 ≤ U) (c : Fin U) (j : Fin (U - 1)) :
    colDelete hU1 c j = finCongr (Nat.sub_add_cancel hU1)
      (((finCongr (Nat.sub_add_cancel hU1)).symm c).succAbove j) := rfl

/-- `colDelete hU1 c` never hits `c`. -/
@[simp]
theorem colDelete_ne {U : ℕ} (hU1 : 1 ≤ U) (c : Fin U) (j : Fin (U - 1)) :
    colDelete hU1 c j ≠ c := fun h ↦ by
  let e := finCongr (Nat.sub_add_cancel hU1)
  exact Fin.succAbove_ne (e.symm c) j (e.injective (by simpa [e, colDelete] using h))

/-- Every index `x ≠ c` in `Fin U` lies in the range of `colDelete hU1 c`. -/
theorem exists_colDelete_eq {U : ℕ} (hU1 : 1 ≤ U) {c x : Fin U} (hx : x ≠ c) :
    ∃ j : Fin (U - 1), colDelete hU1 c j = x := by
  let e := finCongr (Nat.sub_add_cancel hU1)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h : e.symm x = e.symm c ↦ hx (e.symm.injective h))
  exact ⟨j, by simpa [e, colDelete] using congrArg e hj⟩

/-- Cofactor left-null vector of a `Fin U × Fin (U - 1)` matrix when `1 ≤ U`. -/
def cofactorNullVecFin {U : ℕ} (hU1 : 1 ≤ U) {R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) R) : Fin U → R :=
  fun i ↦ cofactorNullVec (M.submatrix (finCongr (Nat.sub_add_cancel hU1)) id)
    ((finCongr (Nat.sub_add_cancel hU1)).symm i)

/-- Unfolding formula for `cofactorNullVecFin`. -/
theorem cofactorNullVecFin_def {U : ℕ} (hU1 : 1 ≤ U) {R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) R) :
    cofactorNullVecFin hU1 M = fun i ↦
      cofactorNullVec (M.submatrix (finCongr (Nat.sub_add_cancel hU1)) id)
        ((finCongr (Nat.sub_add_cancel hU1)).symm i) := by rfl

@[simp, grind =]
theorem cofactorNullVecFin_apply {U : ℕ} (hU1 : 1 ≤ U) {R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) R) (i : Fin U) :
    cofactorNullVecFin hU1 M i =
      cofactorNullVec (M.submatrix (finCongr (Nat.sub_add_cancel hU1)) id)
        ((finCongr (Nat.sub_add_cancel hU1)).symm i) := by rfl

/-- `cofactorNullVecFin hU1 M` is orthogonal to every column of `M`. -/
@[simp]
theorem cofactorNullVecFin_dotProduct_col {U : ℕ} (hU1 : 1 ≤ U) {R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) R) (j : Fin (U - 1)) :
    cofactorNullVecFin hU1 M ⬝ᵥ M.col j = 0 := by
  let e := finCongr (Nat.sub_add_cancel hU1)
  refine ((Equiv.sum_comp e fun i ↦ cofactorNullVecFin hU1 M i * M i j).symm.trans ?_).trans
    (cofactorNullVec_dotProduct_col (M.submatrix e id) j)
  exact Finset.sum_congr rfl fun i' _ ↦ by simp [e, cofactorNullVecFin_apply]

/-- `cofactorNullVecFin hU1 M` lies in the left null space of `M`. -/
@[simp]
theorem vecMul_cofactorNullVecFin {U : ℕ} (hU1 : 1 ≤ U) {R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) R) :
    Matrix.vecMul (cofactorNullVecFin hU1 M) M = 0 :=
  funext fun j ↦ cofactorNullVecFin_dotProduct_col hU1 M j

/-- Forming `cofactorNullVecFin` commutes with entrywise ring homomorphisms. -/
theorem map_cofactorNullVecFin {U : ℕ} (hU1 : 1 ≤ U) {R S : Type*} [CommRing R] [CommRing S]
    (M : Matrix (Fin U) (Fin (U - 1)) R) (φ : R →+* S) (i : Fin U) :
    cofactorNullVecFin hU1 (M.map φ) i = φ (cofactorNullVecFin hU1 M i) := by
  simp only [cofactorNullVecFin_apply]
  exact map_cofactorNullVec (M.submatrix (finCongr (Nat.sub_add_cancel hU1)) id) φ _

/-- Total-degree bound for `cofactorNullVecFin` over `MvPolynomial`. -/
theorem cofactorNullVecFin_totalDegree_le {U : ℕ} (hU1 : 1 ≤ U) {σ R : Type*} [CommRing R]
    (M : Matrix (Fin U) (Fin (U - 1)) (MvPolynomial σ R)) {d : ℕ}
    (hdeg : ∀ i j, (M i j).totalDegree ≤ d) (i : Fin U) :
    (cofactorNullVecFin hU1 M i).totalDegree ≤ (U - 1) * d := by
  rw [cofactorNullVecFin_apply]
  exact cofactorNullVec_totalDegree_le _ (fun a b ↦ hdeg _ b) _

private lemma rank_submatrix_row_equiv {m m' n K : Type*} [Fintype n] [Field K]
    (M : Matrix m n K) (e : m' ≃ m) : (M.submatrix e id).rank = M.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le M e id) ?_
  have heq : M = (M.submatrix e id).submatrix e.symm id := by ext; simp
  conv_lhs => rw [heq]
  exact Matrix.rank_submatrix_le (M.submatrix e id) e.symm id

/-- Over a field, `M : Matrix (Fin U) (Fin (U - 1)) K` has rank `U - 1` iff
`cofactorNullVecFin hU1 M ≠ 0`. -/
theorem cofactorNullVecFin_ne_zero_iff {U : ℕ} (hU1 : 1 ≤ U) {K : Type*} [Field K]
    (M : Matrix (Fin U) (Fin (U - 1)) K) :
    M.rank = U - 1 ↔ cofactorNullVecFin hU1 M ≠ 0 := by
  let e := finCongr (Nat.sub_add_cancel hU1)
  rw [← rank_submatrix_row_equiv M e, cofactorNullVec_ne_zero_iff]
  exact ⟨fun h h0 ↦ h (funext fun i' ↦ by
      simpa [e, cofactorNullVecFin_apply] using congr_fun h0 (e i')),
    fun h h0 ↦ h (funext fun i ↦ by
      simpa [e, cofactorNullVecFin_apply] using congr_fun h0 (e.symm i))⟩

/-- Over a field, every nonzero left null vector of a rank-`(U - 1)` matrix
`M : Matrix (Fin U) (Fin (U - 1)) K` is a nonzero scalar multiple of `cofactorNullVecFin hU1 M`. -/
theorem exists_ne_zero_mul_eq_cofactorNullVecFin {U : ℕ} (hU1 : 1 ≤ U) {K : Type*} [Field K]
    {M : Matrix (Fin U) (Fin (U - 1)) K} (hM : M.rank = U - 1) {v : Fin U → K}
    (hv0 : v ≠ 0) (hvM : Matrix.vecMul v M = 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • cofactorNullVecFin hU1 M := by
  let e := finCongr (Nat.sub_add_cancel hU1)
  have hM' : (M.submatrix e id).rank = U - 1 := (rank_submatrix_row_equiv M e).trans hM
  let v' : Fin (U - 1 + 1) → K := v ∘ e
  have hv0' : v' ≠ 0 := fun h0 ↦ hv0 <| funext fun i ↦ by simpa [v'] using congr_fun h0 (e.symm i)
  have hvM' : Matrix.vecMul v' (M.submatrix e id) = 0 :=
    funext fun j ↦ (Equiv.sum_comp e fun i ↦ v i * M i j).trans (congr_fun hvM j)
  obtain ⟨c, hc0, hveq⟩ := exists_ne_zero_mul_eq_of_vecMul_eq_zero hM' hv0' hvM'
  refine ⟨c, hc0, funext fun i ↦ ?_⟩
  simpa [v', e, cofactorNullVecFin_apply] using congr_fun hveq (e.symm i)

/-- Over a field, deleting any column via `colDelete` from an invertible `U × U` matrix leaves a
matrix of rank `U - 1`. -/
theorem rank_submatrix_colDelete_of_det_ne_zero {U : ℕ} (hU1 : 1 ≤ U) {K : Type*} [Field K]
    (G : Matrix (Fin U) (Fin U) K) (hG : G.det ≠ 0) (c : Fin U) :
    (G.submatrix id (colDelete hU1 c)).rank = U - 1 := by
  let e := finCongr (Nat.sub_add_cancel hU1)
  have hG' : (G.submatrix e e).det ≠ 0 := by rwa [Matrix.det_submatrix_equiv_self]
  have hrk := rank_submatrix_succAbove_of_det_ne_zero (G.submatrix e e) hG' (e.symm c)
  have hsub : (G.submatrix e e).submatrix id (e.symm c).succAbove =
      (G.submatrix id (colDelete hU1 c)).submatrix e id := rfl
  rwa [hsub, rank_submatrix_row_equiv] at hrk

/-- Over a field, if `M : Matrix (Fin U) n K` admits a nonzero left null vector and a column
submatrix of rank `U - 1`, then `M.rank = U - 1`. -/
theorem rank_eq_sub_one_of_vecMul_eq_zero {U : ℕ} (hU1 : 1 ≤ U) {n K : Type*} [Field K]
    [Fintype n] (M : Matrix (Fin U) n K) {v : Fin U → K} (hv0 : v ≠ 0)
    (hvM : Matrix.vecMul v M = 0) (c : Fin (U - 1) ↪ n) (hrc : (M.submatrix id c).rank = U - 1) :
    M.rank = U - 1 := by
  have hle : M.rank ≤ U - 1 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
    have hv_mem : v ∈ LinearMap.ker M.vecMulLinear := by
      simpa [LinearMap.mem_ker, Matrix.vecMulLinear_apply] using hvM
    have hker_pos : 0 < Module.finrank K (LinearMap.ker M.vecMulLinear) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_mem⟩, by simpa using hv0⟩
    have hrange : Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
      rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull; omega
  exact le_antisymm hle (hrc.symm.trans_le (Matrix.rank_submatrix_le M id c))

end CofactorNullVecFin

/-! ### 3. Polynomial matrix `G`, second-round vectors `regime3SPoly`, and `regime3DecPoly` -/

section PolynomialMatrices

/-- Indeterminate index type for the i.i.d. entries of `\mathcal{G}_2` vectors in `G`. -/
abbrev Regime3Var (K U : ℕ) : Type := (Fin (K - U) × Fin U) ⊕ { r : Fin U // K - U ≤ r.1 }

/-- `U × U` polynomial matrix `G` (`\eqref{eq:choice of G}`, Appendix D lines 2069–2086). -/
def regime3GPolyMat (E : Type*) [CommRing E] (K U : ℕ) :
    Matrix (Fin U) (Fin U) (MvPolynomial (Regime3Var K U) E) :=
  Matrix.of fun r c ↦
    if hr : r.1 < K - U then MvPolynomial.X (Sum.inl (⟨r.1, hr⟩, c))
    else if r = c then MvPolynomial.X (Sum.inr ⟨r, Nat.not_lt.mp hr⟩) else 0

/-- Unfolding formula for `regime3GPolyMat`. -/
theorem regime3GPolyMat_def (E : Type*) [CommRing E] (K U : ℕ) :
    regime3GPolyMat E K U = Matrix.of fun r c ↦
      if hr : r.1 < K - U then MvPolynomial.X (Sum.inl (⟨r.1, hr⟩, c))
      else if r = c then MvPolynomial.X (Sum.inr ⟨r, Nat.not_lt.mp hr⟩) else 0 := by rfl

@[simp, grind =]
theorem regime3GPolyMat_apply (E : Type*) [CommRing E] (K U : ℕ) (r c : Fin U) :
    regime3GPolyMat E K U r c =
      if hr : r.1 < K - U then MvPolynomial.X (Sum.inl (⟨r.1, hr⟩, c))
      else if r = c then MvPolynomial.X (Sum.inr ⟨r, Nat.not_lt.mp hr⟩) else 0 := by rfl

private lemma totalDegree_X_le_one {σ R : Type*} [CommRing R] (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (MvPolynomial.X s : MvPolynomial σ R) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1
  · rw [MvPolynomial.totalDegree_X]

/-- Every entry of `regime3GPolyMat E K U` has total degree at most `1`. -/
theorem regime3GPolyMat_totalDegree_le (E : Type*) [CommRing E] (K U : ℕ) (r c : Fin U) :
    (regime3GPolyMat E K U r c).totalDegree ≤ 1 := by
  rw [regime3GPolyMat_apply]
  split_ifs
  · exact totalDegree_X_le_one _
  · exact totalDegree_X_le_one _
  · simp

/-- `(regime3GPolyMat E K U).det` has total degree at most `U`. -/
theorem det_regime3GPolyMat_totalDegree_le (E : Type*) [CommRing E] (K U : ℕ) :
    (regime3GPolyMat E K U).det.totalDegree ≤ U :=
  (det_totalDegree_le (regime3GPolyMat E K U)
    (regime3GPolyMat_totalDegree_le E K U)).trans_eq (mul_one U)

/-- Over any nontrivial commutative ring `E`, `(regime3GPolyMat E K U).det ≠ 0`. -/
theorem det_regime3GPolyMat_ne_zero (E : Type*) [CommRing E] [Nontrivial E] (K U : ℕ) :
    (regime3GPolyMat E K U).det ≠ 0 := by
  let v : Regime3Var K U → E
    | Sum.inl (r, c) => if r.1 = c.1 then 1 else 0
    | Sum.inr _ => 1
  have heval : (regime3GPolyMat E K U).map (MvPolynomial.eval v) = 1 := by
    ext r c
    simp only [Matrix.map_apply, regime3GPolyMat_apply, Matrix.one_apply]
    split_ifs with hr hrc hrc
    · simp [v, hrc]
    · simp [v, show r.1 ≠ c.1 from fun h ↦ hrc (Fin.ext h)]
    · simp [v]
    · simp
  intro h0
  have hev : MvPolynomial.eval v (regime3GPolyMat E K U).det = 0 := by rw [h0, map_zero]
  rw [← mvPoly_matrix_eval_det, heval, Matrix.det_one] at hev
  exact one_ne_zero hev

/-- Top-last variable entry `(K - U - 1, c)` of `regime3GPolyMat` is `MvPolynomial.X` and
nonzero. -/
theorem regime3GPolyMat_topLast_ne_zero (E : Type*) [CommRing E] [Nontrivial E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (c : Fin U) :
    regime3GPolyMat E K U ⟨K - U - 1, by omega⟩ c ≠ 0 := by
  have hlt : K - U - 1 < K - U := by omega
  simp [regime3GPolyMat_apply, hlt, MvPolynomial.X_ne_zero]

/-- Polynomial second-round decoding vector `s_k` (`\eqref{eq:unknown G2 matrix}` and
`\eqref{eq:left null vector of user k-u+1}`). -/
def regime3SPoly (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (k : Fin K) :
    Fin U → MvPolynomial (Regime3Var K U) E :=
  if hk : k.1 < K - U then
    cofactorNullVecFin (by omega)
      ((regime3GPolyMat E K U).submatrix id (colDelete (by omega) ⟨k.1, by omega⟩))
  else Pi.single ⟨k.1 - (K - U), by omega⟩ 1

/-- Unfolding formula for `regime3SPoly`. -/
theorem regime3SPoly_def (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (k : Fin K) :
    regime3SPoly E hU_gt hUK_lt k =
      if hk : k.1 < K - U then
        cofactorNullVecFin (by omega)
          ((regime3GPolyMat E K U).submatrix id (colDelete (by omega) ⟨k.1, by omega⟩))
      else Pi.single ⟨k.1 - (K - U), by omega⟩ 1 := by rfl

/-- Evaluation of `regime3SPoly` on `regime3Block1` (`k.1 < K - U`). -/
theorem regime3SPoly_of_lt (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) {k : Fin K} (hk : k.1 < K - U) :
    regime3SPoly E hU_gt hUK_lt k =
      cofactorNullVecFin (by omega)
        ((regime3GPolyMat E K U).submatrix id (colDelete (by omega) ⟨k.1, by omega⟩)) := by
  rw [regime3SPoly_def]; split_ifs; rfl

/-- Evaluation of `regime3SPoly` outside `regime3Block1` (`K - U ≤ k.1`). -/
theorem regime3SPoly_of_ge (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) {k : Fin K} (hk : K - U ≤ k.1) :
    regime3SPoly E hU_gt hUK_lt k = Pi.single ⟨k.1 - (K - U), by omega⟩ 1 := by
  rw [regime3SPoly_def]; split_ifs with h
  · omega
  · rfl

@[simp]
theorem regime3SPoly_apply (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (k : Fin K) (j : Fin U) :
    regime3SPoly E hU_gt hUK_lt k j =
      if hk : k.1 < K - U then
        cofactorNullVecFin (by omega)
          ((regime3GPolyMat E K U).submatrix id (colDelete (by omega) ⟨k.1, by omega⟩)) j
      else
        (Pi.single ⟨k.1 - (K - U), by omega⟩ 1 : Fin U → MvPolynomial (Regime3Var K U) E) j := by
  rw [regime3SPoly_def]; split_ifs <;> rfl

/-- Every coordinate of `regime3SPoly` has total degree at most `U - 1`. -/
theorem regime3SPoly_totalDegree_le (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (k : Fin K) (j : Fin U) :
    (regime3SPoly E hU_gt hUK_lt k j).totalDegree ≤ U - 1 := by
  rw [regime3SPoly_apply]; split_ifs with hk
  · exact (cofactorNullVecFin_totalDegree_le (by omega) _
      (fun a _ ↦ regime3GPolyMat_totalDegree_le E K U a _) j).trans_eq (mul_one _)
  · by_cases hj : j = ⟨k.1 - (K - U), by omega⟩
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]; simp

/-- `U × U` polynomial matrix of second-round decoding vectors for user subset `A`. -/
def regime3DecPolyMat (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A) :
    Matrix (Fin U) (Fin U) (MvPolynomial (Regime3Var K U) E) :=
  Matrix.of fun i j ↦ regime3SPoly E hU_gt hUK_lt (eA i).1 j

/-- Unfolding formula for `regime3DecPolyMat`. -/
theorem regime3DecPolyMat_def (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A) :
    regime3DecPolyMat E hU_gt hUK_lt A eA =
      Matrix.of fun i j ↦ regime3SPoly E hU_gt hUK_lt (eA i).1 j := by rfl

@[simp, grind =]
theorem regime3DecPolyMat_apply (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A)
    (i j : Fin U) :
    regime3DecPolyMat E hU_gt hUK_lt A eA i j = regime3SPoly E hU_gt hUK_lt (eA i).1 j := by rfl

/-- Second-round decodability determinant polynomial for user subset `A` in Regime 3. -/
def regime3DecPoly (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A) :
    MvPolynomial (Regime3Var K U) E :=
  (regime3DecPolyMat E hU_gt hUK_lt A eA).det

/-- Unfolding formula for `regime3DecPoly`. -/
theorem regime3DecPoly_def (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A) :
    regime3DecPoly E hU_gt hUK_lt A eA = (regime3DecPolyMat E hU_gt hUK_lt A eA).det := by rfl

/-- Total degree of `regime3DecPoly` is at most `U * (U - 1)`. -/
theorem regime3DecPoly_totalDegree_le (E : Type*) [CommRing E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) (A : Finset (Fin K)) (eA : Fin U ≃ ↥A) :
    (regime3DecPoly E hU_gt hUK_lt A eA).totalDegree ≤ U * (U - 1) := by
  rw [regime3DecPoly_def]
  exact det_totalDegree_le _ fun i j ↦ regime3SPoly_totalDegree_le E hU_gt hUK_lt (eA i).1 j

end PolynomialMatrices

/-! ### 4. Proof of Lemma 3 (`det_regime3DecPoly_ne_zero`, Appendix D) -/

section DecodabilityRankProof

private def finSplitEquiv (U t : ℕ) :
    Fin U ≃ { i : Fin U // i.1 < t } ⊕ { i : Fin U // t ≤ i.1 } where
  toFun i := if hi : i.1 < t then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Nat.not_lt.mp hi⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by dsimp; split_ifs <;> rfl
  right_inv := Sum.rec (fun ⟨_, hi⟩ ↦ by simp [hi]) (fun ⟨_, hi⟩ ↦ by simp [Nat.not_lt.mpr hi])

private noncomputable def equivSumOfFilterCard {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] {m n : ℕ}
    (hm : (Finset.univ.filter p).card = m) (hn : (Finset.univ.filter fun a ↦ ¬ p a).card = n) :
    α ≃ Fin m ⊕ Fin n :=
  (Equiv.Set.sumCompl {a | p a}).symm.trans <|
    Equiv.sumCongr (Fintype.equivFinOfCardEq ((Fintype.card_subtype p).trans hm))
      (Fintype.equivFinOfCardEq ((Fintype.card_subtype fun a ↦ ¬ p a).trans hn))

private lemma equivSumOfFilterCard_symm_inl_prop {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] {m n : ℕ}
    (hm : (Finset.univ.filter p).card = m) (hn : (Finset.univ.filter fun a ↦ ¬ p a).card = n)
    (i : Fin m) : p ((equivSumOfFilterCard p hm hn).symm (Sum.inl i)) :=
  ((Fintype.equivFinOfCardEq ((Fintype.card_subtype p).trans hm)).symm i).2

private lemma det_ne_zero_of_mulVec_trivial {n : ℕ} {E : Type*} [Field E]
    (M : Matrix (Fin n) (Fin n) E) (h : ∀ w : Fin n → E, M.mulVec w = 0 → w = 0) : M.det ≠ 0 := by
  have hinj : Function.Injective M.mulVec := fun u v huv ↦
    sub_eq_zero.mp (h (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

private structure DecPartition (K U : ℕ) (A : Finset (Fin K)) where
  g₁ : ℕ
  g₂ : ℕ
  g₃ : ℕ
  y : ℕ
  rowEquiv : Fin U ≃ ((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) ⊕ (Fin y ⊕ Fin g₃)
  colEquiv : Fin U ≃ ((Fin g₁ ⊕ Fin g₃) ⊕ Fin g₂) ⊕ (Fin y ⊕ Fin g₃)
  rowEquiv_inl_lt : ∀ r, (rowEquiv.symm (Sum.inl r)).1 < K - U
  rowEquiv_inr_ge : ∀ r, K - U ≤ (rowEquiv.symm (Sum.inr r)).1
  colEquiv_row_inr : ∀ r, colEquiv (rowEquiv.symm (Sum.inr r)) = Sum.inr r
  row_shift_mem : ∀ s : Fin g₃ ⊕ Fin g₂,
    ∀ h : (rowEquiv.symm (Sum.inl (Sum.inl s))).1 + (K - U) < K,
      (⟨(rowEquiv.symm (Sum.inl (Sum.inl s))).1 + (K - U), h⟩ : Fin K) ∈ A
  bot_shift_mem : ∀ b : Fin y,
    ∀ h : (rowEquiv.symm (Sum.inr (Sum.inl b))).1 + (K - U) < K,
      (⟨(rowEquiv.symm (Sum.inr (Sum.inl b))).1 + (K - U), h⟩ : Fin K) ∈ A
  col_g1_lt : ∀ i : Fin g₁, (colEquiv.symm (Sum.inl (Sum.inl (Sum.inl i)))).1 < K - U
  col_g1_mem : ∀ i : Fin g₁, ∀ h : (colEquiv.symm (Sum.inl (Sum.inl (Sum.inl i)))).1 < K,
    (⟨(colEquiv.symm (Sum.inl (Sum.inl (Sum.inl i)))).1, h⟩ : Fin K) ∈ A
  col_g3_lt : ∀ j : Fin g₃, (colEquiv.symm (Sum.inl (Sum.inl (Sum.inr j)))).1 < K - U
  col_g3_mem : ∀ j : Fin g₃, ∀ h : (colEquiv.symm (Sum.inl (Sum.inl (Sum.inr j)))).1 < K,
    (⟨(colEquiv.symm (Sum.inl (Sum.inl (Sum.inr j)))).1, h⟩ : Fin K) ∈ A

private noncomputable def mkDecPartition {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (A : Finset (Fin K)) (hA : A.card = U) : DecPartition K U A := by
  classical
  let A₀ := A ∩ regime3Block1 K U
  let S₁ := A ∩ regime3Block2 K U
  let S₂ := A ∩ regime3Block3 K U
  let x := S₁.card; let y := S₂.card
  have hpartA : A₀ ∪ S₁ ∪ S₂ = A := by
    rw [Finset.union_assoc, ← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
      ← Finset.union_assoc, regime3Block1_union_regime3Block2_union_regime3Block3,
      Finset.inter_univ]
  have hdisj01 : Disjoint A₀ S₁ :=
    (disjoint_regime3Block1_regime3Block2 K U).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hdisj01_2 : Disjoint (A₀ ∪ S₁) S₂ :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_regime3Block1_regime3Block3 K U).mono Finset.inter_subset_right
          Finset.inter_subset_right,
       (disjoint_regime3Block2_regime3Block3 K U).mono Finset.inter_subset_right
          Finset.inter_subset_right⟩
  have hsum_card : A₀.card + x + y = U := by
    have hc := congrArg Finset.card hpartA
    rwa [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01, hA] at hc
  have hA₀_le : A₀.card ≤ K - U :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_regime3Block1 (by omega))
  have hx_le : x ≤ K - U :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_regime3Block2 (by omega))
  have hy_le : y ≤ U - (K - U) := by
    have := (Finset.card_le_card (s := S₂) Finset.inter_subset_right).trans_eq
      (card_regime3Block3 (by omega))
    omega
  let g₁ := (K - U) - x; let g₃ := (U - (K - U)) - y; let g₂ := (x + y) - (U - (K - U))
  have hg13 : g₁ + g₃ = A₀.card := by omega
  have hg32 : g₃ + g₂ = x := by omega
  let TopIdx := { i : Fin U // i.1 < K - U }
  let BotIdx := { i : Fin U // K - U ≤ i.1 }
  have hcardTop : Fintype.card TopIdx = K - U :=
    (Fintype.card_congr {
      toFun := fun (i : TopIdx) ↦ (⟨i.1.1, i.2⟩ : Fin (K - U))
      invFun := fun (j : Fin (K - U)) ↦ ⟨⟨j.1, by have := j.isLt; omega⟩, j.isLt⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }).trans (Fintype.card_fin _)
  have hcardBot : Fintype.card BotIdx = U - (K - U) :=
    (Fintype.card_congr {
      toFun := fun (i : BotIdx) ↦
        (⟨i.1.1 - (K - U), by have := i.1.isLt; have := i.2; omega⟩ : Fin (U - (K - U)))
      invFun := fun (j : Fin (U - (K - U))) ↦
        ⟨⟨j.1 + (K - U), by have := j.isLt; omega⟩, by dsimp; omega⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by have := i.2; dsimp; omega))
      right_inv := fun _ ↦ Fin.ext (by dsimp; omega) }).trans (Fintype.card_fin _)
  let pCol1 : TopIdx → Prop := fun c ↦ (⟨c.1.1, by have := c.2; omega⟩ : Fin K) ∈ A
  have hpCol1_pos : (Finset.univ.filter pCol1).card = g₁ + g₃ := by
    rw [hg13]
    refine Finset.card_bij (fun c _ ↦ (⟨c.1.1, by have := c.2; omega⟩ : Fin K))
      (fun c hc ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, mem_regime3Block1.mpr c.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))) fun k hk ↦ ?_
    obtain ⟨hkA, hkB⟩ := Finset.mem_inter.mp hk
    exact ⟨⟨⟨k.1, by have := mem_regime3Block1.mp hkB; omega⟩, mem_regime3Block1.mp hkB⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA⟩, Fin.ext rfl⟩
  have hpCol1_neg : (Finset.univ.filter fun c ↦ ¬ pCol1 c).card = g₂ := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ) pCol1
    rw [Finset.card_univ, hcardTop, hpCol1_pos] at hcompl; omega
  let e1 : TopIdx ≃ (Fin g₁ ⊕ Fin g₃) ⊕ Fin g₂ :=
    (equivSumOfFilterCard pCol1 hpCol1_pos hpCol1_neg).trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let pRow1 : TopIdx → Prop := fun r ↦ (⟨r.1.1 + (K - U), by have := r.1.isLt; omega⟩ : Fin K) ∈ A
  have hpRow1_pos : (Finset.univ.filter pRow1).card = g₃ + g₂ := by
    rw [hg32]
    refine Finset.card_bij (fun r _ ↦ (⟨r.1.1 + (K - U), by have := r.1.isLt; omega⟩ : Fin K))
      (fun r hr ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2,
        mem_regime3Block2.mpr ⟨by dsimp; omega, by have := r.2; dsimp; omega⟩⟩)
      (fun _ _ _ _ h ↦ by have := Fin.mk.inj h; exact Subtype.ext (Fin.ext (by omega)))
      fun k hk ↦ ?_
    obtain ⟨hkA, hkB⟩ := Finset.mem_inter.mp hk; obtain ⟨hge, hlt⟩ := mem_regime3Block2.mp hkB
    refine ⟨⟨⟨k.1 - (K - U), by omega⟩, by dsimp; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
    dsimp [pRow1]; convert hkA using 1; exact Fin.ext (by dsimp; omega)
  have hpRow1_neg : (Finset.univ.filter fun r ↦ ¬ pRow1 r).card = g₁ := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ) pRow1
    rw [Finset.card_univ, hcardTop, hpRow1_pos] at hcompl; omega
  let e2 : TopIdx ≃ (Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁ :=
    (equivSumOfFilterCard pRow1 hpRow1_pos hpRow1_neg).trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let pBot : BotIdx → Prop := fun r ↦ (⟨r.1.1 + (K - U), by have := r.1.isLt; omega⟩ : Fin K) ∈ A
  have hpBot_pos : (Finset.univ.filter pBot).card = y := by
    refine Finset.card_bij (fun r _ ↦ (⟨r.1.1 + (K - U), by have := r.1.isLt; omega⟩ : Fin K))
      (fun r hr ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2,
        mem_regime3Block3.mpr (by have := r.2; dsimp; omega)⟩)
      (fun _ _ _ _ h ↦ by have := Fin.mk.inj h; exact Subtype.ext (Fin.ext (by omega)))
      fun k hk ↦ ?_
    obtain ⟨hkA, hkB⟩ := Finset.mem_inter.mp hk; have hge := mem_regime3Block3.mp hkB
    refine ⟨⟨⟨k.1 - (K - U), by have := k.isLt; omega⟩, by dsimp; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
    dsimp [pBot]; convert hkA using 1; exact Fin.ext (by dsimp; omega)
  have hpBot_neg : (Finset.univ.filter fun r ↦ ¬ pBot r).card = g₃ := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ) pBot
    rw [Finset.card_univ, hcardBot, hpBot_pos] at hcompl; omega
  let e3 : BotIdx ≃ Fin y ⊕ Fin g₃ := equivSumOfFilterCard pBot hpBot_pos hpBot_neg
  let rowEquiv : Fin U ≃ ((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) ⊕ (Fin y ⊕ Fin g₃) :=
    (finSplitEquiv U (K - U)).trans (Equiv.sumCongr e2 e3)
  let colEquiv : Fin U ≃ ((Fin g₁ ⊕ Fin g₃) ⊕ Fin g₂) ⊕ (Fin y ⊕ Fin g₃) :=
    (finSplitEquiv U (K - U)).trans (Equiv.sumCongr e1 e3)
  exact
    { g₁ := g₁, g₂ := g₂, g₃ := g₃, y := y
      rowEquiv := rowEquiv, colEquiv := colEquiv
      rowEquiv_inl_lt := fun r ↦ (e2.symm r).2
      rowEquiv_inr_ge := fun r ↦ (e3.symm r).2
      colEquiv_row_inr := fun r ↦ by
        let rBot : BotIdx := e3.symm r
        have hnot : ¬ rBot.1.1 < K - U := Nat.not_lt.mpr rBot.2
        change Equiv.sumCongr e1 e3 (finSplitEquiv U (K - U) rBot.1) = Sum.inr r
        have hsp : finSplitEquiv U (K - U) rBot.1 = Sum.inr rBot := by simp [finSplitEquiv, hnot]
        rw [hsp, Equiv.sumCongr_apply, Sum.map_inr, e3.apply_symm_apply]
      row_shift_mem := fun s h ↦ by
        have hp := equivSumOfFilterCard_symm_inl_prop pRow1 hpRow1_pos hpRow1_neg
          (finSumFinEquiv s)
        exact hp
      bot_shift_mem := fun b h ↦ equivSumOfFilterCard_symm_inl_prop pBot hpBot_pos hpBot_neg b
      col_g1_lt := fun i ↦ (e1.symm (Sum.inl (Sum.inl i))).2
      col_g1_mem := fun i h ↦ equivSumOfFilterCard_symm_inl_prop pCol1 hpCol1_pos hpCol1_neg
        (finSumFinEquiv (Sum.inl i))
      col_g3_lt := fun j ↦ (e1.symm (Sum.inl (Sum.inr j))).2
      col_g3_mem := fun j h ↦ equivSumOfFilterCard_symm_inl_prop pCol1 hpCol1_pos hpCol1_neg
        (finSumFinEquiv (Sum.inr j)) }

private def topBlockVal (E : Type*) [Ring E] {g₁ g₂ g₃ y : ℕ} :
    ((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) → (((Fin g₁ ⊕ Fin g₃) ⊕ Fin g₂) ⊕ (Fin y ⊕ Fin g₃)) → E
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl (Sum.inr b)) => if a = b then 1 else 0
  | Sum.inl (Sum.inl a), Sum.inr (Sum.inr b) => if a = b then -1 else 0
  | Sum.inl (Sum.inl _), _ => 0
  | Sum.inl (Sum.inr a), Sum.inl (Sum.inr b) => if a = b then 1 else 0
  | Sum.inl (Sum.inr _), _ => 0
  | Sum.inr a, Sum.inl (Sum.inl (Sum.inl b)) => if a = b then 1 else 0
  | Sum.inr _, Sum.inl (Sum.inl (Sum.inr _)) => -1
  | Sum.inr _, Sum.inl (Sum.inr _) => -1
  | Sum.inr _, Sum.inr _ => 1

private def topBlockValExt (E : Type*) [Ring E] {g₁ g₂ g₃ y : ℕ} :
    (((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) ⊕ (Fin y ⊕ Fin g₃)) →
      (((Fin g₁ ⊕ Fin g₃) ⊕ Fin g₂) ⊕ (Fin y ⊕ Fin g₃)) → E
  | Sum.inl r, c => topBlockVal E r c
  | Sum.inr _, _ => 0

private noncomputable def specVal (E : Type*) [Ring E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A) : Regime3Var K U → E
  | Sum.inl (r, c) => topBlockValExt E (P.rowEquiv ⟨r.1, by omega⟩) (P.colEquiv c)
  | Sum.inr _ => 1

private noncomputable def specG (E : Type*) [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A) : Matrix (Fin U) (Fin U) E :=
  (regime3GPolyMat E K U).map (MvPolynomial.eval (specVal E hU_gt P))

private lemma specG_top (E : Type*) [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A)
    (r : (Fin P.g₃ ⊕ Fin P.g₂) ⊕ Fin P.g₁) (c : Fin U) :
    specG E hU_gt P (P.rowEquiv.symm (Sum.inl r)) c = topBlockVal E r (P.colEquiv c) := by
  have hlt := P.rowEquiv_inl_lt r
  simp only [specG, Matrix.map_apply, regime3GPolyMat_apply, hlt, ↓reduceDIte, MvPolynomial.eval_X,
    specVal]
  have heq : (⟨(P.rowEquiv.symm (Sum.inl r)).1, (P.rowEquiv.symm (Sum.inl r)).isLt⟩ : Fin U) =
      P.rowEquiv.symm (Sum.inl r) := Fin.ext rfl
  rw [heq, P.rowEquiv.apply_symm_apply]; rfl

private lemma specG_bot (E : Type*) [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A)
    (r : Fin P.y ⊕ Fin P.g₃) (c : Fin U) :
    specG E hU_gt P (P.rowEquiv.symm (Sum.inr r)) c =
      if P.colEquiv c = Sum.inr r then 1 else 0 := by
  have hnot := Nat.not_lt.mpr (P.rowEquiv_inr_ge r)
  have hrc := P.colEquiv_row_inr r
  simp only [specG, Matrix.map_apply, regime3GPolyMat_apply, hnot, ↓reduceDIte]
  split_ifs with h1 h2 h2
  · simp [specVal]
  · exact absurd (h1 ▸ hrc) h2
  · exact absurd (P.colEquiv.injective (hrc.trans h2.symm)) h1
  · simp

private lemma specG_det_ne_zero (E : Type*) [Field E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A) : (specG E hU_gt P).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_trivial (specG E hU_gt P) fun w hw ↦ ?_
  have hrow0 (r : Fin U) :
      (∑ bc, specG E hU_gt P r (P.colEquiv.symm bc) * w (P.colEquiv.symm bc)) = 0 :=
    (Equiv.sum_comp P.colEquiv.symm fun c ↦ specG E hU_gt P r c * w c).trans (congr_fun hw r)
  have hwC4 (b : Fin P.y) : w (P.colEquiv.symm (Sum.inr (Sum.inl b))) = 0 := by
    simpa [specG_bot] using hrow0 (P.rowEquiv.symm (Sum.inr (Sum.inl b)))
  have hwC5 (b : Fin P.g₃) : w (P.colEquiv.symm (Sum.inr (Sum.inr b))) = 0 := by
    simpa [specG_bot] using hrow0 (P.rowEquiv.symm (Sum.inr (Sum.inr b)))
  have hwC3 (b : Fin P.g₂) : w (P.colEquiv.symm (Sum.inl (Sum.inr b))) = 0 := by
    simpa [specG_top, topBlockVal, Fintype.sum_sum_type] using
      hrow0 (P.rowEquiv.symm (Sum.inl (Sum.inl (Sum.inr b))))
  have hwC2 (b : Fin P.g₃) : w (P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inr b)))) = 0 := by
    simpa [specG_top, topBlockVal, Fintype.sum_sum_type, hwC5] using
      hrow0 (P.rowEquiv.symm (Sum.inl (Sum.inl (Sum.inl b))))
  have hwC1 (b : Fin P.g₁) : w (P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inl b)))) = 0 := by
    simpa [specG_top, topBlockVal, Fintype.sum_sum_type, hwC2, hwC3, hwC4, hwC5] using
      hrow0 (P.rowEquiv.symm (Sum.inl (Sum.inr b)))
  ext c; obtain ⟨((b1 | b2) | b3) | (b4 | b5), rfl⟩ := P.colEquiv.symm.surjective c
  · exact hwC1 b1
  · exact hwC2 b2
  · exact hwC3 b3
  · exact hwC4 b4
  · exact hwC5 b5

private def u1VecBody (E : Type*) [Ring E] {g₁ g₂ g₃ y : ℕ} (i : Fin g₁) :
    (((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) ⊕ (Fin y ⊕ Fin g₃)) → E
  | Sum.inl (Sum.inl (Sum.inl _)) => 1
  | Sum.inl (Sum.inl (Sum.inr _)) => 1
  | Sum.inl (Sum.inr a) => if a = i then 1 else 0
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => 0

private def u1Vec (E : Type*) [Ring E] {K U : ℕ} {A : Finset (Fin K)} (P : DecPartition K U A)
    (i : Fin P.g₁) : Fin U → E :=
  fun r ↦ u1VecBody E i (P.rowEquiv r)

private lemma u1Vec_ne_zero (E : Type*) [Ring E] [Nontrivial E] {K U : ℕ} {A : Finset (Fin K)}
    (P : DecPartition K U A) (i : Fin P.g₁) : u1Vec E P i ≠ 0 := fun h0 ↦ by
  simpa [u1Vec, u1VecBody] using congr_fun h0 (P.rowEquiv.symm (Sum.inl (Sum.inr i)))

private lemma u1Vec_dot_eq (E : Type*) [Ring E] {K U : ℕ} {A : Finset (Fin K)}
    (P : DecPartition K U A) (i : Fin P.g₁) (w : Fin U → E) :
    u1Vec E P i ⬝ᵥ w = ∑ br, u1VecBody E i br * w (P.rowEquiv.symm br) :=
  (Equiv.sum_comp P.rowEquiv.symm fun r ↦ u1Vec E P i r * w r).symm.trans
    (Finset.sum_congr rfl fun br _ ↦ by simp [u1Vec])

private lemma u1Vec_orth (E : Type*) [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A) (i : Fin P.g₁) (c : Fin U)
    (hc : c ≠ P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inl i)))) :
    u1Vec E P i ⬝ᵥ (specG E hU_gt P).col c = 0 := by
  rw [u1Vec_dot_eq]
  obtain ⟨((b1 | b2) | b3) | (b4 | b5), rfl⟩ := P.colEquiv.symm.surjective c
  · have hbi : b1 ≠ i := fun h ↦ hc (by rw [h])
    simp [Matrix.col_apply, Fintype.sum_sum_type, u1VecBody, specG_top, specG_bot, topBlockVal,
      hbi]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u1VecBody, specG_top, specG_bot, topBlockVal]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u1VecBody, specG_top, specG_bot, topBlockVal]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u1VecBody, specG_top, specG_bot, topBlockVal]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u1VecBody, specG_top, specG_bot, topBlockVal]

private def u2VecBody (E : Type*) [Ring E] {g₁ g₂ g₃ y : ℕ} (j : Fin g₃) :
    (((Fin g₃ ⊕ Fin g₂) ⊕ Fin g₁) ⊕ (Fin y ⊕ Fin g₃)) → E
  | Sum.inl (Sum.inl (Sum.inl a)) => if a = j then 1 else 0
  | Sum.inr (Sum.inr a) => if a = j then 1 else 0
  | _ => 0

private def u2Vec (E : Type*) [Ring E] {K U : ℕ} {A : Finset (Fin K)} (P : DecPartition K U A)
    (j : Fin P.g₃) : Fin U → E :=
  fun r ↦ u2VecBody E j (P.rowEquiv r)

private lemma u2Vec_ne_zero (E : Type*) [Ring E] [Nontrivial E] {K U : ℕ} {A : Finset (Fin K)}
    (P : DecPartition K U A) (j : Fin P.g₃) : u2Vec E P j ≠ 0 := fun h0 ↦ by
  simpa [u2Vec, u2VecBody] using congr_fun h0 (P.rowEquiv.symm (Sum.inl (Sum.inl (Sum.inl j))))

private lemma u2Vec_dot_eq (E : Type*) [Ring E] {K U : ℕ} {A : Finset (Fin K)}
    (P : DecPartition K U A) (j : Fin P.g₃) (w : Fin U → E) :
    u2Vec E P j ⬝ᵥ w = ∑ br, u2VecBody E j br * w (P.rowEquiv.symm br) :=
  (Equiv.sum_comp P.rowEquiv.symm fun r ↦ u2Vec E P j r * w r).symm.trans
    (Finset.sum_congr rfl fun br _ ↦ by simp [u2Vec])

private lemma u2Vec_orth (E : Type*) [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    {A : Finset (Fin K)} (P : DecPartition K U A) (j : Fin P.g₃) (c : Fin U)
    (hc : c ≠ P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inr j)))) :
    u2Vec E P j ⬝ᵥ (specG E hU_gt P).col c = 0 := by
  rw [u2Vec_dot_eq]
  obtain ⟨((b1 | b2) | b3) | (b4 | b5), rfl⟩ := P.colEquiv.symm.surjective c
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u2VecBody, specG_top, specG_bot, topBlockVal]
  · have hbj : b2 ≠ j := fun h ↦ hc (by rw [h])
    simp [Matrix.col_apply, Fintype.sum_sum_type, u2VecBody, specG_top, specG_bot, topBlockVal,
      hbj]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u2VecBody, specG_top, specG_bot, topBlockVal]
  · simp [Matrix.col_apply, Fintype.sum_sum_type, u2VecBody, specG_top, specG_bot, topBlockVal]
  · simp only [Matrix.col_apply, Fintype.sum_sum_type, u2VecBody, specG_top, specG_bot,
      topBlockVal, Equiv.apply_symm_apply]
    by_cases hjb : j = b5
    · subst hjb; simp
    · simp

private lemma specDec_det_ne_zero (E : Type*) [Field E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (A : Finset (Fin K)) (hA : A.card = U) (eA : Fin U ≃ ↥A) :
    let P := mkDecPartition hU_gt hUK_lt A hA
    ((regime3DecPolyMat E hU_gt hUK_lt A eA).map
      (MvPolynomial.eval (specVal E hU_gt P))).det ≠ 0 := by
  intro P
  let v := specVal E hU_gt P
  let Gspec := specG E hU_gt P
  have hG_det : Gspec.det ≠ 0 := specG_det_ne_zero E hU_gt P
  refine det_ne_zero_of_mulVec_trivial _ fun w hw ↦ ?_
  let sSpec (k : Fin K) : Fin U → E := fun j ↦ MvPolynomial.eval v (regime3SPoly E hU_gt hUK_lt k j)
  have hs_orth : ∀ k ∈ A, sSpec k ⬝ᵥ w = 0 := fun k hk ↦ by
    let idx : Fin U := eA.symm ⟨k, hk⟩
    have heq : (eA idx).1 = k := by simp [idx]
    simpa [Matrix.mulVec, dotProduct, sSpec, v, heq] using congr_fun hw idx
  have hw_of_shift (r : Fin U)
      (hkA : (⟨r.1 + (K - U), by have := r.isLt; omega⟩ : Fin K) ∈ A) : w r = 0 := by
    let k : Fin K := ⟨r.1 + (K - U), by have := r.isLt; omega⟩
    have hs_k : sSpec k = Pi.single r 1 := by
      ext j; dsimp [sSpec]
      rw [regime3SPoly_of_ge E hU_gt hUK_lt (by dsimp [k]; omega),
        show (⟨k.1 - (K - U), by omega⟩ : Fin U) = r from Fin.ext (by dsimp [k]; omega)]
      by_cases hj : j = r
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    have h0 := hs_orth k hkA; rwa [hs_k, single_dotProduct, one_mul] at h0
  have htop_null_orth (c : Fin U) (hc_lt : c.1 < K - U)
      (hcA : (⟨c.1, by omega⟩ : Fin K) ∈ A) (u : Fin U → E) (hu0 : u ≠ 0)
      (huG : ∀ c' : Fin U, c' ≠ c → u ⬝ᵥ Gspec.col c' = 0) : u ⬝ᵥ w = 0 := by
    let k : Fin K := ⟨c.1, by omega⟩
    have hU1 : 1 ≤ U := by omega
    have hs_eq : sSpec k = cofactorNullVecFin hU1 (Gspec.submatrix id (colDelete hU1 c)) := by
      ext j; dsimp [sSpec]
      rw [regime3SPoly_of_lt E hU_gt hUK_lt hc_lt,
        show (⟨k.1, c.isLt⟩ : Fin U) = c from Fin.ext rfl, ← map_cofactorNullVecFin]
      dsimp [Gspec, specG]; rw [Matrix.submatrix_map]
    have hrk := rank_submatrix_colDelete_of_det_ne_zero hU1 Gspec hG_det c
    have hu_vecMul : Matrix.vecMul u (Gspec.submatrix id (colDelete hU1 c)) = 0 :=
      funext fun j ↦ huG (colDelete hU1 c j) (colDelete_ne hU1 c j)
    obtain ⟨α, _, rfl⟩ := exists_ne_zero_mul_eq_cofactorNullVecFin hU1 hrk hu0 hu_vecMul
    rw [← hs_eq, smul_dotProduct, hs_orth k hcA, smul_zero]
  have hwR12 (s : Fin P.g₃ ⊕ Fin P.g₂) : w (P.rowEquiv.symm (Sum.inl (Sum.inl s))) = 0 :=
    hw_of_shift (P.rowEquiv.symm (Sum.inl (Sum.inl s))) (P.row_shift_mem s _)
  have hwR4 (b : Fin P.y) : w (P.rowEquiv.symm (Sum.inr (Sum.inl b))) = 0 :=
    hw_of_shift (P.rowEquiv.symm (Sum.inr (Sum.inl b))) (P.bot_shift_mem b _)
  have hwR3 (i : Fin P.g₁) : w (P.rowEquiv.symm (Sum.inl (Sum.inr i))) = 0 := by
    let c := P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inl i)))
    have h0 := htop_null_orth c (P.col_g1_lt i) (P.col_g1_mem i _)
      (u1Vec E P i) (u1Vec_ne_zero E P i) (u1Vec_orth E hU_gt P i)
    rw [u1Vec_dot_eq] at h0
    simpa [Fintype.sum_sum_type, u1VecBody, hwR12, hwR4] using h0
  have hwR5 (j : Fin P.g₃) : w (P.rowEquiv.symm (Sum.inr (Sum.inr j))) = 0 := by
    let c := P.colEquiv.symm (Sum.inl (Sum.inl (Sum.inr j)))
    have h0 := htop_null_orth c (P.col_g3_lt j) (P.col_g3_mem j _)
      (u2Vec E P j) (u2Vec_ne_zero E P j) (u2Vec_orth E hU_gt P j)
    rw [u2Vec_dot_eq] at h0
    simpa [Fintype.sum_sum_type, u2VecBody, hwR12] using h0
  ext r; obtain ⟨(s12 | b3) | (b4 | b5), rfl⟩ := P.rowEquiv.symm.surjective r
  · exact hwR12 s12
  · exact hwR3 b3
  · exact hwR4 b4
  · exact hwR5 b5

/-- **Lemma 3 (`lem:decodability rank lemma`, Appendix D).** Over any field `E`, for every
`U`-subset `A ⊆ Fin K` in Regime 3 (`K - U + 1 < U < K - 1`), the decodability determinant
polynomial `regime3DecPoly E hU_gt hUK_lt A eA` is identically nonzero. -/
theorem det_regime3DecPoly_ne_zero (E : Type*) [Field E] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1)
    (A : Finset (Fin K)) (hA : A.card = U) (eA : Fin U ≃ ↥A) :
    regime3DecPoly E hU_gt hUK_lt A eA ≠ 0 := by
  let P := mkDecPartition hU_gt hUK_lt A hA
  intro h0
  have hev : MvPolynomial.eval (specVal E hU_gt P) (regime3DecPoly E hU_gt hUK_lt A eA) = 0 := by
    rw [h0, map_zero]
  rw [regime3DecPoly_def, ← mvPoly_matrix_eval_det] at hev
  exact specDec_det_ne_zero E hU_gt hUK_lt A hA eA hev

end DecodabilityRankProof

end Papers.arxiv_2204_11364
