module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rajendra Bhatia and Rajesh Sharma, "Eigenvalues and Diagonal Elements", arXiv:2205.02756
(2022-04-03), https://arxiv.org/abs/2205.02756. Original paper copyright (c) 2022 Rajendra Bhatia
and Rajesh Sharma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.SchurMajorization
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.Weighted.Basic
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2205_02756.Defs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Schur Majorization, Permutation Similarity, and Class Properties

This module develops the ordered-diagonal API, permutation similarity invariance, Schur
majorization (`Equation (2)` and `TauCeti.MajorizedBy` bridges), the full Schur–Horn
characterization (`exists_isHermitian_eigenvaluesInc_and_diag_eq_iff`), extremal
eigenvalue–diagonal bounds (`Equation (1)`), and class properties and graph signless Laplacian
bridges for $\mathcal{P}$ and $\mathcal{I}$ from Rajendra Bhatia and Rajesh Sharma,
*Eigenvalues and Diagonal Elements* (`arXiv:2205.02756`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02756

open Finset Function Matrix
open scoped BigOperators Matrix

/-! ### Ordered Diagonal API and Permutation Similarity Invariance -/

section SortedDiag

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma orderStatistic_comp_equiv {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ}
    (hcard : a = b) (e : Fin a ≃ Fin b) (hxy : ∀ i, x i = y (e i)) (k : Fin a) :
    TauCeti.orderStatistic k x = TauCeti.orderStatistic (Fin.cast hcard k) y := by
  classical
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_le_iff, Fin.val_cast]
  have heq : #{i | x i ≤ t} = #{j | y j ≤ t} :=
    Finset.card_equiv e fun i ↦ by simp [hxy i]
  rw [heq]

private lemma orderStatistic_neg {a : ℕ} (j : Fin a) (x : Fin a → ℝ) :
    TauCeti.orderStatistic j (-x) = -TauCeti.orderStatistic j.rev x := by
  classical
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff]
  have hnot : -TauCeti.orderStatistic j.rev x ≤ t ↔ ¬TauCeti.orderStatistic j.rev x < -t := by
    rw [not_lt, neg_le]
  rw [hnot, TauCeti.orderStatistic_lt_iff, not_lt]
  have hpart : #{i : Fin a | x i < -t} + #{i : Fin a | (-x) i ≤ t} = a := by
    have heq : #{i : Fin a | (-x) i ≤ t} = #{i : Fin a | ¬x i < -t} := by
      congr 1; ext i; simp [Pi.neg_apply, neg_le]
    rw [heq, Finset.card_filter_add_card_filter_not (fun i : Fin a ↦ x i < -t),
      Finset.card_univ, Fintype.card_fin]
  have hrev : j.rev.1 = a - (j.1 + 1) := Fin.val_rev j
  have hj : j.1 < a := j.isLt
  omega

/-- `sortedDiag A` depends only on the real parts of the diagonal entries of `A`. -/
theorem sortedDiag_congr {A B : Matrix n n 𝕜} (h : ∀ i, RCLike.re (A i i) = RCLike.re (B i i)) :
    sortedDiag A = sortedDiag B := by
  ext k
  simp only [sortedDiag_def, h]

/-- The sorted diagonal list of `A` is nondecreasing. -/
theorem sortedDiag_mono (A : Matrix n n 𝕜) : Monotone (sortedDiag A) := fun _ _ hij ↦ by
  let x : Fin (Fintype.card n) → ℝ :=
    fun i ↦ RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
  rw [sortedDiag_def, sortedDiag_def]
  change TauCeti.orderStatistic _ x ≤ TauCeti.orderStatistic _ x
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- `sortedDiag A` is invariant under arbitrary reindexing of the matrix indices. -/
theorem sortedDiag_reindex (A : Matrix n n 𝕜) (e : n ≃ m) (k : Fin (Fintype.card m)) :
    sortedDiag (A.reindex e e) k = sortedDiag A (Fin.cast (Fintype.card_congr e).symm k) := by
  let φ : Fin (Fintype.card m) ≃ Fin (Fintype.card n) :=
    (Fintype.equivFin m).symm.trans (e.symm.trans (Fintype.equivFin n))
  rw [sortedDiag_def, sortedDiag_def]
  exact orderStatistic_comp_equiv (Fintype.card_congr e).symm φ (fun i ↦ by
    simp [φ, Matrix.reindex_apply, Matrix.submatrix_apply]) k

/-- `sortedDiag` is invariant under passing to a reindexed submatrix along an equivalence. -/
theorem sortedDiag_submatrix_equiv (A : Matrix n n 𝕜) (e : m ≃ n) (k : Fin (Fintype.card m)) :
    sortedDiag (A.submatrix e e) k = sortedDiag A (Fin.cast (Fintype.card_congr e) k) := by
  have heq : A.submatrix e e = A.reindex e.symm e.symm := by
    ext i j; simp [Matrix.reindex_apply]
  rw [heq]
  have h := sortedDiag_reindex A e.symm k
  refine h.trans (congrArg (sortedDiag A) (Fin.ext ?_))
  simp

/-- For a matrix indexed by `Fin k`, `sortedDiag A` coincides with `TauCeti.orderStatistic` on
the diagonal tuple. -/
theorem sortedDiag_fin {k : ℕ} (A : Matrix (Fin k) (Fin k) 𝕜)
    (i : Fin (Fintype.card (Fin k))) :
    sortedDiag A i = TauCeti.orderStatistic (Fin.cast (Fintype.card_fin k) i)
      fun r : Fin k ↦ RCLike.re (A r r) := by
  let f : Fin (Fintype.card (Fin k)) → ℝ := fun j ↦
    RCLike.re (A ((Fintype.equivFin (Fin k)).symm j) ((Fintype.equivFin (Fin k)).symm j))
  let g : Fin k → ℝ := fun r ↦ RCLike.re (A r r)
  rw [sortedDiag_def]
  exact orderStatistic_comp_equiv (Fintype.card_fin k) (Fintype.equivFin (Fin k)).symm
    (x := f) (y := g) (fun _ ↦ rfl) i

/-- For a matrix indexed by `Fin k`, `sortedDiag A` coincides with `TauCeti.incSort` on the real
parts of the diagonal entries. -/
theorem sortedDiag_fin_eq_incSort {k : ℕ} (A : Matrix (Fin k) (Fin k) 𝕜)
    (i : Fin (Fintype.card (Fin k))) :
    sortedDiag A i =
      TauCeti.incSort (fun r : Fin k ↦ RCLike.re (A r r)) (Fin.cast (Fintype.card_fin k) i) := by
  rw [sortedDiag_fin, TauCeti.orderStatistic_def, TauCeti.incSort_def, Function.comp_apply]

/-- If a matrix indexed by `Fin k` already has nondecreasing real diagonal parts, `sortedDiag`
recovers them verbatim. -/
theorem sortedDiag_eq_of_monotone {k : ℕ} {A : Matrix (Fin k) (Fin k) 𝕜}
    (hmono : Monotone fun r : Fin k ↦ RCLike.re (A r r)) (i : Fin (Fintype.card (Fin k))) :
    sortedDiag A i = RCLike.re (A (Fin.cast (Fintype.card_fin k) i)
      (Fin.cast (Fintype.card_fin k) i)) := by
  let d : Fin k → ℝ := fun r ↦ RCLike.re (A r r)
  rw [sortedDiag_fin, TauCeti.orderStatistic_def]
  have hid : d ∘ Tuple.sort d = d ∘ Equiv.refl (Fin k) :=
    Tuple.unique_monotone (Tuple.monotone_sort d) hmono
  exact congrFun hid (Fin.cast (Fintype.card_fin k) i)

/-- The first sorted diagonal entry is the minimum real part of the diagonal entries. -/
@[simp]
theorem sortedDiag_zero [Nonempty n] (A : Matrix n n 𝕜) :
    sortedDiag A 0 =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ RCLike.re (A i i) := by
  classical
  rw [sortedDiag_def, TauCeti.orderStatistic_zero]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun i : n ↦ RCLike.re (A i i)
    rw [hi]
    exact Finset.inf'_le _ (Finset.mem_univ (Fintype.equivFin n i)) |>.trans_eq (by simp)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      fun j : Fin (Fintype.card n) ↦
        RCLike.re (A ((Fintype.equivFin n).symm j) ((Fintype.equivFin n).symm j))
    rw [hj]
    exact Finset.inf'_le _ (Finset.mem_univ ((Fintype.equivFin n).symm j))

/-- The last sorted diagonal entry is the maximum real part of the diagonal entries. -/
@[simp]
theorem sortedDiag_last [Nonempty n] (A : Matrix n n 𝕜) :
    sortedDiag A ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ RCLike.re (A i i) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := n)).ne'
  have hlast : (⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card n)) = Fin.cast hm.symm (Fin.last m) := by
    ext; simp [hm]
  let f : Fin (Fintype.card n) → ℝ := fun j ↦
    RCLike.re (A ((Fintype.equivFin n).symm j) ((Fintype.equivFin n).symm j))
  let g : Fin (m + 1) → ℝ := fun j ↦ f (finCongr hm.symm j)
  have hord := orderStatistic_comp_equiv hm (finCongr hm) (x := f) (y := g)
    (fun j ↦ congrArg f (Fin.ext rfl)) (Fin.cast hm.symm (Fin.last m))
  have hcast : Fin.cast hm (Fin.cast hm.symm (Fin.last m)) = Fin.last m := by ext; rfl
  rw [hcast] at hord
  rw [hlast, sortedDiag_def]
  change TauCeti.orderStatistic (Fin.cast hm.symm (Fin.last m)) f = _
  rw [hord, TauCeti.orderStatistic_last]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hj]
    exact Finset.le_sup' (fun i : n ↦ RCLike.re (A i i))
      (Finset.mem_univ ((Fintype.equivFin n).symm (finCongr hm.symm j)))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i : n ↦ RCLike.re (A i i)
    rw [hi]
    exact (Finset.le_sup' g (Finset.mem_univ (finCongr hm (Fintype.equivFin n i)))).trans_eq'
      (by simp [g, f])

/-- Negating a matrix negates and reverses its sorted diagonal list. -/
@[simp]
theorem sortedDiag_neg (A : Matrix n n 𝕜) (j : Fin (Fintype.card n)) :
    sortedDiag (-A) j = -sortedDiag A j.rev := by
  rw [sortedDiag_def, sortedDiag_def]
  have hneg : (fun i : Fin (Fintype.card n) ↦
      RCLike.re ((-A) ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))) =
      -(fun i : Fin (Fintype.card n) ↦
        RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))) := by
    ext i; simp [Matrix.neg_apply]
  rw [hneg, orderStatistic_neg]

/-- The sum of the sorted diagonal entries equals the sum of the real parts of the diagonal. -/
theorem sum_sortedDiag (A : Matrix n n 𝕜) :
    ∑ k : Fin (Fintype.card n), sortedDiag A k = ∑ i : n, RCLike.re (A i i) := by
  let x : Fin (Fintype.card n) → ℝ :=
    fun i ↦ RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
  have hstep : ∑ k : Fin (Fintype.card n), sortedDiag A k =
      ∑ k : Fin (Fintype.card n), x (Tuple.sort x k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [sortedDiag_def, TauCeti.orderStatistic_def]
  rw [hstep, Equiv.sum_comp (Tuple.sort x) x]
  dsimp only [x]
  exact Equiv.sum_comp (Fintype.equivFin n).symm fun i ↦ RCLike.re (A i i)

/-- Every matrix admits an index equivalence `e : Fin (Fintype.card n) ≃ n` sorting its diagonal
real parts in increasing order. -/
theorem exists_equiv_submatrix_sortedDiag (A : Matrix n n 𝕜) :
    ∃ e : Fin (Fintype.card n) ≃ n,
      ∀ i : Fin (Fintype.card n),
        RCLike.re ((A.submatrix e e) i i) = sortedDiag A i := by
  let x : Fin (Fintype.card n) → ℝ :=
    fun i ↦ RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
  refine ⟨(Tuple.sort x).trans (Fintype.equivFin n).symm, fun i ↦ ?_⟩
  rw [Matrix.submatrix_apply, sortedDiag_def, TauCeti.orderStatistic_def]
  rfl

/-- Permutation conjugation `P * A * Pᵀ` acts as simultaneous index permutation
`A.submatrix σ σ`. -/
theorem permMatrix_mul_mul_transpose_eq_submatrix [DecidableEq n]
    (σ : Equiv.Perm n) (A : Matrix n n 𝕜) :
    Equiv.Perm.permMatrix 𝕜 σ * A * (Equiv.Perm.permMatrix 𝕜 σ)ᵀ = A.submatrix σ σ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.transpose_permMatrix]
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero]
  rw [Equiv.Perm.inv_def]
  simp only [Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    simp [show (Equiv.symm σ) k ≠ j from fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])]
  · intro hmem; exact absurd (Finset.mem_univ (σ j)) hmem

/-- For a matrix indexed by `Fin m`, there exists a permutation matrix `P = σ.permMatrix 𝕜` whose
conjugate `P * A * Pᵀ` has nondecreasing real diagonal entries equal to `sortedDiag A`. -/
theorem exists_permMatrix_conj_sortedDiag {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    ∃ σ : Equiv.Perm (Fin m),
      ∀ i : Fin m,
        RCLike.re ((Equiv.Perm.permMatrix 𝕜 σ * A * (Equiv.Perm.permMatrix 𝕜 σ)ᵀ) i i) =
          sortedDiag A (Fin.cast (Fintype.card_fin m).symm i) := by
  let x : Fin m → ℝ := fun i ↦ RCLike.re (A i i)
  refine ⟨Tuple.sort x, fun i ↦ ?_⟩
  rw [permMatrix_mul_mul_transpose_eq_submatrix, Matrix.submatrix_apply, sortedDiag_fin]
  have hcast : Fin.cast (Fintype.card_fin m) (Fin.cast (Fintype.card_fin m).symm i) = i := by
    ext; rfl
  rw [hcast, TauCeti.orderStatistic_def]

/-- Conjugating a Hermitian matrix by a permutation matrix `P * A * Pᵀ` preserves Hermiticity. -/
theorem isHermitian_permMatrix_conj [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (σ : Equiv.Perm n) :
    (Equiv.Perm.permMatrix 𝕜 σ * A * (Equiv.Perm.permMatrix 𝕜 σ)ᵀ).IsHermitian := by
  rw [permMatrix_mul_mul_transpose_eq_submatrix]
  exact hA.submatrix σ

/-- Conjugating a Hermitian matrix by a permutation matrix `P * A * Pᵀ` preserves its ascending
eigenvalues. -/
theorem eigenvaluesInc_permMatrix_conj [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (σ : Equiv.Perm n) (i : Fin (Fintype.card n)) :
    (isHermitian_permMatrix_conj hA σ).eigenvaluesInc i = hA.eigenvaluesInc i := by
  rw [IsHermitian.eigenvaluesInc_congr (permMatrix_mul_mul_transpose_eq_submatrix σ A)
    (isHermitian_permMatrix_conj hA σ) (hA.submatrix σ)]
  have heq : A.submatrix σ σ = A.reindex σ.symm σ.symm := by
    ext a b; simp [Matrix.reindex_apply]
  rw [IsHermitian.eigenvaluesInc_congr heq (hA.submatrix σ) (hA.reindex σ.symm),
    hA.eigenvaluesInc_reindex σ.symm]
  exact congrArg hA.eigenvaluesInc (Fin.ext rfl)

/-- Conjugating a matrix by a permutation matrix `P * A * Pᵀ` preserves its sorted diagonal
entries. -/
theorem sortedDiag_permMatrix_conj [DecidableEq n] (A : Matrix n n 𝕜) (σ : Equiv.Perm n)
    (i : Fin (Fintype.card n)) :
    sortedDiag (Equiv.Perm.permMatrix 𝕜 σ * A * (Equiv.Perm.permMatrix 𝕜 σ)ᵀ) i =
      sortedDiag A i := by
  rw [permMatrix_mul_mul_transpose_eq_submatrix, sortedDiag_submatrix_equiv]
  exact congrArg (sortedDiag A) (Fin.ext rfl)

end SortedDiag

/-! ### Schur Majorization, Schur–Horn Converse, and Extremal Eigenvalue–Diagonal Bounds -/

section Majorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- For a Hermitian matrix, the sum of its ascending eigenvalues equals the sum of its sorted
diagonal entries. -/
theorem sum_eigenvaluesInc_eq_sum_sortedDiag [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i =
      ∑ i : Fin (Fintype.card n), sortedDiag A i := by
  have htr : ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i = RCLike.re A.trace := by
    rw [hA.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re, IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def]
    simp_rw [← Fin.revPerm_apply]
    rw [Equiv.sum_comp Fin.revPerm hA.eigenvalues₀]
    exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm
      hA.eigenvalues₀).symm
  rw [htr, Matrix.trace, map_sum]
  exact (sum_sortedDiag A).symm

private lemma prefixSum_rev_eq_sum_sub_prefixSum {m : ℕ} (f : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ m) :
    TauCeti.prefixSum k (fun i ↦ f i.rev) =
      ∑ i : Fin m, f i - TauCeti.prefixSum (m - k) f := by
  have hsplit : TauCeti.prefixSum k (fun i ↦ f i.rev) + TauCeti.prefixSum (m - k) f =
      ∑ i : Fin m, f i := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    have hcomp : ∑ i : Fin m with i.1 < k, f i.rev =
        ∑ i : Fin m with m - k ≤ i.1, f i := by
      refine Finset.sum_bij (fun i _ ↦ i.rev) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
        omega
      · intro i _ j _ h; exact Fin.rev_inj.mp h
      · intro j hj
        refine ⟨j.rev, ?_, Fin.rev_rev j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
        omega
      · intro i _; rfl
    rw [hcomp, add_comm]
    have hneg : univ.filter (fun i : Fin m ↦ m - k ≤ i.1) =
        univ.filter (fun i : Fin m ↦ ¬i.1 < m - k) := by
      ext i; simp [not_lt]
    rw [hneg, Finset.sum_filter_add_sum_filter_not]
  linarith

private lemma sortedDiag_rev_mem_convexHull [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    (fun j : Fin (Fintype.card n) ↦ sortedDiag A j.rev) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (Fintype.card n)) ↦
        hA.eigenvalues₀ ∘ σ) := by
  have hdiag : (fun i : n ↦ RCLike.re (A i i)) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm n ↦ hA.eigenvalues ∘ σ) := by
    rw [← hA.range_re_diag_unitary_mul_mul_star]
    exact ⟨1, by ext i; simp⟩
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have he : (fun j : Fin (Fintype.card n) ↦ RCLike.re (A (e j) (e j))) ∈
      convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin (Fintype.card n)) ↦
        hA.eigenvalues₀ ∘ τ) := by
    have himg : LinearMap.funLeft ℝ ℝ e ''
        Set.range (fun σ : Equiv.Perm n ↦ hA.eigenvalues ∘ σ) ⊆
        Set.range (fun τ : Equiv.Perm (Fin (Fintype.card n)) ↦ hA.eigenvalues₀ ∘ τ) := by
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      refine ⟨e.trans (σ.trans e.symm), ?_⟩
      ext j
      simp only [LinearMap.funLeft_apply, Function.comp_apply, Equiv.trans_apply,
        IsHermitian.eigenvalues, e]
    refine convexHull_mono himg ?_
    rw [← LinearMap.image_convexHull]
    exact ⟨_, hdiag, rfl⟩
  let x : Fin (Fintype.card n) → ℝ :=
    fun i ↦ RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
  let π : Equiv.Perm (Fin (Fintype.card n)) :=
    Fin.revPerm.trans ((Tuple.sort x).trans ((Fintype.equivFin n).symm.trans e.symm))
  have hcomp : (fun j ↦ RCLike.re (A (e j) (e j))) ∘ π = fun j ↦ sortedDiag A j.rev := by
    ext j
    simp [π, x, sortedDiag_def, TauCeti.orderStatistic_def]
  rw [← hcomp]
  exact (Equiv.Perm.comp_perm_mem_convexHull_range_comp_perm_iff π).mpr he

/-- **Schur majorization**, prefix-sum form: for every `k : ℕ`, the sum of the `k` smallest
eigenvalues is at most the sum of the `k` smallest diagonal entries. -/
theorem prefixSum_eigenvaluesInc_le_prefixSum_sortedDiag [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    TauCeti.prefixSum k hA.eigenvaluesInc ≤ TauCeti.prefixSum k (sortedDiag A) := by
  by_cases hk : k ≤ Fintype.card n
  · have hmem := sortedDiag_rev_mem_convexHull hA
    have hpre := TauCeti.prefixSum_le_of_mem_convexHull_range_comp_perm
      hA.eigenvalues₀_antitone hmem (Fintype.card n - k)
    have hsum_inc : ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i =
        ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
      simp_rw [IsHermitian.eigenvaluesInc_def, ← Fin.revPerm_apply]
      exact Equiv.sum_comp Fin.revPerm hA.eigenvalues₀
    have hsum_d : ∑ i : Fin (Fintype.card n), sortedDiag A i =
        ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i := by
      rw [← sum_eigenvaluesInc_eq_sum_sortedDiag hA, hsum_inc]
    have hrev : (fun i : Fin (Fintype.card n) ↦ hA.eigenvaluesInc i.rev) = hA.eigenvalues₀ := by
      ext i; simp [IsHermitian.eigenvaluesInc_def]
    have hrev_d : TauCeti.prefixSum (Fintype.card n - k) (fun j ↦ sortedDiag A j.rev) =
        ∑ i, sortedDiag A i - TauCeti.prefixSum k (sortedDiag A) := by
      have hm := prefixSum_rev_eq_sum_sub_prefixSum (sortedDiag A) (Nat.sub_le (Fintype.card n) k)
      rwa [Nat.sub_sub_self hk] at hm
    have hrev_l : TauCeti.prefixSum (Fintype.card n - k) hA.eigenvalues₀ =
        ∑ i, hA.eigenvalues₀ i - TauCeti.prefixSum k hA.eigenvaluesInc := by
      have hm :=
        prefixSum_rev_eq_sum_sub_prefixSum hA.eigenvaluesInc (Nat.sub_le (Fintype.card n) k)
      rwa [hrev, Nat.sub_sub_self hk, hsum_inc] at hm
    rw [hrev_d, hrev_l, hsum_d] at hpre
    linarith
  · have hk' : Fintype.card n ≤ k := le_of_not_ge hk
    rw [TauCeti.prefixSum_of_le hk', TauCeti.prefixSum_of_le hk',
      sum_eigenvaluesInc_eq_sum_sortedDiag hA]

/-- **Schur majorization** (`Equation (2)`): for every `k ≤ Fintype.card n`, the sum of the `k`
smallest eigenvalues is at most the sum of the `k` smallest diagonal entries. -/
theorem sum_eigenvaluesInc_le_sum_sortedDiag [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card n) :
    ∑ j : Fin k, hA.eigenvaluesInc (Fin.castLE hk j) ≤
      ∑ j : Fin k, sortedDiag A (Fin.castLE hk j) := by
  rw [← TauCeti.prefixSum_eq_sum_castLE hk, ← TauCeti.prefixSum_eq_sum_castLE hk]
  exact prefixSum_eigenvaluesInc_le_prefixSum_sortedDiag hA k

/-- **Schur majorization** (`TauCeti.MajorizedBy` form for arbitrary diagonal ordering): for any
Hermitian matrix `A : Matrix n n 𝕜` and equivalence `e : Fin (Fintype.card n) ≃ n`, the real
diagonal tuple `i ↦ RCLike.re (A (e i) (e i))` is majorized by `hA.eigenvaluesInc`. -/
theorem re_diag_majorizedBy_eigenvaluesInc [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (e : Fin (Fintype.card n) ≃ n) :
    TauCeti.MajorizedBy (fun i ↦ RCLike.re (A (e i) (e i))) hA.eigenvaluesInc :=
  Matrix.IsHermitian.re_diag_majorizedBy_eigenvaluesInc hA e

/-- **Schur majorization** (`TauCeti.MajorizedBy` form): for any Hermitian matrix
`A : Matrix n n 𝕜`, the sorted diagonal tuple `sortedDiag A` is majorized by
`hA.eigenvaluesInc`. -/
theorem sortedDiag_majorizedBy_eigenvaluesInc [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    TauCeti.MajorizedBy (sortedDiag A) hA.eigenvaluesInc := by
  obtain ⟨e, he⟩ := exists_equiv_submatrix_sortedDiag A
  have hfun : (fun i ↦ RCLike.re (A (e i) (e i))) = sortedDiag A := funext he
  simpa only [hfun] using re_diag_majorizedBy_eigenvaluesInc hA e

/-- **Schur–Horn characterization converse**: any two nondecreasing real `m`-tuples `lam` and `d`
such that `lam` majorizes `d` (`∑_{j < k} lam_j ≤ ∑_{j < k} d_j` for all `k` with equality for
total sums) are realized as the ordered eigenvalues and diagonal entries of an `m × m` Hermitian
matrix. -/
theorem exists_isHermitian_eigenvaluesInc_and_diag_eq {m : ℕ} {lam d : Fin m → ℝ}
    (hlam : Monotone lam) (hd : Monotone d)
    (hmaj : ∀ k : ℕ, TauCeti.prefixSum k lam ≤ TauCeti.prefixSum k d)
    (hsum : ∑ i : Fin m, lam i = ∑ i : Fin m, d i) :
    ∃ A : Matrix (Fin m) (Fin m) 𝕜, ∃ hA : A.IsHermitian,
      (∀ i : Fin (Fintype.card (Fin m)),
        hA.eigenvaluesInc i = lam (Fin.cast (Fintype.card_fin m) i)) ∧
      (∀ i : Fin m, RCLike.re (A i i) = d i) ∧
      (∀ i : Fin (Fintype.card (Fin m)),
        sortedDiag A i = d (Fin.cast (Fintype.card_fin m) i)) := by
  let lamRev : Fin m → ℝ := fun i ↦ lam i.rev
  let dRev : Fin m → ℝ := fun i ↦ d i.rev
  have hlamRev : Antitone lamRev := fun _ _ h ↦ hlam (Fin.rev_le_rev.mpr h)
  have hdRev : Antitone dRev := fun _ _ h ↦ hd (Fin.rev_le_rev.mpr h)
  have hpre : ∀ k : ℕ, TauCeti.prefixSum k dRev ≤ TauCeti.prefixSum k lamRev := by
    intro k
    by_cases hk : k ≤ m
    · rw [prefixSum_rev_eq_sum_sub_prefixSum d hk, prefixSum_rev_eq_sum_sub_prefixSum lam hk, hsum]
      exact sub_le_sub_left (hmaj (m - k)) _
    · have hk' : m ≤ k := le_of_not_ge hk
      rw [TauCeti.prefixSum_of_le hk', TauCeti.prefixSum_of_le hk']
      have hs1 : ∑ i : Fin m, dRev i = ∑ i : Fin m, d i := Equiv.sum_comp Fin.revPerm d
      have hs2 : ∑ i : Fin m, lamRev i = ∑ i : Fin m, lam i := Equiv.sum_comp Fin.revPerm lam
      rw [hs1, hs2, hsum]
  have hsumRev : ∑ i : Fin m, dRev i = ∑ i : Fin m, lamRev i := by
    simp_rw [dRev, lamRev, ← Fin.revPerm_apply, Equiv.sum_comp Fin.revPerm]
    exact hsum.symm
  have hdRevMem : dRev ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) ↦ lamRev ∘ σ) :=
    (TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone hlamRev hdRev).mpr ⟨hpre, hsumRev⟩
  have hdMem : d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin m) ↦ lam ∘ σ) := by
    have himg : Set.range (fun σ : Equiv.Perm (Fin m) ↦ lamRev ∘ σ) =
        Set.range (fun σ : Equiv.Perm (Fin m) ↦ lam ∘ σ) := by
      ext v
      simp only [Set.mem_range]
      constructor <;> rintro ⟨σ, rfl⟩ <;> exact ⟨Fin.revPerm * σ, by ext i; simp [lamRev]⟩
    rw [← himg]
    have hcomp : dRev ∘ Fin.revPerm = d := by ext i; simp [dRev, Fin.revPerm_apply]
    rw [← hcomp]
    exact (Equiv.Perm.comp_perm_mem_convexHull_range_comp_perm_iff Fin.revPerm).mpr hdRevMem
  obtain ⟨U, hU, hUdiag⟩ :=
    Matrix.exists_mem_unitaryGroup_re_diag_mul_diagonal_mul_star_eq (𝕜 := 𝕜) hdMem
  let D : Matrix (Fin m) (Fin m) 𝕜 := diagonal fun i ↦ (lam i : 𝕜)
  have hD : D.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  let A : Matrix (Fin m) (Fin m) 𝕜 := U * D * star U
  have hUstar : (star U)ᴴ = U := star_star U
  have hAeq : A = (star U)ᴴ * D * star U := by simp [A, hUstar]
  have hA : A.IsHermitian := by
    rw [hAeq]
    exact isHermitian_conjTranspose_mul_mul (star U) hD
  have hUnit : (star U)ᴴ * star U = 1 := by
    rw [hUstar]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨A, hA, fun i ↦ ?_, hUdiag, fun i ↦ ?_⟩
  · rw [IsHermitian.eigenvaluesInc_congr hAeq hA (isHermitian_conjTranspose_mul_mul (star U) hD),
      hD.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hUnit, hD.eigenvaluesInc_diagonal hlam]
  · rw [sortedDiag_congr (B := diagonal fun i ↦ (d i : 𝕜)) (fun j ↦ ?_),
      sortedDiag_eq_of_monotone (fun a b hab ↦ by simpa using hd hab)]
    · simp
    · change RCLike.re (A j j) = RCLike.re ((diagonal fun k ↦ (d k : 𝕜)) j j)
      rw [hUdiag j]; simp

/-- **Schur–Horn characterization** (`Equation (2)`): two nondecreasing real `m`-tuples `lam` and
`d` are realized as the ordered eigenvalues and diagonal entries of an `m × m` Hermitian matrix if
and only if `∑_{j=1}^k lam_j ≤ ∑_{j=1}^k d_j` for all `1 ≤ k ≤ m` with equality when `k = m`. -/
theorem exists_isHermitian_eigenvaluesInc_and_diag_eq_iff {m : ℕ} {lam d : Fin m → ℝ}
    (hlam : Monotone lam) (hd : Monotone d) :
    (∃ A : Matrix (Fin m) (Fin m) 𝕜, ∃ hA : A.IsHermitian,
      (∀ i : Fin (Fintype.card (Fin m)),
        hA.eigenvaluesInc i = lam (Fin.cast (Fintype.card_fin m) i)) ∧
      (∀ i : Fin m, RCLike.re (A i i) = d i) ∧
      (∀ i : Fin (Fintype.card (Fin m)),
        sortedDiag A i = d (Fin.cast (Fintype.card_fin m) i))) ↔
    (∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ m,
      ∑ j : Fin k, lam (Fin.castLE hk j) ≤ ∑ j : Fin k, d (Fin.castLE hk j)) ∧
      ∑ i : Fin m, lam i = ∑ i : Fin m, d i := by
  constructor
  · rintro ⟨A, hA, hEig, _, hSort⟩
    refine ⟨fun k _ hk ↦ ?_, ?_⟩
    · have hk' : k ≤ Fintype.card (Fin m) := (Fintype.card_fin m).symm ▸ hk
      have h := sum_eigenvaluesInc_le_sum_sortedDiag hA hk'
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun j _ ↦ (hEig (Fin.castLE hk' j)).symm
      · exact Finset.sum_congr rfl fun j _ ↦ hSort (Fin.castLE hk' j)
    · have htr := sum_eigenvaluesInc_eq_sum_sortedDiag hA
      have h1 : ∑ i : Fin (Fintype.card (Fin m)), hA.eigenvaluesInc i = ∑ i : Fin m, lam i := by
        simp_rw [hEig, ← finCongr_apply]
        exact Equiv.sum_comp (finCongr (Fintype.card_fin m)) lam
      have h2 : ∑ i : Fin (Fintype.card (Fin m)), sortedDiag A i = ∑ i : Fin m, d i := by
        simp_rw [hSort, ← finCongr_apply]
        exact Equiv.sum_comp (finCongr (Fintype.card_fin m)) d
      linarith
  · rintro ⟨hmaj, hsum⟩
    refine exists_isHermitian_eigenvaluesInc_and_diag_eq hlam hd (fun k ↦ ?_) hsum
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · by_cases hk : k ≤ m
      · rw [TauCeti.prefixSum_eq_sum_castLE hk, TauCeti.prefixSum_eq_sum_castLE hk]
        exact hmaj k hkpos hk
      · have hk' : m ≤ k := le_of_not_ge hk
        rw [TauCeti.prefixSum_of_le hk', TauCeti.prefixSum_of_le hk', hsum]

/-- **Extremal eigenvalue–diagonal bound (lower)** (`Equation (1)`): for any nonempty Hermitian
matrix, the smallest eigenvalue is at most the smallest diagonal entry: $\lambda_1 \le a_1$. -/
theorem eigenvaluesInc_zero_le_sortedDiag_zero [Nonempty n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤ sortedDiag A ⟨0, Fintype.card_pos⟩ := by
  have h := sum_eigenvaluesInc_le_sum_sortedDiag hA (Nat.succ_le_of_lt Fintype.card_pos)
  simp only [Fin.sum_univ_one] at h
  have h0 : Fin.castLE (Nat.succ_le_of_lt (Fintype.card_pos (α := n))) 0 =
      ⟨0, Fintype.card_pos⟩ := rfl
  rwa [h0] at h

/-- **Extremal eigenvalue–diagonal bound (upper)** (`Equation (1)`): for any nonempty Hermitian
matrix, the largest diagonal entry is at most the largest eigenvalue: $a_n \le \lambda_n$. -/
theorem sortedDiag_last_le_eigenvaluesInc_last [Nonempty n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    sortedDiag A ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hneg := eigenvaluesInc_zero_le_sortedDiag_zero hA.neg
  have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    ext; simp
  rw [hA.eigenvaluesInc_neg, sortedDiag_neg, hrev, neg_le_neg_iff] at hneg
  exact hneg

end Majorization

/-! ### Matrix Class Properties and Graph Signless Laplacian Inclusions -/

section ClassProperties

/-- Conjugating a Hermitian matrix in $\mathcal{P}$ by a permutation matrix preserves
$\mathcal{P}$. -/
theorem IsHermitianNonnegOffDiag.permMatrix_conj {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    [Fintype n] {A : Matrix n n 𝕜} (hA : IsHermitianNonnegOffDiag A) (σ : Equiv.Perm n) :
    IsHermitianNonnegOffDiag (Equiv.Perm.permMatrix 𝕜 σ * A * (Equiv.Perm.permMatrix 𝕜 σ)ᵀ) := by
  rw [permMatrix_mul_mul_transpose_eq_submatrix]
  exact hA.submatrix σ.toEmbedding

/-- Conjugating a complex Hermitian matrix in $\mathcal{I}$ by a permutation matrix preserves
$\mathcal{I}$. -/
theorem IsHermitianPureImagOffDiag.permMatrix_conj {n : Type*} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℂ} (hA : IsHermitianPureImagOffDiag A) (σ : Equiv.Perm n) :
    IsHermitianPureImagOffDiag
      (Equiv.Perm.permMatrix ℂ σ * A * (Equiv.Perm.permMatrix ℂ σ)ᵀ) := by
  rw [permMatrix_mul_mul_transpose_eq_submatrix]
  exact hA.submatrix σ.toEmbedding

/-- Unlike $\mathcal{I}$, the class $\mathcal{P}$ is not closed under negation. -/
theorem exists_isHermitianNonnegOffDiag_not_neg :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      IsHermitianNonnegOffDiag A ∧ ¬IsHermitianNonnegOffDiag (-A) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  simp only [isHermitianNonnegOffDiag_iff]
  refine ⟨A, ⟨?_, ?_⟩, fun ⟨_, hneg⟩ ↦ ?_⟩
  · ext i j; simp [A, eq_comm]
  · simp [A]
  · have h := ((hasNonnegOffDiag_complex_iff (-A)).mp hneg (i := 0) (j := 1) (by decide)).2
    simp [A] at h
    linarith

/-- Every real symmetric entrywise nonnegative matrix belongs to $\mathcal{P}$, and its complex
cast belongs to $\mathcal{P}$ over `ℂ`. -/
theorem isHermitianNonnegOffDiag_of_isSymm_nonneg {n : Type*} {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    IsHermitianNonnegOffDiag A ∧ IsHermitianNonnegOffDiag (A.map Complex.ofReal) := by
  simp only [isHermitianNonnegOffDiag_iff]
  refine ⟨⟨hSymm, (hasNonnegOffDiag_real_iff A).mpr fun i j _ ↦ hnn i j⟩, ?_, ?_⟩
  · ext i j; simp [hSymm.apply j i]
  · rw [hasNonnegOffDiag_complex_iff]
    intro i j _
    simp [hnn i j]

/-- The weighted signless Laplacian `weightedSignlessLapMatrix G w` decomposes as the sum of the
weighted degree diagonal matrix and `G.edgeWeightedAdjMatrix w`. -/
theorem weightedSignlessLapMatrix_eq_diagonal_add_edgeWeightedAdjMatrix
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) :
    weightedSignlessLapMatrix G w =
      Matrix.diagonal (fun u ↦ ∑ v : V, if G.Adj u v then w u v else 0) +
        G.edgeWeightedAdjMatrix w := by
  rw [weightedSignlessLapMatrix_def, SimpleGraph.edgeWeightedAdjMatrix_def]

/-- For unit edge weights, the weighted signless Laplacian reduces to
`G.degMatrix ℝ + G.adjMatrix ℝ`. -/
theorem weightedSignlessLapMatrix_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedSignlessLapMatrix G (fun _ _ ↦ 1) = G.degMatrix ℝ + G.adjMatrix ℝ := by
  ext u v
  simp only [weightedSignlessLapMatrix_def, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.of_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    ← SimpleGraph.degree_eq_sum_if_adj]

/-- For unit edge weights, the weighted signless Laplacian coincides with the canonical signless
Laplacian `G.signlessLapMatrix ℝ`. -/
theorem weightedSignlessLapMatrix_one_eq_signlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedSignlessLapMatrix G (fun _ _ ↦ 1) = G.signlessLapMatrix ℝ := by
  rw [weightedSignlessLapMatrix_one, SimpleGraph.signlessLapMatrix_def]

/-- The signless Laplacian of a simple graph with symmetric nonnegative edge weights belongs to the
class $\mathcal{P}$ (both over `ℝ` and via complex embedding over `ℂ`). -/
theorem isHermitianNonnegOffDiag_weightedSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw_symm : ∀ u v, G.Adj u v → w u v = w v u) (hw_nonneg : ∀ u v, G.Adj u v → 0 ≤ w u v) :
    IsHermitianNonnegOffDiag (weightedSignlessLapMatrix G w) ∧
      IsHermitianNonnegOffDiag ((weightedSignlessLapMatrix G w).map Complex.ofReal) := by
  have hSymm : (weightedSignlessLapMatrix G w).IsSymm := by
    ext u v
    by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := fun h ↦ huv h.symm
      simp only [Matrix.transpose_apply, weightedSignlessLapMatrix_apply_ne G w huv,
        weightedSignlessLapMatrix_apply_ne G w hvu]
      by_cases hadj : G.Adj u v
      · have hadj' : G.Adj v u := hadj.symm
        simp only [hadj, hadj', ↓reduceIte]
        exact hw_symm v u hadj'
      · have hadj' : ¬G.Adj v u := fun h ↦ hadj h.symm
        simp [hadj, hadj']
  have hOff : HasNonnegOffDiag (weightedSignlessLapMatrix G w) := by
    rw [hasNonnegOffDiag_real_iff]
    intro u v huv
    simp only [weightedSignlessLapMatrix_apply_ne G w huv]
    split_ifs with hadj
    · exact hw_nonneg u v hadj
    · exact le_rfl
  simp only [isHermitianNonnegOffDiag_iff]
  refine ⟨⟨hSymm, hOff⟩, ?_, ?_⟩
  · ext u v; simp [hSymm.apply v u]
  · rw [hasNonnegOffDiag_complex_iff]
    intro u v huv
    exact ⟨by simp, by simpa using (hasNonnegOffDiag_real_iff _).mp hOff huv⟩

/-- The canonical real signless Laplacian `G.signlessLapMatrix ℝ` of a simple graph belongs to
the class $\mathcal{P}$. -/
theorem isHermitianNonnegOffDiag_signlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHermitianNonnegOffDiag (G.signlessLapMatrix ℝ) := by
  rw [← weightedSignlessLapMatrix_one_eq_signlessLapMatrix]
  exact (isHermitianNonnegOffDiag_weightedSignlessLapMatrix G
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one)).1

/-- For a canonical weighted graph `G : Combinatorics.WeightedGraph V`, the weighted signless
Laplacian `weightedSignlessLapMatrix G.supportGraph G.weight` equals
`Matrix.diagonal G.weightedDegree + G.weightMatrix`. -/
theorem weightedSignlessLapMatrix_supportGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : Combinatorics.WeightedGraph V) [DecidableRel G.supportGraph.Adj] :
    weightedSignlessLapMatrix G.supportGraph G.weight =
      Matrix.diagonal G.weightedDegree + G.weightMatrix := by
  have hite (u v : V) :
      (if G.supportGraph.Adj u v then G.weight u v else 0) = G.weight u v := by
    split_ifs with h
    · rfl
    · exact (G.weight_eq_zero_of_not_adj h).symm
  have hdeg : (fun u ↦ ∑ v : V, if G.supportGraph.Adj u v then G.weight u v else 0) =
      G.weightedDegree := by
    ext u
    simp only [hite, Combinatorics.WeightedGraph.weightedDegree_def]
  have hadj : Matrix.of (fun u v ↦ if G.supportGraph.Adj u v then G.weight u v else 0) =
      G.weightMatrix := by
    ext u v
    simp only [Matrix.of_apply, hite, Combinatorics.WeightedGraph.weightMatrix_apply]
  rw [weightedSignlessLapMatrix_def, hdeg, hadj]

/-- The signless Laplacian `Matrix.diagonal G.weightedDegree + G.weightMatrix` of any canonical
weighted graph `G : Combinatorics.WeightedGraph V` belongs to $\mathcal{P}$ (both over `ℝ` and
via complex embedding over `ℂ`). -/
theorem isHermitianNonnegOffDiag_weightedGraph_signlessLap {V : Type*} [Fintype V] [DecidableEq V]
    (G : Combinatorics.WeightedGraph V) :
    IsHermitianNonnegOffDiag (Matrix.diagonal G.weightedDegree + G.weightMatrix) ∧
      IsHermitianNonnegOffDiag
        ((Matrix.diagonal G.weightedDegree + G.weightMatrix).map Complex.ofReal) := by
  refine isHermitianNonnegOffDiag_of_isSymm_nonneg
    ((Matrix.isSymm_diagonal G.weightedDegree).add G.isSymm_weightMatrix) fun u v ↦ ?_
  rw [Matrix.add_apply, Combinatorics.WeightedGraph.weightMatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [Matrix.diagonal_apply_eq]
    exact add_nonneg (G.weightedDegree_nonneg u) (G.weight_nonneg u u)
  · rw [Matrix.diagonal_apply_ne _ huv, zero_add]
    exact G.weight_nonneg u v

end ClassProperties

end Papers.arxiv_2205_02756

end
