/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua E. Ducey, Colby J. Sherwood, "A
   representation-theoretic computation of the rank of $1$-intersection incidence matrices:
   $2$-subsets vs. $n$-subsets", arXiv:2205.04660, https://arxiv.org/abs/2205.04660, DOI:
   https://doi.org/10.1080/00927872.2025.2539431. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SimpleHead
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.SpechtSeries
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Subset-Intersection Incidence Matrices, Intertwining Maps, and Column Evaluations

This module formalizes the subset-intersection incidence matrices $W_{k,n}^i(m)$, their
permutation-module linear maps $\tau_{n,k}^i$, the canonical `Representation.IntertwiningMap`
realizations on the two-row Young permutation modules `M^{(m - n, n)}`, complement symmetries,
the characteristic-$2$ factorization $\rho_{n,2} = \psi_{1,2} \circ \psi_{n,1}$, the column
evaluations of $\psi_{2,0}$ and $\psi_{2,1}$ on $\rho_{n,2}$ (Lemma 3.2), and the alternating
binomial coefficients `polytabloidCoeff` appearing in the general $j$-polytabloid formula.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04660.subsetIntersectionMatrix`,
  `Papers.arxiv_2205_04660.card_kSubsets`: the $\binom{m}{k} \times \binom{m}{n}$
  matrix $W_{k,n}^i(m)$ with $(S, T)$-entry $1$ if $|S \cap T| = i$ and $0$ otherwise, and
  the $\binom{m}{k}$ cardinality of $k$-subsets of `Fin m`.
* `Papers.arxiv_2205_04660.complKSubsetEquiv`,
  `Papers.arxiv_2205_04660.rank_subsetIntersectionMatrix_zero_eq_compl`,
  `Papers.arxiv_2205_04660.rank_subsetIntersectionMatrix_two_one_eq_compl`: complement
  symmetries for $W_{k,n}^0(m)$ and $W_{2,n}^1(m)$.
* `Papers.arxiv_2205_04660.subsetIntersectionLinearMap`,
  `Papers.arxiv_2205_04660.toMatrix_subsetIntersectionLinearMap`,
  `Papers.arxiv_2205_04660.rank_subsetIntersectionMatrix_eq_finrank_range`,
  `Papers.arxiv_2205_04660.subsetIntersectionLinearMap_two_one_eq_comp_of_charTwo`: linear maps
  on `MonoidAlgebra R {S // S.card = k}`, rank identification, and characteristic-$2$
  factorization.
* `Papers.arxiv_2205_04660.subsetIntersectionHom`,
  `Papers.arxiv_2205_04660.oneIntersectionHom`,
  `Papers.arxiv_2205_04660.subsetIntersectionHom_eq_twoRowInclusionHom`,
  `Papers.arxiv_2205_04660.rank_subsetIntersectionMatrix_eq_finrank_range_hom`,
  `Papers.arxiv_2205_04660.oneIntersectionHom_eq_comp_of_charTwo`: canonical
  `Representation.IntertwiningMap` realizations on `TauCeti.permutationModule`.
* `Papers.arxiv_2205_04660.allOnesPermVec_zero_eq_single_empty`,
  `Papers.arxiv_2205_04660.lem_maps2_part1`,
  `Papers.arxiv_2205_04660.lem_maps2_part2`,
  `Papers.arxiv_2205_04660.twoRowInclusionHom_two_one_oneIntersectionHom_mem_allOnes_of_eq`,
  `Papers.arxiv_2205_04660.twoRowInclusionHom_two_one_oneIntersectionHom_eq_zero_of_dvd`:
  Lemma 3.2 and its corollaries.
* `Papers.arxiv_2205_04660.polytabloidCoeff`,
  `Papers.arxiv_2205_04660.polytabloidCoeff_self`,
  `Papers.arxiv_2205_04660.polytabloidCoeff_inclusion`,
  `Papers.arxiv_2205_04660.polytabloidCoeff_two_one_zero`,
  `Papers.arxiv_2205_04660.polytabloidCoeff_two_one_one`,
  `Papers.arxiv_2205_04660.polytabloidCoeff_two_one_two`: guarded alternating binomial
  coefficients and special evaluations for Lemma 5.1.

## Source correspondence

Formalizes the incidence-matrix definitions, complement symmetries, characteristic-$2$
factorization, Lemma 3.2, and the combinatorial coefficient evaluations for
Lemma 5.1 from `main.tex` (arXiv:2205.04660).
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup

/-! ### Canonical subset-intersection incidence matrix -/

section Matrix

/-- The subset-intersection incidence matrix $W_{k,n}^i(m)$ over a semiring `R`, with rows
indexed by $k$-subsets `S` of `Fin m`, columns indexed by $n$-subsets `T` of `Fin m`, and
$(S, T)$-entry equal to `1` if `|S ∩ T| = i` and `0` otherwise. -/
def subsetIntersectionMatrix (R : Type*) [Semiring R] (m k n i : ℕ) :
    Matrix {S : Finset (Fin m) // S.card = k} {T : Finset (Fin m) // T.card = n} R :=
  fun S T ↦ if (S.1 ∩ T.1).card = i then 1 else 0

/-- Unfolding identity for `subsetIntersectionMatrix`. -/
theorem subsetIntersectionMatrix_def (R : Type*) [Semiring R] (m k n i : ℕ) :
    subsetIntersectionMatrix R m k n i =
      fun S T ↦ if (S.1 ∩ T.1).card = i then 1 else 0 := by
  rfl

@[simp]
theorem subsetIntersectionMatrix_apply (R : Type*) [Semiring R] (m k n i : ℕ)
    (S : {S : Finset (Fin m) // S.card = k}) (T : {T : Finset (Fin m) // T.card = n}) :
    subsetIntersectionMatrix R m k n i S T = if (S.1 ∩ T.1).card = i then 1 else 0 := by
  rfl

/-- The number of $k$-subsets of `Fin m` is `Nat.choose m k`. -/
theorem card_kSubsets (m k : ℕ) :
    Fintype.card {S : Finset (Fin m) // S.card = k} = Nat.choose m k := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- Entrywise ring-homomorphism image of `subsetIntersectionMatrix`. -/
theorem subsetIntersectionMatrix_map {R R' : Type*} [Semiring R] [Semiring R']
    (f : R →+* R') (m k n i : ℕ) :
    (subsetIntersectionMatrix R m k n i).map f = subsetIntersectionMatrix R' m k n i := by
  ext S T
  simp only [Matrix.map_apply, subsetIntersectionMatrix_apply]
  split_ifs <;> simp

end Matrix

/-! ### Complement symmetries -/

section Complement

/-- The complement bijection between $n$-subsets and $(m - n)$-subsets of `Fin m`, valid
whenever `n ≤ m`. -/
def complKSubsetEquiv {m n : ℕ} (hn : n ≤ m) :
    {T : Finset (Fin m) // T.card = n} ≃ {T : Finset (Fin m) // T.card = m - n} where
  toFun T := ⟨T.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, T.2]⟩
  invFun T := ⟨T.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, T.2, Nat.sub_sub_self hn]⟩
  left_inv T := Subtype.ext (compl_compl T.1)
  right_inv T := Subtype.ext (compl_compl T.1)

/-- Unfolding identity for `complKSubsetEquiv`. -/
theorem complKSubsetEquiv_def {m n : ℕ} (hn : n ≤ m)
    (T : {T : Finset (Fin m) // T.card = n}) :
    (complKSubsetEquiv hn T).1 = T.1ᶜ := by
  rfl

@[simp]
theorem complKSubsetEquiv_apply_val {m n : ℕ} (hn : n ≤ m)
    (T : {T : Finset (Fin m) // T.card = n}) :
    (complKSubsetEquiv hn T).1 = T.1ᶜ := by
  rfl

@[simp]
theorem complKSubsetEquiv_symm_apply_val {m n : ℕ} (hn : n ≤ m)
    (T : {T : Finset (Fin m) // T.card = m - n}) :
    ((complKSubsetEquiv hn).symm T).1 = T.1ᶜ := by
  rfl

/-- Disjointness equals inclusion into the complement: reindexing the columns of
`W_{k, m - n}^k(m)` by `complKSubsetEquiv hn` yields `W_{k, n}^0(m)`. -/
theorem subsetIntersectionMatrix_zero_eq_submatrix_compl (R : Type*) [Semiring R]
    {m k n : ℕ} (hn : n ≤ m) :
    subsetIntersectionMatrix R m k n 0 =
      (subsetIntersectionMatrix R m k (m - n) k).submatrix id (complKSubsetEquiv hn) := by
  ext S T
  simp only [subsetIntersectionMatrix_apply, Matrix.submatrix_apply, id_eq,
    complKSubsetEquiv_apply_val]
  have hsum : (S.1 ∩ T.1).card + (S.1 ∩ T.1ᶜ).card = k := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff, S.2]
  have hiff : (S.1 ∩ T.1).card = 0 ↔ (S.1 ∩ T.1ᶜ).card = k := by omega
  simp [hiff]

/-- Over any commutative semiring `R`, the disjointness matrix $W_{k,n}^0(m)$ and the inclusion
matrix $W_{k,m-n}^k(m)$ have the same rank whenever `n ≤ m`. -/
theorem rank_subsetIntersectionMatrix_zero_eq_compl (R : Type*) [CommSemiring R]
    {m k n : ℕ} (hn : n ≤ m) :
    (subsetIntersectionMatrix R m k n 0).rank =
      (subsetIntersectionMatrix R m k (m - n) k).rank := by
  rw [subsetIntersectionMatrix_zero_eq_submatrix_compl R hn]
  exact Matrix.rank_submatrix _ (Equiv.refl _) (complKSubsetEquiv hn)

/-- Complement symmetry for $2$-subsets vs. $n$-subsets with $1$-intersection: a $2$-subset meets
`T` in $1$ element iff it meets `Tᶜ` in $1$ element. -/
theorem subsetIntersectionMatrix_two_one_eq_submatrix_compl (R : Type*) [Semiring R]
    {m n : ℕ} (hn : n ≤ m) :
    subsetIntersectionMatrix R m 2 n 1 =
      (subsetIntersectionMatrix R m 2 (m - n) 1).submatrix id (complKSubsetEquiv hn) := by
  ext S T
  simp only [subsetIntersectionMatrix_apply, Matrix.submatrix_apply, id_eq,
    complKSubsetEquiv_apply_val]
  have hsum : (S.1 ∩ T.1).card + (S.1 ∩ T.1ᶜ).card = 2 := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff, S.2]
  have hiff : (S.1 ∩ T.1).card = 1 ↔ (S.1 ∩ T.1ᶜ).card = 1 := by omega
  simp [hiff]

/-- Over any commutative semiring `R`, $W_{2,n}^1(m)$ and $W_{2,m-n}^1(m)$ have the same rank
whenever `n ≤ m`. -/
theorem rank_subsetIntersectionMatrix_two_one_eq_compl (R : Type*) [CommSemiring R]
    {m n : ℕ} (hn : n ≤ m) :
    (subsetIntersectionMatrix R m 2 n 1).rank =
      (subsetIntersectionMatrix R m 2 (m - n) 1).rank := by
  rw [subsetIntersectionMatrix_two_one_eq_submatrix_compl R hn]
  exact Matrix.rank_submatrix _ (Equiv.refl _) (complKSubsetEquiv hn)

end Complement

/-! ### Symmetric-group action on $k$-subsets -/

section PermAction

/-- Image of a $k$-subset of `Fin m` under a permutation `σ : Equiv.Perm (Fin m)`. -/
def mapKSubset {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) : {S : Finset (Fin m) // S.card = k} :=
  σ • S

/-- Unfolding identity for `mapKSubset`. -/
theorem mapKSubset_def {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) :
    mapKSubset σ S = σ • S := by
  rfl

@[simp]
theorem mapKSubset_val {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) :
    (mapKSubset σ S).1 = S.1.map σ.toEmbedding := by
  rfl

@[simp]
theorem mapKSubset_one {m k : ℕ} (S : {S : Finset (Fin m) // S.card = k}) :
    mapKSubset (1 : Equiv.Perm (Fin m)) S = S :=
  one_smul _ S

@[simp]
theorem mapKSubset_mul {m k : ℕ} (σ τ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) :
    mapKSubset (σ * τ) S = mapKSubset σ (mapKSubset τ S) :=
  mul_smul σ τ S

/-- The permutation of $k$-subsets of `Fin m` induced by `σ : Equiv.Perm (Fin m)`. -/
def mapKSubsetEquiv {m k : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm {S : Finset (Fin m) // S.card = k} where
  toFun := mapKSubset σ
  invFun := mapKSubset σ⁻¹
  left_inv S := by rw [← mapKSubset_mul, inv_mul_cancel, mapKSubset_one]
  right_inv S := by rw [← mapKSubset_mul, mul_inv_cancel, mapKSubset_one]

@[simp]
theorem mapKSubsetEquiv_apply {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) :
    mapKSubsetEquiv σ S = mapKSubset σ S := by
  rfl

@[simp]
theorem mapKSubsetEquiv_symm {m k : ℕ} (σ : Equiv.Perm (Fin m)) :
    (mapKSubsetEquiv (k := k) σ).symm = mapKSubsetEquiv σ⁻¹ := by
  rfl

/-- Applying a permutation `σ` to `S` and `T` preserves `|S ∩ T|`. -/
theorem card_inter_mapKSubset {m k n : ℕ} (σ : Equiv.Perm (Fin m))
    (S : {S : Finset (Fin m) // S.card = k}) (T : {T : Finset (Fin m) // T.card = n}) :
    ((mapKSubset σ S).1 ∩ (mapKSubset σ T).1).card = (S.1 ∩ T.1).card := by
  rw [mapKSubset_val, mapKSubset_val, ← Finset.map_inter, Finset.card_map]

end PermAction

/-! ### Permutation-module linear maps $\tau_{n,k}^i$ and inclusion maps -/

section LinearMap

/-- The $R$-linear map $\tau_{n,k}^i$ from `MonoidAlgebra R {T // T.card = n}` to
`MonoidAlgebra R {S // S.card = k}` sending a basis element `single T 1` to the sum of
`single S 1` over all $k$-subsets `S` with `|S ∩ T| = i`. -/
noncomputable def subsetIntersectionLinearMap (R : Type*) [CommSemiring R] (m k n i : ℕ) :
    MonoidAlgebra R {T : Finset (Fin m) // T.card = n} →ₗ[R]
      MonoidAlgebra R {S : Finset (Fin m) // S.card = k} :=
  (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R).constr R fun T ↦
    ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
      (S.1 ∩ T.1).card = i), MonoidAlgebra.single S (1 : R)

/-- Unfolding identity for `subsetIntersectionLinearMap`. -/
theorem subsetIntersectionLinearMap_def (R : Type*) [CommSemiring R] (m k n i : ℕ) :
    subsetIntersectionLinearMap R m k n i =
      (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R).constr R fun T ↦
        ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
          (S.1 ∩ T.1).card = i), MonoidAlgebra.single S (1 : R) := by
  rfl

@[simp]
theorem subsetIntersectionLinearMap_single (R : Type*) [CommSemiring R] (m k n i : ℕ)
    (T : {T : Finset (Fin m) // T.card = n}) :
    subsetIntersectionLinearMap R m k n i (MonoidAlgebra.single T (1 : R)) =
      ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
        (S.1 ∩ T.1).card = i), MonoidAlgebra.single S (1 : R) := by
  rw [subsetIntersectionLinearMap_def, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- Coefficient of `S` in `subsetIntersectionLinearMap R m k n i (single T 1)`. -/
theorem coeff_subsetIntersectionLinearMap_single (R : Type*) [CommSemiring R] (m k n i : ℕ)
    (T : {T : Finset (Fin m) // T.card = n}) (S : {S : Finset (Fin m) // S.card = k}) :
    (subsetIntersectionLinearMap R m k n i (MonoidAlgebra.single T (1 : R))).coeff S =
      if (S.1 ∩ T.1).card = i then 1 else 0 := by
  rw [subsetIntersectionLinearMap_single, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- The matrix of `subsetIntersectionLinearMap R m k n i` with respect to the standard
`MonoidAlgebra.basis` bases is `subsetIntersectionMatrix R m k n i`. -/
theorem toMatrix_subsetIntersectionLinearMap (R : Type*) [CommSemiring R] (m k n i : ℕ) :
    LinearMap.toMatrix (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R)
      (MonoidAlgebra.basis {S : Finset (Fin m) // S.card = k} R)
      (subsetIntersectionLinearMap R m k n i) = subsetIntersectionMatrix R m k n i := by
  ext S T
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  change (subsetIntersectionLinearMap R m k n i (MonoidAlgebra.single T (1 : R))).coeff S = _
  rw [coeff_subsetIntersectionLinearMap_single, subsetIntersectionMatrix_apply]

/-- Over any commutative semiring `R`, the rank of `subsetIntersectionMatrix R m k n i` equals
the `Module.finrank` of the range of `subsetIntersectionLinearMap R m k n i`. -/
theorem rank_subsetIntersectionMatrix_eq_finrank_range (R : Type*) [CommSemiring R]
    (m k n i : ℕ) :
    (subsetIntersectionMatrix R m k n i).rank =
      Module.finrank R (LinearMap.range (subsetIntersectionLinearMap R m k n i)) := by
  have hmat := toMatrix_subsetIntersectionLinearMap R m k n i
  rw [← hmat, Matrix.rank_eq_finrank_range_toLin _
    (MonoidAlgebra.basis {S : Finset (Fin m) // S.card = k} R)
    (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R), Matrix.toLin_toMatrix]

/-- Equivariance of `subsetIntersectionLinearMap` under the symmetric-group action on `Fin m`. -/
theorem subsetIntersectionLinearMap_mapDomain (R : Type*) [CommSemiring R] (m k n i : ℕ)
    (σ : Equiv.Perm (Fin m)) (v : MonoidAlgebra R {T : Finset (Fin m) // T.card = n}) :
    MonoidAlgebra.mapDomain (mapKSubset σ) (subsetIntersectionLinearMap R m k n i v) =
      subsetIntersectionLinearMap R m k n i (MonoidAlgebra.mapDomain (mapKSubset σ) v) := by
  change (MonoidAlgebra.mapDomainLinearMap R R (mapKSubset σ) ∘ₗ
    subsetIntersectionLinearMap R m k n i) v =
    (subsetIntersectionLinearMap R m k n i ∘ₗ
      MonoidAlgebra.mapDomainLinearMap R R (mapKSubset σ)) v
  congr 1
  apply (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R).ext
  intro T
  simp only [LinearMap.comp_apply, MonoidAlgebra.basis_apply,
    MonoidAlgebra.mapDomainLinearMap_single, subsetIntersectionLinearMap_single, map_sum]
  refine Finset.sum_bij (fun S _ ↦ mapKSubset σ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rw [card_inter_mapKSubset, hS]
  · intro S₁ _ S₂ _ h
    exact (mapKSubsetEquiv σ).injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨mapKSubset σ⁻¹ S, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := card_inter_mapKSubset σ (mapKSubset σ⁻¹ S) T
      rw [← mapKSubset_mul, mul_inv_cancel, mapKSubset_one] at hcard
      rw [← hcard, hS]
    · rw [← mapKSubset_mul, mul_inv_cancel, mapKSubset_one]
  · intro S _
    rfl

/-- The downward inclusion map $\psi_{k,j}$ sending a $k$-subset `S` to the sum of its
$j$-subsets. Defined as `subsetIntersectionLinearMap R m j k j`. -/
noncomputable def subsetInclusionLinearMap (R : Type*) [CommSemiring R] (m k j : ℕ) :
    MonoidAlgebra R {S : Finset (Fin m) // S.card = k} →ₗ[R]
      MonoidAlgebra R {T : Finset (Fin m) // T.card = j} :=
  subsetIntersectionLinearMap R m j k j

/-- Unfolding identity for `subsetInclusionLinearMap`. -/
theorem subsetInclusionLinearMap_def (R : Type*) [CommSemiring R] (m k j : ℕ) :
    subsetInclusionLinearMap R m k j = subsetIntersectionLinearMap R m j k j := by
  rfl

/-- Action of `subsetInclusionLinearMap` on a basis element `single S 1`: it sums `single T 1`
over all $j$-subsets `T` contained in `S`. -/
theorem subsetInclusionLinearMap_single (R : Type*) [CommSemiring R] (m k j : ℕ)
    (S : {S : Finset (Fin m) // S.card = k}) :
    subsetInclusionLinearMap R m k j (MonoidAlgebra.single S (1 : R)) =
      ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (Fin m) // T.card = j} ↦ T.1 ⊆ S.1),
        MonoidAlgebra.single T (1 : R) := by
  rw [subsetInclusionLinearMap_def, subsetIntersectionLinearMap_single]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hsub : T.1 ∩ S.1 = T.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, T.2])
    exact hsub ▸ Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h, T.2]

/-- The upward inclusion map $\psi_{j,k}$ sending a $j$-subset `T` to the sum of all $k$-subsets
containing `T`. Defined as `subsetIntersectionLinearMap R m k j j`. -/
noncomputable def subsetUpInclusionLinearMap (R : Type*) [CommSemiring R] (m j k : ℕ) :
    MonoidAlgebra R {T : Finset (Fin m) // T.card = j} →ₗ[R]
      MonoidAlgebra R {S : Finset (Fin m) // S.card = k} :=
  subsetIntersectionLinearMap R m k j j

/-- Unfolding identity for `subsetUpInclusionLinearMap`. -/
theorem subsetUpInclusionLinearMap_def (R : Type*) [CommSemiring R] (m j k : ℕ) :
    subsetUpInclusionLinearMap R m j k = subsetIntersectionLinearMap R m k j j := by
  rfl

/-- Action of `subsetUpInclusionLinearMap` on a basis element `single T 1`: it sums `single S 1`
over all $k$-subsets `S` containing `T`. -/
theorem subsetUpInclusionLinearMap_single (R : Type*) [CommSemiring R] (m j k : ℕ)
    (T : {T : Finset (Fin m) // T.card = j}) :
    subsetUpInclusionLinearMap R m j k (MonoidAlgebra.single T (1 : R)) =
      ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦ T.1 ⊆ S.1),
        MonoidAlgebra.single S (1 : R) := by
  rw [subsetUpInclusionLinearMap_def, subsetIntersectionLinearMap_single]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hsub : S.1 ∩ T.1 = T.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, T.2])
    exact hsub ▸ Finset.inter_subset_left
  · intro h
    rw [Finset.inter_eq_right.mpr h, T.2]

/-- In characteristic $2$ (i.e. whenever `(2 : R) = 0`), the $1$-intersection map $\rho_{n,2}$
factors through $1$-subsets as $\psi_{1,2} \circ \psi_{n,1}$. -/
theorem subsetIntersectionLinearMap_two_one_eq_comp_of_charTwo (R : Type*) [CommSemiring R]
    (h2 : (2 : R) = 0) (m n : ℕ) :
    subsetIntersectionLinearMap R m 2 n 1 =
      (subsetUpInclusionLinearMap R m 1 2).comp (subsetInclusionLinearMap R m n 1) := by
  apply (MonoidAlgebra.basis {T : Finset (Fin m) // T.card = n} R).ext
  intro T
  rw [MonoidAlgebra.basis_apply, LinearMap.comp_apply, subsetInclusionLinearMap_single, map_sum]
  simp_rw [subsetUpInclusionLinearMap_single]
  apply MonoidAlgebra.coeff_injective
  ext S
  rw [coeff_subsetIntersectionLinearMap_single, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have hinner :
      ∀ U : {U : Finset (Fin m) // U.card = 1},
        (∑ S' ∈ Finset.univ.filter (fun S' : {S' : Finset (Fin m) // S'.card = 2} ↦ U.1 ⊆ S'.1),
          if S' = S then (1 : R) else 0) = if U.1 ⊆ S.1 then 1 else 0 := by
    intro U
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  have hcard :
      ((Finset.univ.filter (fun U : {U : Finset (Fin m) // U.card = 1} ↦ U.1 ⊆ T.1)).filter
        (fun U ↦ U.1 ⊆ S.1)).card = (S.1 ∩ T.1).card := by
    symm
    refine Finset.card_bij
      (fun (x : Fin m) _ ↦ (⟨{x}, Finset.card_singleton x⟩ :
        {U : Finset (Fin m) // U.card = 1})) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_inter] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff]
      exact ⟨hx.2, hx.1⟩
    · intro x₁ _ x₂ _ h
      exact Finset.singleton_injective (congrArg Subtype.val h)
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp U.2
      refine ⟨x, Finset.mem_inter.mpr ⟨hU.2 (hx ▸ Finset.mem_singleton_self x),
        hU.1 (hx ▸ Finset.mem_singleton_self x)⟩, Subtype.ext hx.symm⟩
  rw [hcard]
  have hle : (S.1 ∩ T.1).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2
  have hcases : (S.1 ∩ T.1).card = 0 ∨ (S.1 ∩ T.1).card = 1 ∨ (S.1 ∩ T.1).card = 2 := by omega
  rcases hcases with h0 | h1 | h2c
  · simp [h0]
  · simp [h1]
  · simp [h2c, h2]

end LinearMap

/-! ### Canonical `Representation.IntertwiningMap` interface on two-row permutation modules -/

section Intertwining

private theorem ofMulAction_eq_mapDomain (R : Type*) [CommSemiring R] (m k : ℕ)
    (σ : Equiv.Perm (Fin m)) (v : MonoidAlgebra R {S : Finset (Fin m) // S.card = k}) :
    (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}) σ v =
      MonoidAlgebra.mapDomain (mapKSubset σ) v := by
  change (Representation.ofMulAction R (Equiv.Perm (Fin m))
      {S : Finset (Fin m) // S.card = k}) σ v =
    MonoidAlgebra.mapDomainLinearMap R R (mapKSubset σ) v
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single S r =>
    rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearMap_single, mapKSubset_def]

private noncomputable def subsetIntersectionSubsetHom (R : Type*) [CommRing R] (m k n i : ℕ) :
    Representation.IntertwiningMap
      (Representation.ofMulAction R (Equiv.Perm (Fin m)) {T : Finset (Fin m) // T.card = n})
      (Representation.ofMulAction R (Equiv.Perm (Fin m)) {S : Finset (Fin m) // S.card = k}) :=
  (subsetIntersectionLinearMap R m k n i).intertwiningMap_of_isIntertwiningMap _ _ fun σ v ↦ by
    rw [ofMulAction_eq_mapDomain, ofMulAction_eq_mapDomain,
      subsetIntersectionLinearMap_mapDomain]

/-- The canonical $S_m$-intertwining map $\tau_{n,k}^i : M^{(m-n, n)} \to M^{(m-k, k)}$
corresponding to the subset-intersection matrix $W_{k,n}^i(m)$. -/
noncomputable def subsetIntersectionHom (R : Type*) [CommRing R] {m k n : ℕ}
    (hn : 2 * n ≤ m) (hk : 2 * k ≤ m) (i : ℕ) :
    Representation.IntertwiningMap
      (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).ρ
      (permutationModule (R := R) (Nat.Partition.twoRow m k hk)).ρ :=
  (twoRowPermutationModuleEquiv R m k hk).symm.toIntertwiningMap.comp
    ((subsetIntersectionSubsetHom R m k n i).comp
      (twoRowPermutationModuleEquiv R m n hn).toIntertwiningMap)

/-- Conjugation characterization of `subsetIntersectionHom` via `twoRowPermutationModuleEquiv`. -/
theorem twoRowEquiv_subsetIntersectionHom (R : Type*) [CommRing R] {m k n : ℕ}
    (hn : 2 * n ≤ m) (hk : 2 * k ≤ m) (i : ℕ)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).V) :
    twoRowPermutationModuleEquiv R m k hk (subsetIntersectionHom R hn hk i v) =
      subsetIntersectionLinearMap R m k n i (twoRowPermutationModuleEquiv R m n hn v) := by
  change (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv
      ((twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.symm
        (subsetIntersectionLinearMap R m k n i
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv v))) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- Action of `subsetIntersectionHom` on a single $n$-subset basis vector, expressed via
`twoRowPermutationModuleEquiv`. -/
theorem subsetIntersectionHom_apply_single (R : Type*) [CommRing R] {m k n : ℕ}
    (hn : 2 * n ≤ m) (hk : 2 * k ≤ m) (i : ℕ) (T : {T : Finset (Fin m) // T.card = n}) :
    twoRowPermutationModuleEquiv R m k hk
        (subsetIntersectionHom R hn hk i
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : R)))) =
      ∑ S ∈ Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = k} ↦
        (S.1 ∩ T.1).card = i), MonoidAlgebra.single S (1 : R) := by
  rw [twoRowEquiv_subsetIntersectionHom]
  change subsetIntersectionLinearMap R m k n i
      ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv
        ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
          (MonoidAlgebra.single T (1 : R)))) = _
  rw [LinearEquiv.apply_symm_apply, subsetIntersectionLinearMap_single]

/-- For `i = k`, `subsetIntersectionHom R hn hk k` coincides with the downward inclusion map
`SymmetricGroup.twoRowInclusionHom R hn hk`. -/
theorem subsetIntersectionHom_eq_twoRowInclusionHom (R : Type*) [CommRing R] {m k n : ℕ}
    (hn : 2 * n ≤ m) (hk : 2 * k ≤ m) :
    subsetIntersectionHom R hn hk k = SymmetricGroup.twoRowInclusionHom R hn hk := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.injective
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    simp only [map_smul]
    congr 1
    change twoRowPermutationModuleEquiv R m k hk
        (subsetIntersectionHom R hn hk k (MonoidAlgebra.single q (1 : R))) =
      twoRowPermutationModuleEquiv R m k hk
        (twoRowInclusionHom R hn hk (MonoidAlgebra.single q (1 : R)))
    rw [twoRowEquiv_subsetIntersectionHom, twoRowPermutationModuleEquiv_single,
      ← subsetInclusionLinearMap_def, subsetInclusionLinearMap_single, twoRowInclusionHom_single,
      Finset.sum_filter]

/-- For `i = j`, `subsetIntersectionHom R hj hk j` coincides with the upward inclusion map
`SymmetricGroup.twoRowUpInclusionHom R hj hk`. -/
theorem subsetIntersectionHom_eq_twoRowUpInclusionHom (R : Type*) [CommRing R] {m j k : ℕ}
    (hj : 2 * j ≤ m) (hk : 2 * k ≤ m) :
    subsetIntersectionHom R hj hk j = SymmetricGroup.twoRowUpInclusionHom R hj hk := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (twoRowPermutationModuleEquiv R m k hk).toLinearEquiv.injective
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single]
    simp only [map_smul]
    congr 1
    change twoRowPermutationModuleEquiv R m k hk
        (subsetIntersectionHom R hj hk j (MonoidAlgebra.single q (1 : R))) =
      twoRowPermutationModuleEquiv R m k hk
        (twoRowUpInclusionHom R hj hk (MonoidAlgebra.single q (1 : R)))
    rw [twoRowEquiv_subsetIntersectionHom, twoRowPermutationModuleEquiv_single,
      ← subsetUpInclusionLinearMap_def, subsetUpInclusionLinearMap_single,
      twoRowUpInclusionHom_single, Finset.sum_filter]

/-- The $1$-intersection $S_m$-intertwining map $\rho_{n,2} : M^{(m-n, n)} \to M^{(m-2, 2)}$. -/
noncomputable def oneIntersectionHom (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    Representation.IntertwiningMap
      (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).ρ
      (permutationModule (R := R) (Nat.Partition.twoRow m 2 hm2)).ρ :=
  subsetIntersectionHom R hn hm2 1

/-- Unfolding identity for `oneIntersectionHom`. -/
theorem oneIntersectionHom_def (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    oneIntersectionHom R hn hm2 = subsetIntersectionHom R hn hm2 1 := by
  rfl

/-- Over any field `F`, the rank of $W_{k,n}^i(m)$ equals `Module.finrank F` of the range of
`subsetIntersectionHom F hn hk i`. -/
theorem rank_subsetIntersectionMatrix_eq_finrank_range_hom (F : Type*) [Field F] {m k n : ℕ}
    (hn : 2 * n ≤ m) (hk : 2 * k ≤ m) (i : ℕ) :
    (subsetIntersectionMatrix F m k n i).rank =
      Module.finrank F (LinearMap.range (subsetIntersectionHom F hn hk i).toLinearMap) := by
  rw [rank_subsetIntersectionMatrix_eq_finrank_range]
  let e₁ := (twoRowPermutationModuleEquiv F m n hn).toLinearEquiv
  let e₂ := (twoRowPermutationModuleEquiv F m k hk).toLinearEquiv
  have hcomp : (subsetIntersectionHom F hn hk i).toLinearMap =
      e₂.symm.toLinearMap.comp ((subsetIntersectionLinearMap F m k n i).comp e₁.toLinearMap) := by
    apply LinearMap.ext
    intro v
    apply e₂.injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact twoRowEquiv_subsetIntersectionHom F hn hk i v
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact (LinearEquiv.finrank_map_eq e₂.symm _).symm

/-- In characteristic $2$ (i.e. whenever `(2 : R) = 0`), $\rho_{n,2}$ factors as
$\psi_{1,2} \circ \psi_{n,1}$ on two-row Young permutation modules. -/
theorem oneIntersectionHom_eq_comp_of_charTwo (R : Type*) [CommRing R] (h2 : (2 : R) = 0)
    {m n : ℕ} (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) :
    oneIntersectionHom R hn hm2 =
      (SymmetricGroup.twoRowUpInclusionHom R (by omega : 2 * 1 ≤ m) hm2).comp
        (SymmetricGroup.twoRowInclusionHom R hn (by omega : 2 * 1 ≤ m)) := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (twoRowPermutationModuleEquiv R m 2 hm2).toLinearEquiv.injective
  have hm1 : 2 * 1 ≤ m := by omega
  change twoRowPermutationModuleEquiv R m 2 hm2 (oneIntersectionHom R hn hm2 v) =
    twoRowPermutationModuleEquiv R m 2 hm2
      (twoRowUpInclusionHom R hm1 hm2 (twoRowInclusionHom R hn hm1 v))
  rw [oneIntersectionHom_def, twoRowEquiv_subsetIntersectionHom,
    ← subsetIntersectionHom_eq_twoRowUpInclusionHom R hm1 hm2,
    ← subsetIntersectionHom_eq_twoRowInclusionHom R hn hm1,
    twoRowEquiv_subsetIntersectionHom, twoRowEquiv_subsetIntersectionHom,
    ← subsetUpInclusionLinearMap_def, ← subsetInclusionLinearMap_def,
    ← LinearMap.comp_apply, subsetIntersectionLinearMap_two_one_eq_comp_of_charTwo R h2]

end Intertwining

/-! ### Lemma 3.2 and its corollaries -/

section LemmaMaps2

/-- For `k = 0`, `allOnesPermVec R hm0` is the image of the unique empty-subset basis vector
`single ⟨∅, _⟩ 1`. -/
theorem allOnesPermVec_zero_eq_single_empty (R : Type*) [CommRing R] {m : ℕ} (hm0 : 2 * 0 ≤ m) :
    allOnesPermVec R hm0 =
      (twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.symm
        (MonoidAlgebra.single ⟨∅, Finset.card_empty⟩ (1 : R)) := by
  rw [allOnesPermVec_def, allOnesSubsetVec_def]
  congr 1
  have huniv : (Finset.univ : Finset {S : Finset (Fin m) // S.card = 0}) =
      {⟨∅, Finset.card_empty⟩} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    exact Finset.card_eq_zero.mp S.2
  rw [huniv, Finset.sum_singleton]

private theorem card_twoSubsets_mem_and_card_inter_eq_one {m : ℕ} (A : Finset (Fin m))
    {x : Fin m} (hxA : x ∉ A) :
    ((Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
      (S.1 ∩ A).card = 1)).filter (fun S ↦ x ∈ S.1)).card = A.card := by
  symm
  refine Finset.card_bij
    (fun y hy ↦ (⟨{x, y}, Finset.card_pair fun hxy ↦ hxA (hxy ▸ hy)⟩ :
      {S : Finset (Fin m) // S.card = 2})) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, and_true]
    have hinter : ({x, y} : Finset (Fin m)) ∩ A = {y} := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hu, huA⟩ ↦ hu.elim (fun h ↦ absurd (h ▸ huA) hxA) id,
        fun h ↦ ⟨Or.inr h, h ▸ hy⟩⟩
    rw [hinter, Finset.card_singleton]
  · intro y₁ hy₁ _ _ heq
    have hset : ({x, y₁} : Finset (Fin m)) = _ := congrArg Subtype.val heq
    have hmem : y₁ ∈ ({x, _} : Finset (Fin m)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd (h ▸ hy₁) hxA
    · exact Finset.mem_singleton.mp h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hS.1
    have hy_mem : y ∈ S.1 ∩ A := hy ▸ Finset.mem_singleton_self y
    rw [Finset.mem_inter] at hy_mem
    refine ⟨y, hy_mem.2, Subtype.ext ?_⟩
    have hpair : ({x, y} : Finset (Fin m)) ⊆ S.1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hS.2
      · exact (Finset.mem_singleton.mp hu) ▸ hy_mem.1
    have hcard_pair : ({x, y} : Finset (Fin m)).card = 2 :=
      Finset.card_pair fun hxy ↦ hxA (hxy ▸ hy_mem.2)
    exact Finset.eq_of_subset_of_card_le hpair (by rw [S.2, hcard_pair])

/-- Lemma 3.2, Part (1): applying $\psi_{2,0}$ to the column
$\rho_{n,2}(\{T\})$ yields $n(m - n) \cdot \mathbf{1}_0$. -/
theorem lem_maps2_part1 (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm0 : 2 * 0 ≤ m)
    (T : {T : Finset (Fin m) // T.card = n}) :
    twoRowInclusionHom R hm2 hm0
        (oneIntersectionHom R hn hm2
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : R)))) =
      ((n * (m - n) : ℕ) : R) • allOnesPermVec R hm0 := by
  apply (twoRowPermutationModuleEquiv R m 0 hm0).toLinearEquiv.injective
  rw [allOnesPermVec_zero_eq_single_empty, map_smul, LinearEquiv.apply_symm_apply]
  change twoRowPermutationModuleEquiv R m 0 hm0
      (twoRowInclusionHom R hm2 hm0
        (oneIntersectionHom R hn hm2
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : R))))) = _
  rw [← subsetIntersectionHom_eq_twoRowInclusionHom R hm2 hm0,
    twoRowEquiv_subsetIntersectionHom, oneIntersectionHom_def,
    subsetIntersectionHom_apply_single, ← subsetInclusionLinearMap_def, map_sum]
  have hterm : ∀ S : {S : Finset (Fin m) // S.card = 2},
      subsetInclusionLinearMap R m 2 0 (MonoidAlgebra.single S (1 : R)) =
        MonoidAlgebra.single (⟨∅, Finset.card_empty⟩ : {S : Finset (Fin m) // S.card = 0})
          (1 : R) := by
    intro S
    rw [subsetInclusionLinearMap_single]
    have hfilt : Finset.univ.filter (fun U : {U : Finset (Fin m) // U.card = 0} ↦ U.1 ⊆ S.1) =
        {⟨∅, Finset.card_empty⟩} := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff]
      exact ⟨fun _ ↦ Finset.card_eq_zero.mp U.2, fun h ↦ by simp [h]⟩
    rw [hfilt, Finset.sum_singleton]
  simp_rw [hterm]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]
  congr 2
  have hcard :
      (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
        (S.1 ∩ T.1).card = 1)).card = (T.1 ×ˢ T.1ᶜ).card := by
    symm
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) hp ↦
        (⟨{p.1, p.2}, by
          rw [Finset.mem_product, Finset.mem_compl] at hp
          exact Finset.card_pair fun heq ↦ hp.2 (heq ▸ hp.1)⟩ :
          {S : Finset (Fin m) // S.card = 2})) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_compl] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinter : ({p.1, p.2} : Finset (Fin m)) ∩ T.1 = {p.1} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxT⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hxT) hp.2,
          fun h ↦ ⟨Or.inl h, h ▸ hp.1⟩⟩
      rw [hinter, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
      have hset : ({p₁.1, p₁.2} : Finset (Fin m)) = {p₂.1, p₂.2} := congrArg Subtype.val heq
      have h1 : p₁.1 = p₂.1 := by
        rcases Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self p₁.1 {p₁.2}) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h ▸ hp₁.1) hp₂.2
      have h2 : p₁.2 = p₂.2 := by
        rcases Finset.mem_insert.mp
            (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)) with h | h
        · exact absurd (h ▸ hp₂.1) hp₁.2
        · exact Finset.mem_singleton.mp h
      exact Prod.ext h1 h2
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hsdiff : (S.1 \ T.1).card = 1 := by
        have hsum := Finset.card_inter_add_card_sdiff S.1 T.1
        rw [hS, S.2] at hsum
        omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsdiff
      have ha_mem : a ∈ S.1 ∩ T.1 := ha ▸ Finset.mem_singleton_self a
      have hb_mem : b ∈ S.1 \ T.1 := hb ▸ Finset.mem_singleton_self b
      rw [Finset.mem_inter] at ha_mem
      rw [Finset.mem_sdiff] at hb_mem
      refine ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem.2, Finset.mem_compl.mpr hb_mem.2⟩,
        Subtype.ext ?_⟩
      have hpair : ({a, b} : Finset (Fin m)) ⊆ S.1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha_mem.1
        · exact (Finset.mem_singleton.mp hx) ▸ hb_mem.1
      have hcard_pair : ({a, b} : Finset (Fin m)).card = 2 :=
        Finset.card_pair fun hab ↦ hb_mem.2 (hab ▸ ha_mem.2)
      exact Finset.eq_of_subset_of_card_le hpair (by rw [S.2, hcard_pair])
  rw [hcard, Finset.card_product, Finset.card_compl, Fintype.card_fin, T.2]

/-- Lemma 3.2, Part (2): applying $\psi_{2,1}$ to the column
$\rho_{n,2}(\{T\})$ yields $(m - n) \sum_{\{z\} \subseteq T} \{z\} +
n \sum_{\{z'\} \not\subseteq T} \{z'\}$. -/
theorem lem_maps2_part2 (R : Type*) [CommRing R] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm1 : 2 * 1 ≤ m)
    (T : {T : Finset (Fin m) // T.card = n}) :
    twoRowInclusionHom R hm2 hm1
        (oneIntersectionHom R hn hm2
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : R)))) =
      (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.symm
        (((m - n : ℕ) : R) •
          (∑ z ∈ Finset.univ.filter (fun z : {S : Finset (Fin m) // S.card = 1} ↦ z.1 ⊆ T.1),
            MonoidAlgebra.single z (1 : R)) +
        (n : R) •
          (∑ z ∈ Finset.univ.filter (fun z : {S : Finset (Fin m) // S.card = 1} ↦ ¬ z.1 ⊆ T.1),
            MonoidAlgebra.single z (1 : R))) := by
  apply (twoRowPermutationModuleEquiv R m 1 hm1).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  change twoRowPermutationModuleEquiv R m 1 hm1
      (twoRowInclusionHom R hm2 hm1
        (oneIntersectionHom R hn hm2
          ((twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
            (MonoidAlgebra.single T (1 : R))))) = _
  rw [← subsetIntersectionHom_eq_twoRowInclusionHom R hm2 hm1,
    twoRowEquiv_subsetIntersectionHom, oneIntersectionHom_def,
    subsetIntersectionHom_apply_single, ← subsetInclusionLinearMap_def, map_sum]
  simp_rw [subsetInclusionLinearMap_single]
  apply MonoidAlgebra.coeff_injective
  ext z
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have hinner :
      ∀ S : {S : Finset (Fin m) // S.card = 2},
        (∑ z' ∈ Finset.univ.filter (fun z' : {S : Finset (Fin m) // S.card = 1} ↦ z'.1 ⊆ S.1),
          if z' = z then (1 : R) else 0) = if z.1 ⊆ S.1 then 1 else 0 := by
    intro S
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hinner]
  rw [Finset.sum_boole]
  have hrhs :
      (((m - n : ℕ) : R) •
        (∑ z' ∈ Finset.univ.filter (fun z' : {S : Finset (Fin m) // S.card = 1} ↦ z'.1 ⊆ T.1),
          MonoidAlgebra.single z' (1 : R)) +
      (n : R) •
        (∑ z' ∈ Finset.univ.filter (fun z' : {S : Finset (Fin m) // S.card = 1} ↦ ¬ z'.1 ⊆ T.1),
          MonoidAlgebra.single z' (1 : R))).coeff z =
      if z.1 ⊆ T.1 then ((m - n : ℕ) : R) else (n : R) := by
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
      smul_eq_mul]
    split_ifs <;> simp
  rw [hrhs]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp z.2
  have hsub_iff : z.1 ⊆ T.1 ↔ x ∈ T.1 := by rw [hx, Finset.singleton_subset_iff]
  have hmem_filt :
      (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
        (S.1 ∩ T.1).card = 1)).filter (fun S ↦ z.1 ⊆ S.1) =
      (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
        (S.1 ∩ T.1).card = 1)).filter (fun S ↦ x ∈ S.1) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, Finset.singleton_subset_iff]
  rw [hmem_filt]
  split_ifs with hz
  · have hxTc : x ∉ T.1ᶜ := by
      rw [Finset.mem_compl, not_not]
      exact hsub_iff.mp hz
    have hcompl_eq :
        (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
          (S.1 ∩ T.1).card = 1)).filter (fun S ↦ x ∈ S.1) =
        (Finset.univ.filter (fun S : {S : Finset (Fin m) // S.card = 2} ↦
          (S.1 ∩ T.1ᶜ).card = 1)).filter (fun S ↦ x ∈ S.1) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : (S.1 ∩ T.1).card + (S.1 ∩ T.1ᶜ).card = 2 := by
        rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff, S.2]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [hcompl_eq, card_twoSubsets_mem_and_card_inter_eq_one T.1ᶜ hxTc, Finset.card_compl,
      Fintype.card_fin, T.2]
  · have hxT : x ∉ T.1 := mt hsub_iff.mpr hz
    rw [card_twoSubsets_mem_and_card_inter_eq_one T.1 hxT, T.2]

/-- Corollary of Lemma 3.2: whenever `((m - 2 * n : ℕ) : R) = 0` (i.e., `m = 2 * n` in `R`),
the composite $\psi_{2,1} \circ \rho_{n,2}$ maps all of $M^{(m-n, n)}$ into the all-ones
subrepresentation `⟨𝟏⟩` of $M^{(m-1, 1)}$. -/
theorem twoRowInclusionHom_two_one_oneIntersectionHom_mem_allOnes_of_eq (R : Type*) [CommRing R]
    {m n : ℕ} (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm1 : 2 * 1 ≤ m)
    (hmn : ((m - 2 * n : ℕ) : R) = 0)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).V) :
    twoRowInclusionHom R hm2 hm1 (oneIntersectionHom R hn hm2 v) ∈ allOnesSubrep R hm1 := by
  have hcast : ((m - n : ℕ) : R) = (n : R) := by
    have hnat : m - n = (m - 2 * n) + n := by omega
    rw [hnat, Nat.cast_add, hmn, zero_add]
  induction v using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact (allOnesSubrep R hm1).toSubmodule.zero_mem
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (allOnesSubrep R hm1).toSubmodule.add_mem hx hy
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]
    refine (allOnesSubrep R hm1).toSubmodule.smul_mem r ?_
    set T := twoRowTabloidEquivFinset m n hn q
    have hq : MonoidAlgebra.single q (1 : R) =
        (twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
          (MonoidAlgebra.single T (1 : R)) := by
      change MonoidAlgebra.single q (1 : R) =
        (twoRowPermutationModuleEquiv R m n hn).symm (MonoidAlgebra.single T (1 : R))
      rw [twoRowPermutationModuleEquiv_symm_single, Equiv.symm_apply_apply]
    rw [hq, lem_maps2_part2 R hn hm2 hm1 T, hcast, ← smul_add,
      Finset.sum_filter_add_sum_filter_not, ← allOnesSubsetVec_def, map_smul,
      ← allOnesPermVec_def]
    exact (allOnesSubrep R hm1).toSubmodule.smul_mem (n : R)
      (allOnesPermVec_mem_allOnesSubrep R hm1)

/-- Corollary of Lemma 3.2: whenever `(m : R) = 0` and `(n : R) = 0`, the composite
$\psi_{2,1} \circ \rho_{n,2}$ vanishes identically. -/
theorem twoRowInclusionHom_two_one_oneIntersectionHom_eq_zero_of_dvd (R : Type*) [CommRing R]
    {m n : ℕ} (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hm1 : 2 * 1 ≤ m)
    (hm : (m : R) = 0) (hn0 : (n : R) = 0)
    (v : (permutationModule (R := R) (Nat.Partition.twoRow m n hn)).V) :
    twoRowInclusionHom R hm2 hm1 (oneIntersectionHom R hn hm2 v) = 0 := by
  have hcast : ((m - n : ℕ) : R) = 0 := by
    rw [Nat.cast_sub (by omega : n ≤ m), hm, hn0, sub_zero]
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single q r =>
    rw [← mul_one r, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul, map_smul]
    set T := twoRowTabloidEquivFinset m n hn q
    have hq : MonoidAlgebra.single q (1 : R) =
        (twoRowPermutationModuleEquiv R m n hn).toLinearEquiv.symm
          (MonoidAlgebra.single T (1 : R)) := by
      change MonoidAlgebra.single q (1 : R) =
        (twoRowPermutationModuleEquiv R m n hn).symm (MonoidAlgebra.single T (1 : R))
      rw [twoRowPermutationModuleEquiv_symm_single, Equiv.symm_apply_apply]
    rw [hq, lem_maps2_part2 R hn hm2 hm1 T, hcast, hn0, zero_smul, zero_smul, add_zero, map_zero,
      smul_zero]

end LemmaMaps2

/-! ### Alternating binomial coefficients for Lemma 5.1 -/

section PolytabloidCoeff

/-- The guarded alternating binomial coefficient
$\sum_{\ell} (-1)^{j-\ell} \binom{j}{\ell} \binom{n-j}{i-\ell} \binom{m-n-j}{k-i-j+\ell}$
governing the image of a $j$-polytabloid under $\psi_{k,j} \circ \tau_{n,k}^i$. -/
def polytabloidCoeff (m k n i j : ℕ) : ℤ :=
  ∑ ℓ ∈ (Finset.range (j + 1)).filter (fun ℓ ↦ ℓ ≤ i ∧ i + j ≤ k + ℓ),
    (-1 : ℤ) ^ (j - ℓ) *
      ((Nat.choose j ℓ * Nat.choose (n - j) (i - ℓ) *
        Nat.choose (m - n - j) (k + ℓ - (i + j)) : ℕ) : ℤ)

/-- Unfolding identity for `polytabloidCoeff`. -/
theorem polytabloidCoeff_def (m k n i j : ℕ) :
    polytabloidCoeff m k n i j =
      ∑ ℓ ∈ (Finset.range (j + 1)).filter (fun ℓ ↦ ℓ ≤ i ∧ i + j ≤ k + ℓ),
        (-1 : ℤ) ^ (j - ℓ) *
          ((Nat.choose j ℓ * Nat.choose (n - j) (i - ℓ) *
            Nat.choose (m - n - j) (k + ℓ - (i + j)) : ℕ) : ℤ) := by
  rfl

/-- Top-level specialization `j = k`: for `i ≤ k`,
`polytabloidCoeff m k n i k = (-1) ^ (k - i) * Nat.choose k i`. -/
theorem polytabloidCoeff_self (m k n i : ℕ) (hi : i ≤ k) :
    polytabloidCoeff m k n i k = (-1 : ℤ) ^ (k - i) * (Nat.choose k i : ℤ) := by
  rw [polytabloidCoeff_def]
  have hfilt : (Finset.range (k + 1)).filter (fun ℓ ↦ ℓ ≤ i ∧ i + k ≤ k + ℓ) = {i} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]
  have hsub : k + i - (i + k) = 0 := by omega
  rw [Nat.sub_self, hsub, Nat.choose_zero_right, Nat.choose_zero_right, mul_one, mul_one]

/-- Inclusion specialization `i = k`: for `j ≤ k`,
`polytabloidCoeff m k n k j = Nat.choose (n - j) (k - j)`. -/
theorem polytabloidCoeff_inclusion (m k n j : ℕ) (hj : j ≤ k) :
    polytabloidCoeff m k n k j = (Nat.choose (n - j) (k - j) : ℤ) := by
  rw [polytabloidCoeff_def]
  have hfilt : (Finset.range (j + 1)).filter (fun ℓ ↦ ℓ ≤ k ∧ k + j ≤ k + ℓ) = {j} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]
  rw [Nat.sub_self, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, one_mul,
    Nat.choose_zero_right, mul_one]

/-- Specialization `(k, i, j) = (2, 1, 0)`: `polytabloidCoeff m 2 n 1 0 = n * (m - n)`. -/
theorem polytabloidCoeff_two_one_zero {m n : ℕ} (hn : n ≤ m) :
    polytabloidCoeff m 2 n 1 0 = (n : ℤ) * ((m : ℤ) - (n : ℤ)) := by
  rw [polytabloidCoeff_def]
  have hfilt : (Finset.range 1).filter (fun ℓ ↦ ℓ ≤ 1 ∧ 1 + 0 ≤ 2 + ℓ) = {0} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_self, Nat.choose_one_right,
    Nat.add_zero, Nat.reduceSub, Nat.cast_mul, Nat.cast_sub hn]

/-- Specialization `(k, i, j) = (2, 1, 1)`: `polytabloidCoeff m 2 n 1 1 = m - 2 * n`. -/
theorem polytabloidCoeff_two_one_one {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n + 1 ≤ m) :
    polytabloidCoeff m 2 n 1 1 = (m : ℤ) - 2 * (n : ℤ) := by
  rw [polytabloidCoeff_def]
  have hfilt : (Finset.range 2).filter (fun ℓ ↦ ℓ ≤ 1 ∧ 1 + 1 ≤ 2 + ℓ) = {0, 1} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, one_mul, Nat.choose_one_right,
    Nat.add_zero, Nat.sub_self, mul_one, pow_zero, Nat.choose_self, Nat.reduceAdd,
    Nat.reduceSub, neg_one_mul]
  have h1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub hn1
  have h2 : ((m - n - 1 : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m - n), Nat.cast_sub (by omega : n ≤ m), Nat.cast_one]
  rw [h1, h2]
  ring

/-- Specialization `(k, i, j) = (2, 1, 2)`: `polytabloidCoeff m 2 n 1 2 = -2`. -/
theorem polytabloidCoeff_two_one_two (m n : ℕ) :
    polytabloidCoeff m 2 n 1 2 = -2 := by
  rw [polytabloidCoeff_self m 2 n 1 (by decide)]
  norm_num

end PolytabloidCoeff

end Papers.arxiv_2205_04660
