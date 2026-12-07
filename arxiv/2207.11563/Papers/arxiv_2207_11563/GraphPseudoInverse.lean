/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v2), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Papers.arxiv_2207_11563.BlockMoorePenrose

/-!
# Graph Integral Invertibility, Pseudo-Invertibility, and Bipartite Characterization

This module formalizes the graph-theoretic core of Section 3 of `arXiv:2207.11563v2`
(`paper-bw.tex`): integral invertibility, positive/negative integral
invertibility and Moore–Penrose pseudo-invertibility of finite simple graphs, involution and
connectedness of pseudo-inverse graphs, and the bipartite characterization of simultaneous
positive and negative pseudo-invertibility. All declarations are exported in
`namespace Papers.«arxiv-2207.11563».Graph`.

## Main declarations

* `IsIntegrallyInvertible`, `IsPosIntegrallyInvertible`, `IsNegIntegrallyInvertible`,
  `IsPosPseudoInvertible`, `IsNegPseudoInvertible` with determinant, integer-entry,
  `ℤ`-signature, and graph-isomorphism (`iso_*`) equivalences.
* `posInverseMatrix`, `negInverseMatrix`, `posPseudoInverseMatrix`, `negPseudoInverseMatrix` with
  `_def`, `@[simp, grind =]` entrywise evaluation, symmetry, involution, and isomorphism reindexing
  APIs.
* `pseudoInverseSupport`, `iso_pseudoInverseSupport`, and `connected_pseudoInverseSupport_iff`.
* `isPermOffDiagBlock_adjMatrix_of_isBipartite`, `isBipartite_of_isPermOffDiagBlock_adjMatrix`,
  `isPermOffDiagBlock_adjMatrix_iff_isBipartite`,
  `isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isBipartite`, and
  `isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible`.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563».Graph`:
* `\label{def-integerinv}` (`ll. 692–696`), `\label{def:inv}` (`ll. 701–704`),
  `\label{def:pseudoinv}` and involution/connectedness (`ll. 708–720`).
* `\label{theo-bipartite}` (`ll. 770–787`) and `\label{remark-offdiagonal}` (`ll. 342–359`).
-/

public section

namespace Papers.arxiv_2207_11563.Graph

open SimpleGraph
open scoped Matrix Papers.arxiv_2207_11563

/-! ### 1. Integral and Pseudo-Invertibility Definitions and Signed Inverse Matrices -/

section Helpers

private lemma map_cast_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
  ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp

private lemma map_cast_matrix_mul {V : Type*} [Fintype V] (A B : Matrix V V ℤ) :
    (A * B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_cast_matrix_one {V : Type*} [DecidableEq V] :
    (1 : Matrix V V ℤ).map (Int.castRingHom ℝ) = (1 : Matrix V V ℝ) := by
  ext i j; simp [Matrix.one_apply]

private lemma int_matrix_mul_eq_one_of_cast {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℤ)
    (h : A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1) : A * B = 1 := by
  have hm : (A * B).map (Int.castRingHom ℝ) = (1 : Matrix V V ℤ).map (Int.castRingHom ℝ) := by
    rw [map_cast_matrix_mul, h, map_cast_matrix_one]
  ext i j; exact Int.cast_injective (congrFun₂ hm i j)

private lemma submatrix_adjMatrix_equiv {V W R : Type*} [Zero R] [One R]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (H.adjMatrix R).submatrix e.toEquiv e.toEquiv = G.adjMatrix R := by
  ext i j; simp [adjMatrix_apply, e.map_rel_iff]

private lemma submatrix_inv_equiv {V W R : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommRing R] (M : Matrix W W R) (e : V ≃ W) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : (M.submatrix e e).det = M.det := Matrix.det_submatrix_equiv_self e M
  by_cases hu : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, Matrix.mul_nonsing_inv M hu]
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (hdet ▸ hu), Matrix.nonsing_inv_apply_not_isUnit _ hu]
    rfl

private lemma adjMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

end Helpers

section Definitions

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A finite simple graph `G` is *integrally invertible* if `G.adjMatrix ℤ` is a unit in
`Matrix V V ℤ`. -/
def IsIntegrallyInvertible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsUnit (G.adjMatrix ℤ)

/-- Definitional expansion of `IsIntegrallyInvertible`. -/
theorem isIntegrallyInvertible_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIntegrallyInvertible G ↔ IsUnit (G.adjMatrix ℤ) := Iff.rfl

/-- Characterization of `IsIntegrallyInvertible`. -/
@[grind =]
theorem isIntegrallyInvertible_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsIntegrallyInvertible G ↔ IsUnit (G.adjMatrix ℤ) := Iff.rfl

/-- `G` is integrally invertible if and only if `(G.adjMatrix ℤ).det` equals `1` or `-1`. -/
theorem isIntegrallyInvertible_iff_det_eq_one_or_neg_one (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsIntegrallyInvertible G ↔ (G.adjMatrix ℤ).det = 1 ∨ (G.adjMatrix ℤ).det = -1 := by
  rw [isIntegrallyInvertible_def, Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]

/-- `G` is integrally invertible if and only if `|(G.adjMatrix ℤ).det| = 1`. -/
theorem isIntegrallyInvertible_iff_abs_det_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIntegrallyInvertible G ↔ |(G.adjMatrix ℤ).det| = 1 := by
  rw [isIntegrallyInvertible_iff_det_eq_one_or_neg_one, abs_eq (zero_le_one : (0 : ℤ) ≤ 1)]

/-- If `G` is integrally invertible, then `G.adjMatrix ℝ` is a unit. -/
theorem IsIntegrallyInvertible.isUnit_adjMatrix_real {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsIntegrallyInvertible G) : IsUnit (G.adjMatrix ℝ) := by
  have hdet : IsUnit (G.adjMatrix ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isIntegrallyInvertible_def G).mp hG)
  refine ⟨⟨G.adjMatrix ℝ, (G.adjMatrix ℤ)⁻¹.map (Int.castRingHom ℝ), ?_, ?_⟩, rfl⟩
  · rw [← map_cast_adjMatrix G, ← map_cast_matrix_mul, Matrix.mul_nonsing_inv _ hdet,
      map_cast_matrix_one]
  · rw [← map_cast_adjMatrix G, ← map_cast_matrix_mul, Matrix.nonsing_inv_mul _ hdet,
      map_cast_matrix_one]

/-- If `G` is integrally invertible, casting `(G.adjMatrix ℤ)⁻¹` to `ℝ` equals `(G.adjMatrix ℝ)⁻¹`.
-/
theorem IsIntegrallyInvertible.map_cast_adjMatrix_inv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsIntegrallyInvertible G) :
    (G.adjMatrix ℤ)⁻¹.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ)⁻¹ := by
  have hdet : IsUnit (G.adjMatrix ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isIntegrallyInvertible_def G).mp hG)
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← map_cast_adjMatrix G, ← map_cast_matrix_mul, Matrix.mul_nonsing_inv _ hdet,
    map_cast_matrix_one]

/-- `G` is integrally invertible if and only if `G.adjMatrix ℝ` is a unit with all entries of
`(G.adjMatrix ℝ)⁻¹` in `ℤ`. -/
theorem isIntegrallyInvertible_iff_isUnit_real_and_int_inv (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsIntegrallyInvertible G ↔
      IsUnit (G.adjMatrix ℝ) ∧ ∀ i j, ∃ z : ℤ, (G.adjMatrix ℝ)⁻¹ i j = (z : ℝ) := by
  constructor
  · intro hG
    exact ⟨hG.isUnit_adjMatrix_real, fun i j ↦
      ⟨(G.adjMatrix ℤ)⁻¹ i j, by rw [← hG.map_cast_adjMatrix_inv]; rfl⟩⟩
  · rintro ⟨huR, hint⟩
    let B : Matrix V V ℤ := Matrix.of fun i j ↦ (hint i j).choose
    have hB : B.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ)⁻¹ := by
      ext i j; exact (hint i j).choose_spec.symm
    have hdetR : IsUnit (G.adjMatrix ℝ).det := (Matrix.isUnit_iff_isUnit_det _).mp huR
    have hL : G.adjMatrix ℤ * B = 1 := int_matrix_mul_eq_one_of_cast _ _ (by
      rw [map_cast_adjMatrix, hB, Matrix.mul_nonsing_inv _ hdetR])
    have hR : B * G.adjMatrix ℤ = 1 := int_matrix_mul_eq_one_of_cast _ _ (by
      rw [map_cast_adjMatrix, hB, Matrix.nonsing_inv_mul _ hdetR])
    exact (isIntegrallyInvertible_def G).mpr ⟨⟨G.adjMatrix ℤ, B, hL, hR⟩, rfl⟩

/-- Graph isomorphisms preserve integral invertibility. -/
theorem iso_isIntegrallyInvertible_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsIntegrallyInvertible G ↔ IsIntegrallyInvertible H := by
  rw [isIntegrallyInvertible_iff_det_eq_one_or_neg_one,
    isIntegrallyInvertible_iff_det_eq_one_or_neg_one, e.det_adjMatrix_eq ℤ]

/-- `G` is *positively pseudo-invertible* if `(G.adjMatrix ℝ).pinv` is signable to `≥ 0`. -/
def IsPosPseudoInvertible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  arxiv_2207_11563.IsPosPseudoInvertible (G.adjMatrix ℝ)

/-- Definitional expansion of `IsPosPseudoInvertible`. -/
theorem isPosPseudoInvertible_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPosPseudoInvertible G ↔ arxiv_2207_11563.IsPosPseudoInvertible (G.adjMatrix ℝ) := Iff.rfl

/-- Characterization of `IsPosPseudoInvertible`. -/
@[grind =]
theorem isPosPseudoInvertible_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsPosPseudoInvertible G ↔
      ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, 0 ≤ (Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s) i j := by
  rw [isPosPseudoInvertible_def, arxiv_2207_11563.isPosPseudoInvertible_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.isSymm_adjMatrix, h⟩⟩

/-- Graph isomorphisms preserve positive pseudo-invertibility. -/
theorem iso_isPosPseudoInvertible_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsPosPseudoInvertible G ↔ IsPosPseudoInvertible H := by
  rw [isPosPseudoInvertible_def, isPosPseudoInvertible_def, ← submatrix_adjMatrix_equiv e,
    arxiv_2207_11563.isPosPseudoInvertible_submatrix_equiv_iff e.toEquiv]

/-- `G` is *negatively pseudo-invertible* if `(G.adjMatrix ℝ).pinv` is signable to `≤ 0`. -/
def IsNegPseudoInvertible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  arxiv_2207_11563.IsNegPseudoInvertible (G.adjMatrix ℝ)

/-- Definitional expansion of `IsNegPseudoInvertible`. -/
theorem isNegPseudoInvertible_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNegPseudoInvertible G ↔ arxiv_2207_11563.IsNegPseudoInvertible (G.adjMatrix ℝ) := Iff.rfl

/-- Characterization of `IsNegPseudoInvertible`. -/
@[grind =]
theorem isNegPseudoInvertible_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsNegPseudoInvertible G ↔
      ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, (Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s) i j ≤ 0 := by
  rw [isNegPseudoInvertible_def, arxiv_2207_11563.isNegPseudoInvertible_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.isSymm_adjMatrix, h⟩⟩

/-- Graph isomorphisms preserve negative pseudo-invertibility. -/
theorem iso_isNegPseudoInvertible_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsNegPseudoInvertible G ↔ IsNegPseudoInvertible H := by
  rw [isNegPseudoInvertible_def, isNegPseudoInvertible_def, ← submatrix_adjMatrix_equiv e,
    arxiv_2207_11563.isNegPseudoInvertible_submatrix_equiv_iff e.toEquiv]

private lemma exists_real_sign_pinv_iff_int_sign_inv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hInt : IsIntegrallyInvertible G) (Pℝ : ℝ → Prop) (Pℤ : ℤ → Prop)
    (hP : ∀ z : ℤ, Pℝ (z : ℝ) ↔ Pℤ z) :
    (∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, Pℝ ((Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s) i j)) ↔
      (∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
        ∀ i j, Pℤ ((Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s) i j)) := by
  classical
  have hpinv : (G.adjMatrix ℝ).pinv = (G.adjMatrix ℤ)⁻¹.map (Int.castRingHom ℝ) := by
    rw [Matrix.IsUnit.pinv_eq_inv hInt.isUnit_adjMatrix_real, hInt.map_cast_adjMatrix_inv]
  constructor
  · rintro ⟨s, hs, hprop⟩
    let sZ : V → ℤ := fun v ↦ if s v = 1 then 1 else -1
    have hsZ_cast : ∀ v, (sZ v : ℝ) = s v := fun v ↦ by
      rcases hs v with hv | hv
      · simp [sZ, hv]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [sZ, hv, hne]
    refine ⟨sZ, fun v ↦ by dsimp [sZ]; split_ifs <;> simp, fun i j ↦ (hP _).mp ?_⟩
    have hR := hprop i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hpinv, Matrix.map_apply,
      Int.coe_castRingHom, ← hsZ_cast i, ← hsZ_cast j] at hR
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using hR
  · rintro ⟨sZ, hsZ, hprop⟩
    refine ⟨fun v ↦ (sZ v : ℝ), fun v ↦ by rcases hsZ v with hv | hv <;> simp [hv],
      fun i j ↦ ?_⟩
    have hR : (Matrix.diagonal (fun v ↦ (sZ v : ℝ)) * (G.adjMatrix ℝ).pinv *
          Matrix.diagonal (fun v ↦ (sZ v : ℝ))) i j =
          ((Matrix.diagonal sZ * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal sZ) i j : ℝ) := by
        simp [hpinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hR]; exact (hP _).mpr (hprop i j)

/-- A finite simple graph `G` is *positively integrally invertible* if it is integrally invertible
and its real adjacency matrix is positively pseudo-invertible. -/
def IsPosIntegrallyInvertible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsIntegrallyInvertible G ∧ arxiv_2207_11563.IsPosPseudoInvertible (G.adjMatrix ℝ)

/-- Definitional expansion of `IsPosIntegrallyInvertible`. -/
theorem isPosIntegrallyInvertible_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPosIntegrallyInvertible G ↔
      IsIntegrallyInvertible G ∧ arxiv_2207_11563.IsPosPseudoInvertible (G.adjMatrix ℝ) :=
  Iff.rfl

/-- Characterization of `IsPosIntegrallyInvertible`. -/
@[grind =]
theorem isPosIntegrallyInvertible_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsPosIntegrallyInvertible G ↔ IsIntegrallyInvertible G ∧ IsPosPseudoInvertible G := Iff.rfl

/-- `G` is positively integrally invertible if and only if `(G.adjMatrix ℤ).det = ±1` and
`(G.adjMatrix ℤ)⁻¹` is signable by a `±1` integer signature vector to an entrywise nonnegative
matrix. -/
theorem isPosIntegrallyInvertible_iff_det_and_exists_sign (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsPosIntegrallyInvertible G ↔
      ((G.adjMatrix ℤ).det = 1 ∨ (G.adjMatrix ℤ).det = -1) ∧
        ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
          ∀ i j, 0 ≤ (Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s) i j := by
  have hP : ∀ z : ℤ, (0 ≤ (z : ℝ)) ↔ 0 ≤ z := fun z ↦ by
    constructor <;> intro h <;> exact_mod_cast h
  rw [isPosIntegrallyInvertible_iff, isPosPseudoInvertible_iff]
  refine ⟨fun ⟨hInt, hs⟩ ↦ ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one G).mp hInt,
      (exists_real_sign_pinv_iff_int_sign_inv hInt _ _ hP).mp hs⟩,
    fun ⟨hdet, hs⟩ ↦ ?_⟩
  have hInt := (isIntegrallyInvertible_iff_det_eq_one_or_neg_one G).mpr hdet
  exact ⟨hInt, (exists_real_sign_pinv_iff_int_sign_inv hInt _ _ hP).mpr hs⟩

/-- Graph isomorphisms preserve positive integral invertibility. -/
theorem iso_isPosIntegrallyInvertible_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsPosIntegrallyInvertible G ↔ IsPosIntegrallyInvertible H :=
  and_congr (iso_isIntegrallyInvertible_iff e) (iso_isPosPseudoInvertible_iff e)

/-- A finite simple graph `G` is *negatively integrally invertible* if it is integrally invertible
and its real adjacency matrix is negatively pseudo-invertible. -/
def IsNegIntegrallyInvertible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsIntegrallyInvertible G ∧ arxiv_2207_11563.IsNegPseudoInvertible (G.adjMatrix ℝ)

/-- Definitional expansion of `IsNegIntegrallyInvertible`. -/
theorem isNegIntegrallyInvertible_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNegIntegrallyInvertible G ↔
      IsIntegrallyInvertible G ∧ arxiv_2207_11563.IsNegPseudoInvertible (G.adjMatrix ℝ) :=
  Iff.rfl

/-- Characterization of `IsNegIntegrallyInvertible`. -/
@[grind =]
theorem isNegIntegrallyInvertible_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsNegIntegrallyInvertible G ↔ IsIntegrallyInvertible G ∧ IsNegPseudoInvertible G := Iff.rfl

/-- `G` is negatively integrally invertible if and only if `(G.adjMatrix ℤ).det = ±1` and
`(G.adjMatrix ℤ)⁻¹` is signable by a `±1` integer signature vector to an entrywise nonpositive
matrix. -/
theorem isNegIntegrallyInvertible_iff_det_and_exists_sign (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNegIntegrallyInvertible G ↔
      ((G.adjMatrix ℤ).det = 1 ∨ (G.adjMatrix ℤ).det = -1) ∧
        ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧
          ∀ i j, (Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s) i j ≤ 0 := by
  have hP : ∀ z : ℤ, ((z : ℝ) ≤ 0) ↔ z ≤ 0 := fun z ↦ by
    constructor <;> intro h <;> exact_mod_cast h
  rw [isNegIntegrallyInvertible_iff, isNegPseudoInvertible_iff]
  refine ⟨fun ⟨hInt, hs⟩ ↦ ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one G).mp hInt,
      (exists_real_sign_pinv_iff_int_sign_inv hInt (· ≤ (0 : ℝ)) (· ≤ (0 : ℤ)) hP).mp hs⟩,
    fun ⟨hdet, hs⟩ ↦ ?_⟩
  have hInt := (isIntegrallyInvertible_iff_det_eq_one_or_neg_one G).mpr hdet
  exact ⟨hInt, (exists_real_sign_pinv_iff_int_sign_inv hInt (· ≤ (0 : ℝ)) (· ≤ (0 : ℤ)) hP).mpr
    hs⟩

/-- Graph isomorphisms preserve negative integral invertibility. -/
theorem iso_isNegIntegrallyInvertible_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsNegIntegrallyInvertible G ↔ IsNegIntegrallyInvertible H :=
  and_congr (iso_isIntegrallyInvertible_iff e) (iso_isNegPseudoInvertible_iff e)

/-- The integer positive inverse adjacency matrix `D * (G.adjMatrix ℤ)⁻¹ * D`. -/
noncomputable def posInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    Matrix V V ℤ := Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s

/-- Definitional expansion of `posInverseMatrix`. -/
theorem posInverseMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    posInverseMatrix G s = Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s := by
  rw [posInverseMatrix]

@[simp, grind =]
theorem posInverseMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) (i j : V) :
    posInverseMatrix G s i j = s i * (G.adjMatrix ℤ)⁻¹ i j * s j := by
  simp [posInverseMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `posInverseMatrix` is always symmetric. -/
theorem isSymm_posInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    (posInverseMatrix G s).IsSymm := by
  rw [Matrix.IsSymm, posInverseMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_nonsing_inv, G.transpose_adjMatrix,
    ← Matrix.mul_assoc]

/-- Reindexing `posInverseMatrix` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_posInverseMatrix_submatrix {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : W → ℤ) :
    (posInverseMatrix H s).submatrix e e = posInverseMatrix G (s ∘ e) := by
  ext i j
  have hsub : (H.adjMatrix ℤ)⁻¹.submatrix e.toEquiv e.toEquiv = (G.adjMatrix ℤ)⁻¹ := by
    rw [← submatrix_inv_equiv (H.adjMatrix ℤ) e.toEquiv, submatrix_adjMatrix_equiv e]
  have hij := congrFun₂ hsub i j
  dsimp only [Matrix.submatrix_apply, RelIso.coe_fn_toEquiv] at hij
  simp only [Matrix.submatrix_apply, posInverseMatrix_apply, Function.comp_apply, hij]

/-- The integer negative inverse adjacency matrix `-(D * (G.adjMatrix ℤ)⁻¹ * D)`. -/
noncomputable def negInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    Matrix V V ℤ := -(Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s)

/-- Definitional expansion of `negInverseMatrix`. -/
theorem negInverseMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    negInverseMatrix G s = -(Matrix.diagonal s * (G.adjMatrix ℤ)⁻¹ * Matrix.diagonal s) := by
  rw [negInverseMatrix]

@[simp, grind =]
theorem negInverseMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) (i j : V) :
    negInverseMatrix G s i j = -(s i * (G.adjMatrix ℤ)⁻¹ i j * s j) := by
  simp [negInverseMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `negInverseMatrix` equals `-posInverseMatrix G s`. -/
theorem negInverseMatrix_eq_neg_posInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → ℤ) : negInverseMatrix G s = -posInverseMatrix G s := by
  rw [negInverseMatrix_def, posInverseMatrix_def]

/-- `negInverseMatrix` is always symmetric. -/
theorem isSymm_negInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤ) :
    (negInverseMatrix G s).IsSymm := by
  simpa only [negInverseMatrix_eq_neg_posInverseMatrix, Matrix.isSymm_neg_iff] using
    isSymm_posInverseMatrix G s

/-- Reindexing `negInverseMatrix` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_negInverseMatrix_submatrix {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : W → ℤ) :
    (negInverseMatrix H s).submatrix e e = negInverseMatrix G (s ∘ e) := by
  ext i j; simpa only [Matrix.submatrix_apply, negInverseMatrix_apply, posInverseMatrix_apply]
    using congrArg Neg.neg (congrFun₂ (iso_posInverseMatrix_submatrix e s) i j)

/-- The weighted positive pseudo-inverse adjacency matrix `D * (G.adjMatrix ℝ).pinv * D`. -/
noncomputable def posPseudoInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    Matrix V V ℝ := Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s

/-- Definitional expansion of `posPseudoInverseMatrix`. -/
theorem posPseudoInverseMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    posPseudoInverseMatrix G s = Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s := by
  rw [posPseudoInverseMatrix]

@[simp, grind =]
theorem posPseudoInverseMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ)
    (i j : V) :
    posPseudoInverseMatrix G s i j = s i * (G.adjMatrix ℝ).pinv i j * s j := by
  simp [posPseudoInverseMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `posPseudoInverseMatrix` is always symmetric. -/
theorem isSymm_posPseudoInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    (posPseudoInverseMatrix G s).IsSymm := by
  rw [Matrix.IsSymm, posPseudoInverseMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, (arxiv_2207_11563.isSymm_pinv G.isSymm_adjMatrix).eq,
    ← Matrix.mul_assoc]

/-- Reindexing `posPseudoInverseMatrix` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_posPseudoInverseMatrix_submatrix {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : W → ℝ) :
    (posPseudoInverseMatrix H s).submatrix e e = posPseudoInverseMatrix G (s ∘ e) := by
  ext i j
  have hsub : (H.adjMatrix ℝ).pinv.submatrix e.toEquiv e.toEquiv = (G.adjMatrix ℝ).pinv := by
    rw [← arxiv_2207_11563.pinv_submatrix_equiv (H.adjMatrix ℝ) e.toEquiv e.toEquiv,
      submatrix_adjMatrix_equiv e]
  have hij := congrFun₂ hsub i j
  dsimp only [Matrix.submatrix_apply, RelIso.coe_fn_toEquiv] at hij
  simp only [Matrix.submatrix_apply, posPseudoInverseMatrix_apply, Function.comp_apply, hij]

/-- When `G.adjMatrix ℝ` is invertible, `posPseudoInverseMatrix G s` uses `(G.adjMatrix ℝ)⁻¹`. -/
theorem posPseudoInverseMatrix_eq_inv_of_isUnit (G : SimpleGraph V) [DecidableRel G.Adj]
    (hu : IsUnit (G.adjMatrix ℝ)) (s : V → ℝ) :
    posPseudoInverseMatrix G s = Matrix.diagonal s * (G.adjMatrix ℝ)⁻¹ * Matrix.diagonal s := by
  rw [posPseudoInverseMatrix_def, Matrix.IsUnit.pinv_eq_inv hu]

/-- When `G` is integrally invertible, casting `posInverseMatrix G s` to `ℝ` equals
`posPseudoInverseMatrix G (fun v ↦ (s v : ℝ))`. -/
theorem IsIntegrallyInvertible.map_cast_posInverseMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsIntegrallyInvertible G) (s : V → ℤ) :
    (posInverseMatrix G s).map (Int.castRingHom ℝ) =
      posPseudoInverseMatrix G (fun v ↦ (s v : ℝ)) := by
  ext i j
  have hij := congrFun₂ hG.map_cast_adjMatrix_inv i j
  simp only [Matrix.map_apply, posInverseMatrix_apply, posPseudoInverseMatrix_apply,
    Int.coe_castRingHom] at hij ⊢
  rw [Matrix.IsUnit.pinv_eq_inv hG.isUnit_adjMatrix_real]
  push_cast; rw [hij]

/-- The weighted negative pseudo-inverse adjacency matrix `-(D * (G.adjMatrix ℝ).pinv * D)`. -/
noncomputable def negPseudoInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    Matrix V V ℝ := -(Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s)

/-- Definitional expansion of `negPseudoInverseMatrix`. -/
theorem negPseudoInverseMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    negPseudoInverseMatrix G s =
      -(Matrix.diagonal s * (G.adjMatrix ℝ).pinv * Matrix.diagonal s) := by
  rw [negPseudoInverseMatrix]

@[simp, grind =]
theorem negPseudoInverseMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ)
    (i j : V) :
    negPseudoInverseMatrix G s i j = -(s i * (G.adjMatrix ℝ).pinv i j * s j) := by
  simp [negPseudoInverseMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `negPseudoInverseMatrix` equals `-posPseudoInverseMatrix G s`. -/
theorem negPseudoInverseMatrix_eq_neg_posPseudoInverseMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V → ℝ) :
    negPseudoInverseMatrix G s = -posPseudoInverseMatrix G s := by
  rw [negPseudoInverseMatrix_def, posPseudoInverseMatrix_def]

/-- `negPseudoInverseMatrix` is always symmetric. -/
theorem isSymm_negPseudoInverseMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℝ) :
    (negPseudoInverseMatrix G s).IsSymm := by
  simpa only [negPseudoInverseMatrix_eq_neg_posPseudoInverseMatrix, Matrix.isSymm_neg_iff] using
    isSymm_posPseudoInverseMatrix G s

/-- Reindexing `negPseudoInverseMatrix` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_negPseudoInverseMatrix_submatrix {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : W → ℝ) :
    (negPseudoInverseMatrix H s).submatrix e e = negPseudoInverseMatrix G (s ∘ e) := by
  ext i j
  simpa only [Matrix.submatrix_apply, negPseudoInverseMatrix_apply, posPseudoInverseMatrix_apply]
    using congrArg Neg.neg (congrFun₂ (iso_posPseudoInverseMatrix_submatrix e s) i j)

/-- When `G.adjMatrix ℝ` is invertible, `negPseudoInverseMatrix G s` coincides with
`-(Matrix.diagonal s * (G.adjMatrix ℝ)⁻¹ * Matrix.diagonal s)`. -/
theorem negPseudoInverseMatrix_eq_neg_inv_of_isUnit (G : SimpleGraph V) [DecidableRel G.Adj]
    (hu : IsUnit (G.adjMatrix ℝ)) (s : V → ℝ) :
    negPseudoInverseMatrix G s =
      -(Matrix.diagonal s * (G.adjMatrix ℝ)⁻¹ * Matrix.diagonal s) := by
  rw [negPseudoInverseMatrix_def, Matrix.IsUnit.pinv_eq_inv hu]

/-- When `G` is integrally invertible, casting `negInverseMatrix G s` to `ℝ` equals
`negPseudoInverseMatrix G (fun v ↦ (s v : ℝ))`. -/
theorem IsIntegrallyInvertible.map_cast_negInverseMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsIntegrallyInvertible G) (s : V → ℤ) :
    (negInverseMatrix G s).map (Int.castRingHom ℝ) =
      negPseudoInverseMatrix G (fun v ↦ (s v : ℝ)) := by
  ext i j
  have hij := congrFun₂ (hG.map_cast_posInverseMatrix s) i j
  simp only [Matrix.map_apply, negInverseMatrix_apply, negPseudoInverseMatrix_apply,
    posInverseMatrix_apply, posPseudoInverseMatrix_apply, Int.coe_castRingHom,
    Int.cast_neg] at hij ⊢
  exact congrArg Neg.neg hij

/-- Characterization of `IsPosPseudoInvertible G` via nonnegativity of
`posPseudoInverseMatrix G s`. -/
theorem isPosPseudoInvertible_iff_exists_posPseudoInverseMatrix_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsPosPseudoInvertible G ↔
      ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧ ∀ i j, 0 ≤ posPseudoInverseMatrix G s i j :=
  isPosPseudoInvertible_iff

/-- Characterization of `IsNegPseudoInvertible G` via nonnegativity of
`negPseudoInverseMatrix G s`. -/
theorem isNegPseudoInvertible_iff_exists_negPseudoInverseMatrix_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNegPseudoInvertible G ↔
      ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧ ∀ i j, 0 ≤ negPseudoInverseMatrix G s i j := by
  rw [isNegPseudoInvertible_iff]
  simp_rw [negPseudoInverseMatrix_def, Matrix.neg_apply, neg_nonneg]

/-- Characterization of `IsPosIntegrallyInvertible G` via `posInverseMatrix G s`. -/
theorem isPosIntegrallyInvertible_iff_det_and_exists_posInverseMatrix_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsPosIntegrallyInvertible G ↔
      ((G.adjMatrix ℤ).det = 1 ∨ (G.adjMatrix ℤ).det = -1) ∧
        ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ i j, 0 ≤ posInverseMatrix G s i j :=
  isPosIntegrallyInvertible_iff_det_and_exists_sign G

/-- Characterization of `IsNegIntegrallyInvertible G` via nonnegativity of
`negInverseMatrix G s`. -/
theorem isNegIntegrallyInvertible_iff_det_and_exists_negInverseMatrix_nonneg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNegIntegrallyInvertible G ↔
      ((G.adjMatrix ℤ).det = 1 ∨ (G.adjMatrix ℤ).det = -1) ∧
        ∃ s : V → ℤ, (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ i j, 0 ≤ negInverseMatrix G s i j := by
  rw [isNegIntegrallyInvertible_iff_det_and_exists_sign]
  simp_rw [negInverseMatrix_def, Matrix.neg_apply, neg_nonneg]

end Definitions

/-! ### 2. Involution Properties and Connectedness of the Pseudo-Inverse Graph -/

section InvolutionAndConnectedness

section Involution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any `±1` signature vector `s`, the Moore–Penrose pseudoinverse of
`posPseudoInverseMatrix G s` is `Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s`. -/
theorem posPseudoInverseMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ}
    (hs : Discrepancy.IsSignVector s) :
    (posPseudoInverseMatrix G s).pinv = Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s := by
  rw [posPseudoInverseMatrix_def, arxiv_2207_11563.pinv_diagonal_sign_conj _ hs,
    Matrix.pinv_pinv]

/-- For any `±1` signature vector `s`, the Moore–Penrose pseudoinverse of
`negPseudoInverseMatrix G s` is `-(Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s)`. -/
theorem negPseudoInverseMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ}
    (hs : Discrepancy.IsSignVector s) :
    (negPseudoInverseMatrix G s).pinv =
      -(Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s) := by
  rw [negPseudoInverseMatrix_def, arxiv_2207_11563.pinv_neg,
    arxiv_2207_11563.pinv_diagonal_sign_conj _ hs, Matrix.pinv_pinv]

/-- **Positive pseudo-inverse involution**: `posPseudoInverseMatrix G s` is positively
pseudo-invertible and conjugating its pseudoinverse by `diagonal s` recovers `G.adjMatrix ℝ`. -/
theorem posPseudoInverseMatrix_involution (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ}
    (hs : Discrepancy.IsSignVector s) :
    arxiv_2207_11563.IsPosPseudoInvertible (posPseudoInverseMatrix G s) ∧
      Matrix.diagonal s * (posPseudoInverseMatrix G s).pinv * Matrix.diagonal s =
        G.adjMatrix ℝ :=
  arxiv_2207_11563.involution_of_nonneg_pos_pseudoInvertible
    G.isSymm_adjMatrix (adjMatrix_nonneg G) hs

/-- **Negative pseudo-inverse involution**: `negPseudoInverseMatrix G s` is negatively
pseudo-invertible and negating the `diagonal s`-conjugation of its pseudoinverse recovers
`G.adjMatrix ℝ`. -/
theorem negPseudoInverseMatrix_involution (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ}
    (hs : Discrepancy.IsSignVector s) :
    arxiv_2207_11563.IsNegPseudoInvertible (negPseudoInverseMatrix G s) ∧
      -(Matrix.diagonal s * (negPseudoInverseMatrix G s).pinv * Matrix.diagonal s) =
        G.adjMatrix ℝ :=
  arxiv_2207_11563.involution_of_nonneg_neg_pseudoInvertible
    G.isSymm_adjMatrix (adjMatrix_nonneg G) hs

/-- **Integral inverse involution**: when `G` is integrally invertible and `s : V → ℤ` has `±1`
entries, `posInverseMatrix G s` and `negInverseMatrix G s` are units whose signed inverses recover
`G.adjMatrix ℤ`. -/
theorem IsIntegrallyInvertible.pos_and_neg_inverseMatrix_involution {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsIntegrallyInvertible G) {s : V → ℤ}
    (hs : ∀ v, s v = 1 ∨ s v = -1) :
    (IsUnit (posInverseMatrix G s) ∧
        Matrix.diagonal s * (posInverseMatrix G s)⁻¹ * Matrix.diagonal s = G.adjMatrix ℤ) ∧
      (IsUnit (negInverseMatrix G s) ∧
        -(Matrix.diagonal s * (negInverseMatrix G s)⁻¹ * Matrix.diagonal s) = G.adjMatrix ℤ) := by
  set D : Matrix V V ℤ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; rcases hs i with h | h <;> simp [h]
  have hdetA : IsUnit (G.adjMatrix ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isIntegrallyInvertible_def G).mp hG)
  have hL : (D * (G.adjMatrix ℤ)⁻¹ * D) * (D * G.adjMatrix ℤ * D) = 1 := by
    calc (D * (G.adjMatrix ℤ)⁻¹ * D) * (D * G.adjMatrix ℤ * D)
        = D * (G.adjMatrix ℤ)⁻¹ * (D * D) * G.adjMatrix ℤ * D := by simp only [Matrix.mul_assoc]
      _ = D * ((G.adjMatrix ℤ)⁻¹ * G.adjMatrix ℤ) * D := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdetA, Matrix.mul_one, hDD]
  have hR : (D * G.adjMatrix ℤ * D) * (D * (G.adjMatrix ℤ)⁻¹ * D) = 1 := by
    calc (D * G.adjMatrix ℤ * D) * (D * (G.adjMatrix ℤ)⁻¹ * D)
        = D * G.adjMatrix ℤ * (D * D) * (G.adjMatrix ℤ)⁻¹ * D := by simp only [Matrix.mul_assoc]
      _ = D * (G.adjMatrix ℤ * (G.adjMatrix ℤ)⁻¹) * D := by
          rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.mul_one, hDD]
  have hconj : D * (D * G.adjMatrix ℤ * D) * D = G.adjMatrix ℤ := by
    calc D * (D * G.adjMatrix ℤ * D) * D
        = (D * D) * G.adjMatrix ℤ * (D * D) := by simp only [Matrix.mul_assoc]
      _ = G.adjMatrix ℤ := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
  have hneg_L : (-(D * (G.adjMatrix ℤ)⁻¹ * D)) * (-(D * G.adjMatrix ℤ * D)) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hL]
  have hneg_R : (-(D * G.adjMatrix ℤ * D)) * (-(D * (G.adjMatrix ℤ)⁻¹ * D)) = 1 := by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hR]
  refine ⟨⟨⟨⟨posInverseMatrix G s, D * G.adjMatrix ℤ * D, hL, hR⟩, rfl⟩, ?_⟩,
    ⟨⟨⟨negInverseMatrix G s, -(D * G.adjMatrix ℤ * D),
      by rw [negInverseMatrix_def]; exact hneg_L,
      by rw [negInverseMatrix_def]; exact hneg_R⟩, rfl⟩, ?_⟩⟩
  · rwa [Matrix.inv_eq_right_inv (by rw [posInverseMatrix_def]; exact hL)]
  · rw [Matrix.inv_eq_right_inv (by rw [negInverseMatrix_def]; exact hneg_L),
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, hconj]

end Involution

section SupportAndConnectedness

private lemma exists_adj_across_cut_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) hadj q, hu, hv => by
      by_cases hw : w ∈ S
      · exact exists_adj_across_cut_of_walk q hw hv
      · exact ⟨u, hu, w, hw, hadj⟩

private lemma exists_cut_of_not_connected {V : Type*} {G : SimpleGraph V} [Nonempty V] (v₀ : V)
    (hnot : ¬ G.Connected) : ∃ v₁ : V, ¬ G.Reachable v₀ v₁ := by
  by_contra hall; push Not at hall
  exact hnot ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The *pseudo-inverse support graph* `pseudoInverseSupport G : SimpleGraph V` has an edge
between `u ≠ v` if and only if `(G.adjMatrix ℝ).pinv u v ≠ 0`. -/
noncomputable def pseudoInverseSupport (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.adjMatrix ℝ).pinv u v ≠ 0
  symm.symm _ _ h :=
    ⟨h.1.symm, by simpa only [(arxiv_2207_11563.isSymm_pinv G.isSymm_adjMatrix).apply] using h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `pseudoInverseSupport`. -/
theorem pseudoInverseSupport_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (pseudoInverseSupport G).Adj u v ↔ u ≠ v ∧ (G.adjMatrix ℝ).pinv u v ≠ 0 := Iff.rfl

/-- Characterization of adjacency in `pseudoInverseSupport`. -/
@[simp, grind =]
theorem pseudoInverseSupport_adj (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (pseudoInverseSupport G).Adj u v ↔ u ≠ v ∧ (G.adjMatrix ℝ).pinv u v ≠ 0 := Iff.rfl

/-- An edge in `pseudoInverseSupport G` corresponds to a nonzero off-diagonal entry in
`posPseudoInverseMatrix G s` for any `±1` sign vector `s`. -/
theorem pseudoInverseSupport_adj_iff_posPseudoInverseMatrix_ne_zero [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ} (hs : Discrepancy.IsSignVector s)
    (u v : V) :
    (pseudoInverseSupport G).Adj u v ↔ u ≠ v ∧ posPseudoInverseMatrix G s u v ≠ 0 := by
  have hsu : s u ≠ 0 := fun h ↦ by have h1 := hs.abs_eq_one u; simp [h] at h1
  have hsv : s v ≠ 0 := fun h ↦ by have h1 := hs.abs_eq_one v; simp [h] at h1
  simp [pseudoInverseSupport_adj, posPseudoInverseMatrix_apply, hsu, hsv]

/-- An edge in `pseudoInverseSupport G` corresponds to a nonzero off-diagonal entry in
`negPseudoInverseMatrix G s` for any `±1` sign vector `s`. -/
theorem pseudoInverseSupport_adj_iff_negPseudoInverseMatrix_ne_zero [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → ℝ} (hs : Discrepancy.IsSignVector s)
    (u v : V) :
    (pseudoInverseSupport G).Adj u v ↔ u ≠ v ∧ negPseudoInverseMatrix G s u v ≠ 0 := by
  rw [pseudoInverseSupport_adj_iff_posPseudoInverseMatrix_ne_zero G hs]; simp

/-- A graph isomorphism `e : G ≃g H` induces `pseudoInverseSupport G ≃g pseudoInverseSupport H`. -/
noncomputable def iso_pseudoInverseSupport {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    pseudoInverseSupport G ≃g pseudoInverseSupport H where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    have hsub : (H.adjMatrix ℝ).pinv.submatrix e.toEquiv e.toEquiv = (G.adjMatrix ℝ).pinv := by
      rw [← arxiv_2207_11563.pinv_submatrix_equiv (H.adjMatrix ℝ) e.toEquiv e.toEquiv,
        submatrix_adjMatrix_equiv e]
    have huv := congrFun₂ hsub u v
    dsimp only [Matrix.submatrix_apply, RelIso.coe_fn_toEquiv] at huv
    simp [pseudoInverseSupport_adj, e.injective.eq_iff, huv]

@[simp, grind =]
theorem iso_pseudoInverseSupport_apply {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    iso_pseudoInverseSupport e v = e v := by
  rw [iso_pseudoInverseSupport]; rfl

@[simp, grind =]
theorem iso_pseudoInverseSupport_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : W) :
    (iso_pseudoInverseSupport e).symm w = e.symm w := by
  rw [iso_pseudoInverseSupport]; rfl

private lemma pinv_eq_zero_of_forall_eq_zero_cut {M : Matrix V V ℝ} (S : Set V)
    (hcut₁ : ∀ u ∈ S, ∀ v ∉ S, M u v = 0) (hcut₂ : ∀ v ∉ S, ∀ u ∈ S, M v u = 0) :
    ∀ u ∈ S, ∀ v ∉ S, M.pinv u v = 0 := by
  classical
  let e : {u : V // u ∈ S} ⊕ {v : V // v ∉ S} ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := fun x ↦ by
        rcases x with ⟨u, hu⟩ | ⟨v, hv⟩
        · simp [hu]
        · simp [hv]
      right_inv := fun x ↦ by by_cases hx : x ∈ S <;> simp [hx] }
  let A : Matrix {u : V // u ∈ S} {u : V // u ∈ S} ℝ := Matrix.of fun i j ↦ M i.1 j.1
  let B : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ := Matrix.of fun i j ↦ M i.1 j.1
  have hblk : M.submatrix e e = Matrix.fromBlocks A 0 0 B := by
    ext i j
    rcases i with ⟨u, hu⟩ | ⟨v, hv⟩ <;> rcases j with ⟨u', hu'⟩ | ⟨v', hv'⟩
    · rfl
    · exact hcut₁ u hu v' hv'
    · exact hcut₂ v hv u' hu'
    · rfl
  have hpinv : M.pinv.submatrix e e = Matrix.fromBlocks A.pinv 0 0 B.pinv := by
    rw [← arxiv_2207_11563.pinv_submatrix_equiv, hblk,
      arxiv_2207_11563.pinv_fromBlocks_diag]
  intro u hu v hv
  simpa [e] using congrFun₂ hpinv (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨v, hv⟩)

/-- **Connectedness of the pseudo-inverse graph**: for any finite simple graph `G`,
`(pseudoInverseSupport G).Connected ↔ G.Connected`. -/
theorem connected_pseudoInverseSupport_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (pseudoInverseSupport G).Connected ↔ G.Connected := by
  constructor
  · intro hP; by_contra hnot
    have : Nonempty V := hP.nonempty
    let v₀ : V := Classical.arbitrary V
    obtain ⟨v₁, hv₁⟩ := exists_cut_of_not_connected v₀ hnot
    let S : Set V := {v : V | G.Reachable v₀ v}
    have hcut₁ : ∀ u ∈ S, ∀ v ∉ S, G.adjMatrix ℝ u v = 0 := fun u hu v hv ↦ by
      have hn : ¬ G.Adj u v := fun hadj ↦ hv (hu.trans hadj.reachable)
      simp [adjMatrix_apply, hn]
    have hpinv := pinv_eq_zero_of_forall_eq_zero_cut S hcut₁ fun v hv u hu ↦ by
      rw [(G.isSymm_adjMatrix : (G.adjMatrix ℝ).IsSymm).apply]; exact hcut₁ u hu v hv
    obtain ⟨w⟩ := hP v₀ v₁
    obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_across_cut_of_walk w
      (show v₀ ∈ S from Reachable.refl v₀) (show v₁ ∉ S from hv₁)
    exact ((pseudoInverseSupport_adj G a b).mp hab).2 (hpinv a ha b hb)
  · intro hG; by_contra hnot
    have : Nonempty V := hG.nonempty
    let v₀ : V := Classical.arbitrary V
    obtain ⟨v₁, hv₁⟩ := exists_cut_of_not_connected v₀ hnot
    let S : Set V := {v : V | (pseudoInverseSupport G).Reachable v₀ v}
    have hcut₁ : ∀ u ∈ S, ∀ v ∉ S, (G.adjMatrix ℝ).pinv u v = 0 := fun u hu v hv ↦ by
      by_contra hnz
      exact hv (hu.trans ((pseudoInverseSupport_adj G u v).mpr
        ⟨fun heq ↦ hv (heq ▸ hu), hnz⟩).reachable)
    have hA := pinv_eq_zero_of_forall_eq_zero_cut S hcut₁ fun v hv u hu ↦ by
      rw [(arxiv_2207_11563.isSymm_pinv G.isSymm_adjMatrix).apply]; exact hcut₁ u hu v hv
    rw [Matrix.pinv_pinv] at hA
    obtain ⟨w⟩ := hG v₀ v₁
    obtain ⟨a, ha, b, hb, hab⟩ := exists_adj_across_cut_of_walk w
      (show v₀ ∈ S from Reachable.refl v₀) (show v₁ ∉ S from hv₁)
    have h0 := hA a ha b hb; simp [adjMatrix_apply, hab] at h0

end SupportAndConnectedness

end InvolutionAndConnectedness

/-! ### 3. Bipartite Characterization of Simultaneous Pseudo-Invertibility -/

section BipartiteCharacterization

/-- If `G` is bipartite on a finite vertex type, then `G.adjMatrix ℝ` is permutationally similar
to an off-diagonal block matrix `fromBlocks 0 K Kᵀ 0`. -/
theorem isPermOffDiagBlock_adjMatrix_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    arxiv_2207_11563.IsPermOffDiagBlock (G.adjMatrix ℝ) := by
  classical
  obtain ⟨c⟩ := hG
  let e : {v : V // c v = 0} ⊕ {v : V // c v = 1} ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if hv : c v = 0 then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, Fin.ext (by have := (c v).isLt; omega)⟩
      left_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · have hne : c v ≠ 0 := by omega
          simp [hne]
      right_inv := fun v ↦ by by_cases hv : c v = 0 <;> simp [hv] }
  let K : Matrix {v : V // c v = 0} {v : V // c v = 1} ℝ :=
    Matrix.of fun i j ↦ G.adjMatrix ℝ i.1 j.1
  refine arxiv_2207_11563.isPermOffDiagBlock_of_submatrix_equiv e K ?_
  ext i j
  rcases i with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases j with ⟨v, hv⟩ | ⟨v, hv⟩
  · have hn : ¬ G.Adj u v := fun hadj ↦ c.valid hadj (hu.trans hv.symm)
    simp [e, adjMatrix_apply, hn]
  · rfl
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, K,
      Matrix.of_apply]
    change G.adjMatrix ℝ u v = G.adjMatrix ℝ v u
    exact ((G.isSymm_adjMatrix : (G.adjMatrix ℝ).IsSymm).apply u v).symm
  · have hn : ¬ G.Adj u v := fun hadj ↦ c.valid hadj (hu.trans hv.symm)
    simp [e, adjMatrix_apply, hn]

/-- If `G.adjMatrix ℝ` is permutationally similar to an off-diagonal block matrix, then `G` is
bipartite. -/
theorem isBipartite_of_isPermOffDiagBlock_adjMatrix {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hoff : arxiv_2207_11563.IsPermOffDiagBlock (G.adjMatrix ℝ)) :
    G.IsBipartite := by
  obtain ⟨n₁, n₂, e, K, he⟩ := arxiv_2207_11563.isPermOffDiagBlock_iff.mp hoff
  refine ⟨Coloring.mk (fun v ↦ match e.symm v with | .inl _ => 0 | .inr _ => 1) ?_⟩
  intro u v huv heq
  have hsub : ((G.adjMatrix ℝ).submatrix e e) (e.symm u) (e.symm v) = 1 := by
    simp [Matrix.submatrix_apply, adjMatrix_apply, huv]
  rw [he] at hsub
  cases hu : e.symm u <;> cases hv : e.symm v <;> rw [hu, hv] at heq hsub <;> simp at heq hsub

/-- `G.adjMatrix ℝ` is permutationally similar to an off-diagonal block matrix if and only if
`G` is bipartite. -/
theorem isPermOffDiagBlock_adjMatrix_iff_isBipartite {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    arxiv_2207_11563.IsPermOffDiagBlock (G.adjMatrix ℝ) ↔ G.IsBipartite :=
  ⟨isBipartite_of_isPermOffDiagBlock_adjMatrix, isPermOffDiagBlock_adjMatrix_of_isBipartite⟩

/-- **Bipartite characterization, part i**: for any bipartite finite simple graph `G` (not
necessarily connected), `IsPosPseudoInvertible G ↔ IsNegPseudoInvertible G`. -/
theorem isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    IsPosPseudoInvertible G ↔ IsNegPseudoInvertible G := by
  rw [isPosPseudoInvertible_def, isNegPseudoInvertible_def]
  exact arxiv_2207_11563.isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isPermOffDiagBlock
    (isPermOffDiagBlock_adjMatrix_of_isBipartite hG)

/-- **Bipartite characterization, part ii**: any finite simple graph `G` (not necessarily
connected) that is both positively and negatively pseudo-invertible is bipartite. -/
theorem isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hpos : IsPosPseudoInvertible G)
    (hneg : IsNegPseudoInvertible G) :
    G.IsBipartite :=
  isBipartite_of_isPermOffDiagBlock_adjMatrix
    (arxiv_2207_11563.isPermOffDiagBlock_of_pos_of_neg hpos hneg)

end BipartiteCharacterization

end Papers.arxiv_2207_11563.Graph
