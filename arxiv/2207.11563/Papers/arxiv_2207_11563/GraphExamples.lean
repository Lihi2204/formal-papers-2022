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
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2207_11563.GraphPseudoInverse

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments

/-!
# Concrete Graph Examples, Star Pseudoinverses, and Spectral Symmetry

This module formalizes the concrete graph families, counterexamples, and spectral symmetry
characterization from Section 3 of `arXiv:2207.11563v2`
(`paper-bw.tex`), complementing
`Papers.«arxiv-2207.11563».GraphPseudoInverse`. All declarations are exported in
`namespace Papers.«arxiv-2207.11563».Graph`.

## Main declarations

* Path graph `pathGraph 5` counterexample (`\label{remark-offdiagonal}`, `\label{remark3}`):
  `pathGraphFiveOffDiagEquiv`, `pathGraphFiveBlockK`, `connected_pathGraph_five`,
  `isBipartite_pathGraph_five`, `spectrumMultiset_pathGraph_five`,
  `spectrumMultiset_map_neg_pathGraph_five`, `adjMatrix_pathGraph_five_submatrix_offDiag`,
  `isPermOffDiagBlock_adjMatrix_pathGraph_five`, `pinv_adjMatrix_pathGraph_five_entries`,
  `not_isPosPseudoInvertible_pathGraph_five`, `not_isNegPseudoInvertible_pathGraph_five`.
* Star graphs `starGraph (0 : Fin (n + 1))` (`\label{stargraph}`):
  `pinv_adjMatrix_starGraph`, `isPosPseudoInvertible_starGraph`,
  `isNegPseudoInvertible_starGraph`, `spectrumMultiset_starGraph`.
* Godsil–Royle spectral symmetry characterization (Remark after `\label{stargraph}`):
  `isBipartite_iff_spectrumMultiset_map_neg_eq`,
  `isBipartite_iff_forall_eigenvalueMultiplicity_neg`,
  `isBipartite_iff_forall_adjEigenvalues_rev`.
* Sharpness and integral invertibility witnesses:
  `not_isBipartite_completeGraph_fin_three_sum_witness`,
  `spectrumMultiset_completeGraph_fin_three_sum_witness`,
  `mem_spectrumMultiset_neg_iff_completeGraph_fin_three_sum_witness`,
  `spectrumMultiset_map_neg_ne_completeGraph_fin_three_sum_witness`,
  `isPos_and_isNeg_integrallyInvertible_pathGraph_four`,
  `not_isPosPseudoInvertible_completeGraph_fin_three`,
  `not_isNegPseudoInvertible_completeGraph_fin_three`.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563».Graph`:
* `\label{remark-offdiagonal}` (`ll. 342–359`) and `\label{remark3}` (`ll. 791–796`):
  `pathGraphFiveOffDiagEquiv` through `not_isNegPseudoInvertible_pathGraph_five`, plus
  `not_isPosPseudoInvertible_completeGraph_fin_three` and
  `not_isNegPseudoInvertible_completeGraph_fin_three`.
* `\label{stargraph}` (`ll. 813–816`): `pinv_adjMatrix_starGraph`,
  `isPosPseudoInvertible_starGraph`, `isNegPseudoInvertible_starGraph`,
  `spectrumMultiset_starGraph`.
* Godsil–Royle remark (`ll. 819–821`): `isBipartite_iff_spectrumMultiset_map_neg_eq`,
  `isBipartite_iff_forall_eigenvalueMultiplicity_neg`,
  `isBipartite_iff_forall_adjEigenvalues_rev`, and the `K₃ ⊕g (P₂ ⊕g S₅)` witness.
* Table 1 (`ll. 722–766`): `isPos_and_isNeg_integrallyInvertible_pathGraph_four`.
-/

public section

namespace Papers.arxiv_2207_11563.Graph

open SimpleGraph
open scoped Matrix Polynomial Papers.arxiv_2207_11563

/-! ### 1. Counterexample `pathGraph 5`: Bipartite with Symmetric Spectrum, Non-Signable -/

section PathGraphFiveWitness

/-- Bipartition equivalence `Fin 2 ⊕ Fin 3 ≃ Fin 5` separating `{1, 3}` from `{0, 2, 4}` in
`pathGraph 5`. -/
def pathGraphFiveOffDiagEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun
    | .inl 0 => 1 | .inl 1 => 3 | .inr 0 => 0 | .inr 1 => 2 | .inr 2 => 4
  invFun
    | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1 | 3 => .inl 1 | 4 => .inr 2
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- The `2 × 3` off-diagonal adjacency block `K = [[1, 1, 0], [0, 1, 1]]` of `pathGraph 5`. -/
def pathGraphFiveBlockK : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 + 1 = j.1 then 1 else 0

private noncomputable def pathGraphFiveBlockKPinv : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 / 3 | 0, 1 => -(1 / 3) | 1, 0 => 1 / 3
    | 1, 1 => 1 / 3 | 2, 0 => -(1 / 3) | 2, 1 => 2 / 3

private lemma pathGraphFiveBlockK_pinv :
    pathGraphFiveBlockK.pinv = pathGraphFiveBlockKPinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pathGraphFiveBlockK, pathGraphFiveBlockKPinv, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pathGraphFiveBlockK, pathGraphFiveBlockKPinv, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [pathGraphFiveBlockK, pathGraphFiveBlockKPinv, Matrix.mul_apply,
        Fin.sum_univ_three]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [pathGraphFiveBlockK, pathGraphFiveBlockKPinv, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num

/-- `pathGraph 5` is connected. -/
theorem connected_pathGraph_five : (pathGraph 5).Connected :=
  connected_pathGraph.mpr (by decide)

/-- `pathGraph 5` is bipartite. -/
theorem isBipartite_pathGraph_five : (pathGraph 5).IsBipartite := by
  refine ⟨Coloring.mk (fun i : Fin 5 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at huv ⊢

/-- The adjacency spectrum multiset of `pathGraph 5` is `{√3, 1, 0, -1, -√3}`. -/
theorem spectrumMultiset_pathGraph_five :
    (pathGraph 5).spectrumMultiset = {Real.sqrt 3, 1, 0, -1, -Real.sqrt 3} := by
  have hq3 : (pathGraph 3).signedAdjCharpoly ℝ = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
    rw [signedAdjCharpoly_pathGraph_add_two ℝ 1, signedAdjCharpoly_pathGraph_two,
      signedAdjCharpoly_pathGraph_one]; ring
  have hq4 : (pathGraph 4).signedAdjCharpoly ℝ =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
    rw [signedAdjCharpoly_pathGraph_add_two ℝ 2, hq3, signedAdjCharpoly_pathGraph_two]; ring
  have hq5 : (pathGraph 5).signedAdjCharpoly ℝ =
      -Polynomial.X ^ 5 + 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [signedAdjCharpoly_pathGraph_add_two ℝ 3, hq4, hq3]; ring
  have hchar : ((pathGraph 5).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 3)) *
        ((Polynomial.X - Polynomial.C (1 : ℝ)) *
          ((Polynomial.X - Polynomial.C (0 : ℝ)) *
            ((Polynomial.X - Polynomial.C (-1 : ℝ)) *
              (Polynomial.X - Polynomial.C (-Real.sqrt 3))))) := by
    rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin, hq5]
    have hfac : (Polynomial.X - Polynomial.C (Real.sqrt 3)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 3)) = Polynomial.X ^ 2 - 3 := by
      have hC3 : Polynomial.C (Real.sqrt 3) * Polynomial.C (Real.sqrt 3) = 3 := by
        rw [← Polynomial.C_mul, Real.mul_self_sqrt (by norm_num)]; simp only [map_ofNat]
      calc (Polynomial.X - Polynomial.C (Real.sqrt 3)) *
            (Polynomial.X - Polynomial.C (-Real.sqrt 3))
          = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 3) * Polynomial.C (Real.sqrt 3) := by
            simp only [map_neg]; ring
        _ = Polynomial.X ^ 2 - 3 := by rw [hC3]
    calc (-1 : ℝ[X]) ^ 5 * (-Polynomial.X ^ 5 + 4 * Polynomial.X ^ 3 - 3 * Polynomial.X)
        = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X ^ 2 - 3) := by ring
      _ = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) *
            ((Polynomial.X - Polynomial.C (Real.sqrt 3)) *
              (Polynomial.X - Polynomial.C (-Real.sqrt 3))) := by rw [hfac]
      _ = _ := by simp only [map_one, map_zero, map_neg]; ring
  rw [spectrumMultiset_def, hchar]
  have hn : ∀ a : ℝ, Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (hn _) (mul_ne_zero (hn _) (mul_ne_zero (hn _)
    (mul_ne_zero (hn _) (hn _))))),
    Polynomial.roots_mul (mul_ne_zero (hn _) (mul_ne_zero (hn _) (mul_ne_zero (hn _) (hn _)))),
    Polynomial.roots_mul (mul_ne_zero (hn _) (mul_ne_zero (hn _) (hn _))),
    Polynomial.roots_mul (mul_ne_zero (hn _) (hn _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- The adjacency spectrum multiset of `pathGraph 5` is symmetric under negation. -/
theorem spectrumMultiset_map_neg_pathGraph_five :
    (pathGraph 5).spectrumMultiset.map Neg.neg = (pathGraph 5).spectrumMultiset :=
  isBipartite_pathGraph_five.spectrumMultiset_map_neg

/-- Under `pathGraphFiveOffDiagEquiv`, `(pathGraph 5).adjMatrix ℝ` takes the off-diagonal block
form `fromBlocks 0 K Kᵀ 0` with `K = [[1, 1, 0], [0, 1, 1]]`. -/
theorem adjMatrix_pathGraph_five_submatrix_offDiag :
    ((pathGraph 5).adjMatrix ℝ).submatrix pathGraphFiveOffDiagEquiv pathGraphFiveOffDiagEquiv =
      Matrix.fromBlocks 0 pathGraphFiveBlockK pathGraphFiveBlockKᵀ 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [pathGraphFiveOffDiagEquiv, pathGraphFiveBlockK, adjMatrix_apply, pathGraph_adj]

/-- `(pathGraph 5).adjMatrix ℝ` is permutationally similar to an off-diagonal block matrix. -/
theorem isPermOffDiagBlock_adjMatrix_pathGraph_five :
    IsPermOffDiagBlock ((pathGraph 5).adjMatrix ℝ) :=
  isPermOffDiagBlock_of_submatrix_equiv pathGraphFiveOffDiagEquiv pathGraphFiveBlockK
    adjMatrix_pathGraph_five_submatrix_offDiag

/-- Explicit Moore–Penrose pseudoinverse entries of `(pathGraph 5).adjMatrix ℝ` at rows `{1, 3}`
and columns `{0, 2}`, whose product is `-2 / 81 < 0`. -/
theorem pinv_adjMatrix_pathGraph_five_entries :
    ((pathGraph 5).adjMatrix ℝ).pinv 1 0 = 2 / 3 ∧
      ((pathGraph 5).adjMatrix ℝ).pinv 1 2 = 1 / 3 ∧
      ((pathGraph 5).adjMatrix ℝ).pinv 3 0 = -(1 / 3) ∧
      ((pathGraph 5).adjMatrix ℝ).pinv 3 2 = 1 / 3 := by
  have hPsub : ((pathGraph 5).adjMatrix ℝ).pinv.submatrix pathGraphFiveOffDiagEquiv
        pathGraphFiveOffDiagEquiv =
      Matrix.fromBlocks 0 pathGraphFiveBlockKPinvᵀ pathGraphFiveBlockKPinv 0 := by
    rw [← pinv_submatrix_equiv, adjMatrix_pathGraph_five_submatrix_offDiag,
      pinv_fromBlocks_offDiag, pathGraphFiveBlockK_pinv]
  have h10 := congrFun₂ hPsub (.inl 0) (.inr 0)
  have h12 := congrFun₂ hPsub (.inl 0) (.inr 1)
  have h30 := congrFun₂ hPsub (.inl 1) (.inr 0)
  have h32 := congrFun₂ hPsub (.inl 1) (.inr 1)
  simp only [Matrix.submatrix_apply, pathGraphFiveOffDiagEquiv, Equiv.coe_fn_mk,
    Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, pathGraphFiveBlockKPinv,
    Matrix.of_apply] at h10 h12 h30 h32
  exact ⟨h10, h12, h30, h32⟩

private lemma not_exists_same_sign_pathGraph_five :
    ¬ ∃ (s : Fin 5 → ℝ), Discrepancy.IsSignVector s ∧
      ((∀ i j, 0 ≤ (Matrix.diagonal s * ((pathGraph 5).adjMatrix ℝ).pinv *
          Matrix.diagonal s) i j) ∨
        (∀ i j, (Matrix.diagonal s * ((pathGraph 5).adjMatrix ℝ).pinv *
          Matrix.diagonal s) i j ≤ 0)) := by
  rintro ⟨s, hs, hsign⟩
  set P := ((pathGraph 5).adjMatrix ℝ).pinv
  set Q := Matrix.diagonal s * P * Matrix.diagonal s
  have hprod_nonneg : 0 ≤ Q 1 0 * Q 1 2 * Q 3 0 * Q 3 2 := by
    rcases hsign with hpos | hneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hpos 1 0) (hpos 1 2)) (hpos 3 0)) (hpos 3 2)
    · rw [mul_assoc (Q 1 0 * Q 1 2)]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hneg 1 0) (hneg 1 2))
        (mul_nonneg_of_nonpos_of_nonpos (hneg 3 0) (hneg 3 2))
  obtain ⟨h10, h12, h30, h32⟩ := pinv_adjMatrix_pathGraph_five_entries
  have hs_sq : ∀ k : Fin 5, s k * s k = 1 := fun k ↦ by rcases hs k with h | h <;> simp [h]
  have hval : Q 1 0 * Q 1 2 * Q 3 0 * Q 3 2 = -(2 / 81) := by
    have hQ : ∀ i j, Q i j = s i * P i j * s j := fun i j ↦ by
      simp [Q, Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc Q 1 0 * Q 1 2 * Q 3 0 * Q 3 2
        = (s 1 * s 1) * (s 3 * s 3) * (s 0 * s 0) * (s 2 * s 2) *
            (P 1 0 * P 1 2 * P 3 0 * P 3 2) := by
          rw [hQ 1 0, hQ 1 2, hQ 3 0, hQ 3 2]; ring
      _ = P 1 0 * P 1 2 * P 3 0 * P 3 2 := by
          rw [hs_sq 1, hs_sq 3, hs_sq 0, hs_sq 2]; ring
      _ = -(2 / 81) := by rw [show P = ((pathGraph 5).adjMatrix ℝ).pinv from rfl,
          h10, h12, h30, h32]; norm_num
  linarith

/-- `pathGraph 5` is not positively pseudo-invertible, showing that bipartiteness (and symmetry of
the spectrum) does not imply positive pseudo-invertibility. -/
theorem not_isPosPseudoInvertible_pathGraph_five : ¬ IsPosPseudoInvertible (pathGraph 5) := by
  intro hpos
  obtain ⟨s, hs, hnn⟩ := isPosPseudoInvertible_iff.mp hpos
  exact not_exists_same_sign_pathGraph_five ⟨s, hs, Or.inl hnn⟩

/-- `pathGraph 5` is not negatively pseudo-invertible. -/
theorem not_isNegPseudoInvertible_pathGraph_five : ¬ IsNegPseudoInvertible (pathGraph 5) := by
  intro hneg
  obtain ⟨s, hs, hnp⟩ := isNegPseudoInvertible_iff.mp hneg
  exact not_exists_same_sign_pathGraph_five ⟨s, hs, Or.inr hnp⟩

end PathGraphFiveWitness

/-! ### 2. Star Graphs `S_{n+1}`: Explicit Moore–Penrose Pseudoinverse and Spectrum -/

section StarGraph

private lemma adjMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]; split_ifs <;> norm_num

private lemma adjMatrix_starGraph_apply {n : ℕ} (i j : Fin (n + 1)) :
    (starGraph (0 : Fin (n + 1))).adjMatrix ℝ i j =
      if i ≠ j ∧ (i = 0 ∨ j = 0) then 1 else 0 := by
  simp [adjMatrix_apply, starGraph_adj]

private lemma adjMatrix_starGraph_mul_self (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).adjMatrix ℝ * (starGraph (0 : Fin (n + 1))).adjMatrix ℝ =
      Matrix.of fun i j : Fin (n + 1) ↦
        if i = 0 ∧ j = 0 then (n : ℝ) else if i ≠ 0 ∧ j ≠ 0 then 1 else 0 := by
  ext i j; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp only [and_self, ↓reduceIte]
    have hsum : (∑ k : Fin (n + 1),
        (starGraph (0 : Fin (n + 1))).adjMatrix ℝ 0 k *
          (starGraph (0 : Fin (n + 1))).adjMatrix ℝ k 0) =
        ∑ k : Fin (n + 1), if k ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k = 0 <;> simp [hk, ne_comm]
    rw [hsum, Finset.sum_boole, Finset.filter_ne']; simp
  · subst hi; simp only [hj, ↓reduceIte, ne_eq, not_false_eq_true, and_false]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = 0 <;> simp [hk, hj]
  · subst hj; simp only [hi, false_and, ↓reduceIte, ne_eq, not_false_eq_true, false_and]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = 0 <;> simp [hk, hi]
  · simp only [hi, hj, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [hi, hj, ne_comm]
    · intro k _ hk; simp [hi, hj, hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma adjMatrix_starGraph_cube (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).adjMatrix ℝ * (starGraph (0 : Fin (n + 1))).adjMatrix ℝ *
        (starGraph (0 : Fin (n + 1))).adjMatrix ℝ =
      (n : ℝ) • (starGraph (0 : Fin (n + 1))).adjMatrix ℝ := by
  rw [adjMatrix_starGraph_mul_self]
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, adjMatrix_starGraph_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = 0 <;> simp [hk]
  · subst hi; simp only [hj]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [hj, ne_comm]
    · intro k _ hk; simp [hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · subst hj; simp only [ne_eq, hi, not_false_eq_true, or_true, and_self, ↓reduceIte, mul_one]
    have hsum : (∑ k : Fin (n + 1),
        (Matrix.of fun a b : Fin (n + 1) ↦
          if a = 0 ∧ b = 0 then (n : ℝ) else if a ≠ 0 ∧ b ≠ 0 then 1 else 0) i k *
          (starGraph (0 : Fin (n + 1))).adjMatrix ℝ k 0) =
        ∑ k : Fin (n + 1), if k ≠ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k = 0 <;> simp [hi, hk]
    rw [hsum, Finset.sum_boole, Finset.filter_ne']; simp
  · simp only [ne_eq, hi, hj, or_self, and_false, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hi, hj]

/-- **Star graph Moore–Penrose pseudoinverse**: for every `n : ℕ`,
`((starGraph (0 : Fin (n + 1))).adjMatrix ℝ).pinv = (n : ℝ)⁻¹ • adjMatrix`. -/
theorem pinv_adjMatrix_starGraph (n : ℕ) :
    ((starGraph (0 : Fin (n + 1))).adjMatrix ℝ).pinv =
      (n : ℝ)⁻¹ • (starGraph (0 : Fin (n + 1))).adjMatrix ℝ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : (starGraph (0 : Fin 1)).adjMatrix ℝ = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [adjMatrix_apply]
    simp [hA0]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set A := (starGraph (0 : Fin (n + 1))).adjMatrix ℝ
  have hcube := adjMatrix_starGraph_cube n
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A]; rw [Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, inv_mul_cancel₀ hn0,
      one_smul]
  · dsimp only [A]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, smul_smul]
    congr 1; field_simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, transpose_adjMatrix]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_mul,
      Matrix.transpose_smul, Matrix.transpose_mul, transpose_adjMatrix]

/-- Every star graph `starGraph (0 : Fin (n + 1))` is positively pseudo-invertible. -/
theorem isPosPseudoInvertible_starGraph (n : ℕ) :
    IsPosPseudoInvertible (starGraph (0 : Fin (n + 1))) := by
  refine isPosPseudoInvertible_iff.mpr ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one _, ?_⟩
  intro i j
  rw [pinv_adjMatrix_starGraph, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (adjMatrix_nonneg _ i j)

/-- Every star graph `starGraph (0 : Fin (n + 1))` is negatively pseudo-invertible. -/
theorem isNegPseudoInvertible_starGraph (n : ℕ) :
    IsNegPseudoInvertible (starGraph (0 : Fin (n + 1))) :=
  (isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isBipartite
    (IsBipartite.starGraph (0 : Fin (n + 1)))).mp (isPosPseudoInvertible_starGraph n)

private lemma starGraph_neighborFinset_zero (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).neighborFinset 0 = Finset.univ.erase 0 := by
  ext j; simp [mem_neighborFinset, starGraph_adj, ne_comm]

private lemma starGraph_neighborFinset_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    (starGraph (0 : Fin (n + 1))).neighborFinset i = {0} := by
  ext j
  simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
  exact ⟨fun ⟨_, h0⟩ ↦ h0.elim (absurd · hi) id, fun h ↦ ⟨h ▸ hi, Or.inr h⟩⟩

private lemma starGraph_eigenvector_pm_sqrt {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    1 ≤ (starGraph (0 : Fin (n + 1))).eigenvalueMultiplicity (σ * Real.sqrt (n : ℝ)) := by
  set G := starGraph (0 : Fin (n + 1))
  let v : Fin (n + 1) → ℝ := fun i ↦ if i = 0 then σ * Real.sqrt (n : ℝ) else 1
  have h10 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 ⟨1, by omega⟩; simp [v, h10] at h1
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hv_mem : v ∈ G.eigenspace (σ * Real.sqrt (n : ℝ)) := by
    rw [mem_eigenspace_iff_sum_neighborFinset]
    intro a; by_cases ha : a = 0
    · subst ha; rw [starGraph_neighborFinset_zero]
      have hsum : ∑ b ∈ Finset.univ.erase (0 : Fin (n + 1)), v b = (n : ℝ) := by
        have hconst : ∑ b ∈ Finset.univ.erase (0 : Fin (n + 1)), v b =
            ∑ _b ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 : ℝ) :=
          Finset.sum_congr rfl fun b hb ↦ by simp [v, (Finset.mem_erase.mp hb).1]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; simp
      rw [hsum]; simp only [v, ↓reduceIte]
      calc (n : ℝ) = (σ * σ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [hσ_sq, hsqrt_sq, one_mul]
        _ = σ * Real.sqrt (n : ℝ) * (σ * Real.sqrt (n : ℝ)) := by ring
    · rw [starGraph_neighborFinset_of_ne_zero ha, Finset.sum_singleton]; simp [v, ha]
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity, Submodule.one_le_finrank_iff,
    Submodule.ne_bot_iff]
  exact ⟨v, hv_mem, hv_ne⟩

private lemma starGraph_zero_eigenvalue_multiplicity {n : ℕ} (hn : 1 ≤ n) :
    n - 1 ≤ (starGraph (0 : Fin (n + 1))).eigenvalueMultiplicity 0 := by
  set G := starGraph (0 : Fin (n + 1))
  let j₁ : Fin (n + 1) := ⟨1, by omega⟩
  let w : Fin (n - 1) → Fin (n + 1) → ℝ :=
    fun k i ↦ if i = ⟨k.1 + 2, by omega⟩ then 1 else if i = j₁ then -1 else 0
  have hw_mem : ∀ k : Fin (n - 1), w k ∈ G.eigenspace 0 := by
    intro k; rw [mem_eigenspace_iff_sum_neighborFinset]; intro a; rw [zero_mul]
    by_cases ha : a = 0
    · subst ha; rw [starGraph_neighborFinset_zero]
      let jk : Fin (n + 1) := ⟨k.1 + 2, by omega⟩
      have hjk0 : jk ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jk] at hv; omega
      have hj₁0 : j₁ ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega
      have hne : jk ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jk, j₁] at hv; omega
      have hsub : ({jk, j₁} : Finset (Fin (n + 1))) ⊆ Finset.univ.erase 0 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_erase.mpr ⟨hjk0, Finset.mem_univ _⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_erase.mpr ⟨hj₁0, Finset.mem_univ _⟩
      rw [← Finset.sum_subset hsub (fun b _ hnot ↦ by
        simp [w, jk, show b ≠ jk from fun h ↦ hnot (by simp [h]),
          show b ≠ j₁ from fun h ↦ hnot (by simp [h])]), Finset.sum_pair hne]
      simp [w, jk, hne.symm]
    · rw [starGraph_neighborFinset_of_ne_zero ha, Finset.sum_singleton]
      have h0k : (0 : Fin (n + 1)) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      have h01 : (0 : Fin (n + 1)) ≠ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega
      simp [w, h0k, h01]
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro c hc k₀
    have hval := congrFun hc ⟨k₀.1 + 2, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n - 1))),
        k ≠ k₀ → c k * w k ⟨k₀.1 + 2, by omega⟩ = 0 := fun k _ hk ↦ by
      have hne1 : (⟨k₀.1 + 2, by omega⟩ : Fin (n + 1)) ≠ ⟨k.1 + 2, by omega⟩ := fun h ↦
        hk (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      have hne2 : (⟨k₀.1 + 2, by omega⟩ : Fin (n + 1)) ≠ j₁ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [j₁] at hv; omega
      simp [w, hne1, hne2]
    rw [Finset.sum_eq_single k₀ hterm (fun h ↦ False.elim (h (Finset.mem_univ k₀)))] at hval
    simpa [w] using hval
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity]
  calc n - 1 = Fintype.card (Fin (n - 1)) := (Fintype.card_fin _).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := (finrank_span_eq_card hw_li).symm
    _ ≤ Module.finrank ℝ (G.eigenspace 0) := Submodule.finrank_mono
        (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ hw_mem k)

/-- **Star graph spectrum multiset**: for every `1 ≤ n`, the real adjacency spectrum multiset of
`starGraph (0 : Fin (n + 1))` is `Multiset.replicate (n - 1) 0 + {√n, -√n}`. -/
theorem spectrumMultiset_starGraph {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (0 : Fin (n + 1))).spectrumMultiset =
      Multiset.replicate (n - 1) 0 + {Real.sqrt (n : ℝ), -Real.sqrt (n : ℝ)} := by
  set G := starGraph (0 : Fin (n + 1))
  set M : Multiset ℝ := Multiset.replicate (n - 1) 0 + {Real.sqrt (n : ℝ), -Real.sqrt (n : ℝ)}
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hpos1 : 1 ≤ G.eigenvalueMultiplicity (Real.sqrt (n : ℝ)) := by
    simpa using starGraph_eigenvector_pm_sqrt hn 1 (Or.inl rfl)
  have hneg1 : 1 ≤ G.eigenvalueMultiplicity (-Real.sqrt (n : ℝ)) := by
    simpa using starGraph_eigenvector_pm_sqrt hn (-1) (Or.inr rfl)
  have hzero : n - 1 ≤ G.eigenvalueMultiplicity 0 := starGraph_zero_eigenvalue_multiplicity hn
  have hle : M ≤ G.spectrumMultiset := by
    refine Multiset.le_iff_count.mpr fun θ ↦ ?_
    rw [count_spectrumMultiset_eq_eigenvalueMultiplicity]
    dsimp [M]; rw [Multiset.count_add, Multiset.count_replicate]
    have hp : (0 : ℝ) ≠ Real.sqrt (n : ℝ) := hsqrt_pos.ne
    have hm : (0 : ℝ) ≠ -Real.sqrt (n : ℝ) := (neg_lt_zero.mpr hsqrt_pos).ne'
    have hpm : Real.sqrt (n : ℝ) ≠ -Real.sqrt (n : ℝ) := by linarith
    by_cases hθ0 : θ = 0
    · subst hθ0; simp [hp, hm, hzero]
    · by_cases hθp : θ = Real.sqrt (n : ℝ)
      · subst hθp; simpa [hp, hpm] using hpos1
      · by_cases hθm : θ = -Real.sqrt (n : ℝ)
        · subst hθm; simpa [hm, hpm.symm] using hneg1
        · simp [ne_comm.mp hθ0, hθp, hθm]
  have hcard : M.card = G.spectrumMultiset.card := by
    dsimp [M]; rw [Multiset.card_add, Multiset.card_replicate, card_spectrumMultiset,
      Fintype.card_fin]
    simp only [Multiset.card_cons, Multiset.card_singleton]; omega
  exact (Multiset.eq_of_le_of_card_le hle hcard.ge).symm

end StarGraph

/-! ### 3. Godsil–Royle Spectral Symmetry Characterization and Sharpness Witnesses -/

section GodsilRoyle

private lemma multiset_sum_map_neg (s : Multiset ℝ) : (s.map Neg.neg).sum = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Godsil–Royle spectral symmetry theorem (multiset form)**: a finite simple graph `G` (not
necessarily connected) is bipartite if and only if its real adjacency spectrum multiset is invariant
under negation. -/
theorem isBipartite_iff_spectrumMultiset_map_neg_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ G.spectrumMultiset.map Neg.neg = G.spectrumMultiset := by
  refine ⟨fun hG ↦ hG.spectrumMultiset_map_neg, fun hsym ↦ ?_⟩
  by_contra hnb
  let g := G.oddGirth
  have hodd : Odd g := odd_oddGirth hnb
  have hcnt : 0 < G.cycleCount g := cycleCount_oddGirth_pos hnb
  have h3 : 3 ≤ g := three_le_oddGirth hnb
  have hmom : ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ g =
      2 * (g : ℝ) * (G.cycleCount g : ℝ) := sum_adjEigenvalues_pow_oddGirth hnb
  have hpos : 0 < ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ g := by
    rw [hmom]
    have hg : (0 : ℝ) < g := Nat.cast_pos.mpr (by omega)
    have hc : (0 : ℝ) < G.cycleCount g := Nat.cast_pos.mpr hcnt
    positivity
  have hsum_eq : ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i) ^ g =
      (G.spectrumMultiset.map (fun x ↦ x ^ g)).sum := by
    rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map]; rfl
  have hneg_sum : (G.spectrumMultiset.map (fun x ↦ x ^ g)).sum =
      -(G.spectrumMultiset.map (fun x ↦ x ^ g)).sum := by
    conv_lhs => rw [← hsym]
    rw [Multiset.map_map]
    have hfn : ((fun x : ℝ ↦ x ^ g) ∘ Neg.neg) = Neg.neg ∘ (fun x : ℝ ↦ x ^ g) := by
      ext x; exact hodd.neg_pow x
    rw [hfn, ← Multiset.map_map, multiset_sum_map_neg]
  linarith

/-- **Godsil–Royle spectral symmetry theorem (multiplicity form)**: a finite simple graph `G`
is bipartite if and only if `G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ` for all
`θ : ℝ`. -/
theorem isBipartite_iff_forall_eigenvalueMultiplicity_neg (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∀ θ : ℝ, G.eigenvalueMultiplicity (-θ) = G.eigenvalueMultiplicity θ := by
  rw [isBipartite_iff_spectrumMultiset_map_neg_eq]
  constructor
  · intro hsym θ
    have hcount := Multiset.count_map_eq_count' Neg.neg G.spectrumMultiset neg_injective (-θ)
    rw [neg_neg, hsym] at hcount
    simpa [count_spectrumMultiset_eq_eigenvalueMultiplicity] using hcount.symm
  · intro hmult
    ext θ
    have hcount := Multiset.count_map_eq_count' Neg.neg G.spectrumMultiset neg_injective (-θ)
    rw [neg_neg] at hcount
    rw [hcount, count_spectrumMultiset_eq_eigenvalueMultiplicity,
      count_spectrumMultiset_eq_eigenvalueMultiplicity, hmult]

/-- **Godsil–Royle spectral symmetry theorem (ordered eigenvalue form)**: a finite simple graph `G`
is bipartite if and only if `G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i` for all `i`. -/
theorem isBipartite_iff_forall_adjEigenvalues_rev (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔
      ∀ i : Fin (Fintype.card V), G.adjEigenvalues (Fin.rev i) = -G.adjEigenvalues i := by
  refine ⟨fun hG i ↦ hG.adjEigenvalues_rev i, fun hrev ↦ ?_⟩
  rw [isBipartite_iff_forall_eigenvalueMultiplicity_neg]; intro θ
  rw [eigenvalueMultiplicity_eq_card_filter_adjEigenvalues,
    eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]
  refine Finset.card_bij (fun i _ ↦ Fin.rev i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hrev i, (Finset.mem_filter.mp hi).2, neg_neg]⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨Fin.rev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := hrev (Fin.rev j)
      rw [Fin.rev_rev, (Finset.mem_filter.mp hj).2] at h
      exact neg_eq_iff_eq_neg.mp h.symm⟩, Fin.rev_rev j⟩)

end GodsilRoyle

section Witnesses

private lemma spectrumMultiset_sum {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (GA : SimpleGraph A) (GB : SimpleGraph B)
    [DecidableRel GA.Adj] [DecidableRel GB.Adj] :
    (GA ⊕g GB).spectrumMultiset = GA.spectrumMultiset + GB.spectrumMultiset := by
  rw [spectrumMultiset_def, charpoly_adjMatrix_sum, Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    spectrumMultiset_def, spectrumMultiset_def]

/-- Disconnected non-bipartite witness showing that multiplicities in `G.spectrumMultiset` are
essential in the Godsil–Royle characterization: `K₃ ⊕g (P₂ ⊕g S₅)` is non-bipartite, has
negation-symmetric eigenvalue *set* `{-2, -1, 0, 1, 2}`, yet `spectrumMultiset.map Neg.neg ≠
spectrumMultiset`. -/
theorem not_isBipartite_completeGraph_fin_three_sum_witness :
    ¬ (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).IsBipartite := by
  rintro ⟨c⟩
  let c₃ : (completeGraph (Fin 3)).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ c (Sum.inl i)) fun {u v} huv ↦ c.valid (sum_adj_inl.mpr huv)
  have h01 : c₃ 0 ≠ c₃ 1 := c₃.valid (by decide)
  have h02 : c₃ 0 ≠ c₃ 2 := c₃.valid (by decide)
  have h12 : c₃ 1 ≠ c₃ 2 := c₃.valid (by decide)
  omega

/-- Exact spectrum multiset of `K₃ ⊕g (P₂ ⊕g S₅)`:
`{2, -1, -1, 1, -1, 0, 0, 0, 2, -2}`. -/
theorem spectrumMultiset_completeGraph_fin_three_sum_witness :
    (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).spectrumMultiset =
      {2, -1, -1, 1, -1, 0, 0, 0, 2, -2} := by
  have hK3 : (completeGraph (Fin 3)).spectrumMultiset = {2, -1, -1} := by
    have hadj : (completeGraph (Fin 3)).adjMatrix ℝ = (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ := by
      ext i j; simp [adjMatrix_apply]
    have hpoly : ((completeGraph (Fin 3)).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
      rw [hadj, charpoly_adjMatrix_top_fin_three]; simp only [map_ofNat, map_neg, map_one]; ring
    rw [spectrumMultiset_def, hpoly,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hP2 : (pathGraph 2).spectrumMultiset = {1, -1} := by
    have hpoly : ((pathGraph 2).adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
      rw [charpoly_adjMatrix_pathGraph_two]; simp only [map_one, map_neg]; ring
    rw [spectrumMultiset_def, hpoly, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hS5 : (starGraph (0 : Fin 5)).spectrumMultiset = {0, 0, 0, 2, -2} := by
    have h := spectrumMultiset_starGraph (n := 4) (by decide)
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at h
    simpa only [Nat.reduceSub, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.cons_add, Multiset.zero_add, Multiset.insert_eq_cons] using h
  rw [spectrumMultiset_sum, spectrumMultiset_sum, hK3, hP2, hS5]; rfl

/-- Every eigenvalue of `K₃ ⊕g (P₂ ⊕g S₅)` has its negative also in the spectrum (its underlying
set `{-2, -1, 0, 1, 2}` is symmetric under negation). -/
theorem mem_spectrumMultiset_neg_iff_completeGraph_fin_three_sum_witness (θ : ℝ) :
    -θ ∈ (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).spectrumMultiset ↔
      θ ∈ (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).spectrumMultiset := by
  rw [spectrumMultiset_completeGraph_fin_three_sum_witness]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  have hmem : ∀ x : ℝ, (x = 2 ∨ x = -1 ∨ x = -1 ∨ x = 1 ∨ x = -1 ∨ x = 0 ∨ x = 0 ∨ x = 0 ∨
      x = 2 ∨ x = -2) ↔ (x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2) := fun x ↦ by
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]
  have hsym : ∀ a : ℝ, (a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) →
      (-a = -2 ∨ -a = -1 ∨ -a = 0 ∨ -a = 1 ∨ -a = 2) := by
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hmem (-θ), hmem θ]
  exact ⟨fun h ↦ by simpa only [neg_neg] using hsym (-θ) h, hsym θ⟩

/-- The spectrum multiset of `K₃ ⊕g (P₂ ⊕g S₅)` is not invariant under negation. -/
theorem spectrumMultiset_map_neg_ne_completeGraph_fin_three_sum_witness :
    (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).spectrumMultiset.map
        Neg.neg ≠
      (completeGraph (Fin 3) ⊕g (pathGraph 2 ⊕g starGraph (0 : Fin 5))).spectrumMultiset := fun h ↦
  not_isBipartite_completeGraph_fin_three_sum_witness
    ((isBipartite_iff_spectrumMultiset_map_neg_eq _).mpr h)

/-- Nontrivial integrally invertible witness on `Fin 4`: `pathGraph 4` is both positively and
negatively integrally invertible. -/
theorem isPos_and_isNeg_integrallyInvertible_pathGraph_four :
    IsPosIntegrallyInvertible (pathGraph 4) ∧ IsNegIntegrallyInvertible (pathGraph 4) := by
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
    | 0, 3 | 3, 0 => -1
    | _, _ => 0
  have hAB : (pathGraph 4).adjMatrix ℤ * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, adjMatrix_apply, pathGraph_adj, Matrix.mul_apply, Fin.sum_univ_four]
  have hBsym : Bᵀ = B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hBA : B * (pathGraph 4).adjMatrix ℤ = 1 := by
    simpa [Matrix.transpose_mul, transpose_adjMatrix, hBsym] using congrArg Matrix.transpose hAB
  have hInt : IsIntegrallyInvertible (pathGraph 4) :=
    (isIntegrallyInvertible_def (pathGraph 4)).mpr ⟨⟨(pathGraph 4).adjMatrix ℤ, B, hAB, hBA⟩, rfl⟩
  let s : Fin 4 → ℤ := fun i ↦ if i.1 < 2 then 1 else -1
  have hposInt : IsPosIntegrallyInvertible (pathGraph 4) := by
    refine (isPosIntegrallyInvertible_iff_det_and_exists_sign (pathGraph 4)).mpr
      ⟨(isIntegrallyInvertible_iff_det_eq_one_or_neg_one (pathGraph 4)).mp hInt,
        s, fun i ↦ by fin_cases i <;> simp [s], fun i j ↦ ?_⟩
    rw [Matrix.inv_eq_right_inv hAB]
    fin_cases i <;> fin_cases j <;> simp [s, B, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hbip : (pathGraph 4).IsBipartite := by
    refine ⟨Coloring.mk (fun i : Fin 4 ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at huv ⊢
  exact ⟨hposInt, isNegIntegrallyInvertible_iff.mpr ⟨hInt,
    (isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isBipartite hbip).mp
      (isPosIntegrallyInvertible_iff.mp hposInt).2⟩⟩

private noncomputable def completeGraphFinThreeInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = j then -(1 / 2) else 1 / 2

private lemma mul_completeGraphFinThreeInv :
    (completeGraph (Fin 3)).adjMatrix ℝ * completeGraphFinThreeInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [completeGraphFinThreeInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma completeGraphFinThreeInv_mul :
    completeGraphFinThreeInv * (completeGraph (Fin 3)).adjMatrix ℝ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [completeGraphFinThreeInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma pinv_adjMatrix_completeGraph_fin_three :
    ((completeGraph (Fin 3)).adjMatrix ℝ).pinv = completeGraphFinThreeInv := by
  have hu : IsUnit ((completeGraph (Fin 3)).adjMatrix ℝ) :=
    ⟨⟨(completeGraph (Fin 3)).adjMatrix ℝ, completeGraphFinThreeInv,
      mul_completeGraphFinThreeInv, completeGraphFinThreeInv_mul⟩, rfl⟩
  rw [Matrix.IsUnit.pinv_eq_inv hu, Matrix.inv_eq_right_inv mul_completeGraphFinThreeInv]

/-- `completeGraph (Fin 3)` is not positively pseudo-invertible: its adjacency matrix is
invertible with diagonal inverse entries `-1 / 2`, which remain `-1 / 2 < 0` under any `±1`
diagonal signature conjugation. -/
theorem not_isPosPseudoInvertible_completeGraph_fin_three :
    ¬ IsPosPseudoInvertible (completeGraph (Fin 3)) := by
  intro hpos
  obtain ⟨s, hs, hnn⟩ := isPosPseudoInvertible_iff.mp hpos
  have h00 := hnn 0 0
  have hs0 : s 0 * s 0 = 1 := by rcases hs 0 with h | h <;> simp [h]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, pinv_adjMatrix_completeGraph_fin_three] at h00
  simp only [completeGraphFinThreeInv, Matrix.of_apply, ↓reduceIte] at h00
  have hval : s 0 * -(1 / 2 : ℝ) * s 0 = -(1 / 2) := by
    calc s 0 * -(1 / 2 : ℝ) * s 0 = (s 0 * s 0) * -(1 / 2) := by ring
      _ = -(1 / 2) := by rw [hs0]; ring
  linarith

/-- `completeGraph (Fin 3)` is not negatively pseudo-invertible: its inverse adjacency matrix has
off-diagonal entries `1 / 2`, so for any `±1` signature vector `s` the product of the `(0, 1)`,
`(0, 2)`, and `(1, 2)` entries of `D A⁻¹ D` equals `1 / 8 > 0`. -/
theorem not_isNegPseudoInvertible_completeGraph_fin_three :
    ¬ IsNegPseudoInvertible (completeGraph (Fin 3)) := by
  intro hneg
  obtain ⟨s, hs, hnp⟩ := isNegPseudoInvertible_iff.mp hneg
  set Q := Matrix.diagonal s * ((completeGraph (Fin 3)).adjMatrix ℝ).pinv * Matrix.diagonal s
  have hprod_nonpos : Q 0 1 * Q 0 2 * Q 1 2 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (hnp 0 1) (hnp 0 2)) (hnp 1 2)
  have hs_sq : ∀ k : Fin 3, s k * s k = 1 := fun k ↦ by rcases hs k with h | h <;> simp [h]
  have hQ : ∀ i j, Q i j = s i * completeGraphFinThreeInv i j * s j := fun i j ↦ by
    simp only [Q, Matrix.mul_diagonal, Matrix.diagonal_mul, pinv_adjMatrix_completeGraph_fin_three]
  have h01 : completeGraphFinThreeInv 0 1 = 1 / 2 := by
    simp [completeGraphFinThreeInv]
  have h02 : completeGraphFinThreeInv 0 2 = 1 / 2 := by
    simp [completeGraphFinThreeInv]
  have h12 : completeGraphFinThreeInv 1 2 = 1 / 2 := by
    simp [completeGraphFinThreeInv]
  have hval : Q 0 1 * Q 0 2 * Q 1 2 = 1 / 8 := by
    rw [hQ 0 1, hQ 0 2, hQ 1 2, h01, h02, h12]
    calc (s 0 * (1 / 2 : ℝ) * s 1) * (s 0 * (1 / 2 : ℝ) * s 2) * (s 1 * (1 / 2 : ℝ) * s 2)
        = (s 0 * s 0) * (s 1 * s 1) * (s 2 * s 2) * (1 / 8) := by ring
      _ = 1 / 8 := by rw [hs_sq 0, hs_sq 1, hs_sq 2]; ring
  linarith

end Witnesses

end Papers.arxiv_2207_11563.Graph
