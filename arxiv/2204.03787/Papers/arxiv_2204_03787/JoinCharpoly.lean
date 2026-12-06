module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian
public import Papers.arxiv_2204_03787.Spectrum

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Generalized Reciprocal Distance Characteristic Polynomials of Diameter-2 Graphs and Joins

This module establishes the generalized reciprocal distance matrices, characteristic polynomials,
spectra, ordered eigenvalues, and spectral radii for complete graphs and connected diameter-two
regular graphs, develops the matrix coronal and Matrix Determinant Lemma identities, and proves
the block decomposition and characteristic polynomial formula for complete graph joins
$G_1 \vee G_2$ under standard Lean axioms.

## Main declarations

- **Complete graphs and diameter-2 regular graphs**:
  `reciprocalDistMatrix_eq_of_diam_le_two`, `reciprocalTransmission_of_regular_diam_le_two`,
  `genReciprocalDistMatrix_top_eq_convexAdjMatrix`,
  `genReciprocalDistMatrix_top`, `genReciprocalDistCharpoly_top`, `genReciprocalDistSpectrum_top`,
  `genReciprocalDistEigenvalues_top_zero`, `genReciprocalDistEigenvalues_top_of_pos`,
  `genReciprocalDistSpectralRadius_top`, `genReciprocalDistMatrix_of_regular_diam_le_two`,
  `genReciprocalDistCharpoly_of_regular_diam_le_two`,
  `genReciprocalDistSpectrum_of_regular_diam_le_two`,
  `genReciprocalDistEigenvalues_of_regular_diam_le_two_zero`,
  `genReciprocalDistSpectralRadius_of_regular_diam_le_two`,
  `genReciprocalDistEigenvalues_of_regular_diam_le_two_of_pos`.
- **Matrix coronal and Matrix Determinant Lemma**:
  `matrixCoronal`, `adjugateCoronal`, `mul_adjugateCoronal_of_row_sum_eq`,
  `matrixCoronal_of_row_sum_eq`, `det_add_vecMulVec_eq`.
- **Complete join metric, block decomposition, and characteristic polynomial**:
  `connected_join`, `dist_join_inl_inl`, `dist_join_inr_inr`, `joinAuxMatrix`,
  `genReciprocalDistMatrix_join_eq_fromBlocks`, `genReciprocalDistCharpoly_join`,
  `eval_genReciprocalDistCharpoly_join`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 2
(Lines 68–116):
- Complete graphs and diameter-2 regular graphs (Lines 68–83):
  `genReciprocalDistSpectrum_top`, `genReciprocalDistSpectrum_of_regular_diam_le_two`,
  `genReciprocalDistEigenvalues_of_regular_diam_le_two_zero`,
  `genReciprocalDistEigenvalues_of_regular_diam_le_two_of_pos`.
- Matrix coronal and Matrix Determinant Lemma (Lines 84–87):
  `matrixCoronal`, `matrixCoronal_of_row_sum_eq`, `det_add_vecMulVec_eq`.
- Lemma 2.1 (Lines 91–116): `joinAuxMatrix`, `genReciprocalDistMatrix_join_eq_fromBlocks`,
  `genReciprocalDistCharpoly_join`, `eval_genReciprocalDistCharpoly_join`.

## Formalization Notes

None in Lines 68–116. (Note: Lemma 2.1 holds for all nonempty finite vertex sets `V₁` and `V₂`
without requiring `G₁` or `G₂` to be connected, because in `G₁.join G₂` any two nonadjacent
vertices in `V₁` share a common neighbor in `V₂` and hence lie at distance `2`.)
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 1. Complete Graphs and Diameter-2 Regular Graphs -/

section DiamTwoMatrix

/-- For a connected simple graph `G` of diameter at most `2`, `RD(G) = (1 / 2) • (J - I + A(G))`.
-/
theorem reciprocalDistMatrix_eq_of_diam_le_two {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) :
    reciprocalDistMatrix G =
      (1 / 2 : ℝ) • (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - 1 + G.adjMatrix ℝ) := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · simp only [reciprocalDistMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.one_apply_ne huv, sub_zero, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hadj : G.Adj u v
    · rw [G.dist_eq_one_iff_adj.mpr hadj]; simp [hadj]; norm_num
    · have hpos : 0 < G.dist u v := hG.pos_dist_of_ne huv
      have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hadj (G.dist_eq_one_iff_adj.mp h1)
      have hle2 := hdiam u v huv
      rw [show G.dist u v = 2 by omega]; simp [hadj]

/-- In a connected `r`-regular graph of diameter at most `2`, every vertex has reciprocal
transmission `(|V| + r - 1) / 2`. -/
theorem reciprocalTransmission_of_regular_diam_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (u : V) :
    reciprocalTransmission G u = ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2 := by
  classical
  rw [reciprocalTransmission_def, reciprocalDistMatrix_eq_of_diam_le_two hG hdiam]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have hadj_sum : ∑ v : V, G.adjMatrix ℝ u v = (r : ℝ) := by
    have h1 := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
    simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] at h1
    rw [h1, hreg u]
  rw [hadj_sum]; ring

end DiamTwoMatrix

section CompleteAndRegularDiamTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For the complete graph `⊤` on a finite vertex set `V`, `RD_α(⊤)` coincides with the convex
adjacency matrix `(⊤ : SimpleGraph V).convexAdjMatrix α = α • D(⊤) + (1 - α) • A(⊤)`. -/
theorem genReciprocalDistMatrix_top_eq_convexAdjMatrix (α : ℝ) :
    genReciprocalDistMatrix α (⊤ : SimpleGraph V) = (⊤ : SimpleGraph V).convexAdjMatrix α := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have : Nonempty V := ⟨u⟩
    have hdeg : (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := by
      have hnbr : (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u := by
        ext w; simp [eq_comm]
      rw [SimpleGraph.degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [genReciprocalDistMatrix_apply_self, reciprocalTransmission_top,
      SimpleGraph.convexAdjMatrix_apply_self, hdeg, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · rw [genReciprocalDistMatrix_apply_ne α _ huv, SimpleGraph.convexAdjMatrix_apply_ne _ α huv]
    simp [reciprocalDistMatrix_apply, SimpleGraph.dist_top, huv]

/-- Explicit matrix formula for `RD_α(⊤)` on a nonempty finite vertex set `V`. -/
theorem genReciprocalDistMatrix_top [Nonempty V] (α : ℝ) :
    genReciprocalDistMatrix α (⊤ : SimpleGraph V) =
      (α * (Fintype.card V : ℝ) - 1) • (1 : Matrix V V ℝ) +
        (1 - α) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [reciprocalTransmission_top]; ring
  · simp [huv, SimpleGraph.dist_top]

/-- Characteristic polynomial of `RD_α(⊤)`: `(X - (|V| - 1)) * (X - (α * |V| - 1)) ^ (|V| - 1)`. -/
theorem genReciprocalDistCharpoly_top [Nonempty V] (α : ℝ) :
    genReciprocalDistCharpoly α (⊤ : SimpleGraph V) =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1)) ^ (Fintype.card V - 1) := by
  have hcm : (genReciprocalDistMatrix α (⊤ : SimpleGraph V)).charmatrix =
      Matrix.diagonal (fun _ : V ↦ Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1)) -
        Matrix.vecMulVec (fun _ : V ↦ Polynomial.C (1 - α)) (fun _ : V ↦ (1 : ℝ[X])) := by
    ext u v; by_cases huv : u = v
    · subst huv
      rw [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply, mul_one, genReciprocalDistMatrix_apply_self,
        reciprocalTransmission_top,
        show α * ((Fintype.card V : ℝ) - 1) = (α * (Fintype.card V : ℝ) - 1) + (1 - α) by ring,
        map_add, sub_sub]
    · simp [Matrix.charmatrix_apply_ne, huv, Matrix.vecMulVec_apply, SimpleGraph.dist_top]
  set q : ℝ[X] := Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1)
  have hpow : q ^ Fintype.card V = q * q ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  rw [genReciprocalDistCharpoly_def, Matrix.charpoly, hcm, Matrix.det_diagonal_sub_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul, hpow]
  have hlin : q - (Fintype.card V : ℝ[X]) * Polynomial.C (1 - α) =
      Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1) := by
    rw [show (Fintype.card V : ℝ[X]) = Polynomial.C (Fintype.card V : ℝ) by simp, ← map_mul,
      show q = Polynomial.X - Polynomial.C (α * (Fintype.card V : ℝ) - 1) from rfl, sub_sub,
      ← map_add]; congr 2; ring
  calc
    q * q ^ (Fintype.card V - 1) -
        (Fintype.card V : ℝ[X]) * (Polynomial.C (1 - α) * q ^ (Fintype.card V - 1))
      = (q - (Fintype.card V : ℝ[X]) * Polynomial.C (1 - α)) * q ^ (Fintype.card V - 1) := by ring
    _ = (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
          q ^ (Fintype.card V - 1) := by rw [hlin]

/-- Spectrum multiset of `RD_α(⊤)`: `{|V| - 1, (α * |V| - 1)^[|V| - 1]}`. -/
theorem genReciprocalDistSpectrum_top [Nonempty V] (α : ℝ) :
    genReciprocalDistSpectrum α (⊤ : SimpleGraph V) =
      ((Fintype.card V : ℝ) - 1) ::ₘ
        Multiset.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1) := by
  rw [genReciprocalDistSpectrum_def, genReciprocalDistCharpoly_top,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.singleton_add]

private lemma ofFn_genReciprocalDistEigenvalues_top [Nonempty V] {α : ℝ} (hα1 : α ≤ 1) :
    List.ofFn (genReciprocalDistEigenvalues α (⊤ : SimpleGraph V)) =
      ((Fintype.card V : ℝ) - 1) ::
        List.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1) := by
  have hle : α * (Fintype.card V : ℝ) - 1 ≤ (Fintype.card V : ℝ) - 1 := by
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; nlinarith
  let hH := isHermitian_genReciprocalDistMatrix α (⊤ : SimpleGraph V)
  have hre : (⇑RCLike.re : ℝ → ℝ) = id := by ext; simp
  have hrhs : genReciprocalDistSpectrum α (⊤ : SimpleGraph V) =
      ↑(((Fintype.card V : ℝ) - 1) ::
        List.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1)) := by
    rw [genReciprocalDistSpectrum_top]; rfl
  rw [genReciprocalDistEigenvalues_def, ← hH.sort_roots_charpoly_eq_eigenvalues₀, hre,
    Multiset.map_id, ← genReciprocalDistCharpoly_def, ← genReciprocalDistSpectrum_def, hrhs,
    Multiset.coe_sort, List.mergeSort_of_pairwise]
  rw [List.pairwise_cons]
  exact ⟨fun x hx ↦ by rw [List.mem_replicate] at hx; simp [hx.2, hle],
    List.pairwise_replicate.mpr (Or.inr (by simp))⟩

/-- Largest eigenvalue of `RD_α(⊤)` for `α ≤ 1`: equals `|V| - 1`. -/
theorem genReciprocalDistEigenvalues_top_zero [Nonempty V] {α : ℝ} (hα1 : α ≤ 1) :
    genReciprocalDistEigenvalues α (⊤ : SimpleGraph V) ⟨0, Fintype.card_pos⟩ =
      (Fintype.card V : ℝ) - 1 := by
  have hget := congrArg (fun l : List ℝ ↦ l[0]?)
    (ofFn_genReciprocalDistEigenvalues_top (V := V) hα1)
  simpa only [List.getElem?_ofFn, Fintype.card_pos, ↓reduceDIte, List.getElem?_cons_zero,
    Option.some.injEq] using hget

/-- Remaining sorted eigenvalues (`0 < i.val`) of `RD_α(⊤)` for `α ≤ 1`: equal `α * |V| - 1`. -/
theorem genReciprocalDistEigenvalues_top_of_pos [Nonempty V] {α : ℝ} (hα1 : α ≤ 1)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    genReciprocalDistEigenvalues α (⊤ : SimpleGraph V) i = α * (Fintype.card V : ℝ) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = k + 1 := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hk_lt : k < Fintype.card V - 1 := by have := i.isLt; omega
  have hk1_lt : k + 1 < Fintype.card V := hk ▸ i.isLt
  have hget := congrArg (fun l : List ℝ ↦ l[k + 1]?)
    (ofFn_genReciprocalDistEigenvalues_top (V := V) hα1)
  simp only [List.getElem?_ofFn, hk1_lt, ↓reduceDIte, List.getElem?_cons_succ,
    List.getElem?_replicate, hk_lt, ↓reduceIte, Option.some.injEq] at hget
  rwa [show (⟨k + 1, hk1_lt⟩ : Fin (Fintype.card V)) = i from Fin.ext hk.symm] at hget

/-- Spectral radius of `RD_α(⊤)` for `0 ≤ α ≤ 1`: equals `|V| - 1`. -/
theorem genReciprocalDistSpectralRadius_top [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) - 1 := by
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
    genReciprocalDistEigenvalues_top_zero hα1]

/-- In any nonempty `r`-regular finite simple graph `G` (connected or disconnected), the largest
adjacency eigenvalue `G.adjEigenvalues 0` equals `r`. -/
theorem adjEigenvalues_zero_eq_degree_of_regular [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun u v ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    (v := Function.const V (1 : ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext u
  simp [hreg u]

/-- Characteristic polynomial of `a • I + b • A(G)` in terms of `G.adjEigenvalues`. -/
theorem charpoly_smul_one_add_smul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (a + b * G.adjEigenvalues i)) := by
  let hH := G.isHermitian_adjMatrix_real
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let U : Matrix V V ℝ := ↑hH.eigenvectorUnitary
  let d : V → ℝ := fun j ↦ a + b * hH.eigenvalues j
  have hU_apply : ∀ w k, U w k = (⇑(hH.eigenvectorBasis k) : V → ℝ) w := fun w k ↦
    hH.eigenvectorUnitary_apply w k
  have hmul : (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ) * U = U * Matrix.diagonal d := by
    ext u j
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) u
    simp only [Pi.smul_apply, smul_eq_mul] at heig
    have hAU : (G.adjMatrix ℝ * U) u j = hH.eigenvalues j * U u j := by
      calc
        (G.adjMatrix ℝ * U) u j = (G.adjMatrix ℝ *ᵥ fun w ↦ U w j) u := rfl
        _ = (G.adjMatrix ℝ *ᵥ (⇑(hH.eigenvectorBasis j) : V → ℝ)) u := by simp_rw [hU_apply]
        _ = hH.eigenvalues j * U u j := by rw [heig, hU_apply]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, hAU, Matrix.mul_diagonal, d, smul_eq_mul]
    ring
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hM : a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ = U * Matrix.diagonal d * star U := by
    calc
      a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ
        = (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ) * (U * star U) := by
            rw [hUU, Matrix.mul_one]
      _ = ((a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ) * U) * star U :=
            (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal d * star U := by rw [hmul]
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul, Matrix.charpoly_diagonal]
  refine Fintype.prod_equiv eqv.symm _ _ fun j ↦ ?_
  have hev : hH.eigenvalues j = G.adjEigenvalues (eqv.symm j) := by
    simp [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, eqv]
  simp [d, hev]

/-- Matrix formula for `RD_α(G)` on a connected `r`-regular graph of diameter at most `2`. -/
theorem genReciprocalDistMatrix_of_regular_diam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (α : ℝ) :
    genReciprocalDistMatrix α G =
      (1 / 2 : ℝ) •
        ((α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1) • (1 : Matrix V V ℝ) +
          (1 - α) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) +
          (1 - α) • G.adjMatrix ℝ) := by
  ext u v; by_cases huv : u = v
  · subst huv
    simp [reciprocalTransmission_of_regular_diam_le_two hG hreg hdiam, SimpleGraph.adjMatrix_apply]
    ring
  · have hRD := congrFun (congrFun (reciprocalDistMatrix_eq_of_diam_le_two hG hdiam) u) v
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply_ne huv, sub_zero, smul_eq_mul] at hRD
    simp only [genReciprocalDistMatrix_apply_ne α G huv, hRD, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero, zero_add]; ring

/-- Action of `RD_α(G)` on the all-ones vector for a connected `r`-regular graph of diameter at
most `2`. -/
theorem genReciprocalDistMatrix_mulVec_ones_of_regular_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (α : ℝ) :
    genReciprocalDistMatrix α G *ᵥ Function.const V (1 : ℝ) =
      (((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2) • Function.const V (1 : ℝ) := by
  ext u
  rw [genReciprocalDistMatrix_mulVec_const, one_mul,
    reciprocalTransmission_of_regular_diam_le_two hG hreg hdiam, Pi.smul_apply,
    Function.const_apply, smul_eq_mul, mul_one]

/-- Action of `RD_α(G)` on an adjacency eigenvector `x` orthogonal to the all-ones vector in a
connected `r`-regular graph of diameter at most `2`. -/
theorem genReciprocalDistMatrix_mulVec_of_orthog_ones {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (α μ : ℝ) {x : V → ℝ}
    (hx_adj : G.adjMatrix ℝ *ᵥ x = μ • x) (hx_orth : x ⬝ᵥ Function.const V (1 : ℝ) = 0) :
    genReciprocalDistMatrix α G *ᵥ x =
      ((α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * μ) / 2) • x := by
  have hsum_x : ∑ v : V, x v = 0 := by simpa [dotProduct, Function.const_apply] using hx_orth
  have hJx : Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ x = 0 := by
    ext u; simp [Matrix.mulVec, dotProduct, hsum_x]
  rw [genReciprocalDistMatrix_of_regular_diam_le_two hG hreg hdiam α, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hJx, smul_zero, add_zero, Matrix.smul_mulVec, hx_adj, smul_smul,
    ← add_smul, smul_smul]; congr 1; ring

/-- Exact characteristic polynomial of `RD_α(G)` for any connected `r`-regular graph `G` of
diameter at most `2`, in terms of `G.adjEigenvalues`. -/
theorem genReciprocalDistCharpoly_of_regular_diam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (α : ℝ) :
    genReciprocalDistCharpoly α G =
      (Polynomial.X - Polynomial.C (((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2)) *
        ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ :
            Fin (Fintype.card V)),
          (Polynomial.X - Polynomial.C
            ((α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 +
              (1 - α) * G.adjEigenvalues i) / 2)) := by
  let _ : Nonempty V := hG.nonempty
  let hH := G.isHermitian_adjMatrix_real
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let v₀ : V := eqv i₀
  have hρ_adj : G.adjEigenvalues i₀ = (r : ℝ) := adjEigenvalues_zero_eq_degree_of_regular hreg
  let U : Matrix V V ℝ := ↑hH.eigenvectorUnitary
  have hb_v₀_col : ∃ c : ℝ, c ≠ 0 ∧ (⇑(hH.eigenvectorBasis v₀) : V → ℝ) = Function.const V c := by
    let b₀ : V → ℝ := ⇑(hH.eigenvectorBasis v₀)
    have hb₀_ne : b₀ ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero v₀)
    have hb₀_eig : G.adjMatrix ℝ *ᵥ b₀ = (r : ℝ) • b₀ := by
      have he := hH.mulVec_eigenvectorBasis v₀
      have heval : hH.eigenvalues v₀ = G.adjEigenvalues i₀ := by
        simp [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, eqv, v₀, i₀]
      rwa [heval, hρ_adj] at he
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · obtain ⟨u₀⟩ := hG.nonempty
      exact ⟨b₀ u₀, fun h0 ↦ hb₀_ne (funext fun u ↦ Subsingleton.elim u u₀ ▸ h0),
        funext fun u ↦ Subsingleton.elim u u₀ ▸ rfl⟩
    · obtain ⟨c, hc⟩ := hG.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
        (fun _ ↦ zero_lt_one)
        (by
          ext u
          simp [hreg u])
        hb₀_eig
      refine ⟨c, fun h0 ↦ hb₀_ne (by simp [hc, h0]), funext fun u ↦ ?_⟩
      change b₀ u = c
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_one]
  obtain ⟨c₀, hc₀_ne, hb_v₀⟩ := hb_v₀_col
  have hb_orth : ∀ j : V, j ≠ v₀ →
      (⇑(hH.eigenvectorBasis j) : V → ℝ) ⬝ᵥ Function.const V (1 : ℝ) = 0 := fun j hj ↦ by
    have horth : inner ℝ (hH.eigenvectorBasis j) (hH.eigenvectorBasis v₀) = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hj
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hb_v₀] at horth
    have hdot : Function.const V c₀ ⬝ᵥ (⇑(hH.eigenvectorBasis j) : V → ℝ) =
        c₀ * ((⇑(hH.eigenvectorBasis j) : V → ℝ) ⬝ᵥ Function.const V (1 : ℝ)) := by
      simp [dotProduct, Function.const_apply, Finset.mul_sum, mul_comm]
    exact (mul_eq_zero.mp (hdot ▸ horth)).resolve_left hc₀_ne
  let eigVal : V → ℝ := fun j ↦
    if j = v₀ then ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2
    else (α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * hH.eigenvalues j) / 2
  have hmul_U : genReciprocalDistMatrix α G * U = U * Matrix.diagonal eigVal := by
    ext u j
    have hcol : (genReciprocalDistMatrix α G *ᵥ (⇑(hH.eigenvectorBasis j) : V → ℝ)) u =
        eigVal j * (⇑(hH.eigenvectorBasis j) : V → ℝ) u := by
      by_cases hj : j = v₀
      · subst hj
        rw [show (⇑(hH.eigenvectorBasis v₀) : V → ℝ) = c₀ • Function.const V (1 : ℝ) by
            ext w; simp [hb_v₀], Matrix.mulVec_smul,
          genReciprocalDistMatrix_mulVec_ones_of_regular_diam_le_two hG hreg hdiam α]
        simp [eigVal, mul_comm]
      · simpa [eigVal, hj] using congrFun (genReciprocalDistMatrix_mulVec_of_orthog_ones hG hreg
          hdiam α (hH.eigenvalues j) (hH.mulVec_eigenvectorBasis j) (hb_orth j hj)) u
    have hU_apply : ∀ w k, U w k = (⇑(hH.eigenvectorBasis k) : V → ℝ) w := fun w k ↦
      hH.eigenvectorUnitary_apply w k
    calc
      (genReciprocalDistMatrix α G * U) u j
        = (genReciprocalDistMatrix α G *ᵥ fun w ↦ U w j) u := rfl
      _ = (genReciprocalDistMatrix α G *ᵥ (⇑(hH.eigenvectorBasis j) : V → ℝ)) u := by
          simp_rw [hU_apply]
      _ = eigVal j * (⇑(hH.eigenvectorBasis j) : V → ℝ) u := hcol
      _ = U u j * eigVal j := by rw [hU_apply, mul_comm]
      _ = (U * Matrix.diagonal eigVal) u j := by rw [Matrix.mul_diagonal]
  have hRD_eq : genReciprocalDistMatrix α G = U * Matrix.diagonal eigVal * star U := by
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    calc
      genReciprocalDistMatrix α G
        = genReciprocalDistMatrix α G * (U * star U) := by rw [hUU, Matrix.mul_one]
      _ = (genReciprocalDistMatrix α G * U) * star U := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal eigVal * star U := by rw [hmul_U]
  rw [genReciprocalDistCharpoly_def, hRD_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul, Matrix.charpoly_diagonal,
    Fintype.prod_equiv eqv.symm _ (fun i ↦ Polynomial.X - Polynomial.C (eigVal (eqv i)))
      (fun j ↦ by simp), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  · simp [eigVal, v₀]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : eqv i ≠ v₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (eqv.injective h)
    have hev : hH.eigenvalues (eqv i) = G.adjEigenvalues i := by
      simp [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, eqv]
    simp [eigVal, hne, hev]

/-- Spectrum multiset of `RD_α(G)` for a connected `r`-regular graph `G` of diameter at most `2`. -/
theorem genReciprocalDistSpectrum_of_regular_diam_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) (α : ℝ) :
    genReciprocalDistSpectrum α G =
      (((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2) ::ₘ
        ((Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ :
            Fin (Fintype.card V))).val.map fun i ↦
          (α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * G.adjEigenvalues i) / 2) := by
  let _ : Nonempty V := hG.nonempty
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let f : Fin (Fintype.card V) → ℝ := fun i ↦
    (α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * G.adjEigenvalues i) / 2
  have hprod_ne : (∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [genReciprocalDistSpectrum_def,
    genReciprocalDistCharpoly_of_regular_diam_le_two hG hreg hdiam α,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
    Polynomial.roots_X_sub_C, Polynomial.roots_prod _ _ hprod_ne, Multiset.singleton_add]
  congr 1; simp [Polynomial.roots_X_sub_C]; rfl

/-- Largest eigenvalue of `RD_α(G)` (`0 ≤ α ≤ 1`) for a connected `r`-regular graph of diameter at
most `2`: equals `(|V| + r - 1) / 2`. -/
theorem genReciprocalDistEigenvalues_of_regular_diam_le_two_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistEigenvalues α G ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ =
      ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2 := by
  have : Nonempty V := hG.nonempty
  rw [← genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1]
  by_cases h1 : α < 1
  · rw [genReciprocalDistSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (genReciprocalDistMatrix_nonneg hα0 hα1 G) (fun _ ↦ zero_lt_one)
      (genReciprocalDistMatrix_mulVec_ones_of_regular_diam_le_two hG hreg hdiam α)
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.mp h1)
    subst hα_eq; rw [genReciprocalDistSpectralRadius_one]
    refine le_antisymm ?_ ?_
    · rw [maxReciprocalTransmission_def]
      exact Finset.sup'_le _ _ fun u _ ↦
        (reciprocalTransmission_of_regular_diam_le_two hG hreg hdiam u).le
    · obtain ⟨u₀⟩ := hG.nonempty
      exact (reciprocalTransmission_of_regular_diam_le_two hG hreg hdiam u₀).symm.le.trans
        (le_maxReciprocalTransmission G u₀)

/-- Spectral radius of `RD_α(G)` (`0 ≤ α ≤ 1`) for a connected `r`-regular graph of diameter at
most `2`: equals `(|V| + r - 1) / 2`. -/
theorem genReciprocalDistSpectralRadius_of_regular_diam_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α G = ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2 := by
  have : Nonempty V := hG.nonempty
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1,
    genReciprocalDistEigenvalues_of_regular_diam_le_two_zero hG hreg hdiam hα0 hα1]

/-- For `α ≤ 1` and `0 < i.val`, the `i`-th sorted eigenvalue of `RD_α(G)` for a connected
`r`-regular graph `G` of diameter at most `2` equals
`(α * |V| + α * r - 1 + (1 - α) * G.adjEigenvalues i) / 2`. -/
theorem genReciprocalDistEigenvalues_of_regular_diam_le_two_of_pos {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Connected) (hreg : G.IsRegularOfDegree r)
    (hdiam : ∀ u v : V, u ≠ v → G.dist u v ≤ 2) {α : ℝ} (hα1 : α ≤ 1)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    genReciprocalDistEigenvalues α G i =
      (α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * G.adjEigenvalues i) / 2 := by
  let _ : Nonempty V := hG.nonempty
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let g : Fin (Fintype.card V) → ℝ := fun j ↦
    if j.val = 0 then ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2
    else (α * (Fintype.card V : ℝ) + α * (r : ℝ) - 1 + (1 - α) * G.adjEigenvalues j) / 2
  have hρ_adj : G.adjEigenvalues i₀ = (r : ℝ) := adjEigenvalues_zero_eq_degree_of_regular hreg
  have hn_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hg_anti : Antitone g := fun a b hab ↦ by
    dsimp only [g]
    split_ifs with hb0 ha0 ha0
    · exact le_rfl
    · exact absurd (Nat.eq_zero_of_le_zero ((Fin.le_def.mp hab).trans hb0.le)) ha0
    · have hlam : G.adjEigenvalues b ≤ (r : ℝ) :=
        hρ_adj ▸ G.adjEigenvalues_antitone (Fin.zero_le b)
      nlinarith [sub_nonneg.mpr hα1]
    · have hlam := G.adjEigenvalues_antitone hab; nlinarith [sub_nonneg.mpr hα1]
  have hmset : Multiset.map (genReciprocalDistEigenvalues α G) Finset.univ.val =
      Multiset.map g Finset.univ.val := by
    rw [← genReciprocalDistSpectrum_eq_map_eigenvalues,
      genReciprocalDistSpectrum_of_regular_diam_le_two hG hreg hdiam α]
    have huniv : (Finset.univ : Finset (Fin (Fintype.card V))).val =
        i₀ ::ₘ (Finset.univ.erase i₀).val := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀)]
      exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
    conv_rhs => rw [huniv, Multiset.map_cons]
    congr 1; exact Multiset.map_congr rfl fun j hj ↦ by
      have hj0 : j.val ≠ 0 := fun h0 ↦
        (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1 (Fin.ext h0)
      simp only [g, hj0, ↓reduceIte]
  have hre : (⇑RCLike.re : ℝ → ℝ) = id := by ext; simp
  have hsort := (isHermitian_genReciprocalDistMatrix α G).sort_roots_charpoly_eq_eigenvalues₀
  rw [hre, Multiset.map_id, ← genReciprocalDistEigenvalues_def, ← genReciprocalDistCharpoly_def,
    ← genReciprocalDistSpectrum_def, genReciprocalDistSpectrum_eq_map_eigenvalues, hmset,
    Fin.univ_val_map, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hg_anti.sortedGE_ofFn)]
    at hsort
  have hfn : genReciprocalDistEigenvalues α G = g := List.ofFn_injective hsort.symm
  rw [hfn]; simp only [g, hi.ne', ↓reduceIte]

end CompleteAndRegularDiamTwo

/-! ### 2. Matrix Coronal and Matrix Determinant Lemma -/

section CoronalAndDeterminant

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *coronal* $\Gamma_M(\mu) = \mathbf{1}^T (\mu I - M)^{-1} \mathbf{1}$ of a real square
matrix `M` at `μ : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixCoronal (M : Matrix V V ℝ) (μ : ℝ) : ℝ :=
  (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ((μ • (1 : Matrix V V ℝ) - M)⁻¹ *ᵥ (fun _ : V ↦ (1 : ℝ)))

theorem matrixCoronal_def (M : Matrix V V ℝ) (μ : ℝ) :
    matrixCoronal M μ =
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ((μ • (1 : Matrix V V ℝ) - M)⁻¹ *ᵥ (fun _ : V ↦ (1 : ℝ))) := by rfl

/-- The coronal `matrixCoronal M μ` equals the sum of all entries of `(μ • 1 - M)⁻¹`. -/
theorem matrixCoronal_eq_sum (M : Matrix V V ℝ) (μ : ℝ) :
    matrixCoronal M μ = ∑ i : V, ∑ j : V, (μ • (1 : Matrix V V ℝ) - M)⁻¹ i j := by
  simp [matrixCoronal_def, dotProduct, Matrix.mulVec]

/-- The polynomial *adjugate coronal*
$\mathbf{1}^T \mathrm{adj}(X I - M) \mathbf{1} \in \mathbb{R}[X]$, giving the numerator of the
rational coronal $\Gamma_M(X)$. -/
@[nolint defsWithUnderscore]
noncomputable def adjugateCoronal (M : Matrix V V ℝ) : ℝ[X] :=
  (fun _ : V ↦ (1 : ℝ[X])) ⬝ᵥ (M.charmatrix.adjugate *ᵥ (fun _ : V ↦ (1 : ℝ[X])))

theorem adjugateCoronal_def (M : Matrix V V ℝ) :
    adjugateCoronal M =
      (fun _ : V ↦ (1 : ℝ[X])) ⬝ᵥ (M.charmatrix.adjugate *ᵥ (fun _ : V ↦ (1 : ℝ[X]))) := by rfl

/-- Evaluating `adjugateCoronal M` at any `μ : ℝ` gives `1 ⬝ᵥ ((μ • 1 - M).adjugate *ᵥ 1)`. -/
theorem eval_adjugateCoronal (M : Matrix V V ℝ) (μ : ℝ) :
    (adjugateCoronal M).eval μ =
      (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ
        ((μ • (1 : Matrix V V ℝ) - M).adjugate *ᵥ (fun _ : V ↦ (1 : ℝ))) := by
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom μ
  have hcm : φ.mapMatrix M.charmatrix = μ • (1 : Matrix V V ℝ) - M := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, φ]
    · simp [Matrix.charmatrix_apply_ne, hij, φ]
  have hadj : φ.mapMatrix M.charmatrix.adjugate = (μ • (1 : Matrix V V ℝ) - M).adjugate := by
    rw [RingHom.map_adjugate, hcm]
  change φ (adjugateCoronal M) = _
  simp only [adjugateCoronal_def, dotProduct, Matrix.mulVec, one_mul, mul_one, map_sum, ← hadj,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- When `μ • 1 - M` is invertible, `(adjugateCoronal M).eval μ` equals
`M.charpoly.eval μ * matrixCoronal M μ`. -/
theorem eval_adjugateCoronal_of_isUnit (M : Matrix V V ℝ) {μ : ℝ}
    (hU : IsUnit (μ • (1 : Matrix V V ℝ) - M)) :
    (adjugateCoronal M).eval μ = M.charpoly.eval μ * matrixCoronal M μ := by
  set A : Matrix V V ℝ := μ • (1 : Matrix V V ℝ) - M
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hadj_eq : A.adjugate = A.det • A⁻¹ := by
    calc
      A.adjugate = (A⁻¹ * A) * A.adjugate := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
      _ = A⁻¹ * (A * A.adjugate) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * (A.det • (1 : Matrix V V ℝ)) := by rw [Matrix.mul_adjugate]
      _ = A.det • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [eval_adjugateCoronal, hadj_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.eval_charpoly, ← matrixCoronal_def]
  congr 2; ext i j; simp [A, Matrix.one_apply, Matrix.diagonal_apply]

/-- Polynomial coronal identity for constant row-sum matrices: if every row sum of `M` equals `t`,
then `(X - C t) * adjugateCoronal M = |V| * M.charpoly`. -/
theorem mul_adjugateCoronal_of_row_sum_eq {M : Matrix V V ℝ} {t : ℝ}
    (hrow : ∀ i : V, ∑ j : V, M i j = t) :
    (Polynomial.X - Polynomial.C t) * adjugateCoronal M =
      (Fintype.card V : ℝ[X]) * M.charpoly := by
  let e : V → ℝ[X] := fun _ ↦ 1
  have hcm_e : M.charmatrix *ᵥ e = (Polynomial.X - Polynomial.C t) • e := by
    funext i
    simp only [Matrix.mulVec, dotProduct, e, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.charmatrix_apply_eq]
    have hoff : ∑ j ∈ Finset.univ.erase i, M.charmatrix i j =
        -Polynomial.C (∑ j ∈ Finset.univ.erase i, M i j) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ Matrix.charmatrix_apply_ne _ _ _
        (Finset.mem_erase.mp hj).1.symm
    rw [hoff, ← hrow i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_add]
    ring
  have hadj_e : (Polynomial.X - Polynomial.C t) • (M.charmatrix.adjugate *ᵥ e) =
      M.charpoly • e := by
    calc
      (Polynomial.X - Polynomial.C t) • (M.charmatrix.adjugate *ᵥ e)
        = M.charmatrix.adjugate *ᵥ ((Polynomial.X - Polynomial.C t) • e) :=
            (Matrix.mulVec_smul _ _ _).symm
      _ = M.charmatrix.adjugate *ᵥ (M.charmatrix *ᵥ e) := by rw [← hcm_e]
      _ = (M.charmatrix.adjugate * M.charmatrix) *ᵥ e := Matrix.mulVec_mulVec _ _ _
      _ = (M.charmatrix.det • (1 : Matrix V V ℝ[X])) *ᵥ e := by rw [Matrix.adjugate_mul]
      _ = M.charpoly • e := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have hdot := congrArg (e ⬝ᵥ ·) hadj_e
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
  have hee : e ⬝ᵥ e = (Fintype.card V : ℝ[X]) := by simp [dotProduct, e]
  rw [← adjugateCoronal_def, hee, mul_comm M.charpoly] at hdot
  exact hdot

/-- Constant row-sum coronal formula: if every row sum of `M` equals `t` and `μ • 1 - M` is
invertible, then `matrixCoronal M μ = |V| / (μ - t)`. -/
theorem matrixCoronal_of_row_sum_eq {M : Matrix V V ℝ} {t μ : ℝ}
    (hrow : ∀ i : V, ∑ j : V, M i j = t) (hU : IsUnit (μ • (1 : Matrix V V ℝ) - M)) :
    matrixCoronal M μ = (Fintype.card V : ℝ) / (μ - t) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [matrixCoronal_def]
  · set A : Matrix V V ℝ := μ • (1 : Matrix V V ℝ) - M
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
    let e : V → ℝ := fun _ ↦ 1
    have hAe : A *ᵥ e = (μ - t) • e := by
      rw [show A = μ • (1 : Matrix V V ℝ) - M from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, e, mul_one, hrow i,
        smul_eq_mul]
    have hinv_e : e = (μ - t) • (A⁻¹ *ᵥ e) := by
      calc
        e = (A⁻¹ * A) *ᵥ e := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ e) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (μ - t) • (A⁻¹ *ᵥ e) := by rw [hAe, Matrix.mulVec_smul]
    obtain ⟨v₀⟩ := hV
    have hne : μ - t ≠ 0 := by
      intro h0
      have hv₀ := congrFun hinv_e v₀
      simp [e, h0] at hv₀
    have hdot := congrArg (e ⬝ᵥ ·) hinv_e
    rw [dotProduct_smul, smul_eq_mul] at hdot
    have hee : e ⬝ᵥ e = (Fintype.card V : ℝ) := by simp [dotProduct, e]
    rw [hee, ← matrixCoronal_def] at hdot
    exact eq_div_of_mul_eq hne (by linarith)

/-- The *Matrix Determinant Lemma*: for an invertible matrix `M` over a commutative ring `R` and
vectors `x, y`, `(M + vecMulVec x y).det = (1 + y ⬝ᵥ (M⁻¹ *ᵥ x)) * M.det`. -/
theorem det_add_vecMulVec_eq {R : Type*} [CommRing R] {M : Matrix V V R} (hM : IsUnit M)
    (x y : V → R) :
    (M + Matrix.vecMulVec x y).det = (1 + y ⬝ᵥ (M⁻¹ *ᵥ x)) * M.det := by
  rw [Matrix.det_add_vecMulVec hM, mul_comm]

end CoronalAndDeterminant

/-! ### 3. Complete Join Block Decomposition and Characteristic Polynomial -/

section JoinMetricAndBlock

variable {V₁ V₂ : Type*}

/-- The complete join `G₁.join G₂` of two graphs on nonempty vertex sets is connected. -/
theorem connected_join [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.join G₂).Connected := by
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  obtain ⟨w₀⟩ := ‹Nonempty V₂›
  refine ⟨fun x y ↦ ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact (SimpleGraph.join_adj_inl_inr u w₀).reachable.trans
        (SimpleGraph.join_adj_inr_inl w₀ v).reachable
    | inr w => exact (SimpleGraph.join_adj_inl_inr u w).reachable
  | inr u =>
    cases y with
    | inl v => exact (SimpleGraph.join_adj_inr_inl u v).reachable
    | inr w =>
      exact (SimpleGraph.join_adj_inr_inl u u₀).reachable.trans
        (SimpleGraph.join_adj_inl_inr u₀ w).reachable

/-- Distance between a left vertex and a right vertex in `G₁.join G₂` is `1`. -/
@[simp] theorem dist_join_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (w : V₂) :
    (G₁.join G₂).dist (Sum.inl u) (Sum.inr w) = 1 :=
  (G₁.join G₂).dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl_inr u w)

/-- Distance between a right vertex and a left vertex in `G₁.join G₂` is `1`. -/
@[simp] theorem dist_join_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (w : V₂) (u : V₁) :
    (G₁.join G₂).dist (Sum.inr w) (Sum.inl u) = 1 :=
  (G₁.join G₂).dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inr_inl w u)

/-- Exact distance between two left vertices in `G₁.join G₂` when `V₂` is nonempty. -/
theorem dist_join_inl_inl [DecidableEq V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) (u v : V₁) :
    (G₁.join G₂).dist (Sum.inl u) (Sum.inl v) =
      if u = v then 0 else if G₁.Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G₁.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact (G₁.join G₂).dist_eq_one_iff_adj.mpr (SimpleGraph.join_adj_inl.mpr hadj)
    · simp only [hadj, ↓reduceIte]
      obtain ⟨w₀⟩ := ‹Nonempty V₂›
      let p : (G₁.join G₂).Walk (Sum.inl u) (Sum.inl v) :=
        .cons (SimpleGraph.join_adj_inl_inr u w₀) (.cons (SimpleGraph.join_adj_inr_inl w₀ v) .nil)
      have hle2 : (G₁.join G₂).dist (Sum.inl u) (Sum.inl v) ≤ 2 := (G₁.join G₂).dist_le p
      have : Nonempty V₁ := ⟨u⟩
      have hpos : 0 < (G₁.join G₂).dist (Sum.inl u) (Sum.inl v) :=
        (connected_join G₁ G₂).pos_dist_of_ne (Sum.inl_injective.ne huv)
      have hne1 : (G₁.join G₂).dist (Sum.inl u) (Sum.inl v) ≠ 1 := fun h1 ↦
        hadj (SimpleGraph.join_adj_inl.mp ((G₁.join G₂).dist_eq_one_iff_adj.mp h1))
      omega

/-- Exact distance between two right vertices in `G₁.join G₂` when `V₁` is nonempty. -/
theorem dist_join_inr_inr [Nonempty V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (u v : V₂) :
    (G₁.join G₂).dist (Sum.inr u) (Sum.inr v) =
      if u = v then 0 else if G₂.Adj u v then 1 else 2 := by
  classical
  have hiso := (SimpleGraph.Iso.joinComm : G₁.join G₂ ≃g G₂.join G₁).dist_eq (Sum.inr u) (Sum.inr v)
  simpa using hiso.symm.trans (dist_join_inl_inl G₂ G₁ u v)

/-- Every pair of vertices in `G₁.join G₂` (`[Nonempty V₁] [Nonempty V₂]`) has distance at most `2`.
-/
theorem dist_join_le_two [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x y : V₁ ⊕ V₂) : (G₁.join G₂).dist x y ≤ 2 := by
  classical
  cases x with
  | inl u =>
    cases y with
    | inl v => rw [dist_join_inl_inl]; split_ifs <;> omega
    | inr w => rw [dist_join_inl_inr]; omega
  | inr u =>
    cases y with
    | inl v => rw [dist_join_inr_inl]; omega
    | inr w => rw [dist_join_inr_inr]; split_ifs <;> omega

end JoinMetricAndBlock

section JoinTransmission

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Reciprocal transmission of a left vertex `Sum.inl u` in `G₁.join G₂`. -/
theorem reciprocalTransmission_join_inl [Nonempty V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) (u : V₁) :
    reciprocalTransmission (G₁.join G₂) (Sum.inl u) =
      (Fintype.card V₂ : ℝ) + ((Fintype.card V₁ : ℝ) - 1 + (G₁.degree u : ℝ)) / 2 := by
  classical
  have : Nonempty V₁ := ⟨u⟩
  rw [reciprocalTransmission_def, Fintype.sum_sum_type]
  have hright : ∑ w : V₂, reciprocalDistMatrix (G₁.join G₂) (Sum.inl u) (Sum.inr w) =
      (Fintype.card V₂ : ℝ) := by simp [reciprocalDistMatrix_apply]
  have hleft : ∑ v : V₁, reciprocalDistMatrix (G₁.join G₂) (Sum.inl u) (Sum.inl v) =
      ((Fintype.card V₁ : ℝ) - 1 + (G₁.degree u : ℝ)) / 2 := by
    have hterm : ∀ v : V₁, reciprocalDistMatrix (G₁.join G₂) (Sum.inl u) (Sum.inl v) =
        (1 / 2 : ℝ) * ((1 - if u = v then (1 : ℝ) else 0) + G₁.adjMatrix ℝ u v) := fun v ↦ by
      rw [reciprocalDistMatrix_apply, dist_join_inl_inl, SimpleGraph.adjMatrix_apply]
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ↓reduceIte]; split_ifs <;> norm_num
    simp_rw [hterm]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hadj : ∑ v : V₁, G₁.adjMatrix ℝ u v = (G₁.degree u : ℝ) := by
      have h := G₁.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
      simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] at h
      exact h
    rw [hadj]; ring
  rw [hleft, hright]; ring

/-- Reciprocal transmission of a right vertex `Sum.inr w` in `G₁.join G₂`. -/
theorem reciprocalTransmission_join_inr [Nonempty V₁] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (w : V₂) :
    reciprocalTransmission (G₁.join G₂) (Sum.inr w) =
      (Fintype.card V₁ : ℝ) + ((Fintype.card V₂ : ℝ) - 1 + (G₂.degree w : ℝ)) / 2 := by
  have hiso := Iso.reciprocalTransmission_eq
    (SimpleGraph.Iso.joinComm : G₂.join G₁ ≃g G₁.join G₂) (Sum.inl w)
  simpa using hiso.trans (reciprocalTransmission_join_inl G₂ G₁ w)

end JoinTransmission

section JoinCharpoly

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Auxiliary matrix $M(G) = \frac{1}{2}[(|V|\alpha - 1) I + (1 - \alpha) J + A_\alpha(G)]$ used in
the block decomposition of $RD_\alpha(G_1 \vee G_2)$. -/
@[nolint defsWithUnderscore]
noncomputable def joinAuxMatrix {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (1 / 2 : ℝ) •
    (((Fintype.card V : ℝ) * α - 1) • (1 : Matrix V V ℝ) +
      (1 - α) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) +
      G.convexAdjMatrix α)

theorem joinAuxMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    joinAuxMatrix α G =
      (1 / 2 : ℝ) •
        (((Fintype.card V : ℝ) * α - 1) • (1 : Matrix V V ℝ) +
          (1 - α) • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) +
          G.convexAdjMatrix α) := by rfl

@[simp, grind =]
theorem joinAuxMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    joinAuxMatrix α G u u = α * ((Fintype.card V : ℝ) - 1 + (G.degree u : ℝ)) / 2 := by
  simp [joinAuxMatrix_def]; ring

@[simp, grind =]
theorem joinAuxMatrix_apply_ne {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : u ≠ v) :
    joinAuxMatrix α G u v = (1 - α) * (if G.Adj u v then 1 else 1 / 2) := by
  rw [joinAuxMatrix_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne h, Matrix.of_apply,
    SimpleGraph.convexAdjMatrix_apply_ne G α h, smul_eq_mul, mul_zero, zero_add]
  split_ifs <;> ring

/-- Block decomposition of `genReciprocalDistMatrix α (G₁.join G₂)` on `(V₁ ⊕ V₂) × (V₁ ⊕ V₂)`. -/
theorem genReciprocalDistMatrix_join_eq_fromBlocks [Nonempty V₁] [Nonempty V₂] (α : ℝ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    genReciprocalDistMatrix α (G₁.join G₂) =
      Matrix.fromBlocks
        ((α * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ) + joinAuxMatrix α G₁)
        ((1 - α) • Matrix.of (fun _ : V₁ ↦ fun _ : V₂ ↦ (1 : ℝ)))
        ((1 - α) • Matrix.of (fun _ : V₂ ↦ fun _ : V₁ ↦ (1 : ℝ)))
        ((α * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) + joinAuxMatrix α G₂) := by
  ext (u₁ | u₂) (v₁ | v₂)
  · by_cases h : u₁ = v₁
    · subst h; simp [reciprocalTransmission_join_inl]; ring
    · rw [genReciprocalDistMatrix_apply_ne α (G₁.join G₂) (Sum.inl_injective.ne h)]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne h, smul_eq_mul, mul_zero, zero_add, joinAuxMatrix_apply_ne α G₁ h,
        reciprocalDistMatrix_apply, dist_join_inl_inl, h, ↓reduceIte]
      split_ifs <;> norm_num
  · rw [genReciprocalDistMatrix_apply_ne α (G₁.join G₂) Sum.inl_ne_inr]
    simp [reciprocalDistMatrix_apply]
  · rw [genReciprocalDistMatrix_apply_ne α (G₁.join G₂) Sum.inr_ne_inl]
    simp [reciprocalDistMatrix_apply]
  · by_cases h : u₂ = v₂
    · subst h; simp [reciprocalTransmission_join_inr]; ring
    · rw [genReciprocalDistMatrix_apply_ne α (G₁.join G₂) (Sum.inr_injective.ne h)]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne h, smul_eq_mul, mul_zero, zero_add, joinAuxMatrix_apply_ne α G₂ h,
        reciprocalDistMatrix_apply, dist_join_inr_inr, h, ↓reduceIte]
      split_ifs <;> norm_num

private lemma aeval_eq_comp (q p : ℝ[X]) : Polynomial.aeval q p = p.comp q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, Polynomial.algebraMap_eq]

private lemma charmatrix_smul_one_add {V : Type*} [Fintype V] [DecidableEq V] (c : ℝ)
    (M : Matrix V V ℝ) :
    (c • (1 : Matrix V V ℝ) + M).charmatrix =
      (Polynomial.aeval (Polynomial.X - Polynomial.C c : ℝ[X])).toRingHom.mapMatrix
        M.charmatrix := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, map_add, sub_sub, RingHom.mapMatrix_apply,
      Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.algebraMap_eq]
  · simp [Matrix.charmatrix_apply_ne, hij, RingHom.mapMatrix_apply, Polynomial.algebraMap_eq]

/-- Shifting a matrix by `c • 1` composes its characteristic polynomial with `X - C c`. -/
theorem det_charmatrix_smul_one_add {V : Type*} [Fintype V] [DecidableEq V] (c : ℝ)
    (M : Matrix V V ℝ) :
    (c • (1 : Matrix V V ℝ) + M).charpoly =
      M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  change (c • (1 : Matrix V V ℝ) + M).charmatrix.det = _
  rw [charmatrix_smul_one_add, ← RingHom.map_det]
  exact aeval_eq_comp (Polynomial.X - Polynomial.C c) M.charpoly

private lemma adjugateCoronal_charmatrix_smul_one_add {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (M : Matrix V V ℝ) :
    (fun _ : V ↦ (1 : ℝ[X])) ⬝ᵥ
        ((c • (1 : Matrix V V ℝ) + M).charmatrix.adjugate *ᵥ (fun _ : V ↦ (1 : ℝ[X]))) =
      (adjugateCoronal M).comp (Polynomial.X - Polynomial.C c) := by
  let φ : ℝ[X] →+* ℝ[X] := (Polynomial.aeval (Polynomial.X - Polynomial.C c : ℝ[X])).toRingHom
  have hadj : (c • (1 : Matrix V V ℝ) + M).charmatrix.adjugate =
      φ.mapMatrix M.charmatrix.adjugate := by
    rw [charmatrix_smul_one_add, ← RingHom.map_adjugate]
  rw [← aeval_eq_comp (Polynomial.X - Polynomial.C c) (adjugateCoronal M)]
  change _ = φ (adjugateCoronal M)
  simp only [adjugateCoronal_def, dotProduct, Matrix.mulVec, one_mul, mul_one, map_sum, hadj,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- **Characteristic polynomial of a complete join** (`RD_α(G₁.join G₂)`): exact polynomial
identity in `ℝ[X]` in terms of `joinAuxMatrix` and `adjugateCoronal`. -/
theorem genReciprocalDistCharpoly_join [Nonempty V₁] [Nonempty V₂] (α : ℝ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    genReciprocalDistCharpoly α (G₁.join G₂) =
      ((joinAuxMatrix α G₁).charpoly.comp
          (Polynomial.X - Polynomial.C (α * (Fintype.card V₂ : ℝ)))) *
        ((joinAuxMatrix α G₂).charpoly.comp
          (Polynomial.X - Polynomial.C (α * (Fintype.card V₁ : ℝ)))) -
      Polynomial.C ((1 - α) ^ 2) *
        ((adjugateCoronal (joinAuxMatrix α G₁)).comp
          (Polynomial.X - Polynomial.C (α * (Fintype.card V₂ : ℝ)))) *
        ((adjugateCoronal (joinAuxMatrix α G₂)).comp
          (Polynomial.X - Polynomial.C (α * (Fintype.card V₁ : ℝ)))) := by
  set A₁ := ((α * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ) + joinAuxMatrix α G₁).charmatrix
  set A₂ := ((α * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) + joinAuxMatrix α G₂).charmatrix
  let u₁ : V₁ → ℝ[X] := fun _ ↦ Polynomial.C (1 - α)
  let v₁ : V₁ → ℝ[X] := fun _ ↦ 1
  let u₂ : V₂ → ℝ[X] := fun _ ↦ Polynomial.C (1 - α)
  let v₂ : V₂ → ℝ[X] := fun _ ↦ 1
  have hcm : (genReciprocalDistMatrix α (G₁.join G₂)).charmatrix =
      Matrix.fromBlocks A₁ (-Matrix.vecMulVec u₁ v₂) (-Matrix.vecMulVec u₂ v₁) A₂ := by
    rw [genReciprocalDistMatrix_join_eq_fromBlocks]
    ext (i₁ | i₂) (j₁ | j₂)
    · by_cases h : i₁ = j₁
      · subst h; simp [A₁, Matrix.charmatrix_apply_eq]
      · simp [A₁, Matrix.charmatrix_apply_ne, h]
    · simp [Matrix.charmatrix_apply_ne, Matrix.vecMulVec_apply, u₁, v₂]
    · simp [Matrix.charmatrix_apply_ne, Matrix.vecMulVec_apply, u₂, v₁]
    · by_cases h : i₂ = j₂
      · subst h; simp [A₂, Matrix.charmatrix_apply_eq]
      · simp [A₂, Matrix.charmatrix_apply_ne, h]
  have hu₁ : u₁ = Polynomial.C (1 - α) • v₁ := by ext; simp [u₁, v₁]
  have hu₂ : u₂ = Polynomial.C (1 - α) • v₂ := by ext; simp [u₂, v₂]
  rw [genReciprocalDistCharpoly_def, Matrix.charpoly, hcm, Matrix.det_fromBlocks_neg_vecMulVec,
    hu₁, hu₂, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  change ((α * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ) + joinAuxMatrix α G₁).charpoly *
      ((α * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) + joinAuxMatrix α G₂).charpoly - _ = _
  rw [det_charmatrix_smul_one_add, det_charmatrix_smul_one_add,
    adjugateCoronal_charmatrix_smul_one_add, adjugateCoronal_charmatrix_smul_one_add,
    show Polynomial.C ((1 - α) ^ 2) = Polynomial.C (1 - α) * Polynomial.C (1 - α) by
      rw [← map_mul, sq]]
  ring

/-- Scalar evaluation form of the complete-join characteristic polynomial in terms of
`matrixCoronal` whenever `(μ - α * |V₂|) • 1 - M₁` and `(μ - α * |V₁|) • 1 - M₂` are invertible. -/
theorem eval_genReciprocalDistCharpoly_join [Nonempty V₁] [Nonempty V₂] (α : ℝ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    {μ : ℝ}
    (hU₁ : IsUnit ((μ - α * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ) - joinAuxMatrix α G₁))
    (hU₂ : IsUnit ((μ - α * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - joinAuxMatrix α G₂)) :
    (genReciprocalDistCharpoly α (G₁.join G₂)).eval μ =
      (joinAuxMatrix α G₁).charpoly.eval (μ - α * (Fintype.card V₂ : ℝ)) *
        (joinAuxMatrix α G₂).charpoly.eval (μ - α * (Fintype.card V₁ : ℝ)) *
        (1 - (1 - α) ^ 2 *
          matrixCoronal (joinAuxMatrix α G₁) (μ - α * (Fintype.card V₂ : ℝ)) *
          matrixCoronal (joinAuxMatrix α G₂) (μ - α * (Fintype.card V₁ : ℝ))) := by
  rw [genReciprocalDistCharpoly_join]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_C, eval_adjugateCoronal_of_isUnit _ hU₁, eval_adjugateCoronal_of_isUnit _ hU₂]
  ring

end JoinCharpoly

end Papers.arxiv_2204_03787
