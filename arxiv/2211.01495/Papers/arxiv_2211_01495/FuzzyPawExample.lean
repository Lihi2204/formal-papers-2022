/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v1,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01495.Kemeny
public import Papers.arxiv_2211_01495.TraceSumsAndBounds
public import Papers.arxiv_2211_01495.Twins

import Papers.arxiv_2211_01495.RationalCore

/-!
# Fuzzy Paw Graph (`Fin 5`): Simple Spectrum, Complete Edge-Derivative Tables, and Kemeny Values

Formalization of Example `\ref{derivatives}` / Figures `\ref{fig:ex1}` and `\ref{fig:fuzzy paw}`
from *On the Edge Derivative of the Normalized Laplacian with Applications to Kemeny's Constant*
(`arXiv:2211.01495v1`), under standard Lean axioms:

- Definition of `fuzzyPawGraph` on `Fin 5` (triangle `{0, 1, 2}` with two pendant leaves `3, 4`
  attached to `2`), connectivity, degrees `(2, 2, 4, 1, 1)`, true twins `{0, 1}`, and false twins
  `{3, 4}`.
- Explicit orthogonal eigenbasis (`fuzzyPawEigenvalue`, `fuzzyPawEigenvector`), simplicity of every
  eigenvalue in `{0, 1, 3 / 2, (5 + √5) / 4, (5 - √5) / 4}`, and full spectrum characterization.
- Complete 50-entry normalized Laplacian edge-derivative tables across all five edges and all five
  non-edges at `λ ∈ {0, 1, 3 / 2, (5 + √5) / 4, (5 - √5) / 4}`, including exact `ℚ(√5)` values and
  `< 1 / 200` verification of all 20 printed 2-decimal approximations.
- Column-sum (over edges) and row-sum (over eigenvalues) vanishing, exact Kemeny constant `11 / 3`,
  and exact Kemeny edge derivatives on all five edges (`13 / 45`, `-11 / 45`, `1 / 10`).

## Main declarations

- `Papers.arxiv_2211_01495.fuzzyPawGraph`, `Papers.arxiv_2211_01495.fuzzyPawGraph_def`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_connected`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_degrees`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_isTrueTwin_zero_one`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_isFalseTwin_three_four`.
- `Papers.arxiv_2211_01495.fuzzyPawEigenvalue`,
  `Papers.arxiv_2211_01495.fuzzyPawEigenvalue_def`,
  `Papers.arxiv_2211_01495.fuzzyPawEigenvector`,
  `Papers.arxiv_2211_01495.fuzzyPawEigenvector_def`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_orthogonal_eigenvectors`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_finrank_eigenspaces`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_spectrum_iff`.
- `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_zero`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_one_three_four`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_one_edges`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_one_other_nonedges`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_three_halves_zero_one`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_three_halves_edges`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_three_halves_nonedges`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_sqrt5_pos`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_sqrt5_neg`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_normLapEdgeDeriv_sqrt5_approx`.
- `Papers.arxiv_2211_01495.fuzzyPawGraph_column_sum_edges`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_row_sum_spectrum`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_kemenyConstant`,
  `Papers.arxiv_2211_01495.fuzzyPawGraph_kemenyEdgeDeriv_edges`.

## Source correspondence

- `main.tex`:
  - Figure `\ref{fig:ex1}`, Example `\ref{derivatives}`, and edge/non-edge tables (lines 331–394).
  - Figure `\ref{fig:fuzzy paw}` and Section 2.4 twin tightness discussion (lines 808–874).
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

section FuzzyPawGraph

/-- The five-vertex fuzzy paw graph on `Fin 5`: triangle `{0, 1, 2}` together with two pendant
leaves `3` and `4` attached to vertex `2`. -/
def fuzzyPawGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4)}

/-- Definitional characterization of `fuzzyPawGraph`. -/
theorem fuzzyPawGraph_def :
    fuzzyPawGraph = SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4)} := by
  rfl

/-- Decidable adjacency relation on `fuzzyPawGraph`. -/
instance instDecidableRelFuzzyPawGraphAdj : DecidableRel fuzzyPawGraph.Adj := by
  intro u v
  rw [fuzzyPawGraph_def]
  infer_instance

/-- The fuzzy paw graph `fuzzyPawGraph` is connected. -/
theorem fuzzyPawGraph_connected : fuzzyPawGraph.Connected := by
  have hreach2 : ∀ u : Fin 5, fuzzyPawGraph.Reachable 2 u := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact ⟨fun u v ↦ (hreach2 u).symm.trans (hreach2 v)⟩

/-- Vertex degrees `(2, 2, 4, 1, 1)` of `fuzzyPawGraph`. -/
theorem fuzzyPawGraph_degrees :
    fuzzyPawGraph.degree 0 = 2 ∧
    fuzzyPawGraph.degree 1 = 2 ∧
    fuzzyPawGraph.degree 2 = 4 ∧
    fuzzyPawGraph.degree 3 = 1 ∧
    fuzzyPawGraph.degree 4 = 1 := by
  decide

/-- Vertices `0` and `1` are connected (true) twins in `fuzzyPawGraph`. -/
theorem fuzzyPawGraph_isTrueTwin_zero_one : fuzzyPawGraph.IsTrueTwin 0 1 := by
  decide

/-- Vertices `3` and `4` are non-adjacent (false) twins in `fuzzyPawGraph`. -/
theorem fuzzyPawGraph_isFalseTwin_three_four : fuzzyPawGraph.IsFalseTwin 3 4 := by
  decide

/-- Ordered five-element eigenvalue tuple `((5 + √5)/4, 3/2, 1, (5 - √5)/4, 0)` of
`fuzzyPawGraph.normLapMatrix` in strictly decreasing order. -/
def fuzzyPawEigenvalue : Fin 5 → ℝ :=
  ![(5 + Real.sqrt 5) / 4, 3 / 2, 1, (5 - Real.sqrt 5) / 4, 0]

/-- Definitional characterization of `fuzzyPawEigenvalue`. -/
theorem fuzzyPawEigenvalue_def :
    fuzzyPawEigenvalue = ![(5 + Real.sqrt 5) / 4, 3 / 2, 1, (5 - Real.sqrt 5) / 4, 0] := by
  rfl

@[simp]
theorem fuzzyPawEigenvalue_zero : fuzzyPawEigenvalue 0 = (5 + Real.sqrt 5) / 4 := by rfl

@[simp]
theorem fuzzyPawEigenvalue_one : fuzzyPawEigenvalue 1 = 3 / 2 := by rfl

@[simp]
theorem fuzzyPawEigenvalue_two : fuzzyPawEigenvalue 2 = 1 := by rfl

@[simp]
theorem fuzzyPawEigenvalue_three : fuzzyPawEigenvalue 3 = (5 - Real.sqrt 5) / 4 := by rfl

@[simp]
theorem fuzzyPawEigenvalue_four : fuzzyPawEigenvalue 4 = 0 := by rfl

/-- Explicit nonzero orthogonal eigenvectors of `fuzzyPawGraph.normLapMatrix` corresponding to
`fuzzyPawEigenvalue`. -/
def fuzzyPawEigenvector : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
  ![WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4),
      Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4), 4 * ((5 + Real.sqrt 5) / 4) - 3,
      1 - 2 * ((5 + Real.sqrt 5) / 4), 1 - 2 * ((5 + Real.sqrt 5) / 4)],
    WithLp.toLp 2 ![1, -1, 0, 0, 0], WithLp.toLp 2 ![0, 0, 0, 1, -1],
    WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4),
      Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4), 4 * ((5 - Real.sqrt 5) / 4) - 3,
      1 - 2 * ((5 - Real.sqrt 5) / 4), 1 - 2 * ((5 - Real.sqrt 5) / 4)],
    WithLp.toLp 2 fun u ↦ Real.sqrt (fuzzyPawGraph.degree u)]

/-- Definitional characterization of `fuzzyPawEigenvector`. -/
theorem fuzzyPawEigenvector_def :
    fuzzyPawEigenvector =
      ![WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4),
          Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4), 4 * ((5 + Real.sqrt 5) / 4) - 3,
          1 - 2 * ((5 + Real.sqrt 5) / 4), 1 - 2 * ((5 + Real.sqrt 5) / 4)],
        WithLp.toLp 2 ![1, -1, 0, 0, 0], WithLp.toLp 2 ![0, 0, 0, 1, -1],
        WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4),
          Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4), 4 * ((5 - Real.sqrt 5) / 4) - 3,
          1 - 2 * ((5 - Real.sqrt 5) / 4), 1 - 2 * ((5 - Real.sqrt 5) / 4)],
        WithLp.toLp 2 fun u ↦ Real.sqrt (fuzzyPawGraph.degree u)] := by rfl

@[simp]
theorem fuzzyPawEigenvector_zero :
    fuzzyPawEigenvector 0 =
      WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4),
        Real.sqrt 2 * (1 - (5 + Real.sqrt 5) / 4), 4 * ((5 + Real.sqrt 5) / 4) - 3,
        1 - 2 * ((5 + Real.sqrt 5) / 4), 1 - 2 * ((5 + Real.sqrt 5) / 4)] := by rfl

@[simp]
theorem fuzzyPawEigenvector_one :
    fuzzyPawEigenvector 1 = WithLp.toLp 2 ![1, -1, 0, 0, 0] := by rfl

@[simp]
theorem fuzzyPawEigenvector_two :
    fuzzyPawEigenvector 2 = WithLp.toLp 2 ![0, 0, 0, 1, -1] := by rfl

@[simp]
theorem fuzzyPawEigenvector_three :
    fuzzyPawEigenvector 3 =
      WithLp.toLp 2 ![Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4),
        Real.sqrt 2 * (1 - (5 - Real.sqrt 5) / 4), 4 * ((5 - Real.sqrt 5) / 4) - 3,
        1 - 2 * ((5 - Real.sqrt 5) / 4), 1 - 2 * ((5 - Real.sqrt 5) / 4)] := by rfl

@[simp]
theorem fuzzyPawEigenvector_four :
    fuzzyPawEigenvector 4 = WithLp.toLp 2 fun u ↦ Real.sqrt (fuzzyPawGraph.degree u) := by rfl

private lemma fuzzyPaw_sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hs4 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    hs9 ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma fuzzyPawGraph_normLapMatrix_eq :
    fuzzyPawGraph.normLapMatrix =
      !![(1 : ℝ), -1 / 2, -(2 * Real.sqrt 2)⁻¹, 0, 0;
         -1 / 2, 1, -(2 * Real.sqrt 2)⁻¹, 0, 0;
         -(2 * Real.sqrt 2)⁻¹, -(2 * Real.sqrt 2)⁻¹, 1, -1 / 2, -1 / 2;
         0, 0, -1 / 2, 1, 0;
         0, 0, -1 / 2, 0, 1] := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := fuzzyPawGraph_degrees
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs22 : Real.sqrt ((2 : ℝ) * 2) = 2 := by norm_num [hs4]
  have hs24 : Real.sqrt ((2 : ℝ) * 4) = 2 * Real.sqrt 2 := by
    rw [mul_comm (2 : ℝ) 4, Real.sqrt_mul (by norm_num), hs4]
  have hs42 : Real.sqrt ((4 : ℝ) * 2) = 2 * Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num), hs4]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Fin.reduceFinMk, hd0, hd1, hd2, hd3, hd4, hs4, hs22, hs24, hs42,
      show fuzzyPawGraph.Adj 0 1 by decide, show fuzzyPawGraph.Adj 0 2 by decide,
      show ¬ fuzzyPawGraph.Adj 0 3 by decide, show ¬ fuzzyPawGraph.Adj 0 4 by decide,
      show fuzzyPawGraph.Adj 1 0 by decide, show fuzzyPawGraph.Adj 1 2 by decide,
      show ¬ fuzzyPawGraph.Adj 1 3 by decide, show ¬ fuzzyPawGraph.Adj 1 4 by decide,
      show fuzzyPawGraph.Adj 2 0 by decide, show fuzzyPawGraph.Adj 2 1 by decide,
      show fuzzyPawGraph.Adj 2 3 by decide, show fuzzyPawGraph.Adj 2 4 by decide,
      show ¬ fuzzyPawGraph.Adj 3 0 by decide, show ¬ fuzzyPawGraph.Adj 3 1 by decide,
      show fuzzyPawGraph.Adj 3 2 by decide, show ¬ fuzzyPawGraph.Adj 3 4 by decide,
      show ¬ fuzzyPawGraph.Adj 4 0 by decide, show ¬ fuzzyPawGraph.Adj 4 1 by decide,
      show fuzzyPawGraph.Adj 4 2 by decide, show ¬ fuzzyPawGraph.Adj 4 3 by decide] <;>
    ring

private lemma fuzzyPaw_quad_eigenvector {μ : ℝ} (hquad : 4 * μ ^ 2 - 10 * μ + 5 = 0) :
    fuzzyPawGraph.normLapMatrix.toEuclideanLin
      (WithLp.toLp 2 ![Real.sqrt 2 * (1 - μ), Real.sqrt 2 * (1 - μ), 4 * μ - 3,
        1 - 2 * μ, 1 - 2 * μ]) =
      μ • WithLp.toLp 2 ![Real.sqrt 2 * (1 - μ), Real.sqrt 2 * (1 - μ), 4 * μ - 3,
        1 - 2 * μ, 1 - 2 * μ] := by
  have hs2 : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply WithLp.ofLp_injective 2
  ext u
  change (fuzzyPawGraph.normLapMatrix *ᵥ ![Real.sqrt 2 * (1 - μ), Real.sqrt 2 * (1 - μ),
      4 * μ - 3, 1 - 2 * μ, 1 - 2 * μ]) u =
    μ * (![Real.sqrt 2 * (1 - μ), Real.sqrt 2 * (1 - μ), 4 * μ - 3, 1 - 2 * μ, 1 - 2 * μ] u)
  rw [fuzzyPawGraph_normLapMatrix_eq]
  fin_cases u <;> simp [Fin.reduceFinMk] <;> field_simp [hne2] <;> nlinarith [hs2, hquad]

private lemma fuzzyPawGraph_spectrum_bundle :
    (∀ i : Fin 5, fuzzyPawEigenvector i ≠ 0) ∧
    (∀ i : Fin 5,
      fuzzyPawGraph.normLapMatrix.toEuclideanLin (fuzzyPawEigenvector i) =
        fuzzyPawEigenvalue i • fuzzyPawEigenvector i) ∧
    (∀ i j : Fin 5, i ≠ j → ⟪fuzzyPawEigenvector i, fuzzyPawEigenvector j⟫_ℝ = 0) ∧
    (∀ i : Fin 5,
      Module.finrank ℝ
        (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
          (fuzzyPawEigenvalue i)) = 1) ∧
    (∀ i : Fin 5,
      fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀
        (finCongr (Fintype.card_fin 5).symm i) = fuzzyPawEigenvalue i) ∧
    (∀ x : ℝ,
      Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin x ≠ ⊥ ↔
        x ∈ Set.range fuzzyPawEigenvalue) := by
  obtain ⟨hs5_lo, hs5_hi⟩ := fuzzyPaw_sqrt5_bounds
  have hs5_sq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hanti : StrictAnti fuzzyPawEigenvalue := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fuzzyPawEigenvalue] <;> linarith
  have hv_ne : ∀ i : Fin 5, fuzzyPawEigenvector i ≠ 0 := by
    intro i
    fin_cases i <;> intro h0
    · have h3 : (fuzzyPawEigenvector 0).ofLp 3 = 0 := congrFun (congrArg WithLp.ofLp h0) 3
      change 1 - 2 * ((5 + Real.sqrt 5) / 4) = 0 at h3
      linarith
    · have h0' : (fuzzyPawEigenvector 1).ofLp 0 = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      change (1 : ℝ) = 0 at h0'
      norm_num at h0'
    · have h3 : (fuzzyPawEigenvector 2).ofLp 3 = 0 := congrFun (congrArg WithLp.ofLp h0) 3
      change (1 : ℝ) = 0 at h3
      norm_num at h3
    · have h3 : (fuzzyPawEigenvector 3).ofLp 3 = 0 := congrFun (congrArg WithLp.ofLp h0) 3
      change 1 - 2 * ((5 - Real.sqrt 5) / 4) = 0 at h3
      linarith
    · have h3 : (fuzzyPawEigenvector 4).ofLp 3 = 0 := congrFun (congrArg WithLp.ofLp h0) 3
      have hd3 := fuzzyPawGraph_degrees.2.2.2.1
      change Real.sqrt (fuzzyPawGraph.degree 3) = 0 at h3
      rw [hd3] at h3
      norm_num at h3
  have hv_eig : ∀ i : Fin 5,
      fuzzyPawGraph.normLapMatrix.toEuclideanLin (fuzzyPawEigenvector i) =
        fuzzyPawEigenvalue i • fuzzyPawEigenvector i := by
    intro i
    fin_cases i
    · exact fuzzyPaw_quad_eigenvector (by nlinarith [hs5_sq])
    · apply WithLp.ofLp_injective 2
      ext u
      change (fuzzyPawGraph.normLapMatrix *ᵥ ![(1 : ℝ), -1, 0, 0, 0]) u =
        (3 / 2 : ℝ) * (![(1 : ℝ), -1, 0, 0, 0] u)
      rw [fuzzyPawGraph_normLapMatrix_eq]
      fin_cases u <;> simp [Fin.reduceFinMk] <;> norm_num
    · apply WithLp.ofLp_injective 2
      ext u
      change (fuzzyPawGraph.normLapMatrix *ᵥ ![(0 : ℝ), 0, 0, 1, -1]) u =
        (1 : ℝ) * (![(0 : ℝ), 0, 0, 1, -1] u)
      rw [fuzzyPawGraph_normLapMatrix_eq]
      fin_cases u <;> simp [Fin.reduceFinMk]
    · exact fuzzyPaw_quad_eigenvector (by nlinarith [hs5_sq])
    · apply WithLp.ofLp_injective 2
      simpa [fuzzyPawEigenvector, fuzzyPawEigenvalue] using
        fuzzyPawGraph.normLapMatrix_mulVec_sqrtDeg_eq_zero
  obtain ⟨horth, hfin, hev₀, hspec⟩ :=
    simple_spectrum_of_eigenvectors fuzzyPawGraph fuzzyPawEigenvalue hanti fuzzyPawEigenvector
      hv_ne hv_eig
  exact ⟨hv_ne, hv_eig, horth, hfin, hev₀, hspec⟩

/-- The five explicit vectors `fuzzyPawEigenvector` are nonzero, pairwise orthogonal, and
satisfy the normalized Laplacian eigenvalue equation for `fuzzyPawEigenvalue`. -/
theorem fuzzyPawGraph_orthogonal_eigenvectors :
    (∀ i : Fin 5, fuzzyPawEigenvector i ≠ 0) ∧
    (∀ i : Fin 5,
      fuzzyPawGraph.normLapMatrix.toEuclideanLin (fuzzyPawEigenvector i) =
        fuzzyPawEigenvalue i • fuzzyPawEigenvector i) ∧
    (∀ i j : Fin 5, i ≠ j → ⟪fuzzyPawEigenvector i, fuzzyPawEigenvector j⟫_ℝ = 0) :=
  ⟨fuzzyPawGraph_spectrum_bundle.1, fuzzyPawGraph_spectrum_bundle.2.1,
    fuzzyPawGraph_spectrum_bundle.2.2.1⟩

/-- Every normalized Laplacian eigenvalue in `{0, 1, 3 / 2, (5 + √5) / 4, (5 - √5) / 4}` of
`fuzzyPawGraph` is simple (`finrank = 1`). -/
theorem fuzzyPawGraph_finrank_eigenspaces :
    Module.finrank ℝ
      (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin 0) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin 1) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin (3 / 2)) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
        ((5 + Real.sqrt 5) / 4)) = 1 ∧
    Module.finrank ℝ
      (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
        ((5 - Real.sqrt 5) / 4)) = 1 := by
  have h := fuzzyPawGraph_spectrum_bundle.2.2.2.1
  exact ⟨h 4, h 2, h 1, h 0, h 3⟩

/-- Complete normalized Laplacian spectrum of `fuzzyPawGraph`: `μ` has nontrivial eigenspace if
and only if `μ ∈ {0, 1, 3 / 2, (5 + √5) / 4, (5 - √5) / 4}`. -/
theorem fuzzyPawGraph_spectrum_iff (μ : ℝ) :
    Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin μ ≠ ⊥ ↔
      μ ∈ ({0, 1, 3 / 2, (5 + Real.sqrt 5) / 4, (5 - Real.sqrt 5) / 4} : Set ℝ) := by
  rw [fuzzyPawGraph_spectrum_bundle.2.2.2.2.2]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [fuzzyPawEigenvalue]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩

/-- At `λ = 0`, the normalized Laplacian edge derivative on `fuzzyPawGraph` vanishes for every
vertex pair `e : Sym2 (Fin 5)`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_zero (e : Sym2 (Fin 5)) :
    fuzzyPawGraph.normLapEdgeDeriv {e} 0 = 0 := by
  induction e using Sym2.ind with | _ x y =>
  exact normLapEdgeDeriv_zero_of_connected fuzzyPawGraph_connected x y

/-- At the simple eigenvalue `λ = 1` of `fuzzyPawGraph`, the non-adjacent twins `{3, 4}` have edge
derivative `1`, attaining the universal upper bound `2 - λ = 1`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_one_three_four :
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} 1 = 1 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} 1 = 2 - 1 := by
  have h1 : fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} 1 = 1 := by
    rw [normLapEdgeDeriv_isFalseTwin_one_eq_of_connected fuzzyPawGraph_connected
      fuzzyPawGraph_isFalseTwin_three_four fuzzyPawGraph_finrank_eigenspaces.2.1,
      fuzzyPawGraph_degrees.2.2.2.1]
    norm_num
  exact ⟨h1, by linarith⟩

private lemma fuzzyPawGraph_normLapEdgeDeriv_one_of_ne {x y : Fin 5} (hxy : x ≠ y)
    (hne34 : s(x, y) ≠ s(3, 4)) :
    fuzzyPawGraph.normLapEdgeDeriv {s(x, y)} 1 = 0 := by
  let v : EuclideanSpace ℝ (Fin 5) := (Real.sqrt 2)⁻¹ • fuzzyPawEigenvector 2
  have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hv_eig : fuzzyPawGraph.normLapMatrix.toEuclideanLin v = (1 : ℝ) • v := by
    dsimp only [v]
    rw [LinearMap.map_smul, fuzzyPawGraph_spectrum_bundle.2.1 2, fuzzyPawEigenvalue_two,
      smul_comm]
  have hv_norm : ‖v‖ = 1 := by
    have hw_sq : ‖fuzzyPawEigenvector 2‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      simp [fuzzyPawEigenvector]; norm_num
    have hw_norm : ‖fuzzyPawEigenvector 2‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hw_sq]
    rw [norm_smul, hw_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      inv_mul_cancel₀ hne2]
  have hEC : ∀ e ∈ ({s(x, y)} : Finset (Sym2 (Fin 5))), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [fuzzyPawGraph.normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm
    fuzzyPawGraph_finrank_eigenspaces.2.1, Finset.sum_singleton,
    fuzzyPawGraph.normLapEdgeDerivTerm_mk, sub_self, zero_mul, zero_sub]
  have hprod : v x * v y = 0 := by
    fin_cases x <;> fin_cases y <;> simp_all [v, fuzzyPawEigenvector, Fin.reduceFinMk]
  rw [hprod]
  simp

/-- At `λ = 1`, all five edges of `fuzzyPawGraph` have edge derivative `0`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_one_edges :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} 1 = 0 :=
  ⟨fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide)⟩

/-- At `λ = 1`, all four non-edges of `fuzzyPawGraph` other than `{3, 4}` have edge derivative
`0`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_one_other_nonedges :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} 1 = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} 1 = 0 :=
  ⟨fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide),
   fuzzyPawGraph_normLapEdgeDeriv_one_of_ne (by decide) (by decide)⟩

/-- At the simple connected-twin eigenvalue `λ = 3 / 2` of `fuzzyPawGraph`, the twin edge `{0, 1}`
attains the extremal connected-twin derivative `1 / 4`, while every scalar `μ ≠ 3 / 2` satisfies
`fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} μ ≤ 0`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_three_halves_zero_one :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} (3 / 2) = 1 / 4 ∧
    (∀ μ : ℝ, μ ≠ 3 / 2 → fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} μ ≤ 0) := by
  refine ⟨normLapEdgeDeriv_isTrueTwin_eq_quarter fuzzyPawGraph_isTrueTwin_zero_one
    fuzzyPawGraph_degrees.1 fuzzyPawGraph_finrank_eigenspaces.2.2.1, ?_⟩
  intro μ hμ
  refine normLapEdgeDeriv_isTrueTwin_ne_le_zero fuzzyPawGraph_isTrueTwin_zero_one ?_
  rw [fuzzyPawGraph_degrees.1]
  norm_num
  exact hμ

private lemma fuzzyPawGraph_normLapEdgeDeriv_three_halves_eval {x y : Fin 5} (hxy : x ≠ y) :
    fuzzyPawGraph.normLapEdgeDeriv {s(x, y)} (3 / 2) =
      -(1 / 2 : ℝ) *
          (((if x = 0 then (1 : ℝ) else if x = 1 then -1 else 0) ^ 2 / 2) /
              (fuzzyPawGraph.degree x : ℝ) +
            ((if y = 0 then (1 : ℝ) else if y = 1 then -1 else 0) ^ 2 / 2) /
              (fuzzyPawGraph.degree y : ℝ)) -
        ((if x = 0 then (1 : ℝ) else if x = 1 then -1 else 0) *
          (if y = 0 then (1 : ℝ) else if y = 1 then -1 else 0)) /
          Real.sqrt ((fuzzyPawGraph.degree x : ℝ) * (fuzzyPawGraph.degree y : ℝ)) := by
  let v : EuclideanSpace ℝ (Fin 5) := (Real.sqrt 2)⁻¹ • fuzzyPawEigenvector 1
  have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hv_eig : fuzzyPawGraph.normLapMatrix.toEuclideanLin v = (3 / 2 : ℝ) • v := by
    dsimp only [v]
    rw [LinearMap.map_smul, fuzzyPawGraph_spectrum_bundle.2.1 1, fuzzyPawEigenvalue_one,
      smul_comm]
  have hv_norm : ‖v‖ = 1 := by
    have hw_sq : ‖fuzzyPawEigenvector 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      simp [fuzzyPawEigenvector]; norm_num
    have hw_norm : ‖fuzzyPawEigenvector 1‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hw_sq]
    rw [norm_smul, hw_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      inv_mul_cancel₀ hne2]
  have hEC : ∀ e ∈ ({s(x, y)} : Finset (Sym2 (Fin 5))), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy
  have hv_val : ∀ u : Fin 5,
      v u = (Real.sqrt 2)⁻¹ * (if u = 0 then (1 : ℝ) else if u = 1 then -1 else 0) := fun u ↦ by
    fin_cases u <;> simp [v, fuzzyPawEigenvector, Fin.reduceFinMk]
  rw [fuzzyPawGraph.normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm
    fuzzyPawGraph_finrank_eigenspaces.2.2.1, Finset.sum_singleton,
    fuzzyPawGraph.normLapEdgeDerivTerm_mk, hv_val x, hv_val y]
  have hsq_inv : ((Real.sqrt (2 : ℝ))⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, hs2, one_div]
  ring_nf
  rw [hsq_inv]
  ring

/-- Exact rational entries of the edge table on `fuzzyPawGraph` at `λ = 3 / 2`: `1 / 4` on
`{0, 1}`, `-1 / 8` on `{0, 2}` and `{1, 2}`, and `0` on `{2, 3}` and `{2, 4}`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_three_halves_edges :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} (3 / 2) = 1 / 4 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} (3 / 2) = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} (3 / 2) = 0 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := fuzzyPawGraph_degrees
  refine ⟨fuzzyPawGraph_normLapEdgeDeriv_three_halves_zero_one.1, ?_, ?_, ?_, ?_⟩ <;>
    rw [fuzzyPawGraph_normLapEdgeDeriv_three_halves_eval (by decide)] <;>
    simp [hd0, hd1, hd2, hd3, hd4] <;> norm_num

/-- Exact rational entries of the non-edge table on `fuzzyPawGraph` at `λ = 3 / 2`: `-1 / 8` on
`{0, 3}`, `{0, 4}`, `{1, 3}`, `{1, 4}`, and `0` on `{3, 4}`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_three_halves_nonedges :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} (3 / 2) = -1 / 8 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} (3 / 2) = 0 := by
  obtain ⟨hd0, hd1, _, hd3, hd4⟩ := fuzzyPawGraph_degrees
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [fuzzyPawGraph_normLapEdgeDeriv_three_halves_eval (by decide)] <;>
    simp [hd0, hd1, hd3, hd4] <;> norm_num

private noncomputable def fuzzyPawQuadCoord (s : ℝ) : Fin 5 → ℝ :=
  ![-(1 + s) / 4, -(1 + s) / 4, (2 + s) / 2, -(3 + s) / 2, -(3 + s) / 2]

private lemma fuzzyPawGraph_normLapEdgeDeriv_sqrt5_eval (s : ℝ) (hs_sq : s ^ 2 = 5)
    (hs_pos : 0 < 7 + 3 * s)
    (hfin : Module.finrank ℝ (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
      ((5 + s) / 4)) = 1)
    {x y : Fin 5} (hxy : x ≠ y) :
    fuzzyPawGraph.normLapEdgeDeriv {s(x, y)} ((5 + s) / 4) =
      ((7 - 3 * s) / 10) *
        ((-(1 + s) / 4) * (fuzzyPawQuadCoord s x ^ 2 + fuzzyPawQuadCoord s y ^ 2) -
          2 * (fuzzyPawQuadCoord s x * fuzzyPawQuadCoord s y)) := by
  let μ : ℝ := (5 + s) / 4
  let w : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![Real.sqrt 2 * (1 - μ), Real.sqrt 2 * (1 - μ), 4 * μ - 3, 1 - 2 * μ, 1 - 2 * μ]
  have hs2_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw_sq : ‖w‖ ^ 2 = 5 * (7 + 3 * s) / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [w, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hsq2 : (Real.sqrt 2 * (1 - (5 + s) / 4)) ^ 2 = 2 * (1 - (5 + s) / 4) ^ 2 := by
      rw [mul_pow, hs2_sq]
    rw [hsq2]
    ring_nf
    rw [hs_sq]
    ring
  have hw_pos : 0 < ‖w‖ := by
    have hsq_pos : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg w) fun h0 ↦ by
      rw [← h0, sq, mul_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
  let v : EuclideanSpace ℝ (Fin 5) := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_ne]
  have hquad : 4 * μ ^ 2 - 10 * μ + 5 = 0 := by
    dsimp only [μ]
    ring_nf
    rw [hs_sq]
    ring
  have hv_eig : fuzzyPawGraph.normLapMatrix.toEuclideanLin v = μ • v := by
    dsimp only [v]
    rw [LinearMap.map_smul, fuzzyPaw_quad_eigenvector hquad, smul_comm]
  have hEC : ∀ e ∈ ({s(x, y)} : Finset (Sym2 (Fin 5))), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [fuzzyPawGraph.normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm hfin,
    Finset.sum_singleton, fuzzyPawGraph.normLapEdgeDerivTerm_mk]
  have hr : ∀ u : Fin 5, w u / Real.sqrt (fuzzyPawGraph.degree u) = fuzzyPawQuadCoord s u := by
    intro u
    obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := fuzzyPawGraph_degrees
    have hne2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases u <;> simp only [w, μ, fuzzyPawQuadCoord, hd0, hd1, hd2, hd3, hd4,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one, div_one, hs4]
    · rw [mul_div_cancel_left₀ _ hne2]; ring
    · rw [mul_div_cancel_left₀ _ hne2]; ring
    · ring
    · ring
    · ring
  have hv_div : ∀ u : Fin 5, v u / Real.sqrt (fuzzyPawGraph.degree u) =
      ‖w‖⁻¹ * fuzzyPawQuadCoord s u := fun u ↦ by
    simp only [v, PiLp.smul_apply, smul_eq_mul, mul_div_assoc, hr u]
  have hdeg_nonneg : ∀ u : Fin 5, (0 : ℝ) ≤ (fuzzyPawGraph.degree u : ℝ) := fun u ↦
    Nat.cast_nonneg _
  have hvx_sq : v x ^ 2 / (fuzzyPawGraph.degree x : ℝ) =
      (‖w‖ ^ 2)⁻¹ * fuzzyPawQuadCoord s x ^ 2 := by
    rw [← Real.sq_sqrt (hdeg_nonneg x), ← div_pow, hv_div x, mul_pow, inv_pow]
  have hvy_sq : v y ^ 2 / (fuzzyPawGraph.degree y : ℝ) =
      (‖w‖ ^ 2)⁻¹ * fuzzyPawQuadCoord s y ^ 2 := by
    rw [← Real.sq_sqrt (hdeg_nonneg y), ← div_pow, hv_div y, mul_pow, inv_pow]
  have hvxy : (v x * v y) /
      Real.sqrt ((fuzzyPawGraph.degree x : ℝ) * (fuzzyPawGraph.degree y : ℝ)) =
      (‖w‖ ^ 2)⁻¹ * (fuzzyPawQuadCoord s x * fuzzyPawQuadCoord s y) := by
    rw [Real.sqrt_mul (hdeg_nonneg x), ← div_mul_div_comm, hv_div x, hv_div y, sq, mul_inv]
    ring
  have hinv_norm : (‖w‖ ^ 2)⁻¹ = (7 - 3 * s) / 10 := by
    rw [hw_sq]
    have h73_ne : 5 * (7 + 3 * s) / 2 ≠ 0 := by linarith
    field_simp [h73_ne]
    nlinarith [hs_sq]
  rw [hvx_sq, hvy_sq, mul_div_assoc 2, hvxy, hinv_norm]
  have h1m : (1 : ℝ) - μ = -(1 + s) / 4 := by dsimp only [μ]; ring
  rw [h1m]
  ring

private lemma fuzzyPawGraph_normLapEdgeDeriv_sqrt5_table (s : ℝ) (hs_sq : s ^ 2 = 5)
    (hs_pos : 0 < 7 + 3 * s)
    (hfin : Module.finrank ℝ (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
      ((5 + s) / 4)) = 1) :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} ((5 + s) / 4) = -1 / 8 + s / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} ((5 + s) / 4) = 1 / 16 - 3 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} ((5 + s) / 4) = 1 / 16 - 3 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} ((5 + s) / 4) = s / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} ((5 + s) / 4) = s / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} ((5 + s) / 4) = 1 / 16 - 13 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} ((5 + s) / 4) = 1 / 16 - 13 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} ((5 + s) / 4) = 1 / 16 - 13 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} ((5 + s) / 4) = 1 / 16 - 13 * s / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} ((5 + s) / 4) = -1 / 2 - s / 10 := by
  have hs3 : s ^ 3 = 5 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs_sq]
  have hs4 : s ^ 4 = 25 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [fuzzyPawGraph_normLapEdgeDeriv_sqrt5_eval s hs_sq hs_pos hfin (by decide)]
      simp only [fuzzyPawQuadCoord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring_nf
      simp only [hs4, hs3, hs_sq]
      ring

/-- Exact `ℚ(√5)` entries of the edge and non-edge tables on `fuzzyPawGraph` at
`λ = (5 + √5) / 4`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_sqrt5_pos :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} ((5 + Real.sqrt 5) / 4) =
      -1 / 8 + Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 3 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 3 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} ((5 + Real.sqrt 5) / 4) =
      Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} ((5 + Real.sqrt 5) / 4) =
      Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} ((5 + Real.sqrt 5) / 4) =
      1 / 16 - 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} ((5 + Real.sqrt 5) / 4) =
      -1 / 2 - Real.sqrt 5 / 10 := by
  have hs5_sq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < 7 + 3 * Real.sqrt 5 := by linarith [fuzzyPaw_sqrt5_bounds.1]
  exact fuzzyPawGraph_normLapEdgeDeriv_sqrt5_table (Real.sqrt 5) hs5_sq hs_pos
    fuzzyPawGraph_finrank_eigenspaces.2.2.2.1

/-- Exact `ℚ(√5)` entries of the edge and non-edge tables on `fuzzyPawGraph` at
`λ = (5 - √5) / 4`. -/
theorem fuzzyPawGraph_normLapEdgeDeriv_sqrt5_neg :
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} ((5 - Real.sqrt 5) / 4) =
      -1 / 8 - Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 3 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 3 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} ((5 - Real.sqrt 5) / 4) =
      -Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} ((5 - Real.sqrt 5) / 4) =
      -Real.sqrt 5 / 40 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} ((5 - Real.sqrt 5) / 4) =
      1 / 16 + 13 * Real.sqrt 5 / 80 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} ((5 - Real.sqrt 5) / 4) =
      -1 / 2 + Real.sqrt 5 / 10 := by
  have hs_sq : (-Real.sqrt (5 : ℝ)) ^ 2 = 5 := by
    rw [neg_sq]; exact Real.sq_sqrt (by norm_num)
  have hs_lt : Real.sqrt 5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_pos : 0 < 7 + 3 * (-Real.sqrt 5) := by linarith
  have hfin : Module.finrank ℝ (Module.End.eigenspace fuzzyPawGraph.normLapMatrix.toEuclideanLin
      ((5 + (-Real.sqrt 5)) / 4)) = 1 := by
    rw [show (5 + -Real.sqrt 5) / 4 = (5 - Real.sqrt 5) / 4 by ring]
    exact fuzzyPawGraph_finrank_eigenspaces.2.2.2.2
  have ht := fuzzyPawGraph_normLapEdgeDeriv_sqrt5_table (-Real.sqrt 5) hs_sq hs_pos hfin
  simp only [sub_eq_add_neg] at ht ⊢
  rcases ht with ⟨h01, h02, h12, h23, h24, h03, h04, h13, h14, h34⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [h01, h02, h12, h23, h24, h03, h04, h13, h14, h34]

/-- All 20 printed 2-decimal approximations in the `(5 ± √5) / 4` columns of Example
`\ref{derivatives}` agree with the exact normalized Laplacian edge derivatives of `fuzzyPawGraph`
within `1 / 200` (`0.005`). -/
theorem fuzzyPawGraph_normLapEdgeDeriv_sqrt5_approx :
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} ((5 + Real.sqrt 5) / 4) - (-0.07)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} ((5 + Real.sqrt 5) / 4) - (-0.02)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} ((5 + Real.sqrt 5) / 4) - (-0.02)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} ((5 + Real.sqrt 5) / 4) - 0.06| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} ((5 + Real.sqrt 5) / 4) - 0.06| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} ((5 + Real.sqrt 5) / 4) - (-0.30)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} ((5 + Real.sqrt 5) / 4) - (-0.30)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} ((5 + Real.sqrt 5) / 4) - (-0.30)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} ((5 + Real.sqrt 5) / 4) - (-0.30)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} ((5 + Real.sqrt 5) / 4) - (-0.72)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} ((5 - Real.sqrt 5) / 4) - (-0.18)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} ((5 - Real.sqrt 5) / 4) - 0.15| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} ((5 - Real.sqrt 5) / 4) - 0.15| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} ((5 - Real.sqrt 5) / 4) - (-0.06)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} ((5 - Real.sqrt 5) / 4) - (-0.06)| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 3)} ((5 - Real.sqrt 5) / 4) - 0.43| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(0, 4)} ((5 - Real.sqrt 5) / 4) - 0.43| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 3)} ((5 - Real.sqrt 5) / 4) - 0.43| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(1, 4)} ((5 - Real.sqrt 5) / 4) - 0.43| < 1 / 200 ∧
    |fuzzyPawGraph.normLapEdgeDeriv {s(3, 4)} ((5 - Real.sqrt 5) / 4) - (-0.28)| < 1 / 200 := by
  have hlo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 5 < (2237 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨p01, p02, p12, p23, p24, p03, p04, p13, p14, p34⟩ :=
    fuzzyPawGraph_normLapEdgeDeriv_sqrt5_pos
  obtain ⟨n01, n02, n12, n23, n24, n03, n04, n13, n14, n34⟩ :=
    fuzzyPawGraph_normLapEdgeDeriv_sqrt5_neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [p01, p02, p12, p23, p24, p03, p04, p13, p14, p34,
        n01, n02, n12, n23, n24, n03, n04, n13, n14, n34]
      rw [abs_lt]
      constructor <;> linarith

/-- For every scalar `μ : ℝ`, the column sum of `fuzzyPawGraph.normLapEdgeDeriv {e} μ` over the
five edges of `fuzzyPawGraph` vanishes. -/
theorem fuzzyPawGraph_column_sum_edges (μ : ℝ) :
    ∑ e ∈ fuzzyPawGraph.edgeFinset, fuzzyPawGraph.normLapEdgeDeriv {e} μ = 0 ∧
    fuzzyPawGraph.normLapEdgeDeriv {s(0, 1)} μ +
      fuzzyPawGraph.normLapEdgeDeriv {s(0, 2)} μ +
      fuzzyPawGraph.normLapEdgeDeriv {s(1, 2)} μ +
      fuzzyPawGraph.normLapEdgeDeriv {s(2, 3)} μ +
      fuzzyPawGraph.normLapEdgeDeriv {s(2, 4)} μ = 0 := by
  have hsum := sum_edgeFinset_normLapEdgeDeriv_eq_zero fuzzyPawGraph μ
  have hedge : fuzzyPawGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(2, 3), s(2, 4)} := by
    decide
  refine ⟨hsum, ?_⟩
  rw [hedge] at hsum
  simpa [add_assoc] using hsum

/-- For every vertex pair `e : Sym2 (Fin 5)`, the row sum of `fuzzyPawGraph.normLapEdgeDeriv {e}`
across the five simple eigenvalues `{0, 1, 3 / 2, (5 + √5) / 4, (5 - √5) / 4}` equals `0`. -/
theorem fuzzyPawGraph_row_sum_spectrum (e : Sym2 (Fin 5)) :
    fuzzyPawGraph.normLapEdgeDeriv {e} 0 +
      fuzzyPawGraph.normLapEdgeDeriv {e} 1 +
      fuzzyPawGraph.normLapEdgeDeriv {e} (3 / 2) +
      fuzzyPawGraph.normLapEdgeDeriv {e} ((5 + Real.sqrt 5) / 4) +
      fuzzyPawGraph.normLapEdgeDeriv {e} ((5 - Real.sqrt 5) / 4) = 0 := by
  let c : Fin 5 ≃ Fin (Fintype.card (Fin 5)) := finCongr (Fintype.card_fin 5).symm
  have hsum5 : ∑ i : Fin 5, fuzzyPawGraph.normLapEdgeDeriv {e} (fuzzyPawEigenvalue i) = 0 := by
    have hcongr : ∑ i : Fin 5, fuzzyPawGraph.normLapEdgeDeriv {e} (fuzzyPawEigenvalue i) =
        ∑ i : Fin 5, fuzzyPawGraph.normLapEdgeDeriv {e}
          (fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [c]; rw [fuzzyPawGraph_spectrum_bundle.2.2.2.2.1 i]
    exact hcongr.trans <|
      (Fintype.sum_equiv c _ _ (fun _ ↦ rfl)).trans (sum_eigenvalues₀_normLapEdgeDeriv_eq_zero _ _)
  rw [Fin.sum_univ_five] at hsum5
  simp only [fuzzyPawEigenvalue_zero, fuzzyPawEigenvalue_one, fuzzyPawEigenvalue_two,
    fuzzyPawEigenvalue_three, fuzzyPawEigenvalue_four] at hsum5
  linarith

/-- Exact Kemeny constant `11 / 3` of `fuzzyPawGraph` via the Levene–Loizou spectral sum. -/
theorem fuzzyPawGraph_kemenyConstant : fuzzyPawGraph.kemenyConstant = 11 / 3 := by
  rw [SimpleGraph.kemenyConstant_eq_sum_univ_inv_eigenvalues₀ fuzzyPawGraph_connected]
  let c : Fin 5 ≃ Fin (Fintype.card (Fin 5)) := finCongr (Fintype.card_fin 5).symm
  have hsum : (∑ k, (fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ k)⁻¹) =
      ∑ i : Fin 5, (fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i))⁻¹ :=
    (Fintype.sum_equiv c _ _ (fun _ ↦ rfl)).symm
  have hev : ∀ i : Fin 5,
      fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i) = fuzzyPawEigenvalue i :=
    fun i ↦ fuzzyPawGraph_spectrum_bundle.2.2.2.2.1 i
  rw [hsum]
  simp_rw [hev]
  rw [Fin.sum_univ_five]
  simp only [fuzzyPawEigenvalue_zero, fuzzyPawEigenvalue_one, fuzzyPawEigenvalue_two,
    fuzzyPawEigenvalue_three, fuzzyPawEigenvalue_four, _root_.inv_zero]
  have hs5_sq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs5_lo, hs5_hi⟩ := fuzzyPaw_sqrt5_bounds
  have hpos : (5 + Real.sqrt 5 : ℝ) ≠ 0 := by linarith
  have hneg : (5 - Real.sqrt 5 : ℝ) ≠ 0 := by linarith
  have hpair : 4 / (5 + Real.sqrt 5) + 4 / (5 - Real.sqrt 5) = 2 := by
    field_simp [hpos, hneg]; ring_nf; simp only [hs5_sq]; ring
  norm_num
  linarith [hpair]

private lemma fuzzyPawGraph_kemenyEdgeDeriv_eval (e : Sym2 (Fin 5)) :
    fuzzyPawGraph.kemenyEdgeDeriv {e} =
      -((4 / 9 : ℝ) * fuzzyPawGraph.normLapEdgeDeriv {e} (3 / 2) +
        fuzzyPawGraph.normLapEdgeDeriv {e} 1 +
        ((6 - 2 * Real.sqrt 5) / 5) *
          fuzzyPawGraph.normLapEdgeDeriv {e} ((5 + Real.sqrt 5) / 4) +
        ((6 + 2 * Real.sqrt 5) / 5) *
          fuzzyPawGraph.normLapEdgeDeriv {e} ((5 - Real.sqrt 5) / 4)) := by
  rw [SimpleGraph.kemenyEdgeDeriv_eq_sum_univ]
  let c : Fin 5 ≃ Fin (Fintype.card (Fin 5)) := finCongr (Fintype.card_fin 5).symm
  have hsum :
      (∑ k, -(1 / fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ k ^ 2) *
        fuzzyPawGraph.normLapEdgeDeriv {e}
          (fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ k)) =
      ∑ i : Fin 5, -(1 / fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i) ^ 2) *
        fuzzyPawGraph.normLapEdgeDeriv {e}
          (fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i)) :=
    (Fintype.sum_equiv c _ _ (fun _ ↦ rfl)).symm
  have hev : ∀ i : Fin 5,
      fuzzyPawGraph.isHermitian_normLapMatrix.eigenvalues₀ (c i) = fuzzyPawEigenvalue i :=
    fun i ↦ fuzzyPawGraph_spectrum_bundle.2.2.2.2.1 i
  rw [hsum]
  simp_rw [hev]
  rw [Fin.sum_univ_five]
  simp only [fuzzyPawEigenvalue_zero, fuzzyPawEigenvalue_one, fuzzyPawEigenvalue_two,
    fuzzyPawEigenvalue_three, fuzzyPawEigenvalue_four, fuzzyPawGraph_normLapEdgeDeriv_zero,
    mul_zero, add_zero]
  have hs5_sq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_cu : Real.sqrt (5 : ℝ) ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hs5_sq]
  obtain ⟨hs5_lo, hs5_hi⟩ := fuzzyPaw_sqrt5_bounds
  have hpos : (5 + Real.sqrt 5 : ℝ) ≠ 0 := by linarith
  have hneg : (5 - Real.sqrt 5 : ℝ) ≠ 0 := by linarith
  have hinv_pos : 1 / ((5 + Real.sqrt 5) / 4) ^ 2 = (6 - 2 * Real.sqrt 5) / 5 := by
    field_simp [hpos]; ring_nf; simp only [hs5_cu, hs5_sq]; ring
  have hinv_neg : 1 / ((5 - Real.sqrt 5) / 4) ^ 2 = (6 + 2 * Real.sqrt 5) / 5 := by
    field_simp [hneg]; ring_nf; simp only [hs5_cu, hs5_sq]; ring
  rw [hinv_pos, hinv_neg]
  ring

/-- Exact directional derivatives of Kemeny's constant along all five edges of `fuzzyPawGraph`:
`13 / 45` on `{0, 1}`, `-11 / 45` on `{0, 2}` and `{1, 2}`, and `1 / 10` on `{2, 3}` and
`{2, 4}`. -/
theorem fuzzyPawGraph_kemenyEdgeDeriv_edges :
    fuzzyPawGraph.kemenyEdgeDeriv {s(0, 1)} = 13 / 45 ∧
    fuzzyPawGraph.kemenyEdgeDeriv {s(0, 2)} = -11 / 45 ∧
    fuzzyPawGraph.kemenyEdgeDeriv {s(1, 2)} = -11 / 45 ∧
    fuzzyPawGraph.kemenyEdgeDeriv {s(2, 3)} = 1 / 10 ∧
    fuzzyPawGraph.kemenyEdgeDeriv {s(2, 4)} = 1 / 10 := by
  have hs5_sq : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨e01_1, e02_1, e12_1, e23_1, e24_1⟩ := fuzzyPawGraph_normLapEdgeDeriv_one_edges
  obtain ⟨e01_32, e02_32, e12_32, e23_32, e24_32⟩ :=
    fuzzyPawGraph_normLapEdgeDeriv_three_halves_edges
  obtain ⟨p01, p02, p12, p23, p24, _⟩ := fuzzyPawGraph_normLapEdgeDeriv_sqrt5_pos
  obtain ⟨n01, n02, n12, n23, n24, _⟩ := fuzzyPawGraph_normLapEdgeDeriv_sqrt5_neg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fuzzyPawGraph_kemenyEdgeDeriv_eval, e01_1, e01_32, p01, n01]
    ring_nf; simp only [hs5_sq]; ring
  · rw [fuzzyPawGraph_kemenyEdgeDeriv_eval, e02_1, e02_32, p02, n02]
    ring_nf; simp only [hs5_sq]; ring
  · rw [fuzzyPawGraph_kemenyEdgeDeriv_eval, e12_1, e12_32, p12, n12]
    ring_nf; simp only [hs5_sq]; ring
  · rw [fuzzyPawGraph_kemenyEdgeDeriv_eval, e23_1, e23_32, p23, n23]
    ring_nf; simp only [hs5_sq]; ring
  · rw [fuzzyPawGraph_kemenyEdgeDeriv_eval, e24_1, e24_32, p24, n24]
    ring_nf; simp only [hs5_sq]; ring

end FuzzyPawGraph

end Papers.arxiv_2211_01495
