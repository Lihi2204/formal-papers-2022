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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2211_01495.EdgeDerivative

import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
import Mathlib.Algebra.Order.Star.Real

/-!
# Special Eigenvalues and Bipartite Symmetry of Normalized Laplacian Edge Derivatives

Formalization of Section 2.1 of *On the Edge Derivative of the Normalized Laplacian with
Applications to Kemeny's Constant* (`arXiv:2211.01495v1`), under standard Lean axioms:

1. Characterizations of the `0`- and `2`-eigenspaces of `G.normLapMatrix`, spectral enclosure in
   `[0, 2]`, and sign-flip intertwining on `2`-colored graphs.
2. Vanishing of `G.normLapEdgeDeriv` at `λ = 0` for reachable pairs, connected graphs, edge
   subsets `E_C ⊆ G.edgeFinset`, and non-diagonal vertex-pair sets on connected graphs.
3. Vanishing of `G.normLapEdgeDeriv` at `λ = 2` along edges, simplicity of `λ = 2` on connected
   bipartite graphs with an edge, bipartite eigenspace symmetry around `1`, and edge-derivative
   antisymmetry `d(2 - μ)/de = -dμ/de`.

## Main declarations

- `Papers.arxiv_2211_01495.degree_pos_of_connected_nontrivial`,
  `Papers.arxiv_2211_01495.normLapMatrix_mulVec_eq_two_smul_iff`,
  `Papers.arxiv_2211_01495.eigenvalue_nonneg_and_le_two_of_ne_bot`,
  `Papers.arxiv_2211_01495.finrank_eigenspace_normLapMatrix_zero`,
  `Papers.arxiv_2211_01495.finrank_eigenspace_normLapMatrix_zero_of_connected`.
- `Papers.arxiv_2211_01495.normLapEdgeDeriv_zero_of_reachable`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_zero_of_connected`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_zero_of_subset_edgeFinset`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_zero_of_connected_finset`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_of_adj`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_of_connected_bipartite`.
- `Papers.arxiv_2211_01495.normLapMatrix_mulVec_signFlip`,
  `Papers.arxiv_2211_01495.eigenspace_two_sub_equiv_of_bipartite`,
  `Papers.arxiv_2211_01495.finrank_eigenspace_two_sub_of_bipartite`,
  `Papers.arxiv_2211_01495.hasEigenvalue_two_sub_iff_of_bipartite`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_sub_of_bipartite`.

## Source correspondence

- `main.tex`:
  - Section 2.1 remarks (lines 402–403): `finrank_eigenspace_normLapMatrix_zero`,
    `finrank_eigenspace_normLapMatrix_zero_of_connected`.
  - Theorem `\ref{lambda-zero}` & Corollary (lines 405–425): `normLapEdgeDeriv_zero_of_reachable`,
    `normLapEdgeDeriv_zero_of_connected`, `normLapEdgeDeriv_zero_of_subset_edgeFinset`,
    `normLapEdgeDeriv_zero_of_connected_finset`.
  - Theorem `\ref{lambda-two}` (lines 429–449): `normLapEdgeDeriv_two_of_adj`,
    `normLapEdgeDeriv_two_of_connected_bipartite`.
  - Theorem `\ref{eigval-symmetric}` & remarks (lines 455–490):
    `eigenspace_two_sub_equiv_of_bipartite`, `finrank_eigenspace_two_sub_of_bipartite`,
    `hasEigenvalue_two_sub_iff_of_bipartite`, `normLapEdgeDeriv_two_sub_of_bipartite`.
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Spectral Characterizations for the Normalized Laplacian -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Positive vertex degree in any connected finite simple graph on a nontrivial vertex type. -/
theorem degree_pos_of_connected_nontrivial {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (v : V) : 0 < G.degree v :=
  hconn.preconnected.degree_pos_of_nontrivial v

omit [DecidableEq V] in
private lemma degree_pos_of_adj_local {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma dotProduct_two_sub_normLapMatrix_eq_half_sum (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    dotProduct y (((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ y) =
      2 * (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then
          (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2 else 0 := by
  let f : V → ℝ := fun u ↦ y u / Real.sqrt (G.degree u)
  have hsplit : dotProduct y (((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ y) =
      2 * dotProduct y y - dotProduct y (G.normLapMatrix *ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have hdeg_split : dotProduct y y = (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
      ∑ u : V, if G.degree u = 0 then 0 else y u ^ 2 := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : G.degree u = 0 <;> simp [hu, sq]
  have hdeg_edges : 2 * (∑ u : V, if G.degree u = 0 then 0 else y u ^ 2) =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0 := by
    have h1 : ∀ u v : V, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) =
        2 * (if G.Adj u v then f u ^ 2 else 0) +
          2 * (if G.Adj u v then f v ^ 2 else 0) := fun _ _ ↦ by split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsymm : ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
    have hsingle : ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) =
        ∑ u : V, if G.degree u = 0 then 0 else y u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hinner : ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) = (G.degree u : ℝ) * f u ^ 2 := by
        rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [hinner]
      by_cases hu : G.degree u = 0
      · simp [hu]
      · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
        simp only [hu, ↓reduceIte, f, div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
    rw [hsymm, hsingle]
    ring
  rw [hsplit, hdeg_split, mul_add, hdeg_edges, G.dotProduct_normLapMatrix_mulVec_eq_half_sum]
  have hdiff : 2⁻¹ * (∑ u : V, ∑ v : V, if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) -
      2⁻¹ * (∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0) =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (f u + f v) ^ 2 else 0 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  dsimp only [f] at hdiff
  linarith

private lemma two_sub_normLapMatrix_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix).PosSemidef := by
  have hsymm : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymm_one.smul (2 : ℝ)).sub G.isSymm_normLapMatrix
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun y ↦ ?_
  rw [star_trivial, dotProduct_two_sub_normLapMatrix_eq_half_sum]
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity)) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))

/-- Characterization of eigenvectors of `G.normLapMatrix` with eigenvalue `2`: `y` satisfies
`G.normLapMatrix *ᵥ y = (2 : ℝ) • y` if and only if `y` vanishes at all isolated vertices and
`y / √deg` alternates in sign across every edge of `G`. -/
theorem normLapMatrix_mulVec_eq_two_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → ℝ) :
    G.normLapMatrix *ᵥ y = (2 : ℝ) • y ↔
      (∀ u : V, G.degree u = 0 → y u = 0) ∧
      ∀ u v : V, G.Adj u v →
        y u / Real.sqrt (G.degree u) = -(y v / Real.sqrt (G.degree v)) := by
  have h0 : G.normLapMatrix *ᵥ y = (2 : ℝ) • y ↔
      ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ y = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  have hpsd := two_sub_normLapMatrix_posSemidef G
  rw [h0, ← hpsd.dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_two_sub_normLapMatrix_eq_half_sum, add_eq_zero_iff_of_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> positivity))]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg, add_eq_zero_iff_eq_neg]

/-- Any eigenvalue `μ` with nontrivial eigenspace of `G.normLapMatrix` lies in `[0, 2]`. -/
theorem eigenvalue_nonneg_and_le_two_of_ne_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hne : Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥) :
    0 ≤ μ ∧ μ ≤ 2 := by
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hv_mv : G.normLapMatrix *ᵥ (v : V → ℝ) = μ • (v : V → ℝ) := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv_mem
  have hdot_pos : 0 < dotProduct (v : V → ℝ) (v : V → ℝ) := by
    have hnn : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv0
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hnn
  have hq : dotProduct (v : V → ℝ) (G.normLapMatrix *ᵥ (v : V → ℝ)) =
      μ * dotProduct (v : V → ℝ) (v : V → ℝ) := by
    rw [hv_mv, dotProduct_smul, smul_eq_mul]
  have h0 := G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg (v : V → ℝ)
  simp only [star_trivial] at h0
  have h2 := G.dotProduct_normLapMatrix_mulVec_le_two_mul (v : V → ℝ)
  rw [hq] at h0 h2
  exact ⟨nonneg_of_mul_nonneg_left h0 hdot_pos, le_of_mul_le_mul_right h2 hdot_pos⟩

/-- The multiplicity of `0` as an eigenvalue of `G.normLapMatrix.toEuclideanLin` equals the
number of connected components of `G`. -/
theorem finrank_eigenspace_normLapMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0) =
      Fintype.card G.ConnectedComponent := by
  let e : Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0 ≃ₗ[ℝ]
      LinearMap.ker G.normLapMatrix.toLin' :=
    { toFun := fun v ↦ ⟨(v : EuclideanSpace ℝ V).ofLp, by
        have hv := Module.End.mem_eigenspace_iff.mp v.2
        rw [zero_smul] at hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.1, by
        rw [Module.End.mem_eigenspace_iff, zero_smul]; apply WithLp.ofLp_injective 2
        change G.normLapMatrix *ᵥ y.1 = 0
        exact Matrix.toLin'_apply G.normLapMatrix y.1 ▸ LinearMap.mem_ker.mp y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, G.finrank_ker_normLapMatrix_eq_card_connectedComponent]

/-- On any connected finite simple graph `G`, the eigenvalue `0` of
`G.normLapMatrix.toEuclideanLin` is simple (`finrank = 1`). -/
theorem finrank_eigenspace_normLapMatrix_zero_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0) = 1 := by
  rw [finrank_eigenspace_normLapMatrix_zero, Fintype.card_eq_one_iff]
  obtain ⟨u₀⟩ := hconn.nonempty
  refine ⟨G.connectedComponentMk u₀, fun C ↦ ?_⟩
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v => exact SimpleGraph.ConnectedComponent.eq.mpr (hconn v u₀)

end Helpers

/-! ### 2. Special Eigenvalues `0` and `2` and Bipartite Symmetry -/

section ZeroTwoAndBipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any finite simple graph `G` and any vertices `x, y : V` in the same connected component
(`G.Reachable x y`), the edge derivative of the normalized Laplacian eigenvalue `0` with respect
to `{x, y}` is `0`. -/
theorem normLapEdgeDeriv_zero_of_reachable (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hreach : G.Reachable x y) : G.normLapEdgeDeriv {s(x, y)} 0 = 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy; exact G.normLapEdgeDeriv_singleton_diag x 0
  let E₀ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0
  by_cases hdim : Module.finrank ℝ E₀ = 0
  · exact G.normLapEdgeDeriv_of_finrank_eq_zero {s(x, y)} hdim
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E₀)) ℝ E₀ := stdOrthonormalBasis ℝ E₀
  have hnd : ∀ e ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hnd 0 b]
  have hterm : ∀ i : Fin (Module.finrank ℝ E₀),
      G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) 0 s(x, y) = 0 := fun i ↦ by
    have hmem : (b i : EuclideanSpace ℝ V) ∈ E₀ := (b i).2
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hmem
    have hmv : G.normLapMatrix *ᵥ (b i : EuclideanSpace ℝ V) = 0 := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hmem
    have hconst := (G.normLapMatrix_mulVec_eq_zero_iff _).mp hmv
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a c : V}, G.Walk a c →
        (b i : EuclideanSpace ℝ V) a / Real.sqrt (G.degree a) =
          (b i : EuclideanSpace ℝ V) c / Real.sqrt (G.degree c) := by
      intro a c p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hconst _ _ hadj).trans ih
    rw [G.normLapEdgeDerivTerm_sq_diff, hwalk w, sub_self, sq, mul_zero, zero_mul, sub_zero]
  simp [hterm]

/-- For any connected finite simple graph `G` and any vertices `x, y : V`, the edge derivative of
the normalized Laplacian eigenvalue `0` with respect to `{x, y}` is `0`. -/
theorem normLapEdgeDeriv_zero_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (x y : V) : G.normLapEdgeDeriv {s(x, y)} 0 = 0 :=
  normLapEdgeDeriv_zero_of_reachable G (hconn x y)

/-- For any finite simple graph `G` and any collection of edges `E_C ⊆ G.edgeFinset`, the edge
derivative of the normalized Laplacian eigenvalue `0` with respect to `E_C` is `0`. -/
theorem normLapEdgeDeriv_zero_of_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) :
    G.normLapEdgeDeriv E_C 0 = 0 := by
  rw [normLapEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset G hEC 0]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hadj : e ∈ G.edgeSet := G.mem_edgeFinset.mp (hEC he)
  induction e using Sym2.ind with | _ x y =>
  exact normLapEdgeDeriv_zero_of_reachable G (SimpleGraph.Adj.reachable hadj)

/-- For any connected finite simple graph `G` and any finite set `E_C` of non-diagonal vertex
pairs, the edge derivative of the normalized Laplacian eigenvalue `0` with respect to `E_C` is
`0`. -/
theorem normLapEdgeDeriv_zero_of_connected_finset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) :
    G.normLapEdgeDeriv E_C 0 = 0 := by
  rw [G.normLapEdgeDeriv_eq_sum_singleton E_C hEC 0]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  exact normLapEdgeDeriv_zero_of_connected hconn x y

/-- For any finite simple graph `G` and any edge `{x, y}` (`G.Adj x y`), the edge derivative of
the normalized Laplacian value `2` with respect to `{x, y}` is `0`. -/
theorem normLapEdgeDeriv_two_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hadj : G.Adj x y) : G.normLapEdgeDeriv {s(x, y)} 2 = 0 := by
  classical
  let E₂ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2
  by_cases hdim : Module.finrank ℝ E₂ = 0
  · exact G.normLapEdgeDeriv_of_finrank_eq_zero {s(x, y)} hdim
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E₂)) ℝ E₂ := stdOrthonormalBasis ℝ E₂
  have hnd : ∀ e ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e.IsDiag := fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hadj.ne
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hnd 2 b]
  have hterm : ∀ i : Fin (Module.finrank ℝ E₂),
      G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) 2 s(x, y) = 0 := fun i ↦ by
    have hmem : (b i : EuclideanSpace ℝ V) ∈ E₂ := (b i).2
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hmv : G.normLapMatrix *ᵥ (b i : EuclideanSpace ℝ V) =
        (2 : ℝ) • (b i : EuclideanSpace ℝ V) := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hmem
    have hneg := ((normLapMatrix_mulVec_eq_two_smul_iff G _).mp hmv).2 x y hadj
    rw [G.normLapEdgeDerivTerm_sq_add, hneg, neg_add_cancel, sub_self, zero_mul,
      zero_pow (by norm_num), sub_zero]
  simp [hterm]

private def signFlipEquiv (s : V → ℝ) (hs : ∀ v : V, s v = 1 ∨ s v = -1) :
    EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ V :=
  { toFun := fun x ↦ WithLp.toLp 2 fun v ↦ s v * x v
    invFun := fun x ↦ WithLp.toLp 2 fun v ↦ s v * x v
    map_add' := fun x y ↦ by ext v; simp [mul_add]
    map_smul' := fun c x ↦ by ext v; simp; ring
    left_inv := fun x ↦ by ext v; rcases hs v with h | h <;> simp [h]
    right_inv := fun x ↦ by ext v; rcases hs v with h | h <;> simp [h]
    norm_map' := fun x ↦ by
      refine le_antisymm ?_ ?_
      all_goals
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine le_of_eq (Finset.sum_congr rfl fun v _ ↦ ?_)
        rcases hs v with h | h <;> simp [h] }

private lemma normLapMatrix_mulVec_apply_of_degree_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) {u : V} (hdu : G.degree u = 0) :
    (G.normLapMatrix *ᵥ y) u = 0 := by
  have hno : ∀ v : V, ¬ G.Adj u v := fun v hadj ↦ (degree_pos_of_adj_local hadj).ne' hdu
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp [hdu]
  · simp [SimpleGraph.normLapMatrix_apply_of_ne_not_adj G huv (hno v)]

omit [Fintype V] [DecidableEq V] in
private lemma colorSign_opp {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {u v : V}
    (hadj : G.Adj u v) :
    (if c v = 0 then (1 : ℝ) else -1) = -(if c u = 0 then (1 : ℝ) else -1) := by
  have hne := c.valid hadj
  have hcu : c u = 0 ∨ c u = 1 := by omega
  have hcv : c v = 0 ∨ c v = 1 := by omega
  rcases hcu with hu | hu <;> rcases hcv with hv | hv <;> simp_all

/-- Sign-flip intertwining between `G.normLapMatrix` and `2 - G.normLapMatrix` for any
`2`-coloring `c` of `G` and any vector vanishing at isolated vertices. -/
theorem normLapMatrix_mulVec_signFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) {x : V → ℝ} (hx0 : ∀ u : V, G.degree u = 0 → x u = 0) :
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    G.normLapMatrix *ᵥ (fun v ↦ s v * x v) =
      fun u ↦ s u * (2 * x u - (G.normLapMatrix *ᵥ x) u) := by
  intro s
  ext u
  by_cases hdu : G.degree u = 0
  · rw [normLapMatrix_mulVec_apply_of_degree_eq_zero G _ hdu,
      normLapMatrix_mulVec_apply_of_degree_eq_zero G _ hdu, hx0 u hdu]
    ring
  · have hdu_pos : 0 < G.degree u := Nat.pos_of_ne_zero hdu
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ (fun v ↦ G.normLapMatrix u v * x v) (Finset.mem_univ u),
      SimpleGraph.normLapMatrix_apply_self_of_degree_pos G hdu_pos, one_mul]
    have hsum : ∑ v ∈ Finset.univ.erase u, G.normLapMatrix u v * (s v * x v) =
        s u * ∑ v ∈ Finset.univ.erase u, -(G.normLapMatrix u v * x v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      by_cases hadj : G.Adj u v
      · dsimp only [s]; rw [colorSign_opp c hadj]; ring
      · rw [SimpleGraph.normLapMatrix_apply_of_ne_not_adj G huv hadj]; ring
    rw [hsum, Finset.sum_neg_distrib]
    ring

private lemma eigenspace_apply_eq_zero_of_degree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {ν : ℝ} (hν : ν ≠ 0) {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = ν • v) {u : V} (hdu : G.degree u = 0) :
    v u = 0 := by
  have hmv : G.normLapMatrix *ᵥ (v : V → ℝ) = ν • (v : V → ℝ) := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv
  have hu := congrFun hmv u
  rw [normLapMatrix_mulVec_apply_of_degree_eq_zero G _ hdu, Pi.smul_apply, smul_eq_mul] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left hν

private lemma signFlipEquiv_mem_eigenspace_two_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) {ν : ℝ} (hν : ν ≠ 0 ∨ ∀ u : V, 0 < G.degree u)
    {v : EuclideanSpace ℝ V}
    (hv : v ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin ν) :
    signFlipEquiv (fun w ↦ if c w = 0 then 1 else -1)
      (fun w ↦ by split_ifs <;> simp) v ∈
      Module.End.eigenspace G.normLapMatrix.toEuclideanLin (2 - ν) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hx0 : ∀ u : V, G.degree u = 0 → v u = 0 := fun u hdu ↦ by
    rcases hν with hne | hpos
    · exact eigenspace_apply_eq_zero_of_degree_eq_zero G hne hv hdu
    · exact absurd hdu (hpos u).ne'
  apply WithLp.ofLp_injective 2
  have hmv : G.normLapMatrix *ᵥ (v : V → ℝ) = ν • (v : V → ℝ) := by
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hv
  change G.normLapMatrix *ᵥ (fun w ↦ (if c w = 0 then (1 : ℝ) else -1) * v w) =
    (2 - ν) • (fun w ↦ (if c w = 0 then (1 : ℝ) else -1) * v w)
  rw [normLapMatrix_mulVec_signFlip G c hx0, hmv]
  ext u
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For a `2`-coloring `c` of `G` and any scalar `μ` with either `μ ∉ ({0, 2} : Set ℝ)` or no
isolated vertices (`∀ u : V, 0 < G.degree u`), vertex-wise sign-flipping across the color classes
gives a linear isometry equivalence between the `μ`-eigenspace and `(2 - μ)`-eigenspace of
`G.normLapMatrix.toEuclideanLin`. -/
def eigenspace_two_sub_equiv_of_bipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) {μ : ℝ}
    (hμ : μ ∉ ({0, 2} : Set ℝ) ∨ ∀ u : V, 0 < G.degree u) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≃ₗᵢ[ℝ]
      Module.End.eigenspace G.normLapMatrix.toEuclideanLin (2 - μ) := by
  let U := signFlipEquiv (fun w ↦ if c w = 0 then (1 : ℝ) else -1)
    (fun w ↦ by split_ifs <;> simp)
  have h1 : μ ≠ 0 ∨ ∀ u : V, 0 < G.degree u :=
    hμ.imp_left fun h h0 ↦ h (by simp [h0])
  have h2 : 2 - μ ≠ 0 ∨ ∀ u : V, 0 < G.degree u :=
    hμ.imp_left fun h hsub ↦ h (by simp [show μ = 2 by linarith])
  exact
    { toFun := fun v ↦ ⟨U v.1, signFlipEquiv_mem_eigenspace_two_sub G c h1 v.2⟩
      invFun := fun v ↦ ⟨U v.1, by
        have hmem := signFlipEquiv_mem_eigenspace_two_sub G c h2 v.2
        rwa [sub_sub_cancel] at hmem⟩
      map_add' := fun a b ↦ Subtype.ext (U.map_add a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (U.map_smul r a.1)
      left_inv := fun a ↦ Subtype.ext (U.left_inv a.1)
      right_inv := fun a ↦ Subtype.ext (U.right_inv a.1)
      norm_map' := fun a ↦ U.norm_map a.1 }

/-- Coordinate evaluation of `eigenspace_two_sub_equiv_of_bipartite` in `EuclideanSpace ℝ V`. -/
@[simp]
theorem eigenspace_two_sub_equiv_of_bipartite_ofLp_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 2)) {μ : ℝ}
    (hμ : μ ∉ ({0, 2} : Set ℝ) ∨ ∀ u : V, 0 < G.degree u)
    (v : Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) (u : V) :
    ((eigenspace_two_sub_equiv_of_bipartite G c hμ v :
      Module.End.eigenspace G.normLapMatrix.toEuclideanLin (2 - μ)) :
      EuclideanSpace ℝ V).ofLp u =
      (if c u = 0 then (1 : ℝ) else -1) * (v : EuclideanSpace ℝ V).ofLp u := by
  rfl

/-- On any bipartite finite simple graph `G`, the `μ`-eigenspace and `(2 - μ)`-eigenspace of
`G.normLapMatrix.toEuclideanLin` have equal dimension whenever `μ ∉ ({0, 2} : Set ℝ)` or `G` has
no isolated vertices. -/
theorem finrank_eigenspace_two_sub_of_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {μ : ℝ}
    (hμ : μ ∉ ({0, 2} : Set ℝ) ∨ ∀ u : V, 0 < G.degree u) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin (2 - μ)) =
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) := by
  obtain ⟨c⟩ := hbip
  exact (eigenspace_two_sub_equiv_of_bipartite G c hμ).symm.toLinearEquiv.finrank_eq

/-- On any bipartite finite simple graph `G`, `2 - μ` is an eigenvalue of
`G.normLapMatrix.toEuclideanLin` if and only if `μ` is, whenever `μ ∉ ({0, 2} : Set ℝ)` or `G`
has no isolated vertices. -/
theorem hasEigenvalue_two_sub_iff_of_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {μ : ℝ}
    (hμ : μ ∉ ({0, 2} : Set ℝ) ∨ ∀ u : V, 0 < G.degree u) :
    Module.End.HasEigenvalue G.normLapMatrix.toEuclideanLin (2 - μ) ↔
      Module.End.HasEigenvalue G.normLapMatrix.toEuclideanLin μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, ne_eq, ne_eq,
    ← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_eigenspace_two_sub_of_bipartite hbip hμ]

/-- On a connected bipartite finite simple graph `G` with an edge `{x, y}`, the normalized
Laplacian eigenvalue `2` is simple (`finrank = 1`) and its edge derivative with respect to
`{x, y}` is `0`. -/
theorem normLapEdgeDeriv_two_of_connected_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) {x y : V} (hadj : G.Adj x y) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2) = 1 ∧
      G.normLapEdgeDeriv {s(x, y)} 2 = 0 := by
  have : Nontrivial V := ⟨⟨x, y, hadj.ne⟩⟩
  refine ⟨?_, normLapEdgeDeriv_two_of_adj G hadj⟩
  have h2 : (2 : ℝ) = 2 - 0 := by ring
  rw [h2, finrank_eigenspace_two_sub_of_bipartite hbip
    (Or.inr (degree_pos_of_connected_nontrivial hconn)),
    finrank_eigenspace_normLapMatrix_zero_of_connected hconn]

/-- On any bipartite finite simple graph `G`, for any edge `{x, y}` (`G.Adj x y`) and any scalar
`μ : ℝ`, the edge derivative of `2 - μ` with respect to `{x, y}` is the negative of the edge
derivative of `μ` with respect to `{x, y}`. -/
theorem normLapEdgeDeriv_two_sub_of_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) {x y : V} (hadj : G.Adj x y) (μ : ℝ) :
    G.normLapEdgeDeriv {s(x, y)} (2 - μ) = -G.normLapEdgeDeriv {s(x, y)} μ := by
  classical
  rcases eq_or_ne μ 0 with rfl | h0
  · rw [sub_zero, normLapEdgeDeriv_two_of_adj G hadj,
      normLapEdgeDeriv_zero_of_reachable G hadj.reachable, neg_zero]
  rcases eq_or_ne μ 2 with rfl | h2
  · rw [sub_self, normLapEdgeDeriv_zero_of_reachable G hadj.reachable,
      normLapEdgeDeriv_two_of_adj G hadj, neg_zero]
  obtain ⟨c⟩ := hbip
  have hμ02 : μ ∉ ({0, 2} : Set ℝ) := by simp [h0, h2]
  let E₁ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  let E₂ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin (2 - μ)
  let e : E₁ ≃ₗᵢ[ℝ] E₂ := eigenspace_two_sub_equiv_of_bipartite G c (Or.inl hμ02)
  by_cases hdim : Module.finrank ℝ E₁ = 0
  · have hdim2 : Module.finrank ℝ E₂ = 0 := by rw [← e.toLinearEquiv.finrank_eq, hdim]
    rw [G.normLapEdgeDeriv_of_finrank_eq_zero {s(x, y)} hdim2,
      G.normLapEdgeDeriv_of_finrank_eq_zero {s(x, y)} hdim, neg_zero]
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E₁)) ℝ E₁ := stdOrthonormalBasis ℝ E₁
  let b₂ : OrthonormalBasis (Fin (Module.finrank ℝ E₁)) ℝ E₂ := b.map e
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hadj.ne
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hEC (2 - μ) b₂,
    G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hEC μ b]
  simp only [Finset.sum_singleton, ← Finset.sum_neg_distrib, ← mul_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hsqx : s x ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsqy : s y ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_opp : s x * s y = -1 := by
    have hy : s y = -s x := colorSign_opp c hadj
    nlinarith [hsqx, hy]
  have hb2 : ∀ u : V, ((b₂ i : E₂) : EuclideanSpace ℝ V) u =
      s u * ((b i : E₁) : EuclideanSpace ℝ V) u := fun u ↦
    eigenspace_two_sub_equiv_of_bipartite_ofLp_apply G c (Or.inl hμ02) (b i) u
  have hmul : (s x * ((b i : E₁) : EuclideanSpace ℝ V) x) *
      (s y * ((b i : E₁) : EuclideanSpace ℝ V) y) =
      -(((b i : E₁) : EuclideanSpace ℝ V) x * ((b i : E₁) : EuclideanSpace ℝ V) y) := by
    linear_combination ((b i : E₁) : EuclideanSpace ℝ V) x *
      ((b i : E₁) : EuclideanSpace ℝ V) y * hs_opp
  rw [G.normLapEdgeDerivTerm_mk, G.normLapEdgeDerivTerm_mk, hb2 x, hb2 y,
    mul_pow, hsqx, one_mul, mul_pow, hsqy, one_mul, hmul]
  ring

end ZeroTwoAndBipartite

end Papers.arxiv_2211_01495
