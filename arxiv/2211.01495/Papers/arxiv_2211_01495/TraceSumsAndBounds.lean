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

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Papers.arxiv_2211_01495.SpectralStructure

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Trace Sums, Edge Transitivity, Non-Edges, and Eigenvalue Bounds

Formalization of the eigenvalue-sum, edge-sum, edge-transitive, bipartite non-edge, and universal
bound results from Sections 2.1–2.4 of *On the Edge Derivative of the Normalized Laplacian with
Applications to Kemeny's Constant* (`arXiv:2211.01495v1`), under standard Lean axioms:

1. Vanishing of the sum of `G.normLapEdgeDeriv` over all `n` normalized Laplacian eigenvalues
   counted with multiplicity, and over all edges `e ∈ G.edgeFinset`.
2. Vanishing of `G.normLapEdgeDeriv` along every edge of an edge-transitive graph.
3. Simplicity of the eigenvalue `2` on connected nontrivial bipartite graphs and exact non-edge
   derivatives at `λ = 2` for both `2`-colorings `G.Coloring (Fin 2)` and explicit bipartitions
   `G.IsBipartiteWith A B`.
4. Universal sharp bounds `-μ ≤ G.normLapEdgeDeriv {s(x, y)} μ ≤ 2 - μ` for every normalized
   Laplacian eigenvalue `μ`, together with endpoint and interior tightness witnesses on `K₂` and
   `pathGraph 3`.

## Main declarations

- `Papers.arxiv_2211_01495.sum_eigenvalues₀_normLapEdgeDeriv_eq_zero`,
  `Papers.arxiv_2211_01495.sum_eigenvalues₀_normLapEdgeDeriv_singleton_eq_zero`,
  `Papers.arxiv_2211_01495.sum_edgeFinset_normLapEdgeDeriv_eq_zero`.
- `Papers.arxiv_2211_01495.normLapEdgeDeriv_eq_zero_of_isEdgeTransitive`.
- `Papers.arxiv_2211_01495.finrank_eigenspace_two_of_connected_bipartite`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_bipartite_diff_part`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_bipartite_same_part`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_isBipartiteWith_diff_part`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_isBipartiteWith_same_part`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_two_isBipartiteWith_same_part_right`.
- `Papers.arxiv_2211_01495.neg_le_normLapEdgeDeriv_and_le_two_sub`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_lower_tight_zero_of_connected`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_upper_tight_two_of_connected_bipartite`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_bounds_tight_top_fin_two`,
  `Papers.arxiv_2211_01495.normLapEdgeDeriv_upper_tight_pathGraph_three`.

## Source correspondence

- `main.tex`:
  - Theorem `\ref{edge-sum-0}` (lines 547–560):
    `sum_eigenvalues₀_normLapEdgeDeriv_eq_zero`,
    `sum_eigenvalues₀_normLapEdgeDeriv_singleton_eq_zero`.
  - Theorem `\ref{evals-sum-0}` (lines 564–601):
    `sum_edgeFinset_normLapEdgeDeriv_eq_zero`.
  - Theorem `\ref{edge-trans}` (lines 610–621):
    `normLapEdgeDeriv_eq_zero_of_isEdgeTransitive`.
  - Theorems `\ref{bipartite-nonedge-diffpart}` and `\ref{bipartite-nonedge-samepart}`
    (lines 674–702):
    `finrank_eigenspace_two_of_connected_bipartite`,
    `normLapEdgeDeriv_two_bipartite_diff_part`,
    `normLapEdgeDeriv_two_bipartite_same_part`,
    `normLapEdgeDeriv_two_isBipartiteWith_diff_part`,
    `normLapEdgeDeriv_two_isBipartiteWith_same_part`,
    `normLapEdgeDeriv_two_isBipartiteWith_same_part_right`.
  - Theorem `\ref{lambda-bounds}` and tightness remarks (lines 755–830):
    `neg_le_normLapEdgeDeriv_and_le_two_sub`,
    `normLapEdgeDeriv_lower_tight_zero_of_connected`,
    `normLapEdgeDeriv_upper_tight_two_of_connected_bipartite`,
    `normLapEdgeDeriv_bounds_tight_top_fin_two`,
    `normLapEdgeDeriv_upper_tight_pathGraph_three`.
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Trace Sums Over All Eigenvalues and Over All Edges -/

section SumZeroAndTransitive

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_eigenvalues₀_inner_eq_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Matrix V V ℝ) :
    let hH := G.isHermitian_normLapMatrix
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      hH.eigenvectorBasis.reindex e.symm
    ∑ i : Fin (Fintype.card V), ⟪b i, M.toEuclideanLin (b i)⟫_ℝ = M.trace := by
  classical
  intro hH e b
  have htr_e : LinearMap.trace ℝ (EuclideanSpace ℝ V) M.toEuclideanLin = M.trace := by
    let bf := EuclideanSpace.basisFun V ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ bf.toBasis M.toEuclideanLin, Matrix.trace]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bf.coe_toBasis, bf.coe_toBasis_repr_apply,
      bf.repr_apply_apply]
    simp [bf, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      Matrix.toLpLin_apply]
  have htr := LinearMap.trace_eq_matrix_trace ℝ b.toBasis M.toEuclideanLin
  rw [htr_e] at htr
  rw [htr, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]

/-- For any finite simple graph `G` and any finite set `E_C` of vertex pairs, summing the
normalized Laplacian edge derivative `G.normLapEdgeDeriv E_C λ_i` over all `n` eigenvalues `λ_i`
counted with multiplicity equals `0`. -/
theorem sum_eigenvalues₀_normLapEdgeDeriv_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) :
    ∑ i : Fin (Fintype.card V),
      G.normLapEdgeDeriv E_C (G.isHermitian_normLapMatrix.eigenvalues₀ i) = 0 := by
  classical
  let hH := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hH.eigenvectorBasis.reindex e.symm
  have hb : ∀ j : Fin (Fintype.card V),
      G.normLapMatrix.toEuclideanLin (b j) = hH.eigenvalues₀ j • b j := by
    intro j
    apply WithLp.ofLp_injective 2
    have hmv := hH.mulVec_eigenvectorBasis (e j)
    rw [hH.eigenvalues_apply_equivOfCardEq] at hmv
    change G.normLapMatrix *ᵥ ⇑(b j) = hH.eigenvalues₀ j • ⇑(b j)
    simpa [b, OrthonormalBasis.reindex_apply, e] using hmv
  have hfib_sum : ∀ μ : ℝ, (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      hH.eigenvalues₀ j = μ).card • G.normLapEdgeDeriv E_C μ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ hH.eigenvalues₀ j = μ),
        ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ := by
    intro μ
    let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
    let s := Finset.univ.filter fun j : Fin (Fintype.card V) ↦ hH.eigenvalues₀ j = μ
    have hE_eq : E_μ = Submodule.span ℝ (Set.range fun j : s ↦ b j.1) := by
      apply le_antisymm
      · intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hj : hH.eigenvalues₀ j = μ
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
        · have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
          have hmul : (μ - hH.eigenvalues₀ j) * ⟪b j, x⟫_ℝ = 0 := by
            calc (μ - hH.eigenvalues₀ j) * ⟪b j, x⟫_ℝ
                = ⟪b j, μ • x⟫_ℝ - ⟪hH.eigenvalues₀ j • b j, x⟫_ℝ := by
                  rw [inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial]; ring
              _ = ⟪b j, G.normLapMatrix.toEuclideanLin x⟫_ℝ -
                    ⟪G.normLapMatrix.toEuclideanLin (b j), x⟫_ℝ := by rw [hx, hb j]
              _ = 0 := by rw [hsymm (b j) x, sub_self]
          have hzero : b.repr x j = 0 := by
            rw [b.repr_apply_apply]
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hj))
          simp [hzero]
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hb j.1, (Finset.mem_filter.mp j.2).2]
    by_cases hs0 : s.card = 0
    · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs0
      change s.card • G.normLapEdgeDeriv E_C μ =
        ∑ j ∈ s, ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ
      rw [hs_empty]
      simp
    · have hind : LinearIndependent ℝ (fun j : s ↦ b j.1) :=
        b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      have hfin : Module.finrank ℝ E_μ = Fintype.card s := by
        rw [hE_eq, finrank_span_eq_card hind]
      let f : s → E_μ := fun j ↦ ⟨b j.1, by
        rw [Module.End.mem_eigenspace_iff, hb j.1, (Finset.mem_filter.mp j.2).2]⟩
      have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
        have hij := orthonormal_iff_ite.mp b.orthonormal i.1 j.1
        by_cases heq : i = j
        · subst heq; simp [f]
        · have hne : i.1 ≠ j.1 := fun h ↦ heq (Subtype.ext h)
          simp [f, heq, hne] at hij ⊢
      have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
        apply le_of_eq; symm; apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hf_orth.linearIndependent, hfin]
      let bμ : OrthonormalBasis s ℝ E_μ := OrthonormalBasis.mk hf_orth hf_span
      have hfin_b : Module.finrank ℝ E_μ = Fintype.card s :=
        Module.finrank_eq_card_basis bμ.toBasis
      let T : E_μ →ₗ[ℝ] E_μ :=
        (LinearMap.adjoint E_μ.subtype).comp
          ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype)
      have htr : LinearMap.trace ℝ E_μ T =
          ∑ j ∈ s, ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ := by
        rw [LinearMap.trace_eq_matrix_trace ℝ bμ.toBasis, Matrix.trace, Finset.univ_eq_attach,
          ← Finset.sum_attach s fun j ↦ ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bμ.coe_toBasis,
          bμ.coe_toBasis_repr_apply, bμ.repr_apply_apply]
        change ⟪bμ j, T (bμ j)⟫_ℝ = _
        dsimp only [T]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        have hb_eq : (bμ j : EuclideanSpace ℝ V) = b j.1 := by
          simp [bμ, OrthonormalBasis.coe_mk, f]
        change ⟪(bμ j : EuclideanSpace ℝ V),
          (G.normLapDeriv E_C).toEuclideanLin (bμ j : EuclideanSpace ℝ V)⟫_ℝ = _
        rw [hb_eq]
      have hspos : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
      change (s.card : ℕ) • G.normLapEdgeDeriv E_C μ =
        ∑ j ∈ s, ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ
      rw [nsmul_eq_mul, G.normLapEdgeDeriv_def]
      dsimp only
      change (s.card : ℝ) * ((Module.finrank ℝ E_μ : ℝ)⁻¹ * LinearMap.trace ℝ E_μ T) = _
      rw [hfin_b, Fintype.card_coe, ← mul_assoc, mul_inv_cancel₀ hspos, one_mul, htr]
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues₀
  calc ∑ i : Fin (Fintype.card V), G.normLapEdgeDeriv E_C (hH.eigenvalues₀ i)
      = ∑ μ ∈ S, ∑ _i ∈ Finset.univ.filter (fun j ↦ hH.eigenvalues₀ j = μ),
          G.normLapEdgeDeriv E_C μ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues₀) (t := S)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ μ ∈ S, (Finset.univ.filter (fun j ↦ hH.eigenvalues₀ j = μ)).card •
          G.normLapEdgeDeriv E_C μ := by
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_const _
    _ = ∑ μ ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ hH.eigenvalues₀ j = μ),
          ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ := by
        refine Finset.sum_congr rfl fun μ _ ↦ hfib_sum μ
    _ = ∑ j : Fin (Fintype.card V), ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ :=
        Finset.sum_fiberwise_of_maps_to (g := hH.eigenvalues₀) (t := S)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (f := fun j ↦ ⟪b j, (G.normLapDeriv E_C).toEuclideanLin (b j)⟫_ℝ)
    _ = (G.normLapDeriv E_C).trace := sum_eigenvalues₀_inner_eq_trace G _
    _ = 0 := G.trace_normLapDeriv E_C

/-- For any finite simple graph `G` and any vertices `x, y : V`, summing the normalized Laplacian
edge derivative `G.normLapEdgeDeriv {s(x, y)} λ_i` over all `n` eigenvalues counted with
multiplicity equals `0`. -/
theorem sum_eigenvalues₀_normLapEdgeDeriv_singleton_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) :
    ∑ i : Fin (Fintype.card V),
      G.normLapEdgeDeriv {s(x, y)} (G.isHermitian_normLapMatrix.eigenvalues₀ i) = 0 :=
  sum_eigenvalues₀_normLapEdgeDeriv_eq_zero G {s(x, y)}

private lemma normLapDeriv_edgeFinset_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normLapDeriv G.edgeFinset = 0 := by
  have hc : ∀ u : V, SimpleGraph.pairDeg G.edgeFinset u = G.degree u := fun u ↦ by
    rw [SimpleGraph.pairDeg_def, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset,
      G.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have ha : ∀ u v : V,
      SimpleGraph.pairAdjMatrix G.edgeFinset u v = if G.Adj u v then 1 else 0 := fun u v ↦ by
    rw [SimpleGraph.pairAdjMatrix_apply]
    by_cases hadj : G.Adj u v
    · have hm : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      simp [hadj, hadj.ne, hm]
    · have hm : s(u, v) ∉ G.edgeFinset := by rwa [G.mem_edgeFinset]
      simp [hadj, hm]
  ext u v
  rw [G.normLapDeriv_apply, Matrix.zero_apply]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte, hc u, hc v, ha u v]
    by_cases hdu : G.degree u = 0
    · have hno : ¬ G.Adj u v := fun h ↦ by
        have hpos := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
        rw [G.card_neighborFinset_eq_degree] at hpos; omega
      simp [hdu, hno]
    · by_cases hdv : G.degree v = 0
      · have hno : ¬ G.Adj u v := fun h ↦ by
          have hpos := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
          rw [G.card_neighborFinset_eq_degree] at hpos; omega
        simp [hdv, hno]
      · have hdu_r : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdu
        have hdv_r : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdv
        by_cases hadj : G.Adj u v
        · simp only [hadj, ↓reduceIte, div_self hdu_r, div_self hdv_r]; ring
        · simp [hadj]

/-- For any finite simple graph `G` and any scalar `μ : ℝ`, summing `G.normLapEdgeDeriv {e} μ`
over all edges `e ∈ G.edgeFinset` equals `0`. -/
theorem sum_edgeFinset_normLapEdgeDeriv_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) :
    ∑ e ∈ G.edgeFinset, G.normLapEdgeDeriv {e} μ = 0 := by
  have hEC : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
  rw [← G.normLapEdgeDeriv_eq_sum_singleton G.edgeFinset hEC μ, G.normLapEdgeDeriv_def,
    normLapDeriv_edgeFinset_eq_zero]
  simp

/-- If a finite simple graph `G` is edge-transitive, then for every edge `{x, y}` of `G` and
every scalar `μ : ℝ`, the normalized Laplacian edge derivative `G.normLapEdgeDeriv {s(x, y)} μ`
is `0`. -/
theorem normLapEdgeDeriv_eq_zero_of_isEdgeTransitive {G : SimpleGraph V} [DecidableRel G.Adj]
    (het : G.IsEdgeTransitive) {x y : V} (hadj : G.Adj x y) (μ : ℝ) :
    G.normLapEdgeDeriv {s(x, y)} μ = 0 := by
  have hconst : ∀ e ∈ G.edgeFinset,
      G.normLapEdgeDeriv {e} μ = G.normLapEdgeDeriv {s(x, y)} μ := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp he
    obtain ⟨σ, hσ⟩ := het hadj hab
    rw [← hσ]
    exact σ.normLapEdgeDeriv_singleton x y μ
  have hsum := sum_edgeFinset_normLapEdgeDeriv_eq_zero G μ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hsum
  have hpos : (G.edgeFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(x, y), G.mem_edgeFinset.mpr hadj⟩)).ne'
  exact (mul_eq_zero.mp hsum).resolve_left hpos

end SumZeroAndTransitive

/-! ### 2. Simplicity of `2` and Non-Edges in Connected Bipartite Graphs -/

section BipartiteNonEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any connected finite simple bipartite graph `G` on a nontrivial vertex type, the
eigenvalue `2` of `G.normLapMatrix.toEuclideanLin` is simple (`finrank = 1`). -/
theorem finrank_eigenspace_two_of_connected_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (hbip : G.IsBipartite) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2) = 1 := by
  have h2 : (2 : ℝ) = 2 - 0 := by ring
  rw [h2, finrank_eigenspace_two_sub_of_bipartite hbip
    (Or.inr (degree_pos_of_connected_nontrivial hconn)),
    finrank_eigenspace_normLapMatrix_zero_of_connected hconn]

private lemma bipartite_coloring_two_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (c : G.Coloring (Fin 2)) :
    let dsqrt : V → ℝ := fun v ↦ Real.sqrt (G.degree v)
    let w : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ (if c v = 0 then 1 else -1) * dsqrt v
    G.normLapMatrix.toEuclideanLin w = (2 : ℝ) • w ∧
      ‖w‖ ^ 2 = 2 * (G.edgeFinset.card : ℝ) ∧
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2) = 1 := by
  intro dsqrt w
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs_sq : ∀ v : V, s v ^ 2 = 1 := fun v ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hmv : G.normLapMatrix.toEuclideanLin w = (2 : ℝ) • w := by
    apply WithLp.ofLp_injective 2
    change G.normLapMatrix *ᵥ (fun v ↦ s v * dsqrt v) = (2 : ℝ) • (fun v ↦ s v * dsqrt v)
    rw [normLapMatrix_mulVec_signFlip G c (fun u hu ↦ by simp [dsqrt, hu]),
      G.normLapMatrix_mulVec_sqrtDeg_eq_zero]
    ext u
    simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm_sq : ‖w‖ ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ v : V, ‖w v‖ ^ 2
        = ∑ v : V, (G.degree v : ℝ) := Finset.sum_congr rfl fun v _ ↦ by
          change |s v * dsqrt v| ^ 2 = (G.degree v : ℝ)
          rw [sq_abs, mul_pow, hs_sq, one_mul]
          exact Real.sq_sqrt (Nat.cast_nonneg _)
      _ = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
  exact ⟨hmv, hnorm_sq, finrank_eigenspace_two_of_connected_bipartite hconn ⟨c⟩⟩

private lemma bipartite_unit_two_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (c : G.Coloring (Fin 2)) :
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    let w : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ s v * Real.sqrt (G.degree v)
    let v : EuclideanSpace ℝ V := (‖w‖)⁻¹ • w
    G.normLapMatrix.toEuclideanLin v = (2 : ℝ) • v ∧ ‖v‖ = 1 ∧
      ‖w‖ ^ 2 = 2 * (G.edgeFinset.card : ℝ) ∧
      (∀ z : V, v z / Real.sqrt (G.degree z) = (‖w‖)⁻¹ * s z) ∧
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2) = 1 ∧
      0 < (G.edgeFinset.card : ℝ) := by
  intro s w v
  obtain ⟨hmv, hnorm_sq, hdim⟩ := bipartite_coloring_two_eigenvector hconn c
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (degree_pos_of_connected_nontrivial hconn x)
  have hm_pos : (0 : ℝ) < G.edgeFinset.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(x, z), G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset x z).mp hz)⟩)
  have hw_pos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hnorm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg w) (Ne.symm (sq_pos_iff.mp this))
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hv_eig : G.normLapMatrix.toEuclideanLin v = (2 : ℝ) • v := by
    dsimp only [v]; rw [LinearMap.map_smul, hmv, smul_comm]
  have hv_coord : ∀ u : V, v u / Real.sqrt (G.degree u) = (‖w‖)⁻¹ * s u := fun u ↦ by
    have hdu_pos : (0 : ℝ) < Real.sqrt (G.degree u) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected_nontrivial hconn u))
    change ((‖w‖)⁻¹ * (s u * Real.sqrt (G.degree u))) / Real.sqrt (G.degree u) = (‖w‖)⁻¹ * s u
    rw [← mul_assoc, mul_div_cancel_right₀ _ hdu_pos.ne']
  exact ⟨hv_eig, hv_norm, hnorm_sq, hv_coord, hdim, hm_pos⟩

/-- On a connected finite simple graph `G` equipped with a `2`-coloring `c`, if `x` and `y` lie
in opposite color classes (`c x ≠ c y`), then the normalized Laplacian edge derivative at the
simple eigenvalue `2` with respect to `{x, y}` equals `0`. -/
theorem normLapEdgeDeriv_two_bipartite_diff_part {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (c : G.Coloring (Fin 2)) {x y : V} (hdiff : c x ≠ c y) :
    G.normLapEdgeDeriv {s(x, y)} 2 = 0 := by
  have hxy : x ≠ y := fun h ↦ hdiff (by subst h; rfl)
  have : Nontrivial V := ⟨⟨x, y, hxy⟩⟩
  obtain ⟨hv_eig, hv_norm, _, hv_coord, hdim, _⟩ := bipartite_unit_two_eigenvector hconn c
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [G.normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm hdim, Finset.sum_singleton,
    G.normLapEdgeDerivTerm_sq_add, sub_self, zero_mul, zero_sub, hv_coord x, hv_coord y]
  have hs_opp : (if c x = 0 then (1 : ℝ) else -1) = -(if c y = 0 then (1 : ℝ) else -1) := by
    have hcx : c x = 0 ∨ c x = 1 := by omega
    have hcy : c y = 0 ∨ c y = 1 := by omega
    rcases hcx with hx | hx <;> rcases hcy with hy | hy <;> simp_all
  change -( _ * (if c x = 0 then (1 : ℝ) else -1) +
      _ * (if c y = 0 then (1 : ℝ) else -1) ) ^ 2 = 0
  rw [hs_opp]
  ring

/-- On a connected finite simple graph `G` equipped with a `2`-coloring `c`, if `x` and `y` are
distinct vertices in the same color class (`c x = c y`), then the normalized Laplacian edge
derivative at the simple eigenvalue `2` with respect to the non-edge `{x, y}` equals
`-2 / |E(G)|`. -/
theorem normLapEdgeDeriv_two_bipartite_same_part {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (c : G.Coloring (Fin 2)) {x y : V}
    (hne : x ≠ y) (hsame : c x = c y) :
    G.normLapEdgeDeriv {s(x, y)} 2 = -(2 : ℝ) / (G.edgeFinset.card : ℝ) := by
  have : Nontrivial V := ⟨⟨x, y, hne⟩⟩
  obtain ⟨hv_eig, hv_norm, hnorm_sq, hv_coord, hdim, hm_pos⟩ :=
    bipartite_unit_two_eigenvector hconn c
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hne
  rw [G.normLapEdgeDeriv_eq_simple {s(x, y)} hEC hv_eig hv_norm hdim, Finset.sum_singleton,
    G.normLapEdgeDerivTerm_sq_add, sub_self, zero_mul, zero_sub, hv_coord x, hv_coord y]
  change -( _ * (if c x = 0 then (1 : ℝ) else -1) +
      _ * (if c y = 0 then (1 : ℝ) else -1) ) ^ 2 = -(2 : ℝ) / (G.edgeFinset.card : ℝ)
  rw [hsame]
  have hs_sq : (if c y = 0 then (1 : ℝ) else -1) ^ 2 = (1 : ℝ) := by split_ifs <;> norm_num
  have hnorm_sq' : ‖WithLp.toLp 2 (fun v ↦
      (if c v = 0 then (1 : ℝ) else -1) * Real.sqrt (G.degree v))‖ ^ 2 =
      2 * (G.edgeFinset.card : ℝ) := hnorm_sq
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 := hm_pos.ne'
  rw [← two_mul, mul_pow, mul_pow, hs_sq, mul_one, inv_pow, hnorm_sq']
  field_simp [hm_ne]

omit [Fintype V] [DecidableEq V] in
private def coloringOfIsBipartiteWith {G : SimpleGraph V} {A B : Set V}
    [DecidablePred (· ∈ A)] (hbip : G.IsBipartiteWith A B) : G.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v ↦ if v ∈ A then 0 else 1) fun {u w} hadj ↦ by
    rcases hbip.mem_of_adj hadj with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · have hnw : w ∉ A := Set.disjoint_right.mp hbip.disjoint hw
      simp [hu, hnw]
    · have hnu : u ∉ A := Set.disjoint_right.mp hbip.disjoint hu
      simp [hnu, hw]

/-- On a connected finite simple graph `G` that is bipartite with parts `A` and `B`, for any
vertices `x ∈ A` and `y ∈ B` in opposite parts, the normalized Laplacian edge derivative at the
simple eigenvalue `2` with respect to `{x, y}` equals `0`. -/
theorem normLapEdgeDeriv_two_isBipartiteWith_diff_part {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) :
    G.normLapEdgeDeriv {s(x, y)} 2 = 0 := by
  classical
  have hny : y ∉ A := Set.disjoint_right.mp hbip.disjoint hy
  refine normLapEdgeDeriv_two_bipartite_diff_part hconn (coloringOfIsBipartiteWith hbip) ?_
  change (if x ∈ A then (0 : Fin 2) else 1) ≠ (if y ∈ A then 0 else 1)
  simp [hx, hny]

/-- On a connected finite simple graph `G` that is bipartite with parts `A` and `B`, for any
distinct vertices `x, y ∈ A` in the same part `A`, the normalized Laplacian edge derivative at
the simple eigenvalue `2` with respect to the non-edge `{x, y}` equals `-2 / |E(G)|`. -/
theorem normLapEdgeDeriv_two_isBipartiteWith_same_part {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B) {x y : V}
    (hne : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) :
    G.normLapEdgeDeriv {s(x, y)} 2 = -(2 : ℝ) / (G.edgeFinset.card : ℝ) := by
  classical
  refine normLapEdgeDeriv_two_bipartite_same_part hconn (coloringOfIsBipartiteWith hbip) hne ?_
  change (if x ∈ A then (0 : Fin 2) else 1) = (if y ∈ A then 0 else 1)
  simp [hx, hy]

/-- Symmetric counterpart of `normLapEdgeDeriv_two_isBipartiteWith_same_part` for distinct
vertices `x, y ∈ B` in the second part `B` of `G.IsBipartiteWith A B`. -/
theorem normLapEdgeDeriv_two_isBipartiteWith_same_part_right {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {A B : Set V} (hbip : G.IsBipartiteWith A B)
    {x y : V} (hne : x ≠ y) (hx : x ∈ B) (hy : y ∈ B) :
    G.normLapEdgeDeriv {s(x, y)} 2 = -(2 : ℝ) / (G.edgeFinset.card : ℝ) :=
  normLapEdgeDeriv_two_isBipartiteWith_same_part hconn hbip.symm hne hx hy

end BipartiteNonEdges

/-! ### 3. Universal Bounds on Normalized Laplacian Edge Derivatives and Tightness -/

section BoundsAndTightness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any finite simple graph `G`, any eigenvalue `μ` of `G.normLapMatrix` (`eigenspace ≠ ⊥`),
and any vertex pair `{x, y}`, the normalized Laplacian edge derivative satisfies
`-μ ≤ G.normLapEdgeDeriv {s(x, y)} μ ≤ 2 - μ`. -/
theorem neg_le_normLapEdgeDeriv_and_le_two_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {μ : ℝ} (hμ : Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥)
    (x y : V) :
    -μ ≤ G.normLapEdgeDeriv {s(x, y)} μ ∧ G.normLapEdgeDeriv {s(x, y)} μ ≤ 2 - μ := by
  classical
  have ⟨hμ0, hμ2⟩ := eigenvalue_nonneg_and_le_two_of_ne_bot G hμ
  by_cases hxy : x = y
  · subst hxy
    rw [G.normLapEdgeDeriv_singleton_diag]
    exact ⟨by linarith, by linarith⟩
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  have hdim_ne : Module.finrank ℝ E_μ ≠ 0 := fun h0 ↦ hμ (by
    simpa [E_μ] using Submodule.finrank_eq_zero.mp h0)
  have hk_pos : (0 : ℝ) < Module.finrank ℝ E_μ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdim_ne)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E_μ)) ℝ E_μ := stdOrthonormalBasis ℝ E_μ
  have hEC : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hxy
  rw [G.normLapEdgeDeriv_eq_orthonormalBasis {s(x, y)} hEC μ b]
  simp only [Finset.sum_singleton, Fintype.card_fin]
  have hsum_le_one : ∀ i : Fin (Module.finrank ℝ E_μ),
      (b i : EuclideanSpace ℝ V) x ^ 2 / (G.degree x : ℝ) +
        (b i : EuclideanSpace ℝ V) y ^ 2 / (G.degree y : ℝ) ≤ 1 := fun i ↦ by
    have hnorm : ‖(b i : EuclideanSpace ℝ V)‖ = 1 := b.orthonormal.1 i
    have hsq_sum : ∑ z : V, (b i : EuclideanSpace ℝ V) z ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (b i : EuclideanSpace ℝ V)
      rw [hnorm, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hterm_le : ∀ z : V, (b i : EuclideanSpace ℝ V) z ^ 2 / (G.degree z : ℝ) ≤
        (b i : EuclideanSpace ℝ V) z ^ 2 := fun z ↦ by
      by_cases hz : G.degree z = 0
      · simp [hz, sq_nonneg]
      · exact div_le_self (sq_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hz)
    have hpair_le :
        (b i : EuclideanSpace ℝ V) x ^ 2 + (b i : EuclideanSpace ℝ V) y ^ 2 ≤ 1 := by
      rw [← hsq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _
          (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)]
      have hrest : 0 ≤ ∑ z ∈ (Finset.univ.erase x).erase y, (b i : EuclideanSpace ℝ V) z ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    linarith [hterm_le x, hterm_le y]
  have hterm_lower : ∀ i : Fin (Module.finrank ℝ E_μ),
      -μ ≤ G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ s(x, y) := fun i ↦ by
    rw [G.normLapEdgeDerivTerm_sq_diff]
    have h1 : 0 ≤ ((b i : EuclideanSpace ℝ V) x / Real.sqrt (G.degree x) -
        (b i : EuclideanSpace ℝ V) y / Real.sqrt (G.degree y)) ^ 2 := sq_nonneg _
    have h2 : μ * ((b i : EuclideanSpace ℝ V) x ^ 2 / (G.degree x : ℝ) +
        (b i : EuclideanSpace ℝ V) y ^ 2 / (G.degree y : ℝ)) ≤ μ * 1 :=
      mul_le_mul_of_nonneg_left (hsum_le_one i) hμ0
    linarith
  have hterm_upper : ∀ i : Fin (Module.finrank ℝ E_μ),
      G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ s(x, y) ≤ 2 - μ := fun i ↦ by
    rw [G.normLapEdgeDerivTerm_sq_add]
    have h1 : 0 ≤ ((b i : EuclideanSpace ℝ V) x / Real.sqrt (G.degree x) +
        (b i : EuclideanSpace ℝ V) y / Real.sqrt (G.degree y)) ^ 2 := sq_nonneg _
    have h2 : (2 - μ) * ((b i : EuclideanSpace ℝ V) x ^ 2 / (G.degree x : ℝ) +
        (b i : EuclideanSpace ℝ V) y ^ 2 / (G.degree y : ℝ)) ≤ (2 - μ) * 1 :=
      mul_le_mul_of_nonneg_left (hsum_le_one i) (by linarith)
    linarith
  have hk_ne : (Module.finrank ℝ E_μ : ℝ) ≠ 0 := hk_pos.ne'
  constructor
  · have hsum_ge : (Module.finrank ℝ E_μ : ℝ) * (-μ) ≤
        ∑ i : Fin (Module.finrank ℝ E_μ),
          G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ s(x, y) := by
      calc (Module.finrank ℝ E_μ : ℝ) * (-μ)
          = ∑ _i : Fin (Module.finrank ℝ E_μ), (-μ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm_lower i
    calc -μ = (Module.finrank ℝ E_μ : ℝ)⁻¹ * ((Module.finrank ℝ E_μ : ℝ) * (-μ)) := by
          field_simp [hk_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hk_pos.le)
  · have hsum_le : ∑ i : Fin (Module.finrank ℝ E_μ),
          G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ s(x, y) ≤
        (Module.finrank ℝ E_μ : ℝ) * (2 - μ) := by
      calc ∑ i : Fin (Module.finrank ℝ E_μ),
            G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ s(x, y)
          ≤ ∑ _i : Fin (Module.finrank ℝ E_μ), (2 - μ) :=
            Finset.sum_le_sum fun i _ ↦ hterm_upper i
        _ = (Module.finrank ℝ E_μ : ℝ) * (2 - μ) := by simp; ring
    calc _ ≤ (Module.finrank ℝ E_μ : ℝ)⁻¹ * ((Module.finrank ℝ E_μ : ℝ) * (2 - μ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)
      _ = 2 - μ := by field_simp [hk_ne]

/-- Lower-bound tightness on any connected finite simple graph `G`: `0` is a genuine eigenvalue
of `G.normLapMatrix` and `G.normLapEdgeDeriv {s(x, y)} 0` attains `-0` for every vertex pair
`{x, y}`. -/
theorem normLapEdgeDeriv_lower_tight_zero_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (x y : V) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin 0 ≠ ⊥ ∧
      G.normLapEdgeDeriv {s(x, y)} 0 = -(0 : ℝ) := by
  refine ⟨fun hbot ↦ ?_, by rw [normLapEdgeDeriv_zero_of_connected hconn x y, neg_zero]⟩
  have hfin := finrank_eigenspace_normLapMatrix_zero_of_connected hconn
  rw [hbot, finrank_bot] at hfin
  omega

/-- Upper-bound tightness at `μ = 2` on any connected bipartite finite simple graph `G` with an
edge `{x, y}`: `2` is a genuine eigenvalue of `G.normLapMatrix` and
`G.normLapEdgeDeriv {s(x, y)} 2` attains `2 - 2 = 0`. -/
theorem normLapEdgeDeriv_upper_tight_two_of_connected_bipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite) {x y : V}
    (hadj : G.Adj x y) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin 2 ≠ ⊥ ∧
      G.normLapEdgeDeriv {s(x, y)} 2 = 2 - (2 : ℝ) := by
  obtain ⟨hfin, hval⟩ := normLapEdgeDeriv_two_of_connected_bipartite hconn hbip hadj
  refine ⟨fun hbot ↦ ?_, by rw [hval, sub_self]⟩
  rw [hbot, finrank_bot] at hfin
  omega

/-- Simultaneous endpoint tightness of `neg_le_normLapEdgeDeriv_and_le_two_sub` on the complete
graph `K₂ = (⊤ : SimpleGraph (Fin 2))` along its edge `{0, 1}`: `0` and `2` are genuine
eigenvalues attaining `-0` and `2 - 2` respectively. -/
theorem normLapEdgeDeriv_bounds_tight_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).Adj 0 1 ∧
      Module.End.eigenspace (⊤ : SimpleGraph (Fin 2)).normLapMatrix.toEuclideanLin 0 ≠ ⊥ ∧
      Module.End.eigenspace (⊤ : SimpleGraph (Fin 2)).normLapMatrix.toEuclideanLin 2 ≠ ⊥ ∧
      (⊤ : SimpleGraph (Fin 2)).normLapEdgeDeriv {s(0, 1)} 0 = -(0 : ℝ) ∧
      (⊤ : SimpleGraph (Fin 2)).normLapEdgeDeriv {s(0, 1)} 2 = 2 - (2 : ℝ) := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  obtain ⟨h0_eig, h0_eq⟩ := normLapEdgeDeriv_lower_tight_zero_of_connected hconn 0 1
  obtain ⟨h2_eig, h2_eq⟩ :=
    normLapEdgeDeriv_upper_tight_two_of_connected_bipartite hconn hbip hadj
  exact ⟨hconn, hadj, h0_eig, h2_eig, h0_eq, h2_eq⟩

/-- Interior-eigenvalue upper-bound tightness of `neg_le_normLapEdgeDeriv_and_le_two_sub` on
`SimpleGraph.pathGraph 3` at the simple interior eigenvalue `μ = 1` along the non-edge `{0, 2}`
between its degree-`1` leaf twins, achieving `2 - 1 = 1`. -/
theorem normLapEdgeDeriv_upper_tight_pathGraph_three :
    (SimpleGraph.pathGraph 3).Connected ∧
      ¬ (SimpleGraph.pathGraph 3).Adj 0 2 ∧
      (0 : Fin 3) ≠ 2 ∧
      Module.finrank ℝ
        (Module.End.eigenspace (SimpleGraph.pathGraph 3).normLapMatrix.toEuclideanLin 1) = 1 ∧
      Module.End.eigenspace (SimpleGraph.pathGraph 3).normLapMatrix.toEuclideanLin 1 ≠ ⊥ ∧
      (SimpleGraph.pathGraph 3).normLapEdgeDeriv {s(0, 2)} 1 = 2 - (1 : ℝ) := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, by decide, by decide,
    SimpleGraph.finrank_eigenspace_normLapMatrix_pathGraph_three_one,
    SimpleGraph.eigenspace_normLapMatrix_pathGraph_three_one_ne_bot, ?_⟩
  rw [SimpleGraph.normLapEdgeDeriv_pathGraph_three_one]
  norm_num

end BoundsAndTightness

end Papers.arxiv_2211_01495
