module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.MatchingFamilies

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Matching-Family Benchmarks, Concrete Spectra, and Figure 4 Erratum Repair

This module formalizes the concrete Section 5 benchmark graphs and spectral computations from
Figures 3 and 4 (`fig3Graph`, `fig3DoubleG3`, `fig4GraphG2`, `fig4GraphG3`) together with the
disproofs and sharp repair for the printed Figure 4 edge clique partition (`main.tex:625`), proved
under standard Lean axioms:
1. **Figure 3 benchmark (`fig3Graph` and `fig3DoubleG3`)**: constructs the `5`-vertex graph
   `fig3Graph`, its `4`-part tight content decomposition `fig3ECP` (`edgeCliqueContent = 4`,
   `maxEcpCliqueDegree = 2`, `adjMinEigenvalue = -2`), computes its exact characteristic
   polynomial `(X + 2) * X ^ 2 * (X ^ 2 - 2 * X - 4)` and spectrum multiset
   `{-2, 1 - √5, 0, 0, 1 + √5}`, and derives `adjMinEigenvalue = -3` and the `10`-eigenvalue
   spectrum of the identity matching double `fig3DoubleG3`.
2. **Figure 4 benchmark (`fig4GraphG2` and `fig4GraphG3`)**: constructs the `6`-vertex graph
   `fig4GraphG2`, embeds `fig3Graph` via `fig4Embedding` to obtain
   `fig4GraphG2.adjMinEigenvalue ≤ -2` from Corollary 3.5, defines the fiber-preserving
   permutation `fig4Perm` (`[0, 4, 5, 3, 1, 2]`) preserving `fig4Vec`, and forms
   `fig4GraphG3 := matchingDouble fig4GraphG2 fig4Perm`.
3. **Printed ECP discrepancy and sharp repair (`main.tex:625`)**: disproves
   `IsEdgeCliquePartition fig4GraphG2 fig4LiteralTextECP`, verifies that the single-edge typo fix
   `fig4NaiveRepairedECP` is an ECP with `ecpCliqueDegree 2 = 3` and violates Theorem 3.1(2)(b)
   for `fig4Vec` (and fails tightness), and constructs the `4`-part tight content decomposition
   `fig4TightECP` (`maxEcpCliqueDegree = 2`), proving `fig4GraphG2.adjMinEigenvalue = -2`,
   `fig4GraphG3.adjMinEigenvalue = -3`, and non-cospectrality
   `fig4GraphG3.spectrumMultiset ≠ σ(G_2) ± 1`.

## Main declarations

* **Figure 3 (`H` and identity matching double `fig3DoubleG3`)**: `fig3EdgeFinset`,
  `fig3EdgeFinset_def`, `fig3Graph`, `fig3Graph_def`, `fig3Graph_adj`,
  `instDecidableRelFig3GraphAdj`, `fig3ECP`, `fig3ECP_def`, `fig3Vec`, `fig3Vec_def`,
  `fig3Vec_apply`, `isEdgeCliquePartition_fig3ECP`, `edgeCliqueContent_fig3Graph`,
  `isContentDecomp_fig3ECP`, `maxEcpCliqueDegree_fig3ECP`, `isTightECP_fig3ECP`,
  `adjMinEigenvalue_fig3Graph`, `charpoly_adjMatrix_fig3Graph`, `spectrumMultiset_fig3Graph`,
  `fig3DoubleG3`, `fig3DoubleG3_def`, `fig3DoubleG3_adj`, `adjMinEigenvalue_fig3DoubleG3`,
  `spectrumMultiset_fig3DoubleG3`.
* **Figure 4 (`G_2`, `G_3`, disproofs, and sharp repair)**: `fig4EdgeFinset`,
  `fig4EdgeFinset_def`, `fig4GraphG2`, `fig4GraphG2_def`, `fig4GraphG2_adj`,
  `instDecidableRelFig4GraphG2Adj`, `fig4Embedding`, `fig4Embedding_def`, `fig4Embedding_apply`,
  `adjMinEigenvalue_fig4GraphG2_le_neg_two`, `fig4Vec`, `fig4Vec_def`, `fig4Vec_apply`,
  `fig4Perm`, `fig4Perm_def`, `fig4Perm_apply`, `fig4Perm_values`, `fig4Perm_preserves_fig4Vec`,
  `fig4GraphG3`, `fig4GraphG3_def`, `fig4GraphG3_adj`, `fig4LiteralTextECP`,
  `fig4LiteralTextECP_def`, `not_isEdgeCliquePartition_fig4LiteralTextECP`,
  `fig4NaiveRepairedECP`, `fig4NaiveRepairedECP_def`,
  `isEdgeCliquePartition_fig4NaiveRepairedECP`, `maxEcpCliqueDegree_fig4NaiveRepairedECP`,
  `ecpCliqueDegree_fig4NaiveRepairedECP_two`, `ecpCliqueDegree_fig4NaiveRepairedECP_zero`,
  `fig4Vec_not_tight_for_naiveRepairedECP`, `fig4TightECP`, `fig4TightECP_def`,
  `isEdgeCliquePartition_fig4TightECP`, `edgeCliqueContent_fig4GraphG2`,
  `isContentDecomp_fig4TightECP`, `maxEcpCliqueDegree_fig4TightECP`, `isTightECP_fig4TightECP`,
  `adjMinEigenvalue_fig4GraphG2`, `not_isTightECP_fig4NaiveRepairedECP`,
  `isTightECP_fig4GraphG3`, `adjMinEigenvalue_fig4GraphG3`,
  `spectrumMultiset_fig4GraphG3_ne_pm_one`.

## Source correspondence

Corresponds to the Section 5 concrete examples (`main.tex:534-737`, Figures  and
) of Domingos M. Cardoso, Inês Serôdio Costa, and Rui Duarte, *Sharp bounds on
the least eigenvalue of a graph determined from edge clique partitions* (`arXiv:2201.01224`):
* ,  (`main.tex:536-589`, `618-622`): `fig3Graph`, `fig3ECP`,
  `fig3Vec`, `isEdgeCliquePartition_fig3ECP`, `edgeCliqueContent_fig3Graph`,
  `isContentDecomp_fig3ECP`, `maxEcpCliqueDegree_fig3ECP`, `isTightECP_fig3ECP`,
  `adjMinEigenvalue_fig3Graph`, `charpoly_adjMatrix_fig3Graph`, `spectrumMultiset_fig3Graph`,
  `fig3DoubleG3`, `adjMinEigenvalue_fig3DoubleG3`, `spectrumMultiset_fig3DoubleG3`.
* , `\eqref{alternative_permutation}` (`main.tex:589, 623-731`):
  `fig4GraphG2`, `fig4Embedding`, `adjMinEigenvalue_fig4GraphG2_le_neg_two`, `fig4Vec`,
  `fig4Perm`, `fig4Perm_preserves_fig4Vec`, `fig4GraphG3`, `fig4TightECP`,
  `isEdgeCliquePartition_fig4TightECP`, `edgeCliqueContent_fig4GraphG2`,
  `isContentDecomp_fig4TightECP`, `maxEcpCliqueDegree_fig4TightECP`, `isTightECP_fig4TightECP`,
  `adjMinEigenvalue_fig4GraphG2`, `isTightECP_fig4GraphG3`, `adjMinEigenvalue_fig4GraphG3`,
  `spectrumMultiset_fig4GraphG3_ne_pm_one`.

## Formalization Notes

* **`main.tex:625` (printed ECP for `G_2`)**: the printed family
  `P = {{12, 13, 35}, {24}, {34, 35, 45}, {36}, {15, 16, 56}}` (`fig4LiteralTextECP`) is not an
  edge clique partition of `G_2` (`not_isEdgeCliquePartition_fig4LiteralTextECP`): `{12, 13, 35}`
  is not a clique (`2` and `5` are non-adjacent in `G_2`), `35` appears in two parts, and `23` is
  uncovered. Moreover, replacing `35` by `23` in the first part (`fig4NaiveRepairedECP`) gives an
  ECP of `G_2` with clique degree `3` at vertex `3` (`2` in `Fin 6`), violating the Theorem 3.1
  support condition for `X = (1, -1, 0, 1, -1, 0)` (`fig4Vec_not_tight_for_naiveRepairedECP`,
  `not_isTightECP_fig4NaiveRepairedECP`). Replacing `P` by the `4`-part family `fig4TightECP`
  (`K_4` on `{0, 2, 4, 5}`, `K_3` on `{1, 2, 3}`, `{0, 1}`, `{3, 4}`) yields a tight content
  decomposition of `G_2` of maximum clique degree `2` witnessed by `fig4Vec`, recovering
  `G_2.adjMinEigenvalue = -2`, `G_3.adjMinEigenvalue = -3`, and non-cospectrality
  `σ(G_3) ≠ σ(G_2) ± 1`.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph
open scoped Matrix Polynomial

private lemma spectrumMultiset_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj]
    (h : G = H) : G.spectrumMultiset = H.spectrumMultiset := by
  subst h; cases Subsingleton.elim dG dH; rfl

private lemma adjMinEigenvalue_congr_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj]
    (h : G = H) : G.adjMinEigenvalue = H.adjMinEigenvalue := by
  subst h; exact adjMinEigenvalue_congr dG dH

private lemma isTightECP_congr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj]
    (h : G = H) {P : Finset (Finset (Sym2 V))} :
    IsTightECP G P ↔ IsTightECP H P := by
  subst h; cases Subsingleton.elim dG dH; rfl

private lemma four_le_edgeCliqueContent_of_induced_c4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) :
    4 ≤ edgeCliqueContent G := by
  rw [le_edgeCliqueContent_iff]
  intro P hP
  obtain ⟨E₁, ⟨hE₁P, he₁⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(a, b) (mem_edgeFinset.mpr hab)
  obtain ⟨E₂, ⟨hE₂P, he₂⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(b, c) (mem_edgeFinset.mpr hbc)
  obtain ⟨E₃, ⟨hE₃P, he₃⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(c, d) (mem_edgeFinset.mpr hcd)
  obtain ⟨E₄, ⟨hE₄P, he₄⟩, _⟩ :=
    hP.unique_mem_of_mem_edgeFinset s(d, a) (mem_edgeFinset.mpr hda)
  have h12 : E₁ ≠ E₂ := fun hEq ↦ hnac (hP.isClique_edgeEndVerts E₁ hE₁P
    (mem_edgeEndVerts.mpr ⟨s(a, b), he₁, Sym2.mem_mk_left a b⟩)
    (mem_edgeEndVerts.mpr ⟨s(b, c), hEq ▸ he₂, Sym2.mem_mk_right b c⟩) hac)
  have h13 : E₁ ≠ E₃ := fun hEq ↦ hnac (hP.isClique_edgeEndVerts E₁ hE₁P
    (mem_edgeEndVerts.mpr ⟨s(a, b), he₁, Sym2.mem_mk_left a b⟩)
    (mem_edgeEndVerts.mpr ⟨s(c, d), hEq ▸ he₃, Sym2.mem_mk_left c d⟩) hac)
  have h14 : E₁ ≠ E₄ := fun hEq ↦ hnbd (hP.isClique_edgeEndVerts E₁ hE₁P
    (mem_edgeEndVerts.mpr ⟨s(a, b), he₁, Sym2.mem_mk_right a b⟩)
    (mem_edgeEndVerts.mpr ⟨s(d, a), hEq ▸ he₄, Sym2.mem_mk_left d a⟩) hbd)
  have h23 : E₂ ≠ E₃ := fun hEq ↦ hnbd (hP.isClique_edgeEndVerts E₂ hE₂P
    (mem_edgeEndVerts.mpr ⟨s(b, c), he₂, Sym2.mem_mk_left b c⟩)
    (mem_edgeEndVerts.mpr ⟨s(c, d), hEq ▸ he₃, Sym2.mem_mk_right c d⟩) hbd)
  have h24 : E₂ ≠ E₄ := fun hEq ↦ hnbd (hP.isClique_edgeEndVerts E₂ hE₂P
    (mem_edgeEndVerts.mpr ⟨s(b, c), he₂, Sym2.mem_mk_left b c⟩)
    (mem_edgeEndVerts.mpr ⟨s(d, a), hEq ▸ he₄, Sym2.mem_mk_left d a⟩) hbd)
  have h34 : E₃ ≠ E₄ := fun hEq ↦ (fun h ↦ hnac h.symm) (hP.isClique_edgeEndVerts E₃ hE₃P
    (mem_edgeEndVerts.mpr ⟨s(c, d), he₃, Sym2.mem_mk_left c d⟩)
    (mem_edgeEndVerts.mpr ⟨s(d, a), hEq ▸ he₄, Sym2.mem_mk_right d a⟩) hac.symm)
  have hsub : ({E₁, E₂, E₃, E₄} : Finset (Finset (Sym2 V))) ⊆ P := by
    refine Finset.insert_subset_iff.mpr ⟨hE₁P, ?_⟩
    refine Finset.insert_subset_iff.mpr ⟨hE₂P, ?_⟩
    refine Finset.insert_subset_iff.mpr ⟨hE₃P, ?_⟩
    exact Finset.singleton_subset_iff.mpr hE₄P
  have hcard : ({E₁, E₂, E₃, E₄} : Finset (Finset (Sym2 V))).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact hcard ▸ Finset.card_le_card hsub

/-! ### 1. Five-Vertex Benchmark Graph `fig3Graph` and Identity Double `fig3DoubleG3` -/

section Figure3

/-- Edge set of the `5`-vertex graph `fig3Graph` on `Fin 5` (`0`-indexed for `{1..5}`),
consisting of `8` edges `01, 02, 04, 12, 13, 23, 24, 34`. -/
def fig3EdgeFinset : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(0, 2), s(0, 4), s(1, 2), s(1, 3), s(2, 3), s(2, 4), s(3, 4)}

/-- Definitional expansion of `fig3EdgeFinset`. -/
theorem fig3EdgeFinset_def :
    fig3EdgeFinset =
      {s(0, 1), s(0, 2), s(0, 4), s(1, 2), s(1, 3), s(2, 3), s(2, 4), s(3, 4)} := by rfl

/-- The `5`-vertex benchmark graph `fig3Graph` on `Fin 5` with `8` edges
`01, 02, 04, 12, 13, 23, 24, 34`. -/
def fig3Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ fig3EdgeFinset
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `fig3Graph`. -/
theorem fig3Graph_def : fig3Graph = {
    Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ fig3EdgeFinset
    symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `fig3Graph`. -/
@[simp, grind =] theorem fig3Graph_adj {u v : Fin 5} :
    fig3Graph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ fig3EdgeFinset := Iff.rfl

/-- Decidability of adjacency in `fig3Graph`. -/
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ fig3EdgeFinset))

/-- The `4`-part edge clique partition `fig3ECP` of `fig3Graph` consisting of triangles
`{0, 1, 2}` and `{2, 3, 4}` together with singleton edges `{1, 3}` and `{0, 4}`. -/
def fig3ECP : Finset (Finset (Sym2 (Fin 5))) :=
  {{s(0, 1), s(1, 2), s(0, 2)}, {s(2, 3), s(3, 4), s(2, 4)}, {s(1, 3)}, {s(0, 4)}}

/-- Definitional expansion of `fig3ECP`. -/
theorem fig3ECP_def :
    fig3ECP =
      {{s(0, 1), s(1, 2), s(0, 2)}, {s(2, 3), s(3, 4), s(2, 4)}, {s(1, 3)}, {s(0, 4)}} := by rfl

/-- The `{-1, 0, 1}` vector `fig3Vec = ![-1, 1, 0, -1, 1]` on `Fin 5` witnessing tightness of
`fig3ECP`. -/
def fig3Vec : Fin 5 → ℝ := ![-1, 1, 0, -1, 1]

/-- Definitional expansion of `fig3Vec`. -/
theorem fig3Vec_def : fig3Vec = ![-1, 1, 0, -1, 1] := by rfl

/-- Entrywise evaluation of `fig3Vec`. -/
@[simp, grind =] theorem fig3Vec_apply (i : Fin 5) :
    fig3Vec i = ![-1, 1, 0, -1, 1] i := by rfl

/-- `fig3ECP` is a valid edge clique partition of `fig3Graph`. -/
theorem isEdgeCliquePartition_fig3ECP : IsEdgeCliquePartition fig3Graph fig3ECP := by
  have hC : fig3Graph.IsEdgeDisjointCliqueDecomp {{0, 1, 2}, {2, 3, 4}, {1, 3}, {0, 4}} := by
    decide
  have hEq :
      ({{0, 1, 2}, {2, 3, 4}, {1, 3}, {0, 4}} : Finset (Finset (Fin 5))).image cliqueEdgeFinset =
        fig3ECP := by
    decide
  exact hEq ▸ isEdgeCliquePartition_image_cliqueEdgeFinset hC

private lemma card_fig3ECP : #fig3ECP = 4 := by decide

/-- The edge clique content of `fig3Graph` equals `4`. -/
theorem edgeCliqueContent_fig3Graph : edgeCliqueContent fig3Graph = 4 := by
  refine le_antisymm (card_fig3ECP ▸ isEdgeCliquePartition_fig3ECP.edgeCliqueContent_le) ?_
  exact four_le_edgeCliqueContent_of_induced_c4
    (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `fig3ECP` is a content decomposition of `fig3Graph`. -/
theorem isContentDecomp_fig3ECP : IsContentDecomp fig3Graph fig3ECP :=
  isContentDecomp_def.mpr
    ⟨isEdgeCliquePartition_fig3ECP, card_fig3ECP.trans edgeCliqueContent_fig3Graph.symm⟩

/-- Every vertex has clique degree `2` in `fig3ECP`, so `maxEcpCliqueDegree fig3ECP = 2`. -/
theorem maxEcpCliqueDegree_fig3ECP : maxEcpCliqueDegree fig3ECP = 2 := by
  decide

private lemma fig3Vec_ne_zero : fig3Vec ≠ 0 := by
  intro h
  have h0 : fig3Vec 0 = 0 := congrFun h 0
  simp only [fig3Vec_apply] at h0
  norm_num at h0

private lemma sum_edgeEndVerts_fig3ECP_fig3Vec :
    ∀ E' ∈ fig3ECP, ∑ j ∈ edgeEndVerts E', fig3Vec j = 0 := by
  intro E' hE'
  rw [fig3ECP_def] at hE'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE'
  have hV1 : edgeEndVerts ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 5))) =
      {0, 1, 2} := by decide
  have hV2 : edgeEndVerts ({s(2, 3), s(3, 4), s(2, 4)} : Finset (Sym2 (Fin 5))) =
      {2, 3, 4} := by decide
  have hV3 : edgeEndVerts ({s(1, 3)} : Finset (Sym2 (Fin 5))) = {1, 3} := by decide
  have hV4 : edgeEndVerts ({s(0, 4)} : Finset (Sym2 (Fin 5))) = {0, 4} := by decide
  rcases hE' with rfl | rfl | rfl | rfl
  · rw [hV1,
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
      Finset.sum_singleton]
    simp only [fig3Vec_apply]; norm_num
  · rw [hV2,
      Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.sum_singleton]
    simp only [fig3Vec_apply]; norm_num
  · rw [hV3,
      Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3} : Finset (Fin 5))),
      Finset.sum_singleton]
    simp only [fig3Vec_apply]; norm_num
  · rw [hV4,
      Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({4} : Finset (Fin 5))),
      Finset.sum_singleton]
    simp only [fig3Vec_apply]; norm_num

private lemma fig3Vec_supp :
    ∀ v : Fin 5, ecpCliqueDegree fig3ECP v ≠ maxEcpCliqueDegree fig3ECP → fig3Vec v = 0 := by
  have hall : ∀ v : Fin 5, ecpCliqueDegree fig3ECP v = maxEcpCliqueDegree fig3ECP := by decide
  intro v hv
  exact absurd (hall v) hv

/-- `fig3ECP` is a tight edge clique partition of `fig3Graph`, witnessed by `fig3Vec`. -/
theorem isTightECP_fig3ECP : IsTightECP fig3Graph fig3ECP :=
  IsTightECP.of_cond isEdgeCliquePartition_fig3ECP fig3Vec_ne_zero
    sum_edgeEndVerts_fig3ECP_fig3Vec fig3Vec_supp

/-- The adjacency least eigenvalue of `fig3Graph` equals `-2`. -/
theorem adjMinEigenvalue_fig3Graph : fig3Graph.adjMinEigenvalue = -2 := by
  rw [isTightECP_fig3ECP.adjMinEigenvalue_eq, maxEcpCliqueDegree_fig3ECP]
  norm_num

private lemma charmatrix_fig3Graph_apply (i j : Fin 5) :
    (fig3Graph.adjMatrix ℝ).charmatrix i j =
      if i = j then Polynomial.X
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 0
      else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, adjMatrix_apply,
      fig3Graph_adj, fig3EdgeFinset_def]

/-- The monic adjacency characteristic polynomial of `fig3Graph` equals
`(X + 2) * X ^ 2 * (X ^ 2 - 2 * X - 4)`. -/
theorem charpoly_adjMatrix_fig3Graph :
    (fig3Graph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) * Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 2 * Polynomial.X - 4) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Matrix.det_fin_four, Matrix.submatrix_apply, Fin.succAbove,
    charmatrix_fig3Graph_apply]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, Fin.reduceEq, and_false, or_self,
    false_and, one_ne_zero, and_self, true_or]
  norm_num [Polynomial.C_ofNat]
  ring

/-- Exact adjacency spectrum multiset of `fig3Graph`: `{-2, 1 - √5, 0, 0, 1 + √5}`. -/
theorem spectrumMultiset_fig3Graph :
    fig3Graph.spectrumMultiset =
      {-2, 1 - Real.sqrt 5, 0, 0, 1 + Real.sqrt 5} := by
  have hlin : Polynomial.X + (2 : ℝ[X]) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [map_neg, map_ofNat, sub_neg_eq_add]
  have hx2 : (Polynomial.X : ℝ[X]) ^ 2 = (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 := by
    simp
  have hquad : Polynomial.X ^ 2 - 2 * Polynomial.X - (4 : ℝ[X]) =
      (Polynomial.X - Polynomial.C (1 + Real.sqrt 5)) *
        (Polynomial.X - Polynomial.C (1 - Real.sqrt 5)) := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsum : (1 + Real.sqrt 5) + (1 - Real.sqrt 5) = 2 := by ring
    have hprod : (1 + Real.sqrt 5) * (1 - Real.sqrt 5) = -4 := by nlinarith
    have hexp :
        (Polynomial.X - Polynomial.C (1 + Real.sqrt 5)) *
            (Polynomial.X - Polynomial.C (1 - Real.sqrt 5)) =
          Polynomial.X ^ 2 -
            Polynomial.C ((1 + Real.sqrt 5) + (1 - Real.sqrt 5)) * Polynomial.X +
            Polynomial.C ((1 + Real.sqrt 5) * (1 - Real.sqrt 5)) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp, hsum, hprod]
    simp only [map_neg, map_ofNat]
    ring
  have hne1 : Polynomial.X - Polynomial.C (-2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne2 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  have hne3 : Polynomial.X - Polynomial.C (1 + Real.sqrt 5) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hne4 : Polynomial.X - Polynomial.C (1 - Real.sqrt 5) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  rw [spectrumMultiset_def, charpoly_adjMatrix_fig3Graph, hquad, hlin, hx2,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) (mul_ne_zero hne3 hne4)),
    Polynomial.roots_mul (mul_ne_zero hne1 hne2),
    Polynomial.roots_mul (mul_ne_zero hne3 hne4),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [two_smul, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

/-- The identity matching double `matchingDouble fig3Graph (Equiv.refl (Fin 5))` on
`Fin 5 ⊕ Fin 5`. -/
def fig3DoubleG3 : SimpleGraph (Fin 5 ⊕ Fin 5) :=
  matchingDouble fig3Graph (Equiv.refl (Fin 5))

/-- Definitional expansion of `fig3DoubleG3`. -/
theorem fig3DoubleG3_def :
    fig3DoubleG3 = matchingDouble fig3Graph (Equiv.refl (Fin 5)) := by rfl

/-- Adjacency characterization for `fig3DoubleG3`. -/
theorem fig3DoubleG3_adj {u v : Fin 5 ⊕ Fin 5} :
    fig3DoubleG3.Adj u v ↔ (matchingDouble fig3Graph (Equiv.refl (Fin 5))).Adj u v := Iff.rfl

/-- Decidability of adjacency in `fig3DoubleG3`. -/
instance instDecidableRelFig3DoubleG3Adj : DecidableRel fig3DoubleG3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((matchingDouble fig3Graph (Equiv.refl (Fin 5))).Adj u v))

/-- The adjacency least eigenvalue of `fig3DoubleG3` equals `-3`. -/
theorem adjMinEigenvalue_fig3DoubleG3 : fig3DoubleG3.adjMinEigenvalue = -3 := by
  rw [adjMinEigenvalue_congr_eq fig3DoubleG3_def,
    isTightECP_fig3ECP.adjMinEigenvalue_matchingDouble_refl, maxEcpCliqueDegree_fig3ECP]
  norm_num

/-- Exact `10`-eigenvalue spectrum multiset of `fig3DoubleG3`:
`{-3, -√5, -1, -1, √5, -1, 2 - √5, 1, 1, 2 + √5}`. -/
theorem spectrumMultiset_fig3DoubleG3 :
    fig3DoubleG3.spectrumMultiset =
      {-3, -Real.sqrt 5, -1, -1, Real.sqrt 5, -1, 2 - Real.sqrt 5, 1, 1, 2 + Real.sqrt 5} := by
  rw [spectrumMultiset_congr_eq fig3DoubleG3_def, spectrumMultiset_matchingDouble_refl,
    spectrumMultiset_fig3Graph]
  have h1 : (1 - Real.sqrt 5 : ℝ) + 1 = 2 - Real.sqrt 5 := by ring
  have h2 : (1 + Real.sqrt 5 : ℝ) + 1 = 2 + Real.sqrt 5 := by ring
  have h3 : (1 - Real.sqrt 5 : ℝ) - 1 = -Real.sqrt 5 := by ring
  have h4 : (1 + Real.sqrt 5 : ℝ) - 1 = Real.sqrt 5 := by ring
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h1, h2, h3, h4]
  norm_num
  simp only [← Multiset.singleton_add]
  ac_rfl

end Figure3

/-! ### 2. Six-Vertex Benchmark `fig4GraphG2`, Disproofs, and Sharp Repair -/

section Figure4

/-- Edge set of the `6`-vertex graph `fig4GraphG2` on `Fin 6` (`0`-indexed for `{1..6}`),
consisting of `11` edges `01, 02, 04, 05, 12, 13, 25, 23, 34, 24, 45`. -/
def fig4EdgeFinset : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(0, 4), s(0, 5), s(1, 2), s(1, 3),
    s(2, 5), s(2, 3), s(3, 4), s(2, 4), s(4, 5)}

/-- Definitional expansion of `fig4EdgeFinset`. -/
theorem fig4EdgeFinset_def :
    fig4EdgeFinset =
      {s(0, 1), s(0, 2), s(0, 4), s(0, 5), s(1, 2), s(1, 3),
        s(2, 5), s(2, 3), s(3, 4), s(2, 4), s(4, 5)} := by rfl

/-- The `6`-vertex benchmark graph `fig4GraphG2` on `Fin 6` with `11` edges
`01, 02, 04, 05, 12, 13, 25, 23, 34, 24, 45`. -/
def fig4GraphG2 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ fig4EdgeFinset
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `fig4GraphG2`. -/
theorem fig4GraphG2_def : fig4GraphG2 = {
    Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ fig4EdgeFinset
    symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `fig4GraphG2`. -/
@[simp, grind =] theorem fig4GraphG2_adj {u v : Fin 6} :
    fig4GraphG2.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ fig4EdgeFinset := Iff.rfl

/-- Decidability of adjacency in `fig4GraphG2`. -/
instance instDecidableRelFig4GraphG2Adj : DecidableRel fig4GraphG2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ fig4EdgeFinset))

/-- Canonical induced graph embedding `fig3Graph ↪g fig4GraphG2` sending `0..4` to `0..4` via
`Fin.castSucc`. -/
def fig4Embedding : fig3Graph ↪g fig4GraphG2 where
  toEmbedding := Fin.castSuccEmb
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

/-- Definitional expansion of `fig4Embedding`. -/
theorem fig4Embedding_def :
    (fig4Embedding : Fin 5 → Fin 6) = Fin.castSucc := by rfl

/-- Evaluation of `fig4Embedding` at every vertex `i : Fin 5`. -/
@[simp, grind =] theorem fig4Embedding_apply (i : Fin 5) :
    fig4Embedding i = i.castSucc := by rfl

/-- Induced-subgraph upper bound via `fig4Embedding`: `fig4GraphG2.adjMinEigenvalue ≤ -2`. -/
theorem adjMinEigenvalue_fig4GraphG2_le_neg_two : fig4GraphG2.adjMinEigenvalue ≤ -2 := by
  have hle :=
    embedding_adjMinEigenvalue_le_neg_maxEcpCliqueDegree fig4Embedding isTightECP_fig3ECP
  rw [maxEcpCliqueDegree_fig3ECP] at hle
  norm_num at hle
  exact hle

/-- The vector `fig4Vec = ![1, -1, 0, 1, -1, 0]` on `Fin 6` witnessing tightness of
`fig4TightECP`. -/
def fig4Vec : Fin 6 → ℝ := ![1, -1, 0, 1, -1, 0]

/-- Definitional expansion of `fig4Vec`. -/
theorem fig4Vec_def : fig4Vec = ![1, -1, 0, 1, -1, 0] := by rfl

/-- Entrywise evaluation of `fig4Vec`. -/
@[simp, grind =] theorem fig4Vec_apply (i : Fin 6) :
    fig4Vec i = ![1, -1, 0, 1, -1, 0] i := by rfl

/-- The matching permutation `Equiv.swap 1 4 * Equiv.swap 2 5` (`[0, 4, 5, 3, 1, 2]` on `Fin 6`).
-/
def fig4Perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 4 * Equiv.swap 2 5

/-- Definitional expansion of `fig4Perm`. -/
theorem fig4Perm_def : fig4Perm = Equiv.swap 1 4 * Equiv.swap 2 5 := by rfl

/-- Entrywise evaluation of `fig4Perm`. -/
@[simp, grind =] theorem fig4Perm_apply (v : Fin 6) :
    fig4Perm v = ![0, 4, 5, 3, 1, 2] v := by
  fin_cases v <;> simp [fig4Perm_def, Equiv.swap_apply_def]

/-- Explicit coordinate values of `fig4Perm`. -/
theorem fig4Perm_values :
    fig4Perm 0 = 0 ∧ fig4Perm 1 = 4 ∧ fig4Perm 2 = 5 ∧
      fig4Perm 3 = 3 ∧ fig4Perm 4 = 1 ∧ fig4Perm 5 = 2 := by
  simp

/-- `fig4Perm` preserves the fibers of `fig4Vec` (`∀ v, fig4Vec (fig4Perm v) = fig4Vec v`). -/
theorem fig4Perm_preserves_fig4Vec : ∀ v : Fin 6, fig4Vec (fig4Perm v) = fig4Vec v := by
  intro v
  fin_cases v <;> simp

/-- The `12`-vertex matching double `matchingDouble fig4GraphG2 fig4Perm` on `Fin 6 ⊕ Fin 6`. -/
def fig4GraphG3 : SimpleGraph (Fin 6 ⊕ Fin 6) :=
  matchingDouble fig4GraphG2 fig4Perm

/-- Definitional expansion of `fig4GraphG3`. -/
theorem fig4GraphG3_def :
    fig4GraphG3 = matchingDouble fig4GraphG2 fig4Perm := by rfl

/-- Adjacency characterization for `fig4GraphG3`. -/
theorem fig4GraphG3_adj {u v : Fin 6 ⊕ Fin 6} :
    fig4GraphG3.Adj u v ↔ (matchingDouble fig4GraphG2 fig4Perm).Adj u v := Iff.rfl

/-- Decidability of adjacency in `fig4GraphG3`. -/
instance instDecidableRelFig4GraphG3Adj : DecidableRel fig4GraphG3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((matchingDouble fig4GraphG2 fig4Perm).Adj u v))

/-- The literal printed edge family on `Fin 6`:
`{{01, 02, 24}, {13}, {23, 24, 34}, {25}, {04, 05, 45}}`. -/
def fig4LiteralTextECP : Finset (Finset (Sym2 (Fin 6))) :=
  {{s(0, 1), s(0, 2), s(2, 4)}, {s(1, 3)}, {s(2, 3), s(2, 4), s(3, 4)},
    {s(2, 5)}, {s(0, 4), s(0, 5), s(4, 5)}}

/-- Definitional expansion of `fig4LiteralTextECP`. -/
theorem fig4LiteralTextECP_def :
    fig4LiteralTextECP =
      {{s(0, 1), s(0, 2), s(2, 4)}, {s(1, 3)}, {s(2, 3), s(2, 4), s(3, 4)},
        {s(2, 5)}, {s(0, 4), s(0, 5), s(4, 5)}} := by rfl

/-- The edge family `fig4LiteralTextECP` is not an edge clique partition of `fig4GraphG2` (the
first part is not a clique, `s(2, 4)` appears twice, and `s(1, 2)` is uncovered). -/
theorem not_isEdgeCliquePartition_fig4LiteralTextECP :
    ¬ IsEdgeCliquePartition fig4GraphG2 fig4LiteralTextECP := by
  intro hP
  have hadj : fig4GraphG2.Adj 1 2 := by decide
  have hmem : s(1, 2) ∈ fig4GraphG2.edgeFinset := mem_edgeFinset.mpr hadj
  rw [← hP.biUnion_eq_edgeFinset, fig4LiteralTextECP_def] at hmem
  simp at hmem

/-- Single-edge correction of `fig4LiteralTextECP` replacing `s(2, 4)` with `s(1, 2)` in the
first part (`{{01, 02, 12}, {13}, {23, 24, 34}, {25}, {04, 05, 45}}`). -/
def fig4NaiveRepairedECP : Finset (Finset (Sym2 (Fin 6))) :=
  {{s(0, 1), s(0, 2), s(1, 2)}, {s(1, 3)}, {s(2, 3), s(2, 4), s(3, 4)},
    {s(2, 5)}, {s(0, 4), s(0, 5), s(4, 5)}}

/-- Definitional expansion of `fig4NaiveRepairedECP`. -/
theorem fig4NaiveRepairedECP_def :
    fig4NaiveRepairedECP =
      {{s(0, 1), s(0, 2), s(1, 2)}, {s(1, 3)}, {s(2, 3), s(2, 4), s(3, 4)},
        {s(2, 5)}, {s(0, 4), s(0, 5), s(4, 5)}} := by rfl

/-- `fig4NaiveRepairedECP` is a valid edge clique partition of `fig4GraphG2`. -/
theorem isEdgeCliquePartition_fig4NaiveRepairedECP :
    IsEdgeCliquePartition fig4GraphG2 fig4NaiveRepairedECP := by
  have hC : fig4GraphG2.IsEdgeDisjointCliqueDecomp
      {{0, 1, 2}, {1, 3}, {2, 3, 4}, {2, 5}, {0, 4, 5}} := by
    decide
  have hEq :
      ({{0, 1, 2}, {1, 3}, {2, 3, 4}, {2, 5}, {0, 4, 5}} :
          Finset (Finset (Fin 6))).image cliqueEdgeFinset = fig4NaiveRepairedECP := by
    decide
  exact hEq ▸ isEdgeCliquePartition_image_cliqueEdgeFinset hC

/-- The maximum clique degree of `fig4NaiveRepairedECP` is `3`. -/
theorem maxEcpCliqueDegree_fig4NaiveRepairedECP :
    maxEcpCliqueDegree fig4NaiveRepairedECP = 3 := by
  decide

/-- Vertex `2` has clique degree `3` in `fig4NaiveRepairedECP`. -/
theorem ecpCliqueDegree_fig4NaiveRepairedECP_two :
    ecpCliqueDegree fig4NaiveRepairedECP 2 = 3 := by
  decide

/-- Vertex `0` has clique degree `2` in `fig4NaiveRepairedECP`. -/
theorem ecpCliqueDegree_fig4NaiveRepairedECP_zero :
    ecpCliqueDegree fig4NaiveRepairedECP 0 = 2 := by
  decide

/-- `fig4Vec` violates the maximum-clique-degree support condition for `fig4NaiveRepairedECP`:
`fig4Vec 0 = 1 ≠ 0` while `ecpCliqueDegree fig4NaiveRepairedECP 0 = 2 ≠ 3`. -/
theorem fig4Vec_not_tight_for_naiveRepairedECP :
    ¬ (∀ v : Fin 6,
      ecpCliqueDegree fig4NaiveRepairedECP v ≠ maxEcpCliqueDegree fig4NaiveRepairedECP →
        fig4Vec v = 0) := by
  intro h
  have h0 := h 0 (by rw [ecpCliqueDegree_fig4NaiveRepairedECP_zero,
    maxEcpCliqueDegree_fig4NaiveRepairedECP]; decide)
  simp only [fig4Vec_apply] at h0
  norm_num at h0

/-- Sharp `4`-part repaired edge clique partition of `fig4GraphG2`: the `K_4` on `{0, 2, 4, 5}`,
the `K_3` on `{1, 2, 3}`, `{s(0, 1)}`, and `{s(3, 4)}`. -/
def fig4TightECP : Finset (Finset (Sym2 (Fin 6))) :=
  {{s(0, 2), s(0, 4), s(0, 5), s(2, 4), s(2, 5), s(4, 5)},
    {s(1, 2), s(1, 3), s(2, 3)}, {s(0, 1)}, {s(3, 4)}}

/-- Definitional expansion of `fig4TightECP`. -/
theorem fig4TightECP_def :
    fig4TightECP =
      {{s(0, 2), s(0, 4), s(0, 5), s(2, 4), s(2, 5), s(4, 5)},
        {s(1, 2), s(1, 3), s(2, 3)}, {s(0, 1)}, {s(3, 4)}} := by rfl

/-- `fig4TightECP` is a valid edge clique partition of `fig4GraphG2`. -/
theorem isEdgeCliquePartition_fig4TightECP : IsEdgeCliquePartition fig4GraphG2 fig4TightECP := by
  have hC : fig4GraphG2.IsEdgeDisjointCliqueDecomp
      {{0, 2, 4, 5}, {1, 2, 3}, {0, 1}, {3, 4}} := by
    decide
  have hEq :
      ({{0, 2, 4, 5}, {1, 2, 3}, {0, 1}, {3, 4}} :
          Finset (Finset (Fin 6))).image cliqueEdgeFinset = fig4TightECP := by
    decide
  exact hEq ▸ isEdgeCliquePartition_image_cliqueEdgeFinset hC

private lemma card_fig4TightECP : #fig4TightECP = 4 := by decide

/-- The edge clique content of `fig4GraphG2` equals `4`. -/
theorem edgeCliqueContent_fig4GraphG2 : edgeCliqueContent fig4GraphG2 = 4 := by
  refine le_antisymm
    (card_fig4TightECP ▸ isEdgeCliquePartition_fig4TightECP.edgeCliqueContent_le) ?_
  exact four_le_edgeCliqueContent_of_induced_c4
    (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `fig4TightECP` is a content decomposition of `fig4GraphG2`. -/
theorem isContentDecomp_fig4TightECP : IsContentDecomp fig4GraphG2 fig4TightECP :=
  isContentDecomp_def.mpr
    ⟨isEdgeCliquePartition_fig4TightECP,
      card_fig4TightECP.trans edgeCliqueContent_fig4GraphG2.symm⟩

/-- The maximum clique degree of `fig4TightECP` equals `2`. -/
theorem maxEcpCliqueDegree_fig4TightECP : maxEcpCliqueDegree fig4TightECP = 2 := by
  decide

private lemma fig4Vec_ne_zero : fig4Vec ≠ 0 := by
  intro h
  have h0 : fig4Vec 0 = 0 := congrFun h 0
  simp only [fig4Vec_apply] at h0
  norm_num at h0

private lemma sum_edgeEndVerts_fig4TightECP_fig4Vec :
    ∀ E' ∈ fig4TightECP, ∑ j ∈ edgeEndVerts E', fig4Vec j = 0 := by
  intro E' hE'
  rw [fig4TightECP_def] at hE'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE'
  have hV1 : edgeEndVerts
      ({s(0, 2), s(0, 4), s(0, 5), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 6))) =
      {0, 2, 4, 5} := by decide
  have hV2 : edgeEndVerts ({s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 6))) =
      {1, 2, 3} := by decide
  have hV3 : edgeEndVerts ({s(0, 1)} : Finset (Sym2 (Fin 6))) = {0, 1} := by decide
  have hV4 : edgeEndVerts ({s(3, 4)} : Finset (Sym2 (Fin 6))) = {3, 4} := by decide
  rcases hE' with rfl | rfl | rfl | rfl
  · rw [hV1,
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2, 4, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
      Finset.sum_singleton]
    simp only [fig4Vec_apply]; norm_num
  · rw [hV2,
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3} : Finset (Fin 6))),
      Finset.sum_singleton]
    simp only [fig4Vec_apply]; norm_num
  · rw [hV3,
      Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1} : Finset (Fin 6))),
      Finset.sum_singleton]
    simp only [fig4Vec_apply]; norm_num
  · rw [hV4,
      Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4} : Finset (Fin 6))),
      Finset.sum_singleton]
    simp only [fig4Vec_apply]; norm_num

private lemma fig4Vec_supp :
    ∀ v : Fin 6, ecpCliqueDegree fig4TightECP v ≠ maxEcpCliqueDegree fig4TightECP →
      fig4Vec v = 0 := by
  have hdeg : ∀ v : Fin 6, v ≠ 5 →
      ecpCliqueDegree fig4TightECP v = maxEcpCliqueDegree fig4TightECP := by decide
  intro v hv
  by_cases h5 : v = 5
  · subst h5; simp only [fig4Vec_apply]; norm_num
  · exact absurd (hdeg v h5) hv

/-- `fig4TightECP` is a tight edge clique partition of `fig4GraphG2`, witnessed by `fig4Vec`. -/
theorem isTightECP_fig4TightECP : IsTightECP fig4GraphG2 fig4TightECP :=
  IsTightECP.of_cond isEdgeCliquePartition_fig4TightECP fig4Vec_ne_zero
    sum_edgeEndVerts_fig4TightECP_fig4Vec fig4Vec_supp

/-- The adjacency least eigenvalue of `fig4GraphG2` equals `-2`. -/
theorem adjMinEigenvalue_fig4GraphG2 : fig4GraphG2.adjMinEigenvalue = -2 := by
  rw [isTightECP_fig4TightECP.adjMinEigenvalue_eq, maxEcpCliqueDegree_fig4TightECP]
  norm_num

/-- `fig4NaiveRepairedECP` is not a tight edge clique partition of `fig4GraphG2` (its negated
maximum clique degree `-3` is strictly smaller than `fig4GraphG2.adjMinEigenvalue = -2`). -/
theorem not_isTightECP_fig4NaiveRepairedECP :
    ¬ IsTightECP fig4GraphG2 fig4NaiveRepairedECP := by
  intro htight
  have hmem := htight.neg_maxEcpCliqueDegree_mem_spectrumMultiset
  rw [maxEcpCliqueDegree_fig4NaiveRepairedECP] at hmem
  have hle := fig4GraphG2.adjMinEigenvalue_le_of_mem_spectrumMultiset hmem
  rw [adjMinEigenvalue_fig4GraphG2] at hle
  norm_num at hle

/-- Lifting `fig4TightECP` along `fig4Perm` gives a tight edge clique partition of
`fig4GraphG3`. -/
theorem isTightECP_fig4GraphG3 :
    IsTightECP fig4GraphG3 (matchingDoubleECP fig4TightECP fig4Perm) := by
  rw [isTightECP_congr_eq fig4GraphG3_def]
  exact isEdgeCliquePartition_fig4TightECP.isTightECP_matchingDoubleECP fig4Vec_ne_zero
    sum_edgeEndVerts_fig4TightECP_fig4Vec fig4Vec_supp fig4Perm_preserves_fig4Vec

/-- The adjacency least eigenvalue of `fig4GraphG3` equals `-3`. -/
theorem adjMinEigenvalue_fig4GraphG3 : fig4GraphG3.adjMinEigenvalue = -3 := by
  rw [isTightECP_fig4GraphG3.adjMinEigenvalue_eq, maxEcpCliqueDegree_matchingDoubleECP,
    maxEcpCliqueDegree_fig4TightECP]
  norm_num

/-- Non-cospectrality of `fig4GraphG3`: since edge `s(2, 3)` of `fig4GraphG2` is mapped by
`fig4Perm` to the non-edge `s(5, 3)`, `fig4GraphG3.spectrumMultiset ≠
fig4GraphG2.spectrumMultiset.map (· + 1) + fig4GraphG2.spectrumMultiset.map (· - 1)`. -/
theorem spectrumMultiset_fig4GraphG3_ne_pm_one :
    fig4GraphG3.spectrumMultiset ≠
      fig4GraphG2.spectrumMultiset.map (· + 1) + fig4GraphG2.spectrumMultiset.map (· - 1) := by
  rw [spectrumMultiset_congr_eq fig4GraphG3_def]
  refine spectrumMultiset_matchingDouble_ne_pm_one_of_adj_not_adj
    (u := 2) (v := 3) (by decide) ?_
  rw [fig4Perm_apply, fig4Perm_apply]
  decide

end Figure4

end Papers.arxiv_2201_01224
