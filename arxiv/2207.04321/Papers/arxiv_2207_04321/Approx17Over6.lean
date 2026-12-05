module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2207_04321.Approx17Over6Algo
public import Papers.arxiv_2207_04321.CycleContraction
public import Papers.arxiv_2207_04321.CycleContractionSpec
public import Papers.arxiv_2207_04321.Defs
public import Papers.arxiv_2207_04321.PolyTimeConnectivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith

/-!
# Unconditional Polynomial-Time `17/6`-Approximation Algorithm (Lemma 2.7)

This module completes the proof of **Lemma 2.7** (`main.tex:290-299`) of Raed Jaberi,
*Minimum strongly biconnected spanning directed subgraph problem* (`arXiv:2207.04321`):
there exists a polynomial-time (`ComputableInPolyTime`) `17/6`-approximation algorithm for the
minimum strongly biconnected spanning directed subgraph problem.

Combining `contract3Cycles_spec` (`7/4`-approximation for MSCSS) with `augmentToSBSSGraph_spec`
(polynomial-time biconnectivity augmentation adding at most `n - 1` arcs, Lemma 2.5), the
algorithm `approxSBSS17Over6` achieves approximation ratio `11/4 < 17/6` unconditionally under
standard Lean axioms.

## Main results

- `augmentToSBSSGraph_spec`: polynomial-time constructive form of Lemma 2.5.
- `approxSBSS17Over6_spec`, `exists_polyTime_17_over_6_approx_sbss`: **Lemma 2.7** (`17/6`-approx).
- `approxSBSS17Over6_nonvacuity`: concrete non-degenerate 3-cycle witness.
-/

public section

namespace Papers.arxiv_2207_04321

open Cslib.Complexity Turing.MultiTapeTM

section Augmentation

private theorem mem_undirReachAvoid_sub_iff (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (ic ir iy : Fin G.distinctVertices.length) (hrc : ir ≠ ic) :
    G.distinctVertices[iy] ∈
      undirReachAvoid ⟨G.vertices, A⟩ G.distinctVertices[ic] G.distinctVertices[ir] ↔
      ∃ p : (underlyingGraph (subDigraph G A)).Walk ir iy, ic ∉ p.support :=
  @mem_undirReachAvoid_iff ⟨G.vertices, A⟩ ic ir iy hrc

/-- Helper: one step of `augmentStepEdges` strictly reduces `blockCount` whenever `H` is strongly
connected and not yet biconnected, and leaves `H` unchanged once biconnected. -/
private theorem augmentStepEdges_spec (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (hG : IsStronglyBiconnected (toFinDigraph G)) (hsub : A.Sublist G.edges)
    (hHsc : IsStronglyConnected (subDigraph G A)) :
    let A' := augmentStepEdges G A
    A'.Sublist G.edges ∧
    subDigraph G A ≤ subDigraph G A' ∧
    (IsBiconnected (underlyingGraph (subDigraph G A)) →
      subDigraph G A' = subDigraph G A) ∧
    (¬IsBiconnected (underlyingGraph (subDigraph G A)) →
      arcCount (subDigraph G A') ≤ arcCount (subDigraph G A) + 1 ∧
      blockCount (underlyingGraph (subDigraph G A')) <
        blockCount (underlyingGraph (subDigraph G A))) := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  have hsub' : (augmentStepEdges G A).Sublist G.edges := addOptEdge_sublist _ _ _
  have hle' : subDigraph G A ≤ subDigraph G (augmentStepEdges G A) :=
    subDigraph_mono_addOptEdge hsub _
  refine ⟨hsub', hle', ?_, ?_⟩
  · intro hbic
    have hnone : findAugmentArc G A = none := by
      rw [findAugmentArc_eq]
      dsimp only
      have hfind_none : (G.distinctVertices.find? fun c =>
          let rest := G.distinctVertices.filter (· != c)
          !rest.isEmpty &&
            rest.any fun y => !decide (y ∈ undirReachAvoid H c (rest.headD 0))) = none := by
        rw [List.find?_eq_none]
        intro c hc htrue
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.any_eq_true, decide_eq_false_iff_not] at htrue
        obtain ⟨hrest_ne, y, hy_rest, hy_not⟩ := htrue
        obtain ⟨ic, rfl⟩ := exists_fin_getElem_eq hc
        set rest := G.distinctVertices.filter (· != G.distinctVertices[ic])
        have hr_mem : rest.headD 0 ∈ rest := by
          cases hre : rest with
          | nil => exact (hrest_ne hre).elim
          | cons r₀ rs => simp
        obtain ⟨ir, hir⟩ := exists_fin_getElem_eq (List.mem_filter.mp hr_mem).1
        have hrc : ir ≠ ic := fun hEq =>
          (by simpa using (List.mem_filter.mp hr_mem).2 : rest.headD 0 ≠ G.distinctVertices[ic])
            (hir.symm.trans (congrArg (G.distinctVertices[·]) hEq))
        obtain ⟨iy, rfl⟩ := exists_fin_getElem_eq (List.mem_filter.mp hy_rest).1
        have hyc : iy ≠ ic := fun hEq =>
          (by simpa using (List.mem_filter.mp hy_rest).2 : G.distinctVertices[iy] ≠
            G.distinctVertices[ic]) (congrArg (G.distinctVertices[·]) hEq)
        obtain ⟨p, hp⟩ := (hbic.connected ir iy).exists_walk_notMem_support_of_not_isCutVertex
          (hbic.not_isCutVertex ic) hrc hyc
        exact hy_not (hir ▸ (mem_undirReachAvoid_sub_iff G A ic ir iy hrc).mpr ⟨p, hp⟩)
      rw [hfind_none]; rfl
    rw [augmentStepEdges_eq, hnone]
    ext i j
    rw [subDigraph_adj, subDigraph_adj]
    simp only [addOptEdge_none, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub.subset h2, h2⟩⟩
  · intro hnotbic
    have : Nonempty (Fin G.distinctVertices.length) :=
      hG.isBiconnected_underlyingGraph.connected.nonempty
    have hex_cut : ∃ c : Fin G.distinctVertices.length,
        (underlyingGraph (subDigraph G A)).IsCutVertex c := by
      by_contra hall
      push Not at hall
      exact hnotbic (isBiconnected_iff.mpr ⟨hHsc.connected_underlyingGraph, hall⟩)
    -- Show `V.find?` succeeds with some cut vertex `c`.
    have hfindC_some : ∃ c ∈ G.distinctVertices,
        (G.distinctVertices.find? fun c =>
          let rest := G.distinctVertices.filter (· != c)
          !rest.isEmpty &&
            rest.any fun y => !decide (y ∈ undirReachAvoid H c (rest.headD 0))) = some c := by
      cases hf : G.distinctVertices.find? (fun c =>
          let rest := G.distinctVertices.filter (· != c)
          !rest.isEmpty &&
            rest.any fun y => !decide (y ∈ undirReachAvoid H c (rest.headD 0))) with
      | some c => exact ⟨c, List.mem_of_find?_eq_some hf, rfl⟩
      | none =>
        exfalso
        obtain ⟨ic, hic⟩ := hex_cut
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hic
        obtain ⟨u, w, huc, hwc, -, hall⟩ := hic
        have hfalse := List.find?_eq_none.mp hf G.distinctVertices[ic] (List.getElem_mem ic.isLt)
        set rest := G.distinctVertices.filter (· != G.distinctVertices[ic])
        have hu_rest : G.distinctVertices[u] ∈ rest := by
          rw [List.mem_filter, bne_iff_ne]
          exact ⟨List.getElem_mem u.isLt, fun h => huc (distinctVertices_inj h)⟩
        have hw_rest : G.distinctVertices[w] ∈ rest := by
          rw [List.mem_filter, bne_iff_ne]
          exact ⟨List.getElem_mem w.isLt, fun h => hwc (distinctVertices_inj h)⟩
        have hrest_ne : rest ≠ [] := List.ne_nil_of_mem hu_rest
        have hr_mem : rest.headD 0 ∈ rest := by
          cases hre : rest with
          | nil => exact (hrest_ne hre).elim
          | cons _ _ => simp
        obtain ⟨ir, hir⟩ := exists_fin_getElem_eq (List.mem_filter.mp hr_mem).1
        have hrc : ir ≠ ic := fun hEq =>
          (by simpa using (List.mem_filter.mp hr_mem).2 : rest.headD 0 ≠ G.distinctVertices[ic])
            (hir.symm.trans (congrArg (G.distinctVertices[·]) hEq))
        have hreach_all :
            ∀ y ∈ rest, y ∈ undirReachAvoid H G.distinctVertices[ic] (rest.headD 0) := by
          intro y hy
          by_contra hny
          apply hfalse
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.any_eq_true, decide_eq_false_iff_not]
          exact ⟨hrest_ne, y, hy, hny⟩
        obtain ⟨pu, hpu⟩ :=
          (mem_undirReachAvoid_sub_iff G A ic ir u hrc).mp (hir.symm ▸ hreach_all _ hu_rest)
        obtain ⟨pw, hpw⟩ :=
          (mem_undirReachAvoid_sub_iff G A ic ir w hrc).mp (hir.symm ▸ hreach_all _ hw_rest)
        have hmem := hall (pu.reverse.append pw)
        rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
          List.mem_reverse] at hmem
        rcases hmem with h1 | h2
        · exact hpu h1
        · exact hpw h2
    obtain ⟨c, hcV, hfindC⟩ := hfindC_some
    obtain ⟨ic, rfl⟩ := exists_fin_getElem_eq hcV
    have hc_ok := List.find?_some hfindC
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.any_eq_true, decide_eq_false_iff_not] at hc_ok
    obtain ⟨hrest_ne, y₀, hy₀_rest, hy₀_not⟩ := hc_ok
    set rest := G.distinctVertices.filter (· != G.distinctVertices[ic])
    set reach := undirReachAvoid H G.distinctVertices[ic] (rest.headD 0)
    have hr_mem : rest.headD 0 ∈ rest := by
      cases hre : rest with
      | nil => exact (hrest_ne hre).elim
      | cons _ _ => simp
    obtain ⟨ir, hir⟩ := exists_fin_getElem_eq (List.mem_filter.mp hr_mem).1
    have hrc : ir ≠ ic := fun hEq =>
      (by simpa using (List.mem_filter.mp hr_mem).2 : rest.headD 0 ≠ G.distinctVertices[ic])
        (hir.symm.trans (congrArg (G.distinctVertices[·]) hEq))
    obtain ⟨iy₀, rfl⟩ := exists_fin_getElem_eq (List.mem_filter.mp hy₀_rest).1
    have hy₀c : iy₀ ≠ ic := fun hEq =>
      (by simpa using (List.mem_filter.mp hy₀_rest).2 : G.distinctVertices[iy₀] ≠
        G.distinctVertices[ic]) (congrArg (G.distinctVertices[·]) hEq)
    -- Show a crossing arc of `G` exists in `G.edges` (since `U(G) \ {ic}` is connected!).
    let Rset : Set (Fin G.distinctVertices.length) := {z | G.distinctVertices[z] ∈ reach}
    have hir_R : ir ∈ Rset := by
      change G.distinctVertices[ir] ∈ undirReachAvoid H G.distinctVertices[ic] (rest.headD 0)
      rw [← hir]
      exact (mem_undirReachAvoid_sub_iff G A ic ir ir hrc).mpr ⟨.nil, by simp [hrc.symm]⟩
    have hiy₀_nR : iy₀ ∉ Rset := hy₀_not
    have hGc := hG.isBiconnected_underlyingGraph.preconnected_induce_compl ic
    obtain ⟨pG⟩ := hGc ⟨ir, hrc⟩ ⟨iy₀, hy₀c⟩
    have hcross_G : ∀ {a b : ↑({ic}ᶜ : Set (Fin G.distinctVertices.length))}
        (q : ((underlyingGraph (toFinDigraph G)).induce ({ic}ᶜ : Set _)).Walk a b),
        a.1 ∈ Rset → b.1 ∉ Rset →
        ∃ x y : ↑({ic}ᶜ : Set (Fin G.distinctVertices.length)),
          (underlyingGraph (toFinDigraph G)).Adj x.1 y.1 ∧ x.1 ∈ Rset ∧ y.1 ∉ Rset := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a z b haz q ih =>
        intro ha hb
        by_cases hz : z.1 ∈ Rset
        · exact ih hz hb
        · exact ⟨a, z, haz, ha, hz⟩
    obtain ⟨ax, ay, hxyG, haxR, haynR⟩ := hcross_G pG hir_R hiy₀_nR
    -- So `G.edges.find?` in `findAugmentArc` succeeds with some arc `e₀`!
    have hfindE_some : ∃ e₀, findAugmentArc G A = some e₀ := by
      rw [findAugmentArc_eq]
      dsimp only
      rw [hfindC, Option.elim_some]
      cases hfe : G.edges.find? (fun e =>
          decide (e.1 ∈ G.distinctVertices) && decide (e.2 ∈ G.distinctVertices) &&
            (e.1 != G.distinctVertices[ic]) && (e.2 != G.distinctVertices[ic]) &&
            (decide (e.1 ∈ reach) != decide (e.2 ∈ reach))) with
      | some e₀ => exact ⟨e₀, rfl⟩
      | none =>
        exfalso
        rw [underlyingGraph_adj] at hxyG
        rcases hxyG.2 with hdir | hdir
        · rw [toFinDigraph_adj] at hdir
          have hno := List.find?_eq_none.mp hfe _ hdir.2
          apply hno
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          refine ⟨⟨⟨⟨List.getElem_mem ax.1.isLt, List.getElem_mem ay.1.isLt⟩,
            fun h => ax.2 (distinctVertices_inj h)⟩, fun h => ay.2 (distinctVertices_inj h)⟩, ?_⟩
          have h1 : decide (G.distinctVertices[ax.1] ∈ reach) = true := decide_eq_true haxR
          have h2 : decide (G.distinctVertices[ay.1] ∈ reach) = false := decide_eq_false haynR
          rw [h1, h2]; decide
        · rw [toFinDigraph_adj] at hdir
          have hno := List.find?_eq_none.mp hfe _ hdir.2
          apply hno
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
          refine ⟨⟨⟨⟨List.getElem_mem ay.1.isLt, List.getElem_mem ax.1.isLt⟩,
            fun h => ay.2 (distinctVertices_inj h)⟩, fun h => ax.2 (distinctVertices_inj h)⟩, ?_⟩
          have h1 : decide (G.distinctVertices[ay.1] ∈ reach) = false := decide_eq_false haynR
          have h2 : decide (G.distinctVertices[ax.1] ∈ reach) = true := decide_eq_true haxR
          rw [h1, h2]; decide
    obtain ⟨e₀, he₀⟩ := hfindE_some
    have he₀_spec := he₀
    rw [findAugmentArc_eq] at he₀_spec
    dsimp only at he₀_spec
    rw [hfindC, Option.elim_some] at he₀_spec
    have he₀G : e₀ ∈ G.edges := List.mem_of_find?_eq_some he₀_spec
    have hp₀ := List.find?_some he₀_spec
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp₀
    obtain ⟨⟨⟨⟨he1V, he2V⟩, he1c⟩, he2c⟩, hdiff⟩ := hp₀
    obtain ⟨iu, hiu⟩ := exists_fin_getElem_eq he1V
    obtain ⟨iv, hiv⟩ := exists_fin_getElem_eq he2V
    have hiuc : iu ≠ ic := fun h => he1c (hiu.symm.trans (congrArg (G.distinctVertices[·]) h))
    have hivc : iv ≠ ic := fun h => he2c (hiv.symm.trans (congrArg (G.distinctVertices[·]) h))
    have hiuv_ne : iu ≠ iv := fun h =>
      hdiff (congrArg (fun x => decide (x ∈ reach))
        (hiu.symm.trans ((congrArg (G.distinctVertices[·]) h).trans hiv)))
    -- Endpoints `iu, iv` cannot lie in the same block of `U(subDigraph G A)`.
    have hno_blk : ∀ B : Set (Fin G.distinctVertices.length),
        (underlyingGraph (subDigraph G A)).IsBlock B → ¬(iu ∈ B ∧ iv ∈ B) := by
      intro B hB ⟨huB, hvB⟩
      -- Any two vertices in `B \ {ic}` are connected by a walk in `U(H)` avoiding `ic`!
      have hex_walk : ∃ p : (underlyingGraph (subDigraph G A)).Walk iu iv, ic ∉ p.support := by
        by_cases hcB : ic ∈ B
        · obtain ⟨q, hq⟩ :=
            (hB.connected ⟨iu, huB⟩ ⟨iv, hvB⟩).exists_walk_notMem_support_of_not_isCutVertex
              (hB.not_isCutVertex ⟨ic, hcB⟩)
              (fun h => hiuc (congrArg Subtype.val h))
              (fun h => hivc (congrArg Subtype.val h))
          refine ⟨q.map (SimpleGraph.Embedding.induce B).toHom, ?_⟩
          intro hm
          have hm' : ic ∈ (q.map (SimpleGraph.Embedding.induce B).toHom).support := hm
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hm'
          rcases hm' with ⟨z, hz, hzc⟩
          have hz_eq : z = ⟨ic, hcB⟩ := Subtype.ext (show z.1 = ic from hzc)
          exact hq (hz_eq ▸ hz)
        · obtain ⟨q⟩ := hB.connected ⟨iu, huB⟩ ⟨iv, hvB⟩
          refine ⟨q.map (SimpleGraph.Embedding.induce B).toHom, ?_⟩
          intro hm
          have hm' : ic ∈ (q.map (SimpleGraph.Embedding.induce B).toHom).support := hm
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hm'
          rcases hm' with ⟨z, -, hzc⟩
          exact hcB ((show z.1 = ic from hzc) ▸ z.2)
      obtain ⟨p, hp⟩ := hex_walk
      -- Therefore `iu ∈ Rset ↔ iv ∈ Rset`, contradicting `hdiff`!
      have hiff : e₀.1 ∈ reach ↔ e₀.2 ∈ reach := by
        rw [← hiu, ← hiv]
        change G.distinctVertices[iu] ∈ undirReachAvoid H G.distinctVertices[ic] (rest.headD 0) ↔
          G.distinctVertices[iv] ∈ undirReachAvoid H G.distinctVertices[ic] (rest.headD 0)
        rw [← hir, mem_undirReachAvoid_sub_iff G A ic ir iu hrc,
          mem_undirReachAvoid_sub_iff G A ic ir iv hrc]
        constructor
        · rintro ⟨pu, hpu⟩
          refine ⟨pu.append p, fun hm => ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff] at hm
          exact hm.elim hpu hp
        · rintro ⟨pv, hpv⟩
          refine ⟨pv.append p.reverse, fun hm => ?_⟩
          rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] at hm
          exact hm.elim hpv hp
      exact hdiff (decide_eq_decide.mpr hiff)
    -- Now `subDigraph G (augmentStepEdges G A) = addArc (subDigraph G A) iu iv`!
    have hEq_add : subDigraph G (augmentStepEdges G A) = addArc (subDigraph G A) iu iv := by
      rw [augmentStepEdges_eq, he₀]
      ext a b
      rw [subDigraph_adj, addArc_adj, subDigraph_adj]
      simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨hne, _, hA | hpair⟩
        · exact Or.inl ⟨hne, hA⟩
        · right
          exact ⟨distinctVertices_inj ((Prod.mk.inj hpair).1.trans hiu.symm),
            distinctVertices_inj ((Prod.mk.inj hpair).2.trans hiv.symm)⟩
      · rintro (⟨hne, hA⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hne, hsub.subset hA, Or.inl hA⟩
        · exact ⟨hiuv_ne, by rw [hiu, hiv]; exact he₀G, Or.inr (Prod.ext hiu hiv)⟩
    refine ⟨arcCount_addOptEdge_le hsub _, ?_⟩
    rw [hEq_add, underlyingGraph_addArc hiuv_ne]
    exact blockCount_addEdge_lt hHsc.connected_underlyingGraph hno_blk

/-- **Constructive polynomial-time Lemma 2.5**: Running `augmentToSBSSGraph G H₁` on any strongly
connected spanning subgraph `H₁` of a strongly biconnected graph `G` (`H₁.vertices = G.vertices`
and `subDigraph G H₁.edges ≤ toFinDigraph G`) produces a strongly biconnected spanning subgraph
of `G` with `(augmentToSBSSGraph G H₁).edges.Sublist G.edges` and at most
`arcCount (toFinDigraph H₁) + (n - 1)` arcs. -/
theorem augmentToSBSSGraph_spec (G H₁ : Cslib.Complexity.Graph)
    (hG : IsStronglyBiconnected (toFinDigraph G))
    (hV : H₁.vertices = G.vertices)
    (hle₁ : subDigraph G H₁.edges ≤ toFinDigraph G)
    (hH₁sc : IsStronglyConnected (toFinDigraph H₁)) :
    (augmentToSBSSGraph G H₁).vertices = G.vertices ∧
    (augmentToSBSSGraph G H₁).edges.Sublist G.edges ∧
    toFinDigraph (augmentToSBSSGraph G H₁) ≤ toFinDigraph G ∧
    IsStronglyBiconnected (toFinDigraph (augmentToSBSSGraph G H₁)) ∧
    arcCount (toFinDigraph (augmentToSBSSGraph G H₁)) ≤
      arcCount (toFinDigraph H₁) + (G.distinctVertices.length - 1) := by
  let A₀ := G.edges.filter fun e => decide (e ∈ H₁.edges)
  have hA₀_sub : A₀.Sublist G.edges := List.filter_sublist
  -- Since `H₁.vertices = G.vertices` and `subDigraph G H₁.edges ≤ toFinDigraph G`,
  -- we have `subDigraph G A₀ = toFinDigraph H₁`.
  rcases H₁ with ⟨V₁, E₁⟩
  dsimp only at hV hle₁ hH₁sc A₀ ⊢
  subst hV
  have hA₀_eq : subDigraph G A₀ = toFinDigraph ⟨G.vertices, E₁⟩ := by
    ext i j
    rw [subDigraph_adj]
    have h1 := @toFinDigraph_adj ⟨G.vertices, E₁⟩ i j
    rw [h1]
    simp only [A₀, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, _, hE⟩; exact ⟨hne, hE⟩
    · rintro ⟨hne, hE⟩
      have hGadj := hle₁ (h1.mpr ⟨hne, hE⟩)
      exact ⟨hne, (toFinDigraph_adj.mp hGadj).2, hE⟩
  have hsc₀ : IsStronglyConnected (subDigraph G A₀) := hA₀_eq ▸ hH₁sc
  let A_of : ℕ → List (ℕ × ℕ) := fun k => (augmentStepEdges G)^[k] A₀
  have hinv : ∀ k,
      (A_of k).Sublist G.edges ∧
      subDigraph G A₀ ≤ subDigraph G (A_of k) ∧
      arcCount (subDigraph G (A_of k)) + blockCount (underlyingGraph (subDigraph G (A_of k))) ≤
        arcCount (subDigraph G A₀) + blockCount (underlyingGraph (subDigraph G A₀)) ∧
      (IsBiconnected (underlyingGraph (subDigraph G (A_of k))) ∨
        blockCount (underlyingGraph (subDigraph G (A_of k))) + k ≤
          blockCount (underlyingGraph (subDigraph G A₀))) := by
    intro k
    induction k with
    | zero =>
      dsimp only [A_of, Function.iterate_zero_apply]
      exact ⟨hA₀_sub, le_rfl, le_rfl, Or.inr (by omega)⟩
    | succ k ih =>
      obtain ⟨hsubk, hlek, hsumk, htermk⟩ := ih
      have hEq : A_of (k + 1) = augmentStepEdges G (A_of k) :=
        Function.iterate_succ_apply' _ k _
      have hstep := augmentStepEdges_spec G (A_of k) hG hsubk (hsc₀.mono hlek)
      rw [← hEq] at hstep
      obtain ⟨hsub', hle', hbic_fix, hnot_step⟩ := hstep
      by_cases hbic : IsBiconnected (underlyingGraph (subDigraph G (A_of k)))
      · have hfix := hbic_fix hbic
        refine ⟨hsub', hlek.trans hle', by rw [hfix]; exact hsumk,
          Or.inl (by rw [hfix]; exact hbic)⟩
      · obtain ⟨harc', hblk'⟩ := hnot_step hbic
        refine ⟨hsub', hlek.trans hle', by omega, ?_⟩
        rcases htermk with hbic_k | hbound_k
        · exact (hbic hbic_k).elim
        · exact Or.inr (by omega)
  obtain ⟨hsub_end, hle_end, hsum_end, hterm_end⟩ := hinv G.distinctVertices.length
  set A_end := A_of G.distinctVertices.length
  have : Nonempty (Fin G.distinctVertices.length) :=
    hG.isBiconnected_underlyingGraph.connected.nonempty
  have hsc_end : IsStronglyConnected (subDigraph G A_end) := hsc₀.mono hle_end
  have hbic_end : IsBiconnected (underlyingGraph (subDigraph G A_end)) := by
    rcases hterm_end with hbic | hbound
    · exact hbic
    · by_cases h2 : 2 ≤ G.distinctVertices.length
      · have hU₀ := blockCount_le_card_sub_one hsc₀.connected_underlyingGraph (by simpa using h2)
        have hUe := blockCount_le_card_sub_one hsc_end.connected_underlyingGraph (by simpa using h2)
        simp only [Fintype.card_fin] at hU₀ hUe
        omega
      · have hpos : 0 < G.distinctVertices.length := Fintype.card_pos_iff.mpr this |>.trans_eq
          (Fintype.card_fin _)
        have hsub : Subsingleton (Fin G.distinctVertices.length) :=
          Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
        rw [isBiconnected_iff]
        refine ⟨hsc_end.connected_underlyingGraph, fun c hc => ?_⟩
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
        obtain ⟨u, _, huc, _, _, _⟩ := hc
        exact huc (Subsingleton.elim u c)
  have harc_end : arcCount (subDigraph G A_end) ≤
      arcCount (subDigraph G A₀) + (G.distinctVertices.length - 1) := by
    by_cases h2 : 2 ≤ G.distinctVertices.length
    · have hU₀ := blockCount_le_card_sub_one hsc₀.connected_underlyingGraph (by simpa using h2)
      have hUe := blockCount_le_card_sub_one hsc_end.connected_underlyingGraph (by simpa using h2)
      simp only [Fintype.card_fin] at hU₀ hUe
      omega
    · have hpos : 0 < G.distinctVertices.length := by
        have := Fintype.card_pos (α := Fin G.distinctVertices.length)
        simpa using this
      have hsub : Subsingleton (Fin G.distinctVertices.length) :=
        Fintype.card_le_one_iff_subsingleton.mp (by simp; omega)
      have hbic₀ : IsBiconnected (underlyingGraph (subDigraph G A₀)) := by
        rw [isBiconnected_iff]
        refine ⟨hsc₀.connected_underlyingGraph, fun c hc => ?_⟩
        rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
        obtain ⟨u, _, huc, _, _, _⟩ := hc
        exact huc (Subsingleton.elim u c)
      -- Every step preserves `subDigraph G A₀` once biconnected.
      have hall_eq : ∀ k, subDigraph G (A_of k) = subDigraph G A₀ := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          have hEq : A_of (k + 1) = augmentStepEdges G (A_of k) :=
            Function.iterate_succ_apply' _ k _
          have hstep := augmentStepEdges_spec G (A_of k) hG (hinv k).1 (hsc₀.mono (hinv k).2.1)
          rw [← hEq] at hstep
          exact (hstep.2.2.1 (ih.symm ▸ hbic₀)).trans ih
      rw [hall_eq G.distinctVertices.length]
      omega
  have harc_final : arcCount (subDigraph G A_end) ≤
      arcCount (toFinDigraph ⟨G.vertices, E₁⟩) + (G.distinctVertices.length - 1) := by
    rwa [hA₀_eq] at harc_end
  exact ⟨rfl, hsub_end, subDigraph_le_of_sublist hsub_end,
    isStronglyBiconnected_iff.mpr ⟨hsc_end, hbic_end⟩, harc_final⟩

/-- **Main Specification of `approxSBSS17Over6` (Lemma 2.7, `main.tex:290-299`)**:
On every strongly biconnected digraph `G`, `approxSBSS17Over6 G` outputs a strongly biconnected
spanning subgraph of `G` with `4 * arcCount ≤ 11 * optSBSS G`, hence `6 * arcCount ≤ 17 * optSBSS G`
and `(arcCount : ℚ) ≤ (17 / 6 : ℚ) * (optSBSS G : ℚ)`. -/
theorem approxSBSS17Over6_spec (G : Cslib.Complexity.Graph)
    (hG : IsStronglyBiconnected (toFinDigraph G)) :
    (approxSBSS17Over6 G).vertices = G.vertices ∧
    (approxSBSS17Over6 G).edges.Sublist G.edges ∧
    toFinDigraph (approxSBSS17Over6 G) ≤ toFinDigraph G ∧
    IsStronglyBiconnected (toFinDigraph (approxSBSS17Over6 G)) ∧
    4 * arcCount (toFinDigraph (approxSBSS17Over6 G)) ≤ 11 * optSBSS (toFinDigraph G) ∧
    6 * arcCount (toFinDigraph (approxSBSS17Over6 G)) ≤ 17 * optSBSS (toFinDigraph G) ∧
    (arcCount (toFinDigraph (approxSBSS17Over6 G)) : ℚ) ≤
      (17 / 6 : ℚ) * (optSBSS (toFinDigraph G) : ℚ) := by
  obtain ⟨hV₁, hle₁, hsc₁, h74⟩ := contract3Cycles_spec G hG.isStronglyConnected
  obtain ⟨hV₂, hsub₂, hle₂, hsb₂, haug⟩ :=
    augmentToSBSSGraph_spec G (contract3Cycles G) hG hV₁ hle₁ hsc₁
  have hopt_le : optSCSS (toFinDigraph G) ≤ optSBSS (toFinDigraph G) := optSCSS_le_optSBSS hG
  have hsub_le : G.distinctVertices.length - 1 ≤ optSBSS (toFinDigraph G) := by
    by_cases h2 : 2 ≤ G.distinctVertices.length
    · have hge := card_le_optSBSS (G := toFinDigraph G) (by simpa using h2) hG
      simp only [Fintype.card_fin] at hge
      omega
    · have : Nonempty (Fin G.distinctVertices.length) :=
        hG.isBiconnected_underlyingGraph.connected.nonempty
      have hpos : 0 < G.distinctVertices.length := by
        have := Fintype.card_pos (α := Fin G.distinctVertices.length)
        simpa using this
      omega
  have h11 : 4 * arcCount (toFinDigraph (approxSBSS17Over6 G)) ≤ 11 * optSBSS (toFinDigraph G) := by
    change 4 * arcCount (toFinDigraph (augmentToSBSSGraph G (contract3Cycles G))) ≤ _
    omega
  have h17 : 6 * arcCount (toFinDigraph (approxSBSS17Over6 G)) ≤ 17 * optSBSS (toFinDigraph G) := by
    omega
  have h17_q : (arcCount (toFinDigraph (approxSBSS17Over6 G)) : ℚ) ≤
      (17 / 6 : ℚ) * (optSBSS (toFinDigraph G) : ℚ) := by
    have h17' : (6 : ℚ) * (arcCount (toFinDigraph (approxSBSS17Over6 G)) : ℚ) ≤
        (17 : ℚ) * (optSBSS (toFinDigraph G) : ℚ) := by
      exact_mod_cast h17
    linarith
  exact ⟨hV₂, hsub₂, hle₂, hsb₂, h11, h17, h17_q⟩

/-- **Lemma 2.7 (`\label{def:optsolution2esb}`, `main.tex:290-299`)**: There exists a
polynomial-time `17/6`-approximation algorithm for the minimum strongly biconnected spanning
directed subgraph problem. -/
theorem exists_polyTime_17_over_6_approx_sbss :
    ∃ alg : Cslib.Complexity.Graph → Cslib.Complexity.Graph,
      ComputableInPolyTime alg encGraph encGraph ∧
      ∀ G : Cslib.Complexity.Graph, IsStronglyBiconnected (toFinDigraph G) →
        (alg G).vertices = G.vertices ∧
        (∀ e ∈ (alg G).edges, e ∈ G.edges) ∧
        IsStronglyBiconnected (toFinDigraph (alg G)) ∧
        (arcCount (toFinDigraph (alg G)) : ℚ) ≤ (17 / 6 : ℚ) * (optSBSS (toFinDigraph G) : ℚ) :=
  ⟨approxSBSS17Over6, computableInPolyTime_approxSBSS17Over6, fun G hG =>
    let ⟨h1, hsub, _, h3, _, _, h6⟩ := approxSBSS17Over6_spec G hG
    ⟨h1, fun _ he => hsub.subset he, h3, h6⟩⟩

/-- Concrete non-vacuity witness for `approxSBSS17Over6` on a 3-cycle digraph. -/
theorem approxSBSS17Over6_nonvacuity :
    ∃ G : Cslib.Complexity.Graph,
      G.distinctVertices.length = 3 ∧
      IsStronglyBiconnected (toFinDigraph G) ∧
      IsStronglyBiconnected (toFinDigraph (approxSBSS17Over6 G)) ∧
      arcCount (toFinDigraph (approxSBSS17Over6 G)) = 3 := by
  let G : Cslib.Complexity.Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
  have hdv : G.distinctVertices = [0, 1, 2] := by decide
  have hlen : G.distinctVertices.length = 3 := by rw [hdv]; rfl
  have hget : ∀ k : Fin G.distinctVertices.length, G.distinctVertices[k] = k.val := by
    intro ⟨k, hk'⟩
    have hk : k < 3 := hlen ▸ hk'
    have hg : G.distinctVertices[k]'hk' = [0, 1, 2][k]'hk := by simp [hdv]
    change G.distinctVertices[k]'hk' = k
    rw [hg]; interval_cases k <;> rfl
  have hadj : ∀ i j : Fin G.distinctVertices.length,
      (toFinDigraph G).Adj i j ↔ (i.val + 1) % 3 = j.val := by
    intro i j
    rw [toFinDigraph_adj, hget i, hget j]
    have hi : i.val < 3 := hlen ▸ i.isLt
    have hj : j.val < 3 := hlen ▸ j.isLt
    change (i ≠ j ∧ (i.val, j.val) ∈ [(0, 1), (1, 2), (2, 0)]) ↔ (i.val + 1) % 3 = j.val
    constructor
    · rintro ⟨_, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      omega
    · intro hmod
      refine ⟨fun hEq => by subst hEq; omega, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      omega
  have hsc : IsStronglyConnected (toFinDigraph G) := by
    rw [isStronglyConnected_iff]
    intro i j
    have hi : i.val < 3 := hlen ▸ i.isLt
    have hj : j.val < 3 := hlen ▸ j.isLt
    let step : Fin G.distinctVertices.length → Fin G.distinctVertices.length :=
      fun x => ⟨(x.val + 1) % 3, by omega⟩
    have hstep : ∀ x, (toFinDigraph G).Adj x (step x) := fun x => (hadj x (step x)).mpr rfl
    by_cases h0 : i = j
    · subst h0; exact Relation.ReflTransGen.refl
    · by_cases h1 : step i = j
      · exact Relation.ReflTransGen.single (h1 ▸ hstep i)
      · have h2 : step (step i) = j := by
          apply Fin.ext; dsimp [step]
          have : i.val ≠ j.val := fun h => h0 (Fin.ext h)
          have : (i.val + 1) % 3 ≠ j.val := fun h => h1 (Fin.ext h)
          omega
        exact Relation.ReflTransGen.head (hstep i)
          (Relation.ReflTransGen.single (h2 ▸ hstep (step i)))
  have : Nonempty (Fin G.distinctVertices.length) := ⟨⟨0, by omega⟩⟩
  have hbic : IsBiconnected (underlyingGraph (toFinDigraph G)) := by
    rw [isBiconnected_iff]
    refine ⟨hsc.connected_underlyingGraph, fun c hc => ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hc
    obtain ⟨u, w, huc, hwc, -, hall⟩ := hc
    by_cases huw : u = w
    · subst huw
      have hmem := hall .nil
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact huc hmem.symm
    · have hu_lt : u.val < 3 := hlen ▸ u.isLt
      have hw_lt : w.val < 3 := hlen ▸ w.isLt
      have huw_val : u.val ≠ w.val := fun h => huw (Fin.ext h)
      have huw_adj : (underlyingGraph (toFinDigraph G)).Adj u w := by
        rw [underlyingGraph_adj, hadj, hadj]
        exact ⟨huw, by omega⟩
      have hmem := hall (.cons huw_adj .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact huc rfl
      · exact hwc rfl
  have hGsb : IsStronglyBiconnected (toFinDigraph G) := isStronglyBiconnected_iff.mpr ⟨hsc, hbic⟩
  obtain ⟨hV, -, hle, hsb, -, -, -⟩ := approxSBSS17Over6_spec G hGsb
  have hGcard : arcCount (toFinDigraph G) ≤ 3 := by
    classical
    rw [arcCount_eq_card_filter]
    refine (Finset.card_le_card_of_injOn (fun p => p.1) (fun _ _ => Finset.mem_univ _) ?_).trans
      (by simp [hlen])
    intro p₁ hp₁ p₂ hp₂ hfst
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      toFinDigraph_adj, hget] at hp₁ hp₂
    have h1 : (p₁.1.val, p₁.2.val) ∈ [(0, 1), (1, 2), (2, 0)] := hp₁.2
    have h2 : (p₂.1.val, p₂.2.val) ∈ [(0, 1), (1, 2), (2, 0)] := hp₂.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    have hfst_val : p₁.1.val = p₂.1.val := congrArg Fin.val hfst
    exact Prod.ext hfst (Fin.ext (by omega))
  have hge : 3 ≤ arcCount (toFinDigraph (approxSBSS17Over6 G)) := by
    have hdv' : (approxSBSS17Over6 G).distinctVertices = G.distinctVertices := by
      unfold Cslib.Complexity.Graph.distinctVertices
      rw [hV]
    have hlen' : (approxSBSS17Over6 G).distinctVertices.length = 3 := by rw [hdv', hlen]
    have h2 : 2 ≤ Fintype.card (Fin (approxSBSS17Over6 G).distinctVertices.length) := by
      simp [hlen']
    have := card_le_arcCount_of_isStronglyConnected h2 hsb.isStronglyConnected
    simpa [hlen'] using this
  have hle_c : arcCount (toFinDigraph (approxSBSS17Over6 G)) ≤ 3 :=
    (arcCount_mono hle).trans hGcard
  exact ⟨G, hlen, hGsb, hsb, by omega⟩


end Augmentation

end Papers.arxiv_2207_04321
