module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Morteza Hasanvand,
"The existence of m-tree-connected (g,f+f'-m)-factors using (g,f)-factors and
m-tree-connected (m,f')-factors", arXiv:2205.06717 (v1),
https://arxiv.org/abs/2205.06717. Original paper copyright (c) 2022 Morteza Hasanvand,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Bipartite
public import Papers.arxiv_2205_06717.TreeExchange

/-!
# Highly Tree-Connected Factors with Bounded Degrees for arXiv:2205.06717

This module formalizes Section 3 and the $m$-tree-connected main results of Section 1 in Morteza
Hasanvand's paper *The existence of $m$-tree-connected $(g, f + f' - m)$-factors using
$(g, f)$-factors and $m$-tree-connected $(m, f')$-factors* (`arXiv:2205.06717v1`).

Building on the minimal $m$-tree-connected subgraph predicate
`Papers.arxiv_2205_06717.IsMinTreeConnectedWith` (`Papers/arxiv_2205_06717/Defs.lean`) and the
Nash–Williams–Tutte edge exchange lemma
`Papers.arxiv_2205_06717.isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`
(`Papers/arxiv_2205_06717/TreeExchange.lean`), we establish the bipartite-difference factor
extension theorem by two-stage maximization, prove the unconditional factor degree-interpolation
theorem by induction on $|E(F)|$, and deduce the $(g, f + f' - m)$-factor theorem together with
its equivalence to the degree-interpolation theorem and its consequence for two edge-disjoint
Hamiltonian paths.

## Main declarations

* `Papers.arxiv_2205_06717.exists_isTreeConnected_factor_of_bipartite_deleteEdges`:
  $m$-tree-connected factor extension when `F \ E(T)` is bipartite with one side
  `{v ∈ V(G) | F.degree v ≤ m}` and `M` is a spanning subgraph of `F \ E(T)` satisfying
  `m ≤ M.degree v + (F ⊓ T).degree v` on the other side.
* `Papers.arxiv_2205_06717.exists_isTreeConnected_factor_degree_bounds`: existence of an
  $m$-tree-connected factor `H` satisfying `F.degree v ≤ H.degree v ≤ T.degree v + (F.degree v - m)`
  at every vertex.
* `Papers.arxiv_2205_06717.exists_isTreeConnected_isGFFactor`: existence of an $m$-tree-connected
  $(g, f + f' - m)$-factor from a $(g, f)$-factor and an $m$-tree-connected $(m, f')$-factor when
  `m ≤ f` on `V(G)`.
* `Papers.arxiv_2205_06717.forall_isTreeConnected_factor_degree_bounds_iff_hasGFFactor`:
  equivalence on any finite-edge loopless multigraph between the factor degree-interpolation
  property and the $(g, f + f' - m)$-factor property.
* `Papers.arxiv_2205_06717.exists_isTreeConnected_two_of_disjoint_isHamiltonianPath` and
  `Papers.arxiv_2205_06717.exists_isTreeConnected_two_of_two_le_of_disjoint_isHamiltonianPath`:
  existence of a $2$-tree-connected (hence $2$-edge-connected) $(g, f + 2)$-factor from a
  $(g, f)$-factor (`2 ≤ f` or `2 ≤ g` on `V(G)`) and two edge-disjoint Hamiltonian paths.
* `Papers.arxiv_2205_06717.exists_isTreeConnected_two_factor_completeGraph_four`: concrete
  $m = 2$ intended-domain witness on $K_4$ jointly inhabiting all hypotheses of the main theorems.

## Source correspondence

* Section 3, Lemma 3.1 (, lines 358–360 of `arXiv:2205.06717v1`):
  see `Papers/arxiv_2205_06717/TreeExchange.lean`
  (`Papers.arxiv_2205_06717.exists_isMinTreeConnectedWith`,
  `Papers.arxiv_2205_06717.isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`,
  `Papers.arxiv_2205_06717.exists_minimal_isTreeConnected_subgraph_ambient_not_exchange`).
* Section 3, Theorem 3.2 (, lines 365–436):
  `Papers.arxiv_2205_06717.exists_isTreeConnected_factor_of_bipartite_deleteEdges`.
* Section 3, Theorem 3.4 (, lines 447–477):
  `Papers.arxiv_2205_06717.exists_isTreeConnected_factor_degree_bounds`.
* Section 1, Theorem 1.3 (, lines 182–184) and Section 3,
  Corollary 3.5 (lines 482–490): `Papers.arxiv_2205_06717.exists_isTreeConnected_isGFFactor`.
* Section 3, line 480 (equivalence between Theorem 3.4 and Corollary 3.5):
  `Papers.arxiv_2205_06717.forall_isTreeConnected_factor_degree_bounds_iff_hasGFFactor`.
* Section 1, line 180 (consequence for two edge-disjoint Hamiltonian paths):
  `Papers.arxiv_2205_06717.exists_isTreeConnected_two_of_disjoint_isHamiltonianPath`,
  `Papers.arxiv_2205_06717.exists_isTreeConnected_two_of_two_le_of_disjoint_isHamiltonianPath`.

## Formalization notes

See `Papers/arxiv_2205_06717/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2205_06717/TreeExchange.lean` for the ambient-subgraph statement note in
Section 3, Lemma 3.1 (, line 359 of `arXiv:2205.06717v1`).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2205_06717

/-! ### Bipartite-Difference $m$-Tree-Connected Factor Extension -/

section BipartiteTreeConnectedExtension

variable {α : Type u} {β : Type v}

private lemma exists_max_score {γ : Type*} {P : γ → Prop} (hex : ∃ x, P x) (score : γ → ℕ)
    {B : ℕ} (hbnd : ∀ x, P x → score x ≤ B) :
    ∃ x, P x ∧ ∀ y, P y → score y ≤ score x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hex
  let S : Finset ℕ := (Finset.range (B + 1)).filter fun k ↦ ∃ x, P x ∧ score x = k
  have hmem : ∀ x, P x → score x ∈ S := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbnd x hx)), x, hx, rfl⟩
  obtain ⟨-, xmax, hxmax, hscore⟩ := Finset.mem_filter.mp (S.max'_mem ⟨score x₀, hmem x₀ hx₀⟩)
  exact ⟨xmax, hxmax, fun y hy ↦ hscore ▸ S.le_max' (score y) (hmem y hy)⟩

private lemma exists_edge_mem_sdiff_of_degree_le {G F K Q : Graph α β} [G.Loopless] [Finite E(G)]
    {m : ℕ} {f : β} {v : α} (hF : F ≤ G) (hK : K ≤ G) (hQK : Q ≤ K) (hfF : F.Inc f v)
    (hfK : f ∉ E(K)) (hdF : F.degree v ≤ m) (hdQ : m ≤ Q.degree v) :
    ∃ e ∈ E(Q), e ∉ E(F) ∧ G.Inc e v := by
  by_contra! hall
  have hQG : Q ≤ G := hQK.trans hK
  have hsub : Q.incidenceSet v ⊆ F.incidenceSet v := fun e heQ ↦ by
    have hev : G.Inc e v := heQ.mono hQG
    have heF : e ∈ E(F) := by_contra fun hnF ↦ hall e heQ.edge_mem hnF hev
    exact (hF.inc_congr heF).mpr hev
  have hf_not_Q : f ∉ Q.incidenceSet v := fun hfQ ↦ hfK (hQK.edgeSet_mono hfQ.edge_mem)
  have hssub : Q.incidenceSet v ⊂ F.incidenceSet v :=
    ssubset_iff_subset_not_subset.mpr ⟨hsub, fun hsup ↦ hf_not_Q (hsup hfF)⟩
  have hQL : Q.Loopless := Graph.Loopless.anti hQG
  have hFL : F.Loopless := Graph.Loopless.anti hF
  have hEF : Finite E(F) := hF.finite_edgeSet
  have hlt : Q.degree v < F.degree v := by
    rw [Q.degree_eq_ncard_incidenceSet v, F.degree_eq_ncard_incidenceSet v]
    exact ncard_lt_ncard hssub (F.finite_incidenceSet v)
  omega

private lemma degree_restrict_sdiff_union_props {G K : Graph α β} [G.Loopless] [Finite E(G)]
    {e f : β} {v : α} (hK : K ≤s G) (heK : e ∈ E(K)) (hfK : f ∉ E(K)) (hev : G.Inc e v)
    (hfv : G.Inc f v) :
    (G.restrict ((E(K) \ {e}) ∪ {f})).degree v = K.degree v ∧
      (∀ u, ¬ G.Inc f u → (G.restrict ((E(K) \ {e}) ∪ {f})).degree u ≤ K.degree u) ∧
      (∀ u, (G.restrict ((E(K) \ {e}) ∪ {f})).degree u ≤ K.degree u + 1) := by
  have hKL : K.Loopless := Graph.Loopless.anti hK.le
  have hKE : Finite E(K) := hK.le.finite_edgeSet
  have hf_not : f ∉ E(K) \ {e} := fun h ↦ hfK h.1
  have hdel_eq : G.restrict (E(K) \ {e}) = K.deleteEdges {e} :=
    hK.restrict_sdiff_eq_deleteEdges {e}
  have hdel_le : ∀ u, (K.deleteEdges {e}).degree u ≤ K.degree u :=
    fun u ↦ (Graph.deleteEdges_le (G := K) (F := {e})).degree_mono u
  have hunion : (E(K) \ {e}) ∪ {f} = insert f (E(K) \ {e}) := union_singleton
  refine ⟨?_, fun u hfu ↦ ?_, fun u ↦ ?_⟩
  · rw [hunion, Graph.degree_restrict_insert_of_inc hf_not hfv, hdel_eq]
    exact K.degree_deleteEdges_singleton_of_inc ((hK.le.inc_congr heK).mpr hev)
  · rw [hunion, Graph.degree_restrict_insert_of_not_inc hfu, hdel_eq]
    exact hdel_le u
  · rw [hunion]
    by_cases hfu : G.Inc f u
    · rw [Graph.degree_restrict_insert_of_inc hf_not hfu, hdel_eq]
      exact Nat.add_le_add_right (hdel_le u) 1
    · rw [Graph.degree_restrict_insert_of_not_inc hfu, hdel_eq]
      exact (hdel_le u).trans (Nat.le_succ _)

/-- If `F` is a factor and `T` is an $m$-tree-connected factor of a finite loopless multigraph `G`
such that `F.deleteEdges E(T)` admits a bipartition with one side `{v ∈ V(G) | F.degree v ≤ m}`,
and `M` is a spanning subgraph of `F.deleteEdges E(T)` satisfying
`m ≤ M.degree v + (F ⊓ T).degree v` at every vertex `v ∈ V(G)` with `m < F.degree v`, then `G`
contains an $m$-tree-connected factor `H` containing `F.deleteEdges E(M)` such that
`F.degree v ≤ H.degree v ≤ T.degree v + (F.degree v - m)` for every `v ∈ V(G)`. -/
theorem exists_isTreeConnected_factor_of_bipartite_deleteEdges {G F T M : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] {m : ℕ} (hF : F ≤s G) (hT : T ≤s G)
    (hTm : T.IsTreeConnected m)
    (hbip : ∃ B : Set α, (F.deleteEdges E(T)).IsBipartiteWith {v ∈ V(G) | F.degree v ≤ m} B)
    (hM : M ≤s F.deleteEdges E(T))
    (hM_deg : ∀ v ∈ V(G), m < F.degree v → m ≤ M.degree v + (F ⊓ T).degree v) :
    ∃ H : Graph α β, H ≤s G ∧ H.IsTreeConnected m ∧ F.deleteEdges E(M) ≤ H ∧
      ∀ v ∈ V(G), F.degree v ≤ H.degree v ∧ H.degree v ≤ T.degree v + (F.degree v - m) := by
  let A : Set α := {v ∈ V(G) | F.degree v ≤ m}
  let B : Set α := V(G) \ A
  obtain ⟨B₀, hbip₀⟩ := hbip
  have hVF_del : V(F.deleteEdges E(T)) = V(G) := by
    rw [Graph.vertexSet_deleteEdges, hF.vertexSet_eq]
  have hA_inter : A ∩ V(F.deleteEdges E(T)) = A :=
    inter_eq_left.mpr (hVF_del.symm ▸ fun _ hv ↦ hv.1)
  have hbip_AB : (F.deleteEdges E(T)).IsBipartiteWith A B := by
    have h₁ := hbip₀.inter_vertexSet
    rw [hA_inter] at h₁
    have hB_eq := h₁.right_eq_sdiff_vertexSet inter_subset_right
    rwa [hB_eq, hVF_del] at h₁
  let F' : Graph α β := F.deleteEdges E(M)
  have hF'_span : F' ≤s G :=
    ⟨Graph.deleteEdges_le.trans hF.le, by rw [Graph.vertexSet_deleteEdges, hF.vertexSet_eq]⟩
  have hEM_sub_F : E(M) ⊆ E(F) := hM.le.edgeSet_mono.trans sdiff_subset
  have hEM_disj_T : Disjoint E(T) E(M) :=
    disjoint_left.mpr fun e heT heM ↦ (hM.le.edgeSet_mono heM).2 heT
  have hEF_fin : Finite E(F) := hF.le.finite_edgeSet
  have hVG_fin : Finite V(G) := ‹Finite V(G)›
  have hEG_fin : Finite E(G) := ‹Finite E(G)›
  -- Stage 1: maximize `|E(T₀) ∩ E(F)|` among valid `m`-tree-connected factors disjoint from `E(M)`
  let GoodT₀ : Graph α β → Prop := fun T₀ ↦
    T₀ ≤s G ∧ Disjoint E(T₀) E(M) ∧ T₀.IsTreeConnected m ∧
      (∀ v ∈ A, T₀.degree v ≤ T.degree v) ∧
      (∀ v ∈ B, (G.restrict (E(T₀) ∪ E(F'))).degree v ≤ T.degree v + (F.degree v - m)) ∧
      E(F) ∩ E(T) ⊆ E(T₀)
  have hT_good : GoodT₀ T := by
    refine ⟨hT, hEM_disj_T, hTm, fun _ _ ↦ le_rfl, fun v hvB ↦ ?_, inter_subset_right⟩
    have hvG : v ∈ V(G) := hvB.1
    have hmv : m < F.degree v := not_le.mp fun hle ↦ hvB.2 ⟨hvG, hle⟩
    have hMG : M ≤ G := hM.le.trans (Graph.deleteEdges_le.trans hF.le)
    have hFTG : F ⊓ T ≤ G := inf_le_left.trans hF.le
    have hML : M.Loopless := Graph.Loopless.anti hMG
    have hFTL : (F ⊓ T).Loopless := Graph.Loopless.anti hFTG
    have hTL : T.Loopless := Graph.Loopless.anti hT.le
    have hFL : F.Loopless := Graph.Loopless.anti hF.le
    let Iv : Set β := G.incidenceSet v
    have hIv_fin : Iv.Finite := G.finite_incidenceSet v
    let S_rem : Set β := (E(F) \ E(T)) \ E(M)
    have hE_FT : E(F ⊓ T) = E(F) ∩ E(T) := by
      refine Subset.antisymm
        (subset_inter (inf_le_left : F ⊓ T ≤ F).edgeSet_mono
          (inf_le_right : F ⊓ T ≤ T).edgeSet_mono) fun e ⟨heF, heT⟩ ↦ ?_
      obtain ⟨x, y, hxy⟩ := F.exists_isLink_of_mem_edgeSet heF
      exact (Graph.inf_isLink.mpr ⟨hxy, (hT.le.isLink_iff heT).mpr (hxy.mono hF.le)⟩).edge_mem
    have hdegT : T.degree v = (Iv ∩ E(T)).ncard := by
      rw [T.degree_eq_ncard_incidenceSet v, hT.le.incidenceSet_eq_inter_edgeSet v]
    have hdegF : F.degree v = (Iv ∩ E(F)).ncard := by
      rw [F.degree_eq_ncard_incidenceSet v, hF.le.incidenceSet_eq_inter_edgeSet v]
    have hdegM : M.degree v = (Iv ∩ E(M)).ncard := by
      rw [M.degree_eq_ncard_incidenceSet v, hMG.incidenceSet_eq_inter_edgeSet v]
    have hdegFT : (F ⊓ T).degree v = (Iv ∩ (E(F) ∩ E(T))).ncard := by
      rw [(F ⊓ T).degree_eq_ncard_incidenceSet v, hFTG.incidenceSet_eq_inter_edgeSet v, hE_FT]
    have hunion_TF' : E(T) ∪ E(F') = E(T) ∪ S_rem := by
      ext e
      simp only [F', Graph.edgeSet_deleteEdges, S_rem, mem_union, mem_sdiff]
      tauto
    have hdisj_TS : Disjoint (Iv ∩ E(T)) (Iv ∩ S_rem) :=
      disjoint_left.mpr fun e he₁ he₂ ↦ he₂.2.1.2 he₁.2
    have hdeg_union : (G.restrict (E(T) ∪ E(F'))).degree v = T.degree v + (Iv ∩ S_rem).ncard := by
      rw [G.degree_restrict _ v, hunion_TF', inter_union_distrib_left,
        ncard_union_eq hdisj_TS (hIv_fin.inter_of_left _) (hIv_fin.inter_of_left _), hdegT]
    have hF_split : Iv ∩ E(F) = ((Iv ∩ (E(F) ∩ E(T))) ∪ (Iv ∩ E(M))) ∪ (Iv ∩ S_rem) := by
      ext e
      simp only [S_rem, mem_inter_iff, mem_union, mem_sdiff]
      have hEM_FT : e ∈ E(M) → e ∈ E(F) ∧ e ∉ E(T) := fun heM ↦ hM.le.edgeSet_mono heM
      tauto
    have hdisj_FT_M : Disjoint (Iv ∩ (E(F) ∩ E(T))) (Iv ∩ E(M)) :=
      disjoint_left.mpr fun e he₁ he₂ ↦ disjoint_left.mp hEM_disj_T he₁.2.2 he₂.2
    have hdisj_FTM_S : Disjoint ((Iv ∩ (E(F) ∩ E(T))) ∪ (Iv ∩ E(M))) (Iv ∩ S_rem) := by
      refine disjoint_left.mpr ?_
      rintro e (he₁ | he₂) he₃
      · exact he₃.2.1.2 he₁.2.2
      · exact he₃.2.2 he₂.2
    have hdegF_eq : F.degree v = (F ⊓ T).degree v + M.degree v + (Iv ∩ S_rem).ncard := by
      rw [hdegF, hF_split,
        ncard_union_eq hdisj_FTM_S ((hIv_fin.inter_of_left _).union (hIv_fin.inter_of_left _))
          (hIv_fin.inter_of_left _),
        ncard_union_eq hdisj_FT_M (hIv_fin.inter_of_left _) (hIv_fin.inter_of_left _),
        hdegFT, hdegM]
    have hM_lb := hM_deg v hvG hmv
    omega
  obtain ⟨T₀, ⟨hT₀_span, hT₀_disjM, hT₀m, hT₀_A, hT₀_B, hT₀_FT⟩, hT₀_max⟩ :=
    exists_max_score ⟨T, hT_good⟩ (fun K ↦ (E(K) ∩ E(F)).ncard)
      (B := E(G).ncard) fun K hK ↦
        ncard_le_ncard (inter_subset_left.trans hK.1.le.edgeSet_mono) hEG_fin
  have hclaim : ∀ ⦃f : β⦄ ⦃v x : α⦄, f ∈ E(F') → G.IsLink f v x → v ∈ A → f ∈ E(T₀) := by
    intro f v x hfF' hfvx hvA
    by_contra hfT₀
    have hfF : f ∈ E(F) := hfF'.1
    have hfM : f ∉ E(M) := hfF'.2
    have hfT : f ∉ E(T) := fun hfT ↦ hfT₀ (hT₀_FT ⟨hfF, hfT⟩)
    have hf_del : (F.deleteEdges E(T)).IsLink f v x :=
      ⟨(hF.le.isLink_iff hfF).mpr hfvx, hfT⟩
    have hxB : x ∈ B := hbip_AB.mem_right_of_isLink hf_del hvA
    have hvx : v ≠ x := fun heq ↦ hxB.2 (heq ▸ hvA)
    have hVT₀_fin : Finite V(T₀) := hT₀_span.le.finite_vertexSet
    have hET₀_fin : Finite E(T₀) := hT₀_span.le.finite_edgeSet
    obtain ⟨Q, hQ⟩ := exists_isMinTreeConnectedWith hT₀m
      (hT₀_span.vertexSet_eq.symm ▸ hvA.1) (hT₀_span.vertexSet_eq.symm ▸ hxB.1)
    have hVQ_nt : V(Q).Nontrivial := ⟨v, hQ.left_mem, x, hQ.right_mem, hvx⟩
    have hEQ_fin : Finite E(Q) := (hQ.le.trans hT₀_span.le).finite_edgeSet
    have hdQ : m ≤ Q.degree v := hQ.isTreeConnected.le_degree hVQ_nt hQ.left_mem
    have hfFv : F.Inc f v := ((hF.le.isLink_iff hfF).mpr hfvx).inc_left
    obtain ⟨e, heQ, heF, hev⟩ := exists_edge_mem_sdiff_of_degree_le hF.le hT₀_span.le hQ.le hfFv
      hfT₀ hvA.2 hdQ
    let T₀' : Graph α β := G.restrict ((E(T₀) \ {e}) ∪ {f})
    have hET₀'_sub : (E(T₀) \ {e}) ∪ {f} ⊆ E(G) :=
      union_subset (sdiff_subset.trans hT₀_span.le.edgeSet_mono)
        (singleton_subset_iff.mpr hfvx.edge_mem)
    have hET₀' : E(T₀') = (E(T₀) \ {e}) ∪ {f} := by
      rw [Graph.edgeSet_restrict, inter_eq_right.mpr hET₀'_sub]
    have hdeg_props := degree_restrict_sdiff_union_props hT₀_span (hQ.le.edgeSet_mono heQ) hfT₀
      hev hfvx.inc_left
    have hT₀'_good : GoodT₀ T₀' := by
      refine ⟨G.restrict_isSpanningSubgraph _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hET₀']
        refine disjoint_left.mpr ?_
        rintro g (⟨hgT₀, -⟩ | hgf) hgM
        · exact disjoint_left.mp hT₀_disjM hgT₀ hgM
        · exact hfM (mem_singleton_iff.mp hgf ▸ hgM)
      · exact isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith
          hT₀_span hT₀m hfvx hfT₀ hQ heQ
      · intro u huA
        by_cases huv : u = v
        · rw [huv, hdeg_props.1]; exact hT₀_A v hvA
        · refine (hdeg_props.2.1 u fun hfu ↦ ?_).trans (hT₀_A u huA)
          rcases hfu.eq_or_eq_of_isLink hfvx with rfl | rfl
          · exact huv rfl
          · exact hxB.2 huA
      · intro u huB
        have hsub_union : E(T₀') ∪ E(F') ⊆ E(T₀) ∪ E(F') := by
          rw [hET₀']
          rintro g ((⟨hgT₀, -⟩ | hgf) | hgF')
          · exact Or.inl hgT₀
          · exact Or.inr (mem_singleton_iff.mp hgf ▸ hfF')
          · exact Or.inr hgF'
        exact ((G.restrict_mono_right hsub_union).degree_mono u).trans (hT₀_B u huB)
      · rw [hET₀']
        exact fun g hg ↦ Or.inl ⟨hT₀_FT hg, fun hge ↦ heF (hge ▸ hg.1)⟩
    have hinter_eq : E(T₀') ∩ E(F) = insert f (E(T₀) ∩ E(F)) := by
      rw [hET₀']
      ext g
      simp only [mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff]
      refine ⟨fun ⟨hg, hgF⟩ ↦ hg.elim (fun h₁ ↦ Or.inr ⟨h₁.1, hgF⟩) Or.inl, fun hg ↦ ?_⟩
      rcases hg with rfl | ⟨hgT₀, hgF⟩
      · exact ⟨Or.inr rfl, hfF⟩
      · exact ⟨Or.inl ⟨hgT₀, fun hge ↦ heF (hge ▸ hgF)⟩, hgF⟩
    have hf_not_inter : f ∉ E(T₀) ∩ E(F) := fun h ↦ hfT₀ h.1
    have hcard_gt : (E(T₀) ∩ E(F)).ncard < (E(T₀') ∩ E(F)).ncard := by
      rw [hinter_eq, ncard_insert_of_notMem hf_not_inter ((Set.toFinite E(G)).subset
        (inter_subset_left.trans hT₀_span.le.edgeSet_mono))]
      omega
    exact not_le_of_gt hcard_gt (hT₀_max T₀' hT₀'_good)
  -- Stage 2: maximize `|E(H) ∩ E(M)|` among valid `m`-tree-connected factors containing `F'`
  let GoodH : Graph α β → Prop := fun H ↦
    H ≤s G ∧ H.IsTreeConnected m ∧ F' ≤ H ∧
      ∀ v ∈ V(G), H.degree v ≤ T.degree v + (F.degree v - m)
  let H₀ : Graph α β := G.restrict (E(T₀) ∪ E(F'))
  have hH₀_good : GoodH H₀ := by
    have hT₀_le_H₀ : T₀ ≤s H₀ := by
      refine ⟨?_, by rw [hT₀_span.vertexSet_eq, Graph.vertexSet_restrict]⟩
      rw [← hT₀_span.restrict_edgeSet]
      exact G.restrict_mono_right subset_union_left
    have hF'_le_H₀ : F' ≤ H₀ := by
      rw [← hF'_span.restrict_edgeSet]
      exact G.restrict_mono_right subset_union_right
    refine ⟨G.restrict_isSpanningSubgraph _, hT₀m.mono_spanning hT₀_le_H₀, hF'_le_H₀,
      fun v hvG ↦ ?_⟩
    by_cases hvA : v ∈ A
    · have hinc_eq : G.incidenceSet v ∩ (E(T₀) ∪ E(F')) = G.incidenceSet v ∩ E(T₀) := by
        ext f
        simp only [mem_inter_iff, mem_union]
        refine ⟨fun ⟨hfv, hf⟩ ↦ ⟨hfv, hf.elim id fun hfF' ↦ ?_⟩,
          fun ⟨hfv, hfT₀⟩ ↦ ⟨hfv, Or.inl hfT₀⟩⟩
        obtain ⟨x, hfvx⟩ := hfv
        exact hclaim hfF' hfvx hvA
      have hT₀L : T₀.Loopless := Graph.Loopless.anti hT₀_span.le
      have hdeg_eq : H₀.degree v = T₀.degree v := by
        rw [G.degree_restrict _ v, hinc_eq, T₀.degree_eq_ncard_incidenceSet v,
          hT₀_span.le.incidenceSet_eq_inter_edgeSet v]
      rw [hdeg_eq]
      exact (hT₀_A v hvA).trans (Nat.le_add_right _ _)
    · exact hT₀_B v ⟨hvG, hvA⟩
  obtain ⟨H, ⟨hH_span, hHm, hF'H, hH_ub⟩, hH_max⟩ :=
    exists_max_score ⟨H₀, hH₀_good⟩ (fun K ↦ (E(K) ∩ E(M)).ncard)
      (B := E(G).ncard) fun K hK ↦
        ncard_le_ncard (inter_subset_left.trans hK.1.le.edgeSet_mono) hEG_fin
  refine ⟨H, hH_span, hHm, hF'H, fun x hxG ↦ ⟨?_, hH_ub x hxG⟩⟩
  by_contra! hlt_deg
  have hHL : H.Loopless := Graph.Loopless.anti hH_span.le
  have hFL : F.Loopless := Graph.Loopless.anti hF.le
  have hEH_fin : Finite E(H) := hH_span.le.finite_edgeSet
  have hVH_fin : Finite V(H) := hH_span.le.finite_vertexSet
  have hex_f : ∃ f ∈ F.incidenceSet x, f ∉ E(H) := by
    by_contra! hsub_inc
    have hsub : F.incidenceSet x ⊆ H.incidenceSet x := fun f hfF ↦
      (hH_span.le.inc_congr (hsub_inc f hfF)).mpr (hfF.mono hF.le)
    have hle_deg : F.degree x ≤ H.degree x := by
      rw [F.degree_eq_ncard_incidenceSet x, H.degree_eq_ncard_incidenceSet x]
      exact ncard_le_ncard hsub (H.finite_incidenceSet x)
    omega
  obtain ⟨f, hfFx, hfH⟩ := hex_f
  obtain ⟨v, hfvxF⟩ := hfFx
  have hfvx : G.IsLink f v x := hfvxF.symm.mono hF.le
  have hvx : v ≠ x := hfvx.ne
  have hVG_nt : V(G).Nontrivial := ⟨v, hfvx.left_mem, x, hfvx.right_mem, hvx⟩
  have hxB : x ∈ B := by
    refine ⟨hxG, fun hxA ↦ ?_⟩
    have hm_le_H : m ≤ H.degree x :=
      hHm.le_degree (hH_span.vertexSet_eq.symm ▸ hVG_nt) (hH_span.vertexSet_eq.symm ▸ hxG)
    have hdF : F.degree x ≤ m := hxA.2
    omega
  have hfM : f ∈ E(M) := by_contra fun hfM ↦
    hfH (hF'H.edgeSet_mono ⟨hfvxF.edge_mem, hfM⟩)
  have hf_del : (F.deleteEdges E(T)).IsLink f x v :=
    ⟨hfvxF, (hM.le.edgeSet_mono hfM).2⟩
  have hvA : v ∈ A := hbip_AB.mem_left_of_isLink hf_del hxB
  obtain ⟨Q, hQ⟩ := exists_isMinTreeConnectedWith hHm
    (hH_span.vertexSet_eq.symm ▸ hvA.1) (hH_span.vertexSet_eq.symm ▸ hxG)
  have hVQ_nt : V(Q).Nontrivial := ⟨v, hQ.left_mem, x, hQ.right_mem, hvx⟩
  have hEQ_fin : Finite E(Q) := (hQ.le.trans hH_span.le).finite_edgeSet
  have hdQ : m ≤ Q.degree v := hQ.isTreeConnected.le_degree hVQ_nt hQ.left_mem
  obtain ⟨e, heQ, heF, hev⟩ := exists_edge_mem_sdiff_of_degree_le hF.le hH_span.le hQ.le
    hfvxF.symm.inc_left hfH hvA.2 hdQ
  let H' : Graph α β := G.restrict ((E(H) \ {e}) ∪ {f})
  have hEH'_sub : (E(H) \ {e}) ∪ {f} ⊆ E(G) :=
    union_subset (sdiff_subset.trans hH_span.le.edgeSet_mono)
      (singleton_subset_iff.mpr hfvx.edge_mem)
  have hEH' : E(H') = (E(H) \ {e}) ∪ {f} := by
    rw [Graph.edgeSet_restrict, inter_eq_right.mpr hEH'_sub]
  have hdeg_props := degree_restrict_sdiff_union_props hH_span (hQ.le.edgeSet_mono heQ) hfH hev
    hfvx.inc_left
  have hET_fin : Finite E(T) := hT.le.finite_edgeSet
  have hm_le_Tx : m ≤ T.degree x :=
    hTm.le_degree (hT.vertexSet_eq.symm ▸ hVG_nt) (hT.vertexSet_eq.symm ▸ hxG)
  have hmx : m < F.degree x := not_le.mp fun hle ↦ hxB.2 ⟨hxG, hle⟩
  have hH'_good : GoodH H' := by
    refine ⟨G.restrict_isSpanningSubgraph _,
      isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith hH_span hHm hfvx hfH hQ heQ,
      ?_, fun u huG ↦ ?_⟩
    · refine (Graph.Compatible.of_le_le hF'_span.le Graph.restrict_le).le_iff.mpr
        ⟨by rw [hF'_span.vertexSet_eq, Graph.vertexSet_restrict], ?_⟩
      rw [hEH']
      exact fun g hgF' ↦ Or.inl ⟨hF'H.edgeSet_mono hgF', fun hge ↦ heF (hge ▸ hgF'.1)⟩
    · by_cases huv : u = v
      · rw [huv, hdeg_props.1]; exact hH_ub v hvA.1
      · by_cases hux : u = x
        · rw [hux]
          have h1 : H'.degree x ≤ H.degree x + 1 := hdeg_props.2.2 x
          omega
        · refine (hdeg_props.2.1 u fun hfu ↦ ?_).trans (hH_ub u huG)
          rcases hfu.eq_or_eq_of_isLink hfvx with rfl | rfl
          · exact huv rfl
          · exact hux rfl
  have he_not_M : e ∉ E(M) := fun heM ↦ heF (hEM_sub_F heM)
  have hinter_eq : E(H') ∩ E(M) = insert f (E(H) ∩ E(M)) := by
    rw [hEH']
    ext g
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_singleton_iff, mem_insert_iff]
    refine ⟨fun ⟨hg, hgM⟩ ↦ hg.elim (fun h₁ ↦ Or.inr ⟨h₁.1, hgM⟩) Or.inl, fun hg ↦ ?_⟩
    rcases hg with rfl | ⟨hgH, hgM⟩
    · exact ⟨Or.inr rfl, hfM⟩
    · exact ⟨Or.inl ⟨hgH, fun hge ↦ he_not_M (hge ▸ hgM)⟩, hgM⟩
  have hf_not_inter : f ∉ E(H) ∩ E(M) := fun h ↦ hfH h.1
  have hcard_gt : (E(H) ∩ E(M)).ncard < (E(H') ∩ E(M)).ncard := by
    rw [hinter_eq, ncard_insert_of_notMem hf_not_inter ((Set.toFinite E(G)).subset
      (inter_subset_left.trans hH_span.le.edgeSet_mono))]
    omega
  exact not_le_of_gt hcard_gt (hH_max H' hH'_good)

end BipartiteTreeConnectedExtension

/-! ### Unconditional $m$-Tree-Connected Factor Degree Interpolation -/

section TreeConnectedFactorBounds

variable {α : Type u} {β : Type v}

private lemma exists_isTreeConnected_factor_degree_bounds_aux {m : ℕ} :
    ∀ (n : ℕ) {G T F : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)],
      E(F).ncard = n → T ≤s G → T.IsTreeConnected m → F ≤s G →
      ∃ H : Graph α β, H ≤s G ∧ H.IsTreeConnected m ∧
        ∀ v ∈ V(G), F.degree v ≤ H.degree v ∧ H.degree v ≤ T.degree v + (F.degree v - m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G T F _ _ _ hn hT hTm hF
    let A : Set α := {v ∈ V(G) | F.degree v ≤ m}
    let B : Set α := V(G) \ A
    have hFL : F.Loopless := Graph.Loopless.anti hF.le
    have hEF_fin : Finite E(F) := hF.le.finite_edgeSet
    have hEF_setFin : E(F).Finite := Set.toFinite E(F)
    by_cases hAA : ∃ e ∈ E(F) \ E(T), ∃ x y, F.IsLink e x y ∧ x ∈ A ∧ y ∈ A
    · obtain ⟨e, ⟨heF, -⟩, x, y, hexy, hxA, hyA⟩ := hAA
      let F' : Graph α β := F.deleteEdges {e}
      have hF'_span : F' ≤s G :=
        ⟨Graph.deleteEdges_le.trans hF.le, by rw [Graph.vertexSet_deleteEdges, hF.vertexSet_eq]⟩
      have hF'_card : E(F').ncard < n := by
        have hsdiff := ncard_sdiff_singleton_add_one heF hEF_setFin
        rw [Graph.edgeSet_deleteEdges]; omega
      obtain ⟨H, hH_span, hHm, hH_deg⟩ := ih (E(F').ncard) hF'_card rfl hT hTm hF'_span
      have hVG_nt : V(G).Nontrivial :=
        ⟨x, hxA.1, y, hyA.1, (hexy.mono hF.le).ne⟩
      have hEH_fin : Finite E(H) := hH_span.le.finite_edgeSet
      refine ⟨H, hH_span, hHm, fun v hvG ↦ ?_⟩
      by_cases hev : F.Inc e v
      · have hvA : v ∈ A := by
          rcases hev.eq_or_eq_of_isLink hexy with rfl | rfl <;> assumption
        have hm_le_H : m ≤ H.degree v :=
          hHm.le_degree (hH_span.vertexSet_eq.symm ▸ hVG_nt) (hH_span.vertexSet_eq.symm ▸ hvG)
        have hF'_le_F : F'.degree v ≤ F.degree v :=
          (Graph.deleteEdges_le (G := F) (F := {e})).degree_mono v
        have h1 := (hH_deg v hvG).2
        have h2 := hvA.2
        exact ⟨by omega, by omega⟩
      · have hdeg_eq : F'.degree v = F.degree v := F.degree_deleteEdges_singleton_of_not_inc hev
        rw [← hdeg_eq]
        exact hH_deg v hvG
    by_cases hBB : ∃ e ∈ E(F) \ E(T), ∃ x y, F.IsLink e x y ∧ x ∈ B ∧ y ∈ B
    · obtain ⟨e, ⟨heF, heT⟩, x, y, hexy, hxB, hyB⟩ := hBB
      let G' : Graph α β := G.deleteEdges {e}
      let F' : Graph α β := F.deleteEdges {e}
      have hT_G' : T ≤s G' := by
        refine ⟨(Graph.Compatible.of_le_le hT.le Graph.deleteEdges_le).le_iff.mpr
          ⟨by rw [Graph.vertexSet_deleteEdges, hT.vertexSet_eq], ?_⟩,
          by rw [Graph.vertexSet_deleteEdges, hT.vertexSet_eq]⟩
        rw [Graph.edgeSet_deleteEdges]
        exact fun g hgT ↦ ⟨hT.le.edgeSet_mono hgT,
          fun hge ↦ heT (mem_singleton_iff.mp hge ▸ hgT)⟩
      have hF'_G' : F' ≤s G' :=
        ⟨Graph.deleteEdges_mono_left hF.le {e},
          by rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_deleteEdges, hF.vertexSet_eq]⟩
      have hF'_card : E(F').ncard < n := by
        have hsdiff := ncard_sdiff_singleton_add_one heF hEF_setFin
        rw [Graph.edgeSet_deleteEdges]; omega
      obtain ⟨H', hH'_G', hH'm, hH'_deg⟩ := ih (E(F').ncard) hF'_card rfl hT_G' hTm hF'_G'
      have hH'_G : H' ≤s G :=
        ⟨hH'_G'.le.trans Graph.deleteEdges_le,
          hH'_G'.vertexSet_eq.trans (Graph.vertexSet_deleteEdges G {e})⟩
      have he_not_H' : e ∉ E(H') := fun heH' ↦ (hH'_G'.le.edgeSet_mono heH').2 (mem_singleton e)
      let H : Graph α β := G.restrict (insert e E(H'))
      have hH'_le_H : H' ≤s H := by
        refine ⟨?_, by rw [hH'_G.vertexSet_eq, Graph.vertexSet_restrict]⟩
        rw [← hH'_G.restrict_edgeSet]
        exact G.restrict_mono_right (subset_insert e E(H'))
      refine ⟨H, G.restrict_isSpanningSubgraph _, hH'm.mono_spanning hH'_le_H, fun v hvG ↦ ?_⟩
      have hvG' : v ∈ V(G') := by rwa [Graph.vertexSet_deleteEdges]
      have hbounds' := hH'_deg v hvG'
      by_cases hev : F.Inc e v
      · have hevG : G.Inc e v := hev.mono hF.le
        have hvB : v ∈ B := by
          rcases hev.eq_or_eq_of_isLink hexy with rfl | rfl <;> assumption
        have hmv : m < F.degree v := not_le.mp fun hle ↦ hvB.2 ⟨hvG, hle⟩
        have hH_inc : H.degree v = H'.degree v + 1 := by
          rw [G.degree_restrict_insert_of_inc he_not_H' hevG, hH'_G.restrict_edgeSet]
        have hF'_inc : F'.degree v + 1 = F.degree v := F.degree_deleteEdges_singleton_of_inc hev
        omega
      · have hevG : ¬ G.Inc e v := fun hG ↦ hev ((hF.le.inc_congr heF).mpr hG)
        have hH_ninc : H.degree v = H'.degree v := by
          rw [G.degree_restrict_insert_of_not_inc hevG, hH'_G.restrict_edgeSet]
        have hF'_ninc : F'.degree v = F.degree v := F.degree_deleteEdges_singleton_of_not_inc hev
        rw [hH_ninc, ← hF'_ninc]
        exact hbounds'
    -- Base/bipartite case: `F.deleteEdges E(T)` has bipartition `(A, B)`
    have hbip : (F.deleteEdges E(T)).IsBipartiteWith A B := by
      refine (Graph.isBipartiteWith_def _ A B).mpr ⟨disjoint_sdiff_right, ?_, fun e x y he ↦ ?_⟩
      · rw [Graph.vertexSet_deleteEdges, hF.vertexSet_eq]
        exact fun v hv ↦ by_cases (fun hvA : v ∈ A ↦ Or.inl hvA) (fun hvA ↦ Or.inr ⟨hv, hvA⟩)
      · rw [Graph.deleteEdges_isLink] at he
        have hxG : x ∈ V(G) := hF.vertexSet_eq ▸ he.1.left_mem
        have hyG : y ∈ V(G) := hF.vertexSet_eq ▸ he.1.right_mem
        have he_sdiff : e ∈ E(F) \ E(T) := ⟨he.1.edge_mem, he.2⟩
        by_cases hxA : x ∈ A
        · refine Or.inl ⟨hxA, hyG, fun hyA ↦ hAA ⟨e, he_sdiff, x, y, he.1, hxA, hyA⟩⟩
        · refine Or.inr ⟨⟨hxG, hxA⟩, by_contra fun hyA ↦
            hBB ⟨e, he_sdiff, x, y, he.1, ⟨hxG, hxA⟩, ⟨hyG, hyA⟩⟩⟩
    obtain ⟨H, hH_span, hHm, -, hH_deg⟩ :=
      exists_isTreeConnected_factor_of_bipartite_deleteEdges hF hT hTm ⟨B, hbip⟩
        Graph.IsSpanningSubgraph.rfl fun v _ hmv ↦ by
          have hsum := (Graph.Compatible.of_le_le hF.le hT.le).degree_deleteEdges_add_degree_inf v
          omega
    exact ⟨H, hH_span, hHm, hH_deg⟩

/-- If `T` is an $m$-tree-connected factor and `F` is any factor of a finite loopless multigraph
`G`, then `G` contains an $m$-tree-connected factor `H` satisfying
`F.degree v ≤ H.degree v ≤ T.degree v + (F.degree v - m)` at every vertex `v ∈ V(G)`. -/
theorem exists_isTreeConnected_factor_degree_bounds {G T F : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] {m : ℕ} (hT : T ≤s G) (hTm : T.IsTreeConnected m)
    (hF : F ≤s G) :
    ∃ H : Graph α β, H ≤s G ∧ H.IsTreeConnected m ∧
      ∀ v ∈ V(G), F.degree v ≤ H.degree v ∧ H.degree v ≤ T.degree v + (F.degree v - m) :=
  exists_isTreeConnected_factor_degree_bounds_aux E(F).ncard rfl hT hTm hF

end TreeConnectedFactorBounds

/-! ### $m$-Tree-Connected $(g, f + f' - m)$-Factors and Hamiltonian Consequences -/

section GFFactorsAndHamiltonian

variable {α : Type u} {β : Type v}

/-- If a finite loopless multigraph `G` contains a $(g, f)$-factor and an $m$-tree-connected
$(m, f')$-factor, and `m ≤ f v` for every `v : V(G)`, then `G` contains an $m$-tree-connected
$(g, f + f' - m)$-factor. -/
theorem exists_isTreeConnected_isGFFactor {G : Graph α β}
    [G.Loopless] [Finite V(G)] [Finite E(G)] {m : ℕ} {g f f' : V(G) → ℕ}
    (hF : G.HasGFFactor g f)
    (hT : ∃ T : Graph α β, T.IsTreeConnected m ∧ G.IsGFFactor (fun _ ↦ m) f' T)
    (hf : ∀ v : V(G), m ≤ f v) :
    ∃ H : Graph α β, H.IsTreeConnected m ∧ G.IsGFFactor g (fun v ↦ f v + f' v - m) H := by
  obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
  obtain ⟨T, hTm, hT_fac⟩ := hT
  obtain ⟨H, hH_span, hHm, hH_deg⟩ :=
    exists_isTreeConnected_factor_degree_bounds hT_fac.isSpanningSubgraph hTm
      hF_fac.isSpanningSubgraph
  refine ⟨H, hHm, Graph.isGFFactor_iff_degree.mpr ⟨hH_span, fun v ↦ ?_⟩⟩
  have hgle := hF_fac.degree_ge v
  have hfle := hF_fac.degree_le v
  have hTle := hT_fac.degree_le v
  have hmf := hf v
  obtain ⟨hFH, hHT⟩ := hH_deg v.1 v.2
  exact ⟨by omega, by omega⟩

/-- On any finite-edge loopless multigraph `G`, the existence of an $m$-tree-connected degree-
interpolating factor `H` (`F.degree v ≤ H.degree v ≤ T.degree v + (F.degree v - m)`) for all
factors `T, F` of `G` is logically equivalent to the existence of an $m$-tree-connected
$(g, f + f' - m)$-factor for all degree functions `g, f, f'` with `m ≤ f` on `V(G)`. -/
theorem forall_isTreeConnected_factor_degree_bounds_iff_hasGFFactor {G : Graph α β}
    [G.Loopless] [Finite E(G)] (m : ℕ) :
    (∀ T F : Graph α β, T ≤s G → T.IsTreeConnected m → F ≤s G →
      ∃ H : Graph α β, H ≤s G ∧ H.IsTreeConnected m ∧
        ∀ v ∈ V(G), F.degree v ≤ H.degree v ∧ H.degree v ≤ T.degree v + (F.degree v - m)) ↔
      (∀ g f f' : V(G) → ℕ, G.HasGFFactor g f →
        (∃ T : Graph α β, T.IsTreeConnected m ∧ G.IsGFFactor (fun _ ↦ m) f' T) →
        (∀ v : V(G), m ≤ f v) →
        ∃ H : Graph α β, H.IsTreeConnected m ∧ G.IsGFFactor g (fun v ↦ f v + f' v - m) H) := by
  constructor
  · intro hdeg g f f' hF hT hf
    obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
    obtain ⟨T, hTm, hT_fac⟩ := hT
    obtain ⟨H, hH_span, hHm, hH_deg⟩ :=
      hdeg T F hT_fac.isSpanningSubgraph hTm hF_fac.isSpanningSubgraph
    refine ⟨H, hHm, Graph.isGFFactor_iff_degree.mpr ⟨hH_span, fun v ↦ ?_⟩⟩
    have hgle := hF_fac.degree_ge v
    have hfle := hF_fac.degree_le v
    have hTle := hT_fac.degree_le v
    have hmf := hf v
    obtain ⟨hFH, hHT⟩ := hH_deg v.1 v.2
    exact ⟨by omega, by omega⟩
  · intro hgf T F hT hTm hF
    by_cases hnt : V(G).Nontrivial
    · have hET_fin : Finite E(T) := hT.le.finite_edgeSet
      have hF_fac : G.HasGFFactor (fun v : V(G) ↦ F.degree v.1)
          (fun v : V(G) ↦ max m (F.degree v.1)) :=
        Graph.hasGFFactor_iff.mpr
          ⟨F, Graph.isGFFactor_iff_degree.mpr ⟨hF, fun v ↦ ⟨le_rfl, le_max_right _ _⟩⟩⟩
      have hT_fac : G.IsGFFactor (fun _ ↦ m) (fun v : V(G) ↦ T.degree v.1) T :=
        Graph.isGFFactor_iff_degree.mpr ⟨hT, fun v ↦
          ⟨hTm.le_degree (hT.vertexSet_eq.symm ▸ hnt) (hT.vertexSet_eq.symm ▸ v.2), le_rfl⟩⟩
      obtain ⟨H, hHm, hH_fac⟩ := hgf (fun v ↦ F.degree v.1) (fun v ↦ max m (F.degree v.1))
        (fun v ↦ T.degree v.1) hF_fac ⟨T, hTm, hT_fac⟩ (fun v ↦ le_max_left m (F.degree v.1))
      refine ⟨H, hH_fac.isSpanningSubgraph, hHm, fun v hvG ↦ ?_⟩
      have hge := hH_fac.degree_ge ⟨v, hvG⟩
      have hle := hH_fac.degree_le ⟨v, hvG⟩
      have hmax : max m (F.degree v) + T.degree v - m = T.degree v + (F.degree v - m) := by omega
      exact ⟨hge, hle.trans_eq hmax⟩
    · have hsub : V(G).Subsingleton := Set.not_nontrivial_iff.mp hnt
      have hF_deg : ∀ v, F.degree v = 0 := fun v ↦ by
        have hFL : F.Loopless := Graph.Loopless.anti hF.le
        rw [F.degree_eq_ncard_incidenceSet v]
        suffices h : F.incidenceSet v = ∅ by rw [h, ncard_empty]
        ext e
        simp only [Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
        rintro ⟨w, hevw⟩
        have hvw : v = w :=
          hsub (hF.vertexSet_eq ▸ hevw.left_mem) (hF.vertexSet_eq ▸ hevw.right_mem)
        exact hFL.not_isLoopAt e v (hvw ▸ hevw)
      refine ⟨T, hT, hTm, fun v _ ↦ ?_⟩
      rw [hF_deg v]
      exact ⟨Nat.zero_le _, by omega⟩

/-- If a finite-edge loopless multigraph `G` contains a $(g, f)$-factor with `2 ≤ f v` on `V(G)`
and two edge-disjoint Hamiltonian paths `p₁` and `p₂`, then `G` contains a $2$-tree-connected
(and hence $2$-edge-connected) $(g, f + 2)$-factor. -/
theorem exists_isTreeConnected_two_of_disjoint_isHamiltonianPath {G : Graph α β}
    [G.Loopless] [Finite E(G)] {g f : V(G) → ℕ} {u₁ v₁ u₂ v₂ : α} {p₁ : G.Walk u₁ v₁}
    {p₂ : G.Walk u₂ v₂} (hF : G.HasGFFactor g f) (hf : ∀ v : V(G), 2 ≤ f v)
    (hp₁ : p₁.IsHamiltonianPath) (hp₂ : p₂.IsHamiltonianPath)
    (hdisj : Disjoint {e : β | e ∈ p₁.edges} {e : β | e ∈ p₂.edges}) :
    ∃ H : Graph α β, H.IsTreeConnected 2 ∧ H.IsEdgeConnected 2 ∧
      G.IsGFFactor g (fun v ↦ f v + 2) H := by
  have hVG_fin : Finite V(G) := hp₁.finite_vertexSet.to_subtype
  obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
  let E₁ : Set β := {e : β | e ∈ p₁.edges}
  let E₂ : Set β := {e : β | e ∈ p₂.edges}
  let T : Graph α β := G.restrict (E₁ ∪ E₂)
  have hE₁_sub : E₁ ⊆ E(G) := fun _ he ↦ p₁.edges_subset_edgeSet he
  have hE₂_sub : E₂ ⊆ E(G) := fun _ he ↦ p₂.edges_subset_edgeSet he
  have hET : E(T) = E₁ ∪ E₂ := by
    rw [Graph.edgeSet_restrict, inter_eq_right.mpr (union_subset hE₁_sub hE₂_sub)]
  have hT_span : T ≤s G := G.restrict_isSpanningSubgraph (E₁ ∪ E₂)
  have hTm : T.IsTreeConnected 2 := by
    let Ts : Fin 2 → Set β := fun i ↦ if i = 0 then E₁ else E₂
    refine (Graph.isTreeConnected_def T 2).mpr ⟨Ts, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [Ts]
      split_ifs with hi
      · refine ⟨hET ▸ subset_union_left, ?_⟩
        rw [← hT_span.restrict_eq_of_subset (hET ▸ subset_union_left)]
        exact (Graph.isSpanningTree_def _ _).mpr
          ⟨⟨G.restrict_mono_right subset_union_left, by simp [T]⟩,
            hp₁.isSpanningTree_restrict.isTree⟩
      · refine ⟨hET ▸ subset_union_right, ?_⟩
        rw [← hT_span.restrict_eq_of_subset (hET ▸ subset_union_right)]
        exact (Graph.isSpanningTree_def _ _).mpr
          ⟨⟨G.restrict_mono_right subset_union_right, by simp [T]⟩,
            hp₂.isSpanningTree_restrict.isTree⟩
    · dsimp only [Ts, onFun]
      split_ifs with hi hj hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hij (by omega : i = j)).elim
  have hT_deg : ∀ v : V(G), T.degree v.1 ≤ 4 := by
    intro v
    have hcomp := G.restrict_union E₁ E₂
    have hle_sum : T.degree v.1 ≤ (G.restrict E₁).degree v.1 + (G.restrict E₂).degree v.1 := by
      rw [show T = G.restrict (E₁ ∪ E₂) from rfl, hcomp]
      exact (Graph.Compatible.of_le_le (Graph.restrict_le (G := G) (E₀ := E₁))
        (Graph.restrict_le (G := G) (E₀ := E₂))).degree_union_le_add v.1
    have h₁ : (G.restrict E₁).degree v.1 ≤ 2 := hp₁.degree_restrict_le_two v
    have h₂ : (G.restrict E₂).degree v.1 ≤ 2 := hp₂.degree_restrict_le_two v
    omega
  obtain ⟨H, hH_span, hHm, hH_deg⟩ :=
    exists_isTreeConnected_factor_degree_bounds hT_span hTm hF_fac.isSpanningSubgraph
  refine ⟨H, hHm, hHm.isEdgeConnected, Graph.isGFFactor_iff_degree.mpr ⟨hH_span, fun v ↦ ?_⟩⟩
  have hgle := hF_fac.degree_ge v
  have hfle := hF_fac.degree_le v
  have hTd := hT_deg v
  have h2f := hf v
  obtain ⟨hFH, hHT⟩ := hH_deg v.1 v.2
  exact ⟨by omega, by omega⟩

/-- If a finite-edge loopless multigraph `G` contains a $(g, f)$-factor with `2 ≤ g v` on `V(G)`
and two edge-disjoint Hamiltonian paths `p₁` and `p₂`, then `G` contains a $2$-tree-connected
(and hence $2$-edge-connected) $(g, f + 2)$-factor. -/
theorem exists_isTreeConnected_two_of_two_le_of_disjoint_isHamiltonianPath {G : Graph α β}
    [G.Loopless] [Finite E(G)] {g f : V(G) → ℕ} {u₁ v₁ u₂ v₂ : α} {p₁ : G.Walk u₁ v₁}
    {p₂ : G.Walk u₂ v₂} (hF : G.HasGFFactor g f) (hg : ∀ v : V(G), 2 ≤ g v)
    (hp₁ : p₁.IsHamiltonianPath) (hp₂ : p₂.IsHamiltonianPath)
    (hdisj : Disjoint {e : β | e ∈ p₁.edges} {e : β | e ∈ p₂.edges}) :
    ∃ H : Graph α β, H.IsTreeConnected 2 ∧ H.IsEdgeConnected 2 ∧
      G.IsGFFactor g (fun v ↦ f v + 2) H := by
  obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
  exact exists_isTreeConnected_two_of_disjoint_isHamiltonianPath hF (fun v ↦ by
    have := hg v
    have := hF_fac.le_bounds v
    omega) hp₁ hp₂ hdisj

/-- Intended-domain $m = 2$ non-vacuity witness on $K_4$ (`Fin 4`): $K_4$ is a simple loopless
nontrivial finite multigraph admitting two edge-disjoint Hamiltonian paths `0 - 1 - 2 - 3` and
`1 - 3 - 0 - 2`, a $2$-regular $(2, 2)$-factor (the $4$-cycle `0 - 1 - 2 - 3 - 0`), and a
$2$-tree-connected $(2, 3)$-factor ($K_4$ itself), hence jointly satisfying all hypotheses of the
$m = 2$ tree-connected factor theorems and producing a $2$-tree-connected $(2, 3)$-factor. -/
theorem exists_isTreeConnected_two_factor_completeGraph_four :
    ∃ (G F T : Graph (Fin 4) (Sym2 (Fin 4))) (p₁ : G.Walk 0 3) (p₂ : G.Walk 1 2),
      V(G).Finite ∧ E(G).Finite ∧ G.Simple ∧ V(G).Nontrivial ∧
        p₁.IsHamiltonianPath ∧ p₂.IsHamiltonianPath ∧
        Disjoint {e | e ∈ p₁.edges} {e | e ∈ p₂.edges} ∧
        G.IsGFFactor (fun _ ↦ 2) (fun _ ↦ 2) F ∧
        T.IsTreeConnected 2 ∧ G.IsGFFactor (fun _ ↦ 2) (fun _ ↦ 3) T ∧
        ∃ H : Graph (Fin 4) (Sym2 (Fin 4)),
          H.IsTreeConnected 2 ∧ H.IsEdgeConnected 2 ∧
            G.IsGFFactor (fun _ ↦ 2) (fun _ ↦ 3) H := by
  let G : Graph (Fin 4) (Sym2 (Fin 4)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  have hVG_fin : Finite V(G) := Set.toFinite V(G) |>.to_subtype
  have hEG_fin : Finite E(G) := Set.toFinite E(G) |>.to_subtype
  have hG_link : ∀ {u v : Fin 4}, u ≠ v → G.IsLink s(u, v) u v := fun huv ↦ by
    simp [G, huv]
  let p₁ : G.Walk 0 3 :=
    Graph.Walk.cons s(0, 1) (hG_link (by decide))
      (Graph.Walk.cons s(1, 2) (hG_link (by decide))
        (Graph.Walk.cons s(2, 3) (hG_link (by decide)) Graph.Walk.nil))
  let p₂ : G.Walk 1 2 :=
    Graph.Walk.cons s(1, 3) (hG_link (by decide))
      (Graph.Walk.cons s(3, 0) (hG_link (by decide))
        (Graph.Walk.cons s(0, 2) (hG_link (by decide)) Graph.Walk.nil))
  have hp₁ : p₁.IsHamiltonianPath := by
    rw [Graph.Walk.isHamiltonianPath_def]
    refine ⟨by rw [Graph.Walk.isPath_def]; simp [p₁], ?_⟩
    ext w
    simp only [Graph.Walk.mem_vertexSet_iff, p₁, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    change _ ↔ w ∈ (Set.univ : Set (Fin 4))
    fin_cases w <;> decide
  have hp₂ : p₂.IsHamiltonianPath := by
    rw [Graph.Walk.isHamiltonianPath_def]
    refine ⟨by rw [Graph.Walk.isPath_def]; simp [p₂], ?_⟩
    ext w
    simp only [Graph.Walk.mem_vertexSet_iff, p₂, Graph.Walk.support_cons,
      Graph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    change _ ↔ w ∈ (Set.univ : Set (Fin 4))
    fin_cases w <;> decide
  have hdisj : Disjoint {e : Sym2 (Fin 4) | e ∈ p₁.edges} {e : Sym2 (Fin 4) | e ∈ p₂.edges} := by
    refine disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [p₁, p₂, Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, mem_ofPred_eq] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> simp at he₂
  let F : Graph (Fin 4) (Sym2 (Fin 4)) := G.restrict {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  have hF_fac : G.IsGFFactor (fun _ ↦ 2) (fun _ ↦ 2) F := by
    refine Graph.isGFFactor_iff_degree.mpr ⟨G.restrict_isSpanningSubgraph _, fun v ↦ ?_⟩
    have hinc : G.incidenceSet v.1 ∩ {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} =
        if v.1 = 0 then {s(0, 1), s(3, 0)}
        else if v.1 = 1 then {s(0, 1), s(1, 2)}
        else if v.1 = 2 then {s(1, 2), s(2, 3)}
        else {s(2, 3), s(3, 0)} := by
      ext e
      simp only [mem_inter_iff, Graph.mem_incidenceSet, Graph.Inc, G, Graph.ofSimpleGraph_isLink]
      rcases v with ⟨v, _⟩
      fin_cases v <;> (
        induction e using Sym2.ind with | _ a b =>
        fin_cases a <;> fin_cases b <;> simp)
    have hd : F.degree v.1 = 2 := by
      rw [G.degree_restrict _ v.1, hinc]
      rcases v with ⟨v, _⟩
      fin_cases v <;> simp
    omega
  have hGm : G.IsTreeConnected 2 := by
    let Ts : Fin 2 → Set (Sym2 (Fin 4)) :=
      fun i ↦ if i = 0 then {e | e ∈ p₁.edges} else {e | e ∈ p₂.edges}
    refine (Graph.isTreeConnected_def G 2).mpr ⟨Ts, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [Ts]
      split_ifs
      · exact ⟨fun _ he ↦ p₁.edges_subset_edgeSet he, hp₁.isSpanningTree_restrict⟩
      · exact ⟨fun _ he ↦ p₂.edges_subset_edgeSet he, hp₂.isSpanningTree_restrict⟩
    · dsimp only [Ts, onFun]
      split_ifs with hi hj hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hij (by omega : i = j)).elim
  have hG_fac : G.IsGFFactor (fun _ ↦ 2) (fun _ ↦ 3) G := by
    refine Graph.isGFFactor_iff_degree.mpr ⟨Graph.IsSpanningSubgraph.rfl, fun v ↦ ?_⟩
    have hlb : 2 ≤ G.degree v.1 :=
      hGm.le_degree ⟨0, by simp [G], 1, by simp [G], by decide⟩ v.2
    have hsub : G.incidenceSet v.1 ⊆
        (if v.1 = 0 then {s(0, 1), s(0, 2), s(0, 3)}
         else if v.1 = 1 then {s(1, 0), s(1, 2), s(1, 3)}
         else if v.1 = 2 then {s(2, 0), s(2, 1), s(2, 3)}
         else {s(3, 0), s(3, 1), s(3, 2)}) := by
      intro e he
      obtain ⟨w, hew⟩ := he
      rw [Graph.ofSimpleGraph_isLink] at hew
      rcases hew with ⟨rfl, hw⟩
      rcases v with ⟨v, _⟩
      fin_cases v <;> fin_cases w <;> simp at hw ⊢
    have hub : G.degree v.1 ≤ 3 := by
      rw [G.degree_eq_ncard_incidenceSet v.1]
      refine (ncard_le_ncard hsub ?_).trans ?_
      · rcases v with ⟨v, _⟩
        fin_cases v <;> simp
      · rcases v with ⟨v, _⟩
        fin_cases v <;> simp [ncard_insert_of_notMem]
    exact ⟨hlb, hub⟩
  obtain ⟨H, hHm, hH_fac⟩ := exists_isTreeConnected_isGFFactor
    (Graph.hasGFFactor_iff.mpr ⟨F, hF_fac⟩) ⟨G, hGm, hG_fac⟩ (fun _ ↦ le_rfl)
  refine ⟨G, F, G, p₁, p₂, Set.toFinite V(G), Set.toFinite E(G), inferInstance,
    ⟨0, by simp [G], 1, by simp [G], by decide⟩,
    hp₁, hp₂, hdisj, hF_fac, hGm, hG_fac, H, hHm, hHm.isEdgeConnected, hH_fac⟩

end GFFactorsAndHamiltonian

end Papers.arxiv_2205_06717
