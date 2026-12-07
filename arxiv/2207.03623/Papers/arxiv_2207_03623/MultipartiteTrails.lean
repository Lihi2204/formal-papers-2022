module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.MatchingCriteria

/-!
# Complete Multipartite Transition Graphs and Closed Euler Dynamic $H$-Trails

This module formalizes under standard Lean axioms the connectivity-based merging lemma for closed
dynamic `H`-trails when every vertex transition graph `G_u` is complete `k_u`-partite (`k_u ≥ 2`),
together with the matching characterization of closed Euler dynamic `H`-trails on connected
multigraphs with complete multipartite transition graphs.

## Main declarations

* `merge_closedDynamicHTrails_of_completeKPartite`: merging an edge partition of non-single-block
  closed dynamic `H`-trails into a single condition-(a) closed Euler dynamic `H`-trail (preserving
  single-edge blocks when present).
* `hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite`: matching criterion for closed
  Euler dynamic `H`-trails on connected loopless multigraphs whose vertex transition graphs are
  complete `k_u`-partite (`k_u ≥ 2`).

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v2`), Section 3:

*  (lines 695–736): `merge_closedDynamicHTrails_of_completeKPartite`,
  `hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite`.

## Formalization Notes

In Section 3 (, `main.tex` lines 695--697, `arXiv:2207.03623v2`), the hypothesis
`k_u ∈ ℕ \ {1}` permits `k_u = 0` when `0 ∈ ℕ` (despite "positive integer" in Section 2 line
105). On connected `K₁` (`k1Graph` in `Counterexamples.lean`,
`k1Graph_zeroPartite_matching_without_trail`), `G_0` is empty `0`-partite and `M = ⊥` satisfies
the matching condition vacuously, yet no closed Euler dynamic `H`-trail exists. Requiring `2 ≤ k_u`
restores the characterization (`hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite`).
-/

public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph Sym2

variable {α β γ δ : Type*}

/-! ### Merging Closed Dynamic `H`-Trails under Complete `k`-Partite Transitions -/

section MergeTrails

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

private theorem exists_block_edge_of_mem_edges {U : DynamicHWalk G H c} {e : β}
    (he : e ∈ U.edges) :
    ∃ (r : ℕ) (hr : r < U.blocks.length) (s : ℕ) (hs : s < U.blocks[r].edges.length),
      U.blocks[r].edges[s] = e := by
  rw [DynamicHWalk.edges_def, List.mem_flatMap] at he
  obtain ⟨b, hb, heb⟩ := he
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨s, hs, hse⟩ := List.getElem_of_mem heb
  exact ⟨r, hr, s, hs, hse⟩

private theorem mem_blocks_fst_iff_exists_mem_edges_inc (U : DynamicHWalk G H c)
    (hfst : U.fst = U.snd) (x : α) :
    (∃ b ∈ U.blocks, b.fst = x) ↔ ∃ e ∈ U.edges, G.Inc e x := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b.headEdge, ?_, b.headEdge_isLink.inc_left⟩
    rw [DynamicHWalk.edges_def, List.mem_flatMap]; exact ⟨b, hb, b.headEdge_mem_edges⟩
  · rintro ⟨e, he, hinc⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := exists_block_edge_of_mem_edges he
    let b := U.blocks[r]
    rcases hinc.eq_or_eq_of_isLink (b.isLink_mem _ (List.getElem_mem hs)) with rfl | rfl
    · exact ⟨b, List.getElem_mem hr, rfl⟩
    · by_cases hlast : r + 1 < U.blocks.length
      · exact ⟨U.blocks[r + 1], List.getElem_mem hlast,
          (List.isChain_iff_getElem.mp U.chain_adj r hlast).1.symm⟩
      · have hrl : b = U.lastBlock := by
          have hr_eq : r = U.blocks.length - 1 := by omega
          rw [DynamicHWalk.lastBlock_def, List.getLast_eq_getElem]; subst hr_eq; rfl
        refine ⟨U.headBlock, U.headBlock_def.symm ▸ List.head_mem U.blocks_ne_nil, ?_⟩
        rw [← DynamicHWalk.fst_def, hfst, DynamicHWalk.snd_def, ← hrl]

private theorem firstEdge_ne_lastEdge_of_isClosed (Q : DynamicHWalk G H c)
    (hQ_tr : Q.IsTrail) (hQ_cl : Q.IsClosed) : Q.lastEdge ≠ Q.firstEdge := by
  intro heq
  rw [Q.firstEdge_eq_head_edges, Q.lastEdge_eq_getLast_edges,
    List.head_eq_getElem_zero, List.getLast_eq_getElem] at heq
  have h2 : 2 ≤ Q.edges.length := ((DynamicHWalk.isClosed_def Q).mp hQ_cl).1
  have hinj := List.nodup_iff_injective_getElem.mp ((DynamicHWalk.isTrail_def Q).mp hQ_tr)
  have hidx := congrArg Fin.val (hinj (a₁ := ⟨Q.edges.length - 1, by omega⟩)
    (a₂ := ⟨0, by omega⟩) heq)
  dsimp at hidx; omega

private theorem merge_two_conditionA (Q R : DynamicHWalk G H c)
    (hQ_tr : Q.IsTrail) (hQ_cl : Q.IsClosed) (hQ_fst : Q.fst = Q.snd)
    (hQ_adj : ∀ (h₁ : Q.lastEdge ∈ E(G)) (h₂ : Q.firstEdge ∈ E(G)),
      H.Adj (c ⟨Q.lastEdge, h₁⟩).1 (c ⟨Q.firstEdge, h₂⟩).1)
    (hR_tr : R.IsTrail) (hR_cl : R.IsClosed) (hR_fst : R.fst = R.snd)
    (hR_adj : ∀ (h₁ : R.lastEdge ∈ E(G)) (h₂ : R.firstEdge ∈ E(G)),
      H.Adj (c ⟨R.lastEdge, h₁⟩).1 (c ⟨R.firstEdge, h₂⟩).1)
    (hdisj : List.Disjoint Q.edges R.edges)
    (x₀ : α) (hxQ : ∃ b ∈ Q.blocks, b.fst = x₀) (hxR : ∃ b ∈ R.blocks, b.fst = x₀)
    (hkp : ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c x₀) k) :
    ∃ U : DynamicHWalk G H c, U.IsTrail ∧ U.IsClosed ∧ U.fst = U.snd ∧
      (∀ (h₁ : U.lastEdge ∈ E(G)) (h₂ : U.firstEdge ∈ E(G)),
        H.Adj (c ⟨U.lastEdge, h₁⟩).1 (c ⟨U.firstEdge, h₂⟩).1) ∧
      (∀ e : β, e ∈ U.edges ↔ e ∈ Q.edges ∨ e ∈ R.edges) ∧
      ((∀ b ∈ Q.blocks, b.edges.length = 1) → (∀ b ∈ R.blocks, b.edges.length = 1) →
        ∀ b ∈ U.blocks, b.edges.length = 1) := by
  classical
  let Q' : DynamicHWalk G H c := Q.rotateConditionA hQ_fst hQ_adj x₀ hxQ
  let R' : DynamicHWalk G H c := R.rotateConditionA hR_fst hR_adj x₀ hxR
  have hQ'_perm : Q'.edges.Perm Q.edges := Q.rotateConditionA_edges_perm hQ_fst hQ_adj x₀ hxQ
  have hR'_perm : R'.edges.Perm R.edges := R.rotateConditionA_edges_perm hR_fst hR_adj x₀ hxR
  have hQ'_tr : Q'.IsTrail := (Q.rotateConditionA_isTrail_iff hQ_fst hQ_adj x₀ hxQ).mpr hQ_tr
  have hR'_tr : R'.IsTrail := (R.rotateConditionA_isTrail_iff hR_fst hR_adj x₀ hxR).mpr hR_tr
  have hQ'_cl : Q'.IsClosed := Q.rotateConditionA_isClosed hQ_fst hQ_adj x₀ hxQ
    ((DynamicHWalk.isClosed_def Q).mp hQ_cl).1
  have hR'_cl : R'.IsClosed := R.rotateConditionA_isClosed hR_fst hR_adj x₀ hxR
    ((DynamicHWalk.isClosed_def R).mp hR_cl).1
  have hQ'_fst : Q'.fst = x₀ := Q.rotateConditionA_fst hQ_fst hQ_adj x₀ hxQ
  have hQ'_snd : Q'.snd = x₀ := Q.rotateConditionA_snd hQ_fst hQ_adj x₀ hxQ
  have hR'_fst : R'.fst = x₀ := R.rotateConditionA_fst hR_fst hR_adj x₀ hxR
  have hR'_snd : R'.snd = x₀ := R.rotateConditionA_snd hR_fst hR_adj x₀ hxR
  have hQ'_adj := Q.rotateConditionA_hadj hQ_fst hQ_adj x₀ hxQ
  have hR'_adj := R.rotateConditionA_hadj hR_fst hR_adj x₀ hxR
  have hdisj' : List.Disjoint Q'.edges R'.edges := fun _ he1 he2 ↦
    hdisj (hQ'_perm.mem_iff.mp he1) (hR'_perm.mem_iff.mp he2)
  let e₁ : G.incidenceSet x₀ := ⟨Q'.firstEdge, hQ'_fst ▸ Q'.headBlock.headEdge_isLink.inc_left⟩
  let eₘ : G.incidenceSet x₀ := ⟨Q'.lastEdge, hQ'_snd ▸ Q'.lastBlock.lastEdge_isLink.inc_right⟩
  let f₁ : G.incidenceSet x₀ := ⟨R'.firstEdge, hR'_fst ▸ R'.headBlock.headEdge_isLink.inc_left⟩
  let fₙ : G.incidenceSet x₀ := ⟨R'.lastEdge, hR'_snd ▸ R'.lastBlock.lastEdge_isLink.inc_right⟩
  have h_em_e1_ne : eₘ ≠ e₁ := fun h ↦
    firstEdge_ne_lastEdge_of_isClosed Q' hQ'_tr hQ'_cl (congrArg Subtype.val h)
  have h_fn_f1_ne : fₙ ≠ f₁ := fun h ↦
    firstEdge_ne_lastEdge_of_isClosed R' hR'_tr hR'_cl (congrArg Subtype.val h)
  obtain ⟨ku, _, part, hpart⟩ := hkp
  obtain ⟨i_e1, hi_e1⟩ := hpart.exists_mem e₁
  obtain ⟨i_em, hi_em⟩ := hpart.exists_mem eₘ
  obtain ⟨i_f1, hi_f1⟩ := hpart.exists_mem f₁
  obtain ⟨i_fn, hi_fn⟩ := hpart.exists_mem fₙ
  have h_em_e1_part : i_em ≠ i_e1 := (hpart.adj_iff_ne hi_em hi_e1).mp
    ((transitionGraph_adj G H c x₀ eₘ e₁).mpr ⟨h_em_e1_ne, hQ'_adj _ _⟩)
  have h_fn_f1_part : i_fn ≠ i_f1 := (hpart.adj_iff_ne hi_fn hi_f1).mp
    ((transitionGraph_adj G H c x₀ fₙ f₁).mpr ⟨h_fn_f1_ne, hR'_adj _ _⟩)
  by_cases hcase : i_e1 = i_f1 ∨ i_em = i_fn
  · have h_em_f1_part : i_em ≠ i_f1 :=
      hcase.elim (fun h ↦ h ▸ h_em_e1_part) (fun h ↦ h ▸ h_fn_f1_part)
    have h_fn_e1_part : i_fn ≠ i_e1 :=
      hcase.elim (fun h ↦ h ▸ h_fn_f1_part) (fun h ↦ h ▸ h_em_e1_part)
    have h_em_f1_adj : ∀ (h₁ : Q'.lastEdge ∈ E(G)) (h₂ : R'.firstEdge ∈ E(G)),
        H.Adj (c ⟨Q'.lastEdge, h₁⟩).1 (c ⟨R'.firstEdge, h₂⟩).1 := fun _ _ ↦
      ((transitionGraph_adj G H c x₀ eₘ f₁).mp ((hpart.adj_iff_ne hi_em hi_f1).mpr h_em_f1_part)).2
    have h_fn_e1_adj : ∀ (h₁ : R'.lastEdge ∈ E(G)) (h₂ : Q'.firstEdge ∈ E(G)),
        H.Adj (c ⟨R'.lastEdge, h₁⟩).1 (c ⟨Q'.firstEdge, h₂⟩).1 := fun _ _ ↦
      ((transitionGraph_adj G H c x₀ fₙ e₁).mp ((hpart.adj_iff_ne hi_fn hi_e1).mpr h_fn_e1_part)).2
    let U := Q'.append R' (hQ'_snd.trans hR'_fst.symm) h_em_f1_adj
    refine ⟨U, (DynamicHWalk.isTrail_append _ _).mpr ⟨hQ'_tr, hR'_tr, hdisj'⟩,
      DynamicHWalk.isClosed_append _ _ (hQ'_fst.trans hQ'_snd.symm)
        (hR'_fst.trans hR'_snd.symm) h_fn_e1_adj,
      by simp [U, hQ'_fst, hR'_snd], fun h₁ h₂ ↦ ?_, fun e ↦ ?_, fun hQb hRb ↦ ?_⟩
    · simp only [U, DynamicHWalk.append_lastEdge, DynamicHWalk.append_firstEdge] at h₁ h₂ ⊢
      exact h_fn_e1_adj h₁ h₂
    · simp only [U, DynamicHWalk.edges_append, List.mem_append, hQ'_perm.mem_iff, hR'_perm.mem_iff]
    · exact DynamicHWalk.append_blocks_length_one _ _
        (Q.rotateConditionA_blocks_length_one hQ_fst hQ_adj x₀ hxQ hQb)
        (R.rotateConditionA_blocks_length_one hR_fst hR_adj x₀ hxR hRb)
  · push Not at hcase
    have h_em_fn_adj : ∀ (h₁ : Q'.lastEdge ∈ E(G)) (h₂ : R'.reverse.firstEdge ∈ E(G)),
        H.Adj (c ⟨Q'.lastEdge, h₁⟩).1 (c ⟨R'.reverse.firstEdge, h₂⟩).1 := fun _ h₂ ↦ by
      simp only [DynamicHWalk.reverse_firstEdge] at h₂ ⊢
      exact ((transitionGraph_adj G H c x₀ eₘ fₙ).mp
        ((hpart.adj_iff_ne hi_em hi_fn).mpr hcase.2)).2
    have h_f1_e1_adj : ∀ (h₁ : R'.reverse.lastEdge ∈ E(G)) (h₂ : Q'.firstEdge ∈ E(G)),
        H.Adj (c ⟨R'.reverse.lastEdge, h₁⟩).1 (c ⟨Q'.firstEdge, h₂⟩).1 := fun h₁ _ ↦ by
      simp only [DynamicHWalk.reverse_lastEdge] at h₁ ⊢
      exact ((transitionGraph_adj G H c x₀ f₁ e₁).mp
        ((hpart.adj_iff_ne hi_f1 hi_e1).mpr hcase.1.symm)).2
    let U := Q'.append R'.reverse (by simp [hQ'_snd, hR'_snd]) h_em_fn_adj
    refine ⟨U, (DynamicHWalk.isTrail_append _ _).mpr
        ⟨hQ'_tr, (R'.isTrail_reverse).mpr hR'_tr, fun e heQ heR ↦
          hdisj' heQ (by simpa [DynamicHWalk.reverse_edges] using heR)⟩,
      DynamicHWalk.isClosed_append _ _ (hQ'_fst.trans hQ'_snd.symm)
        (by simp [hR'_fst, hR'_snd]) h_f1_e1_adj,
      by simp [U, hQ'_fst, hR'_fst], fun h₁ h₂ ↦ ?_, fun e ↦ ?_, fun hQb hRb ↦ ?_⟩
    · simp only [U, DynamicHWalk.append_lastEdge, DynamicHWalk.append_firstEdge] at h₁ h₂ ⊢
      exact h_f1_e1_adj h₁ h₂
    · simp only [U, DynamicHWalk.edges_append, DynamicHWalk.reverse_edges, List.mem_append,
        List.mem_reverse, hQ'_perm.mem_iff, hR'_perm.mem_iff]
    · refine DynamicHWalk.append_blocks_length_one _ _
        (Q.rotateConditionA_blocks_length_one hQ_fst hQ_adj x₀ hxQ hQb) fun b hb ↦ ?_
      simp only [DynamicHWalk.reverse_blocks, List.mem_reverse, List.mem_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := hb
      simpa using R.rotateConditionA_blocks_length_one hR_fst hR_adj x₀ hxR hRb b₀ hb₀

private theorem merge_subset_ind (hconn : G.Connected)
    (hkp : ∀ u ∈ V(G), ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c u) k)
    (k : ℕ) (W' : Fin k → DynamicHWalk G H c)
    (hW' : ∀ i, (W' i).IsTrail ∧ (W' i).IsClosed ∧ (W' i).fst = (W' i).snd ∧
      ∀ (h₁ : (W' i).lastEdge ∈ E(G)) (h₂ : (W' i).firstEdge ∈ E(G)),
        H.Adj (c ⟨(W' i).lastEdge, h₁⟩).1 (c ⟨(W' i).firstEdge, h₂⟩).1)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (W' i).edges (W' j).edges)
    (hcov : ∀ e ∈ E(G), ∃ i, e ∈ (W' i).edges) :
    ∀ (m : ℕ) (S : Finset (Fin k)) (Q : DynamicHWalk G H c),
      (Finset.univ \ S).card = m →
      Q.IsTrail → Q.IsClosed → Q.fst = Q.snd →
      (∀ (h₁ : Q.lastEdge ∈ E(G)) (h₂ : Q.firstEdge ∈ E(G)),
        H.Adj (c ⟨Q.lastEdge, h₁⟩).1 (c ⟨Q.firstEdge, h₂⟩).1) →
      (∀ e : β, e ∈ Q.edges ↔ ∃ i ∈ S, e ∈ (W' i).edges) →
      ((∀ i, ∀ b ∈ (W' i).blocks, b.edges.length = 1) → ∀ b ∈ Q.blocks, b.edges.length = 1) →
      ∃ U : DynamicHWalk G H c, U.IsEuler ∧ U.IsClosed ∧ U.fst = U.snd ∧
        (∀ (h₁ : U.lastEdge ∈ E(G)) (h₂ : U.firstEdge ∈ E(G)),
          H.Adj (c ⟨U.lastEdge, h₁⟩).1 (c ⟨U.firstEdge, h₂⟩).1) ∧
        ((∀ i, ∀ b ∈ (W' i).blocks, b.edges.length = 1) → ∀ b ∈ U.blocks, b.edges.length = 1) := by
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro S Q hm hQ_tr hQ_cl hQ_fst hQ_adj hQ_cov hQ_len1
  by_cases hS : S = Finset.univ
  · refine ⟨Q, ⟨hQ_tr, fun e he ↦ ?_⟩, hQ_cl, hQ_fst, hQ_adj, hQ_len1⟩
    obtain ⟨i, hi⟩ := hcov e he
    exact (hQ_cov e).mpr ⟨i, hS ▸ Finset.mem_univ i, hi⟩
  · have hTne : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun heq ↦
      hS (Finset.eq_univ_of_forall fun i ↦ by
        by_contra hni
        exact Finset.notMem_empty i (heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩))
    obtain ⟨i₀, hi₀⟩ := hTne
    have hi₀_notS : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
    let VQ : Set α := { x : α | ∃ b ∈ Q.blocks, b.fst = x }
    have hVQ_mem : ∀ x ∈ VQ, x ∈ V(G) := fun x ⟨b, _, hbx⟩ ↦ hbx ▸ b.fst_mem
    have hx₀_pair : ∃ j ∉ S, ∃ x₀ : α, (∃ b ∈ Q.blocks, b.fst = x₀) ∧
        (∃ b ∈ (W' j).blocks, b.fst = x₀) := by
      by_cases hu0 : (W' i₀).fst ∈ VQ
      · exact ⟨i₀, hi₀_notS, (W' i₀).fst, hu0,
          ⟨(W' i₀).headBlock,
            (W' i₀).headBlock_def.symm ▸ List.head_mem (W' i₀).blocks_ne_nil,
            (W' i₀).fst_def.symm⟩⟩
      · have hreach : G.Reachable Q.fst (W' i₀).fst :=
          hconn.reachable (Q.fst_def ▸ Q.headBlock.fst_mem)
            ((W' i₀).fst_def ▸ (W' i₀).headBlock.fst_mem)
        obtain ⟨e, he_cut⟩ := hreach.edgeCut_nonempty (S := VQ)
          ⟨Q.headBlock, Q.headBlock_def.symm ▸ List.head_mem Q.blocks_ne_nil, Q.fst_def.symm⟩ hu0
        obtain ⟨x, y, hlink, hxVQ, hyVQ⟩ := Graph.mem_edgeCut_iff.mp he_cut
        have he_notQ : e ∉ Q.edges := fun heQ ↦ hyVQ
          ((mem_blocks_fst_iff_exists_mem_edges_inc Q hQ_fst y).mpr ⟨e, heQ, hlink.inc_right⟩)
        obtain ⟨j, hej⟩ := hcov e hlink.edge_mem
        have hj_notS : j ∉ S := fun hjS ↦ he_notQ ((hQ_cov e).mpr ⟨j, hjS, hej⟩)
        exact ⟨j, hj_notS, x, hxVQ,
          (mem_blocks_fst_iff_exists_mem_edges_inc (W' j) (hW' j).2.2.1 x).mpr
            ⟨e, hej, hlink.inc_left⟩⟩
    obtain ⟨j, hj_notS, x₀, hxQ, hxR⟩ := hx₀_pair
    have hdisj_QR : List.Disjoint Q.edges (W' j).edges := fun e heQ heR ↦ by
      obtain ⟨i, hiS, hei⟩ := (hQ_cov e).mp heQ
      exact hdisj (fun heq ↦ hj_notS (by rw [← heq]; exact hiS)) hei heR
    obtain ⟨Qnew, hQn_tr, hQn_cl, hQn_fst, hQn_adj, hQn_cov, hQn_len1⟩ :=
      merge_two_conditionA Q (W' j) hQ_tr hQ_cl hQ_fst hQ_adj
        (hW' j).1 (hW' j).2.1 (hW' j).2.2.1 (hW' j).2.2.2 hdisj_QR x₀ hxQ hxR
        (hkp x₀ (hVQ_mem x₀ hxQ))
    have hcard_lt : (Finset.univ \ insert j S).card < m := by
      have hssub : Finset.univ \ insert j S ⊂ Finset.univ \ S :=
        Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Subset.rfl
          (Finset.subset_insert j S)) |>.mpr ⟨j, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, hj_notS⟩, fun h ↦ (Finset.mem_sdiff.mp h).2
              (Finset.mem_insert_self j S)⟩
      exact hm ▸ Finset.card_lt_card hssub
    refine ih (Finset.univ \ insert j S).card hcard_lt (insert j S) Qnew rfl
      hQn_tr hQn_cl hQn_fst hQn_adj (fun e ↦ ?_) (fun hlen ↦ hQn_len1 (hQ_len1 hlen) (hlen j))
    rw [hQn_cov, hQ_cov]; simp [Finset.mem_insert, or_comm]

/-- **Merging Closed Dynamic `H`-Trails under Complete `k`-Partite Transitions**: if `G` is
connected with at least one edge, every vertex transition graph `G_u` (`u ∈ V(G)`) is complete
`k_u`-partite (`k_u ≥ 2`), and `E(G)` is partitioned into non-single-block closed dynamic `H`-trails
`W i`, then they merge into a single condition-(a) closed Euler dynamic `H`-trail `U` (preserving
single-edge blocks when every `W i` satisfies condition (a) with single-edge blocks). -/
theorem merge_closedDynamicHTrails_of_completeKPartite
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    (hconn : G.Connected) (hE : E(G).Nonempty)
    (hkp : ∀ u ∈ V(G), ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c u) k)
    (k : ℕ) (W : Fin k → DynamicHWalk G H c)
    (hW : ∀ i, (W i).IsTrail ∧ (W i).IsClosed ∧ ¬ (W i).IsSingleBlock)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (W i).edges (W j).edges)
    (hcov : ∀ e ∈ E(G), ∃ i, e ∈ (W i).edges) :
    ∃ U : DynamicHWalk G H c, U.IsEuler ∧ U.IsClosed ∧
      U.fst = U.snd ∧
      (∀ (h₁ : U.lastEdge ∈ E(G)) (h₂ : U.firstEdge ∈ E(G)),
        H.Adj (c ⟨U.lastEdge, h₁⟩).1 (c ⟨U.firstEdge, h₂⟩).1) ∧
      ((∀ i, (W i).fst = (W i).snd ∧
          (∀ (h₁ : (W i).lastEdge ∈ E(G)) (h₂ : (W i).firstEdge ∈ E(G)),
            H.Adj (c ⟨(W i).lastEdge, h₁⟩).1 (c ⟨(W i).firstEdge, h₂⟩).1) ∧
          ∀ b ∈ (W i).blocks, b.edges.length = 1) →
        ∀ b ∈ U.blocks, b.edges.length = 1) := by
  classical
  let W' : Fin k → DynamicHWalk G H c := fun i ↦
    (W i).rotateToVert (hW i).2.1 (hW i).2.2 (W i).fst
      ⟨(W i).headBlock, (W i).headBlock_def.symm ▸ List.head_mem (W i).blocks_ne_nil,
        (W i).fst_def.symm⟩
  have hW' : ∀ i, (W' i).IsTrail ∧ (W' i).IsClosed ∧ (W' i).fst = (W' i).snd ∧
      ∀ (h₁ : (W' i).lastEdge ∈ E(G)) (h₂ : (W' i).firstEdge ∈ E(G)),
        H.Adj (c ⟨(W' i).lastEdge, h₁⟩).1 (c ⟨(W' i).firstEdge, h₂⟩).1 := fun i ↦
    ⟨((W i).rotateToVert_isTrail_iff _ _ _ _).mpr (hW i).1,
     (W i).rotateToVert_isClosed _ _ _ _,
     ((W i).rotateToVert_fst _ _ _ _).trans ((W i).rotateToVert_snd _ _ _ _).symm,
     (W i).rotateToVert_hadj _ _ _ _⟩
  have hperm : ∀ i, (W' i).edges.Perm (W i).edges :=
    fun i ↦ (W i).rotateToVert_edges_perm _ _ _ _
  have hdisj' : Pairwise fun i j ↦ List.Disjoint (W' i).edges (W' j).edges := fun i j hij e h1 h2 ↦
    hdisj hij ((hperm i).mem_iff.mp h1) ((hperm j).mem_iff.mp h2)
  have hcov' : ∀ e ∈ E(G), ∃ i, e ∈ (W' i).edges := fun e he ↦
    let ⟨i, hi⟩ := hcov e he; ⟨i, (hperm i).mem_iff.mpr hi⟩
  have hk_pos : 0 < k := by
    obtain ⟨e, he⟩ := hE; obtain ⟨i, _⟩ := hcov' e he; exact Fin.pos i
  let i₀ : Fin k := ⟨0, hk_pos⟩
  obtain ⟨U, hU_eu, hU_cl, hU_fst, hU_adj, hU_len1⟩ := merge_subset_ind hconn hkp k W' hW' hdisj'
    hcov' (Finset.univ \ {i₀}).card {i₀} (W' i₀) rfl
    (hW' i₀).1 (hW' i₀).2.1 (hW' i₀).2.2.1 (hW' i₀).2.2.2
    (fun e ↦ by simp) (fun h _ hb ↦ h i₀ _ hb)
  refine ⟨U, hU_eu, hU_cl, hU_fst, hU_adj, fun hcond ↦ hU_len1 fun i ↦ ?_⟩
  exact (W i).rotateToVert_blocks_length_one (hW i).2.1 (hW i).2.2 (W i).fst _
    ⟨(hcond i).1, (hcond i).2.1⟩ (hcond i).2.2

end MergeTrails

/-! ### Theorem 5: Matching Criterion under Complete `k`-Partite Transitions -/

section Theorem5

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

private theorem edgeSet_nonempty_of_connected_completeKPartite (hconn : G.Connected)
    (hkp : ∀ u ∈ V(G), ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c u) k) :
    E(G).Nonempty := by
  obtain ⟨u, hu⟩ := hconn.nonempty
  obtain ⟨k, hk, _, hpart⟩ := hkp u hu
  obtain ⟨⟨e, he⟩, _⟩ := hpart.nonempty_part ⟨0, by omega⟩
  exact ⟨e, he.edge_mem⟩

private theorem list_nodup_length_two_mem {X : Type*} {l : List X} (hnd : l.Nodup)
    (hlen : l.length = 2) {a b : X} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    ∀ z ∈ l, z = a ∨ z = b := by
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  | [u, v] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons] at hnd ha hb ⊢
    intro z hz
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact hz
    · exact hz.symm
    · exact (hne rfl).elim

private theorem split_singleBlock_euler
    (hkp : ∀ u ∈ V(G), ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c u) k)
    (W : DynamicHWalk G H c) (hWeu : W.IsEuler) (hWcl : W.IsClosed)
    (hsingle : W.IsSingleBlock) :
    ∃ W' : DynamicHWalk G H c, W'.IsTrail ∧ W'.IsClosed ∧ ¬ W'.IsSingleBlock ∧
      ∀ e ∈ E(G), e ∈ W'.edges := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp ((DynamicHWalk.isSingleBlock_def W).mp hsingle)
  have hWed : W.edges = b.edges := by simp [DynamicHWalk.edges_def, hb]
  have hm : 2 ≤ b.edges.length := by simpa [hWed] using ((DynamicHWalk.isClosed_def W).mp hWcl).1
  have hnd : b.edges.Nodup := by simpa [hWed] using (DynamicHWalk.isTrail_def W).mp hWeu.1
  have hcov : ∀ e ∈ E(G), e ∈ b.edges := fun e he ↦ hWed ▸ hWeu.2 e he
  let x := b.fst; let y := b.snd
  obtain ⟨k, hk, part, hpart⟩ := hkp x b.headEdge_isLink.left_mem
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  obtain ⟨e₀, he₀_part⟩ := hpart.nonempty_part i₀
  obtain ⟨e₁, he₁_part⟩ := hpart.nonempty_part i₁
  have hadj01 := (hpart.adj_iff_ne he₀_part he₁_part).mpr hi01
  rw [transitionGraph_adj] at hadj01
  have hne01 : e₀.1 ≠ e₁.1 := fun h ↦ hadj01.1 (Subtype.ext h)
  have he₀_link : G.IsLink e₀.1 x y := b.isLink_mem e₀.1 (hcov e₀.1 e₀.2.edge_mem)
  have he₁_link : G.IsLink e₁.1 x y := b.isLink_mem e₁.1 (hcov e₁.1 e₁.2.edge_mem)
  rcases Nat.eq_or_lt_of_le hm with hm2 | hm3
  · let W' : DynamicHWalk G H c :=
      { blocks := [ParallelBlock.single he₀_link, ParallelBlock.single he₁_link.symm]
        blocks_ne_nil := by simp
        chain_adj := List.isChain_cons_cons.mpr
          ⟨⟨rfl, fun _ _ ↦ hadj01.2⟩, List.isChain_singleton _⟩ }
    have hW'_edges : W'.edges = [e₀.1, e₁.1] := by simp [W', DynamicHWalk.edges_def]
    refine ⟨W', ?_, ?_, ?_, fun e he ↦ ?_⟩
    · rw [DynamicHWalk.isTrail_def, hW'_edges]; simp [hne01]
    · rw [DynamicHWalk.isClosed_def, hW'_edges]
      exact ⟨by simp, Or.inl ⟨rfl, fun _ _ ↦ hadj01.2.symm⟩⟩
    · simp [DynamicHWalk.isSingleBlock_def, W']
    · rw [hW'_edges]
      simpa using list_nodup_length_two_mem hnd hm2.symm
        (hcov e₀.1 e₀.2.edge_mem) (hcov e₁.1 e₁.2.edge_mem) hne01 e (hcov e he)
  · classical
    let l₁ := b.edges.erase e₀.1
    have hp1 : b.edges.Perm (e₀.1 :: l₁) := List.perm_cons_erase (hcov e₀.1 e₀.2.edge_mem)
    have he₁_l1 : e₁.1 ∈ l₁ := (List.mem_erase_of_ne hne01.symm).mpr (hcov e₁.1 e₁.2.edge_mem)
    let l₂ := l₁.erase e₁.1
    have hp12 : b.edges.Perm (e₀.1 :: e₁.1 :: l₂) :=
      hp1.trans ((List.perm_cons_erase he₁_l1).cons e₀.1)
    have hl₂_ne : l₂ ≠ [] := fun h0 ↦ by have hlen := hp12.length_eq; simp [h0] at hlen; omega
    let ek_val := l₂.head hl₂_ne; let rest := l₂.tail
    have hp_full : b.edges.Perm (e₀.1 :: e₁.1 :: ek_val :: rest) := by
      rwa [List.cons_head_tail hl₂_ne]
    have hnd_full : (e₀.1 :: e₁.1 :: ek_val :: rest).Nodup := hp_full.nodup_iff.mp hnd
    have hek_link : G.IsLink ek_val x y := b.isLink_mem ek_val (hp_full.mem_iff.mpr (by simp))
    let ek : G.incidenceSet x := ⟨ek_val, hek_link.inc_left⟩
    obtain ⟨ik, hik_part⟩ := hpart.exists_mem ek
    have hcases : ik ≠ i₀ ∨ ik ≠ i₁ := by
      by_contra h; push Not at h; exact hi01 (h.1.symm.trans h.2)
    have make_walk : ∀ (a d g : G.incidenceSet x) (ha_link : G.IsLink a.1 x y)
        (hd_link : G.IsLink d.1 x y) (hg_link : G.IsLink g.1 x y)
        (hnd_all : (a.1 :: d.1 :: g.1 :: rest).Nodup)
        (hcov_all : ∀ e ∈ E(G), e ∈ a.1 :: d.1 :: g.1 :: rest)
        (had : H.Adj (c ⟨a.1, a.2.edge_mem⟩).1 (c ⟨d.1, d.2.edge_mem⟩).1)
        (hga : H.Adj (c ⟨g.1, g.2.edge_mem⟩).1 (c ⟨a.1, a.2.edge_mem⟩).1),
        ∃ W' : DynamicHWalk G H c, W'.IsTrail ∧ W'.IsClosed ∧ ¬ W'.IsSingleBlock ∧
          ∀ e ∈ E(G), e ∈ W'.edges := by
      intro a d g ha_link hd_link hg_link hnd_all hcov_all had hga
      let b₁ := ParallelBlock.single ha_link
      let b₂ : ParallelBlock G :=
        { fst := y, snd := x, edges := d.1 :: rest ++ [g.1], edges_ne_nil := by simp
          isLink_mem := fun e he ↦ by
            simp only [List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false] at he
            rcases he with rfl | hr | rfl
            · exact hd_link.symm
            · exact (b.isLink_mem e (hp_full.mem_iff.mpr (by simp [hr]))).symm
            · exact hg_link.symm }
      let W' : DynamicHWalk G H c :=
        { blocks := [b₁, b₂], blocks_ne_nil := by simp
          chain_adj := List.isChain_cons_cons.mpr ⟨⟨rfl, fun _ _ ↦ by
            simpa [b₁, b₂, ParallelBlock.headEdge_def] using had⟩, List.isChain_singleton _⟩ }
      have hW'_edges : W'.edges = a.1 :: (d.1 :: rest ++ [g.1]) := by
        simp [W', DynamicHWalk.edges_def, b₁, b₂]
      have hp_w : (a.1 :: (d.1 :: rest ++ [g.1])).Perm (a.1 :: d.1 :: g.1 :: rest) :=
        List.Perm.cons a.1 (List.Perm.cons d.1 (List.perm_append_singleton g.1 rest))
      refine ⟨W', ?_, ?_, by simp [DynamicHWalk.isSingleBlock_def, W'], fun e he ↦ ?_⟩
      · rw [DynamicHWalk.isTrail_def, hW'_edges]; exact hp_w.nodup_iff.mpr hnd_all
      · rw [DynamicHWalk.isClosed_def, hW'_edges]
        refine ⟨by simp, Or.inl ⟨rfl, fun h₁ h₂ ↦ ?_⟩⟩
        simpa [W', DynamicHWalk.lastEdge_def, DynamicHWalk.firstEdge_def,
          DynamicHWalk.lastBlock_def, DynamicHWalk.headBlock_def, b₁, b₂,
          ParallelBlock.lastEdge_def] using hga
      · rw [hW'_edges]; exact hp_w.mem_iff.mpr (hcov_all e he)
    rcases hcases with hik0 | hik1
    · have hadj_k0 := (hpart.adj_iff_ne hik_part he₀_part).mpr hik0
      rw [transitionGraph_adj] at hadj_k0
      exact make_walk e₀ e₁ ek he₀_link he₁_link hek_link hnd_full
        (fun e he ↦ hp_full.mem_iff.mp (hcov e he)) hadj01.2 hadj_k0.2
    · have hadj_k1 := (hpart.adj_iff_ne hik_part he₁_part).mpr hik1
      rw [transitionGraph_adj] at hadj_k1
      have hperm_swap : (e₀.1 :: e₁.1 :: ek_val :: rest).Perm
          (e₁.1 :: e₀.1 :: ek_val :: rest) := List.Perm.swap e₁.1 e₀.1 (ek_val :: rest)
      exact make_walk e₁ e₀ ek he₁_link he₀_link hek_link (hperm_swap.nodup_iff.mp hnd_full)
        (fun e he ↦ hperm_swap.mem_iff.mp (hp_full.mem_iff.mp (hcov e he)))
        hadj01.2.symm hadj_k1.2

/-- **Matching Criterion for Closed Euler Dynamic `H`-Trails under Complete `k`-Partite
Transitions**: let `G` be a connected loopless multigraph with finitely many edges such that every
vertex transition graph `G_u` (`u ∈ V(G)`) is complete `k_u`-partite for some `k_u ≥ 2`. Then
`G` admits a closed Euler dynamic `H`-trail if and only if `L₂^H(G)` has a matching `M` satisfying
at every nonempty `E_{xy}` either `C_{xy}^M = E_{xy}` or `|C_{xy}^M| < |E_{xy}|` with
`1 ≤ |A_{xy}^M| = |B_{xy}^M|`. -/
theorem hasClosedEulerDynamicHTrail_iff_matching_of_completeKPartite
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}
    [Finite E(G)] [G.Loopless] (hconn : G.Connected)
    (hkp : ∀ u ∈ V(G), ∃ k : ℕ, 2 ≤ k ∧ IsCompleteKPartite (transitionGraph G H c u) k) :
    HasClosedEulerDynamicHTrail G H c ↔
      ∃ M : (L2H G H c).Subgraph, M.IsMatching ∧
        ∀ x y : α, (parallelEdges G x y).Nonempty →
          matchingSetC G H c M x y = parallelEdges G x y ∨
            ((matchingSetC G H c M x y).ncard < (parallelEdges G x y).ncard ∧
              1 ≤ (matchingSetA G H c M x y).ncard ∧
              (matchingSetA G H c M x y).ncard = (matchingSetB G H c M x y).ncard) := by
  have hE := edgeSet_nonempty_of_connected_completeKPartite hconn hkp
  constructor
  · rintro ⟨W, hWeu, hWcl⟩
    by_cases hsingle : W.IsSingleBlock
    · obtain ⟨W', hW'_tr, hW'_cl, hW'_ns, hW'_cov⟩ :=
        split_singleBlock_euler hkp W hWeu hWcl hsingle
      obtain ⟨M, hM, _, hcond⟩ := (exists_partition_nonSingleBlock_iff_matching hE).mp
        ⟨1, fun _ ↦ W', fun _ ↦ ⟨hW'_tr, hW'_cl, hW'_ns⟩,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun e he ↦ ⟨0, hW'_cov e he⟩⟩
      exact ⟨M, hM, hcond⟩
    · obtain ⟨M, hM, _, hcond⟩ := (exists_partition_nonSingleBlock_iff_matching hE).mp
        ⟨1, fun _ ↦ W, fun _ ↦ ⟨hWeu.1, hWcl, hsingle⟩,
          fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun e he ↦ ⟨0, hWeu.2 e he⟩⟩
      exact ⟨M, hM, hcond⟩
  · rintro ⟨M, hM, hcond⟩
    obtain ⟨k, W, hW, hdisj, hcov⟩ :=
      exists_partition_nonSingleBlock_iff_matching_allowEmpty.mpr ⟨M, hM, hcond⟩
    obtain ⟨U, hU_eu, hU_cl, _⟩ :=
      merge_closedDynamicHTrails_of_completeKPartite hconn hE hkp k W hW hdisj hcov
    exact ⟨U, hU_eu, hU_cl⟩

end Theorem5

end Papers.arxiv_2207_03623
