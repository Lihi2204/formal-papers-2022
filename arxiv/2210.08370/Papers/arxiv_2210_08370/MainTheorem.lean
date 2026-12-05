module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stacie Baumann and Joseph Briggs, "A Proof of the $(n,k,t)$ Conjectures", arXiv:2210.08370
(https://arxiv.org/abs/2210.08370; The Electronic Journal of Combinatorics, 2025-02-14, DOI
https://doi.org/10.37236/12707). Original paper copyright (c) 2022--2025 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2210_08370.Preliminary
public import Papers.arxiv_2210_08370.ClusterExtremal
public import Papers.arxiv_2210_08370.CenterExtension

/-!
# Proof of the $(n,k,t)$ Conjectures

Formalization of the main theorem (`\label{mainthm}`) and the Strong and Weak $(n,k,t)$-Conjectures
(`\label{strongthm}`, `\label{strongconj}`) from Baumann and Briggs,
*A Proof of the $(n,k,t)$ Conjectures* (`arXiv:2210.08370`, `main.tex`).

## Main declarations

- **Main theorem on minimum $(n,k,t,r)$-graphs (`\label{mainthm}`)**:
  `isClusterGraph_of_isMinNKTRGraph`, `exists_isMinNKTRGraph_and_isClusterGraph`,
  `exists_isMinNKTRGraph_and_isClusterGraph_of_le`.
- **Strong and Weak $(n,k,t)$-Conjectures (`\label{strongthm}`)**:
  `isClusterGraph_of_isMinNKTGraph`, `exists_isMinNKTGraph_and_isClusterGraph`,
  `exists_isMinNKTGraph_and_isClusterGraph_of_card_eq`,
  `exists_isMinNKTGraph_and_isClusterGraph_of_le`,
  `indepNum_ne_of_isMinNKTGraph_of_isEmpty_iso`.

## Source correspondence

Corresponds to `main.tex` Section 1 (lines 161--181) and Section 3
(lines 408--738):
- `isClusterGraph_of_isMinNKTRGraph`, `exists_isMinNKTRGraph_and_isClusterGraph`, and
  `exists_isMinNKTRGraph_and_isClusterGraph_of_le` ↔ `\label{mainthm}` (lines 408--716) together
  with the parameter-relaxation remark (lines 721--725).
- `isClusterGraph_of_isMinNKTGraph` ↔ `\label{strongthm}` and `\label{strongconj}`
  (lines 166--179, 718--719).
- `exists_isMinNKTGraph_and_isClusterGraph`,
  `exists_isMinNKTGraph_and_isClusterGraph_of_card_eq`, and
  `exists_isMinNKTGraph_and_isClusterGraph_of_le` ↔ Weak $(n,k,t)$-Conjecture (lines 161--164).
- `indepNum_ne_of_isMinNKTGraph_of_isEmpty_iso` ↔ unconditional independence-number uniqueness for
  minimum $(n,k,t)$-graphs (line 737).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_08370

universe u

/-! ### 1. Inductive Step Helpers for Minimum $(n, k, t, r)$-Graphs -/

section InductiveHelpers

private lemma inductive_step_of_isMinNKTRGraph
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k t r : ℕ}
    (ih : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
      {n' k' r' : ℕ}, IsMinNKTRGraph H n' k' (t - 1) r' → H.IsClusterGraph)
    (ht : 2 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hr_low : k ≤ r * (t - 1)) (hr_high : r ≤ k - t + 1)
    (hG : IsMinNKTRGraph G n k t r) :
    G.IsClusterGraph := by
  classical
  have ht3 : 3 ≤ t := by
    by_contra! ht2
    have hteq : t = 2 := by lia
    subst hteq
    lia
  have hr1 : 1 ≤ r := by
    by_contra! hr0
    have hreq : r = 0 := by lia
    subst hreq
    lia
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [hG.isNKTRGraph.indepNum_eq] at hS
  let W := ↑(S : Set V)ᶜ
  let GS : SimpleGraph W := G.induce (S : Set V)ᶜ
  have hGS_nkt : IsNKTGraph GS (n - r) (k - r) (t - 1) := by
    simpa [hS.card_eq] using hG.isNKTRGraph.isNKTGraph.induce_compl_indepSet hS.isIndepSet
  have hGS_indep_le : GS.indepNum ≤ r :=
    (indepNum_induce_le G (S : Set V)ᶜ).trans_eq hG.isNKTRGraph.indepNum_eq
  have hW_card : Fintype.card W = n - r := hGS_nkt.card_eq
  obtain ⟨H, hdecH, hH⟩ := exists_isMinNKTLeIndepGraph_of_exists ⟨GS, hGS_nkt, hGS_indep_le⟩
  have hH_clust : H.IsClusterGraph := ih hH.isMinNKTRGraph
  have hcH : Nat.card H.ConnectedComponent ≤ r := by
    rw [← indepNum_eq_natCard_connectedComponent hH_clust]
    exact hH.indepNum_le
  let G' := addCentersGraph H r
  have hG'_clust : G'.IsClusterGraph := isClusterGraph_addCentersGraph hH_clust r
  have hG'_nkt : IsNKTGraph G' n k t :=
    isNKTGraph_addCentersGraph hH_clust ht htk hkn hr_high hcH hH.isNKTGraph
  have hG'_nktr : IsNKTRGraph G' n k t r :=
    isNKTRGraph_iff.mpr ⟨hG'_nkt, indepNum_addCentersGraph hH_clust hcH⟩
  have hG_le_G' : #G.edgeFinset ≤ #G'.edgeFinset :=
    hG.card_edgeFinset_le_of_isNKTRGraph hG'_nktr
  have hG'_edges : #G'.edgeFinset = #H.edgeFinset + (n - r) := by
    rw [card_edgeFinset_addCentersGraph hcH, hW_card]
  have hH_le_GS : #H.edgeFinset ≤ #GS.edgeFinset :=
    hH.card_edgeFinset_le_of_isNKTGraph hGS_nkt hGS_indep_le
  have hG_edges : #G.edgeFinset = #GS.edgeFinset + ∑ v : W, #{s ∈ S | G.Adj v.1 s} := by
    convert card_edgeFinset_eq_induce_compl_add_sum G hS.isIndepSet
  have hsum_ge : n - r ≤ ∑ v : W, #{s ∈ S | G.Adj v.1 s} := by
    calc n - r = ∑ _v : W, 1 := by simp [hW_card]
      _ ≤ ∑ v : W, #{s ∈ S | G.Adj v.1 s} :=
          Finset.sum_le_sum fun v _ ↦
            one_le_card_neighbors_in_maxIndep G (hG.isNKTRGraph.indepNum_eq ▸ hS) v
  have hGS_eq_H : #GS.edgeFinset = #H.edgeFinset := by lia
  have hsum_eq : ∑ v : W, #{s ∈ S | G.Adj v.1 s} = ∑ _v : W, 1 := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hW_card]
    lia
  have hGS_min : IsMinNKTLeIndepGraph GS (n - r) (k - r) (t - 1) r :=
    isMinNKTLeIndepGraph_iff.mpr ⟨⟨hGS_nkt, hGS_indep_le⟩, fun H' _ hH'1 hH'2 ↦
      hGS_eq_H.trans_le ((isMinNKTLeIndepGraph_iff.mp hH).2 hH'1 hH'2)⟩
  have hGS_clust : GS.IsClusterGraph := ih hGS_min.isMinNKTRGraph
  have huniq_nbr : ∀ v : W, #{s ∈ S | G.Adj v.1 s} = 1 := by
    intro v
    have h1 := one_le_card_neighbors_in_maxIndep G (hG.isNKTRGraph.indepNum_eq ▸ hS) v
    by_contra! hne
    have hgt : 2 ≤ #{s ∈ S | G.Adj v.1 s} := by lia
    have hlt : ∑ _u : W, 1 < ∑ u : W, #{s ∈ S | G.Adj u.1 s} :=
      Finset.sum_lt_sum
        (fun u _ ↦ one_le_card_neighbors_in_maxIndep G (hG.isNKTRGraph.indepNum_eq ▸ hS) u)
        ⟨v, Finset.mem_univ v, by lia⟩
    lia
  choose nbr hnbr_eq using fun v : W ↦ Finset.card_eq_one.mp (huniq_nbr v)
  have hnbr_mem : ∀ v : W, nbr v ∈ S ∧ G.Adj v.1 (nbr v) := fun v ↦ by
    have hm : nbr v ∈ ({s ∈ S | G.Adj v.1 s} : Finset V) := by
      rw [hnbr_eq v]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have hnbr_unique : ∀ (v : W) {s : V}, s ∈ S → G.Adj v.1 s → s = nbr v := by
    intro v s hs hadj
    have hm : s ∈ ({s ∈ S | G.Adj v.1 s} : Finset V) := Finset.mem_filter.mpr ⟨hs, hadj⟩
    rw [hnbr_eq v] at hm
    exact Finset.mem_singleton.mp hm
  -- Property (♦): vertices in different components of `GS` have distinct neighbors in `S`.
  have hdiamond : ∀ {u v : W}, GS.connectedComponentMk u ≠ GS.connectedComponentMk v →
      nbr u ≠ nbr v := by
    intro u v hcomp heq
    have hnot_adj : ¬ G.Adj u.1 v.1 := fun hadj ↦
      hcomp (ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    have huv_ne : u.1 ≠ v.1 := fun h ↦ hcomp (congrArg GS.connectedComponentMk (Subtype.ext h))
    let w : V := nbr u
    have hwS : w ∈ S := (hnbr_mem u).1
    let S' : Finset V := insert u.1 (insert v.1 (S.erase w))
    have hu_not_er : u.1 ∉ S.erase w := fun h ↦ u.2 (Finset.mem_of_mem_erase h)
    have hv_not_er : v.1 ∉ S.erase w := fun h ↦ v.2 (Finset.mem_of_mem_erase h)
    have hu_not_ins : u.1 ∉ insert v.1 (S.erase w) := by
      rw [Finset.mem_insert]; exact not_or.mpr ⟨huv_ne, hu_not_er⟩
    have hS'_card : #S' = r + 1 := by
      dsimp only [S']
      rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv_not_er,
        Finset.card_erase_of_mem hwS, hS.card_eq]
      lia
    have hS'_ind : G.IsIndepSet (S' : Set V) := by
      intro a ha b hb hab hadj
      simp only [S', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | ⟨haS, haw⟩ <;>
        rcases hb with rfl | rfl | ⟨hbS, hbw⟩
      · exact hab rfl
      · exact hnot_adj hadj
      · exact hbw (hnbr_unique u hbS hadj)
      · exact hnot_adj hadj.symm
      · exact hab rfl
      · exact hbw ((hnbr_unique v hbS hadj).trans heq.symm)
      · exact haw (hnbr_unique u haS hadj.symm)
      · exact haw ((hnbr_unique v haS hadj.symm).trans heq.symm)
      · exact hS.isIndepSet haS hbS hab hadj
    have hle := hS'_ind.card_le_indepNum
    rw [hS'_card, hG.isNKTRGraph.indepNum_eq] at hle
    lia
  -- Property (♥): vertices in the same component of `GS` have the same neighbor in `S`.
  have hheart : ∀ {u v : W}, GS.connectedComponentMk u = GS.connectedComponentMk v →
      nbr u = nbr v := by
    intro u v hcomp
    by_contra hfne
    have huv_ne : u ≠ v := fun h ↦ hfne (congrArg nbr h)
    have := Fintype.ofFinite GS.ConnectedComponent
    let F : GS.ConnectedComponent := GS.connectedComponentMk u
    let rep (c : GS.ConnectedComponent) : W := Classical.choose c.exists_rep
    have hrep : ∀ c, GS.connectedComponentMk (rep c) = c :=
      fun c ↦ Classical.choose_spec c.exists_rep
    -- Fact (i): `Nat.card GS.ConnectedComponent < r`, hence `GS.indepNum < r`.
    let gInj : Option GS.ConnectedComponent → S := fun
      | none => ⟨nbr v, (hnbr_mem v).1⟩
      | some c => if c = F then ⟨nbr u, (hnbr_mem u).1⟩ else ⟨nbr (rep c), (hnbr_mem (rep c)).1⟩
    have hgInj : Function.Injective gInj := by
      rintro (_ | c₁) (_ | c₂) h
      · rfl
      · dsimp only [gInj] at h
        split_ifs at h with hc₂
        · exact absurd (congrArg Subtype.val h) (Ne.symm hfne)
        · have hne_comp : GS.connectedComponentMk v ≠ GS.connectedComponentMk (rep c₂) := by
            rw [hrep c₂, ← hcomp]; exact Ne.symm hc₂
          exact absurd (congrArg Subtype.val h) (hdiamond hne_comp)
      · dsimp only [gInj] at h
        split_ifs at h with hc₁
        · exact absurd (congrArg Subtype.val h) hfne
        · have hne_comp : GS.connectedComponentMk (rep c₁) ≠ GS.connectedComponentMk v := by
            rw [hrep c₁, ← hcomp]; exact hc₁
          exact absurd (congrArg Subtype.val h) (hdiamond hne_comp)
      · dsimp only [gInj] at h
        split_ifs at h with hc₁ hc₂
        · exact congrArg some (hc₁.trans hc₂.symm)
        · have hne_comp : GS.connectedComponentMk u ≠ GS.connectedComponentMk (rep c₂) := by
            rw [hrep c₂]; exact Ne.symm hc₂
          exact absurd (congrArg Subtype.val h) (hdiamond hne_comp)
        · have hne_comp : GS.connectedComponentMk (rep c₁) ≠ GS.connectedComponentMk u := by
            rw [hrep c₁]; exact hc₁
          exact absurd (congrArg Subtype.val h) (hdiamond hne_comp)
        · congr 1
          by_contra hne
          have hne_comp : GS.connectedComponentMk (rep c₁) ≠ GS.connectedComponentMk (rep c₂) := by
            rw [hrep c₁, hrep c₂]; exact hne
          exact hdiamond hne_comp (congrArg Subtype.val h)
    have hcomp_lt_r : Nat.card GS.ConnectedComponent < r := by
      have hcard_opt := Fintype.card_le_of_injective gInj hgInj
      rw [Fintype.card_option, Fintype.card_coe, hS.card_eq,
        ← Nat.card_eq_fintype_card] at hcard_opt
      lia
    have hGS_indep_lt : GS.indepNum < r := by
      rw [indepNum_eq_natCard_connectedComponent hGS_clust]; exact hcomp_lt_r
    -- Fact (ii): every vertex in a component of `GS` of size `< t - 1` is isolated in `GS`.
    have hisol : ∀ x : W, Nat.card (GS.connectedComponentMk x) < t - 1 → GS.IsIsolated x := by
      intro x hx
      by_contra hnot_isol
      let GS' := GS.deleteIncidenceSet x
      have hGS'_clust : GS'.IsClusterGraph := isClusterGraph_deleteIncidenceSet hGS_clust x
      have hGS'_small : clusterSmallVertCount GS' (t - 1) = clusterSmallVertCount GS (t - 1) :=
        clusterSmallVertCount_deleteIncidenceSet GS hx
      have hGS'_large : clusterLargeCompCount GS' (t - 1) = clusterLargeCompCount GS (t - 1) :=
        clusterLargeCompCount_deleteIncidenceSet GS hx
      have hGS'_nkt : IsNKTGraph GS' (n - r) (k - r) (t - 1) := by
        rw [isNKTGraph_iff_largeCompCount_mul_add_smallVertCount_le hGS'_clust
          hGS_nkt.card_eq (by lia : 1 ≤ t - 1) (by lia : 1 ≤ k - r), hGS'_large, hGS'_small]
        exact largeCompCount_mul_add_smallVertCount_le_of_isNKTGraph hGS_clust
          hGS_nkt (by lia : 1 ≤ t - 1) (by lia : 1 ≤ k - r)
      have hGS'_indep : GS'.indepNum ≤ r := by
        have := indepNum_deleteIncidenceSet_le GS x
        lia
      obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hnot_isol
      have hlt : #GS'.edgeFinset < #GS.edgeFinset := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
          (edgeFinset_mono (GS.deleteIncidenceSet_le x))).mpr
            ⟨s(x, y), mem_edgeFinset.mpr hxy, ?_⟩)
        simp [mem_edgeFinset, deleteIncidenceSet_adj]
      have hle := hGS_min.card_edgeFinset_le_of_isNKTGraph hGS'_nkt hGS'_indep
      lia
    have hF_large : t - 1 ≤ Nat.card F := by
      by_contra! hF_small
      have hu_isol : GS.IsIsolated u := hisol u hF_small
      have huv_adj : GS.Adj u v :=
        (isClusterGraph_iff_forall_reachable.mp hGS_clust)
          (ConnectedComponent.exact hcomp) huv_ne
      exact hu_isol v huv_adj
    have heq4 : (t - 2) * clusterLargeCompCount GS (t - 1) +
        clusterSmallVertCount GS (t - 1) = k - r - 1 := by
      rcases lt_or_eq_of_le (by lia : t - 1 ≤ k - r) with hlt_kr | heq_kr
      · have hnot_pred : ¬ IsNKTGraph GS (n - r) (k - r - 1) (t - 1) :=
          not_isNKTGraph_pred_of_isMinNKTLeIndepGraph_of_two_le
            (by lia : 2 ≤ t - 1) hlt_kr (by lia : k - r ≤ n - r) hGS_min hGS_indep_lt
        exact largeCompCount_mul_add_smallVertCount_eq_of_not_isNKTGraph_pred hGS_clust
          hGS_nkt hnot_pred (by lia : 1 ≤ t - 1) (by lia : 1 ≤ k - r)
      · have hGS_top : GS = ⊤ :=
          ((isNKTGraph_self_iff_top (by lia : 2 ≤ t - 1) (by lia : t - 1 ≤ n - r)).mp
            (heq_kr ▸ hGS_nkt)).2
        have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by lia)
        have hcomp_one : Nat.card GS.ConnectedComponent = 1 := by
          rw [← indepNum_eq_natCard_connectedComponent hGS_clust, hGS_top,
            indepNum_top_of_nonempty]
        have hsmall0 : clusterSmallVertCount GS (t - 1) = 0 := by
          rw [clusterSmallVertCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
          refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
          have heqF : GS.connectedComponentMk x = F :=
            Fintype.card_le_one_iff.mp (by rw [← Nat.card_eq_fintype_card]; lia) _ _
          rw [heqF] at hx; lia
        have hlarge1 : clusterLargeCompCount GS (t - 1) = 1 := by
          rw [clusterLargeCompCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
          refine ⟨⟨F, hF_large⟩, fun a ↦ Subtype.ext ?_⟩
          exact Fintype.card_le_one_iff.mp (by rw [← Nat.card_eq_fintype_card]; lia) a.1 F
        rw [hsmall0, hlarge1, mul_one, add_zero]; lia
    let compFin (c : GS.ConnectedComponent) : Finset W :=
      Finset.univ.filter (fun x : W ↦ GS.connectedComponentMk x = c)
    have hcompFin_card : ∀ c : GS.ConnectedComponent, #(compFin c) = Nat.card c := fun c ↦ by
      simp only [compFin, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    let Asmall : Finset W :=
      Finset.univ.filter (fun x : W ↦ Nat.card (GS.connectedComponentMk x) < t - 1)
    have hAsmall_card : #Asmall = clusterSmallVertCount GS (t - 1) := by
      rw [clusterSmallVertCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    let Bother : Finset GS.ConnectedComponent :=
      Finset.univ.filter (fun c : GS.ConnectedComponent ↦ t - 1 ≤ Nat.card c ∧ c ≠ F)
    have hBother_card : #Bother = clusterLargeCompCount GS (t - 1) - 1 := by
      let Ball : Finset GS.ConnectedComponent :=
        Finset.univ.filter (fun c : GS.ConnectedComponent ↦ t - 1 ≤ Nat.card c)
      have hF_mem : F ∈ Ball := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_large⟩
      have hBother_eq : Bother = Ball.erase F := by
        ext c; simp only [Bother, Ball, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and]; tauto
      rw [hBother_eq, Finset.card_erase_of_mem hF_mem, clusterLargeCompCount_def,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hchooseY : ∀ c : GS.ConnectedComponent,
        ∃ sub : Finset W, c ∈ Bother → sub ⊆ compFin c ∧ #sub = t - 2 := by
      intro c
      by_cases hc : c ∈ Bother
      · have hct : t - 1 ≤ Nat.card c := (Finset.mem_filter.mp hc).2.1
        obtain ⟨sub, hsub, hcard⟩ :=
          (compFin c).exists_subset_card_eq (n := t - 2) (by rw [hcompFin_card]; lia)
        exact ⟨sub, fun _ ↦ ⟨hsub, hcard⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hc⟩
    choose gY hgY_spec using hchooseY
    let Y : Finset W := Bother.biUnion gY
    have hY_disj : (Bother : Set GS.ConnectedComponent).PairwiseDisjoint gY := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hm₁ := (Finset.mem_filter.mp ((hgY_spec c₁ hc₁).1 hx₁)).2
      have hm₂ := (Finset.mem_filter.mp ((hgY_spec c₂ hc₂).1 hx₂)).2
      exact hne (hm₁.symm.trans hm₂)
    have hY_card : #Y = (t - 2) * (clusterLargeCompCount GS (t - 1) - 1) := by
      rw [Finset.card_biUnion hY_disj]
      calc ∑ c ∈ Bother, #(gY c)
        _ = ∑ _c ∈ Bother, (t - 2) :=
            Finset.sum_congr rfl fun c hc ↦ (hgY_spec c hc).2
        _ = #Bother * (t - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (t - 2) * (clusterLargeCompCount GS (t - 1) - 1) := by rw [hBother_card, mul_comm]
    let Frem : Finset W := (compFin F) \ {u, v}
    have huF : u ∈ compFin F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hvF : v ∈ compFin F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp.symm⟩
    have huv_sub : ({u, v} : Finset W) ⊆ compFin F :=
      Finset.insert_subset_iff.mpr ⟨huF, Finset.singleton_subset_iff.mpr hvF⟩
    have hFrem_card : t - 3 ≤ #Frem := by
      rw [Finset.card_sdiff_of_subset huv_sub, hcompFin_card, Finset.card_pair huv_ne]
      lia
    obtain ⟨Z, hZFrem, hZ_card⟩ := Finset.exists_subset_card_eq (n := t - 3) hFrem_card
    let W' : Finset W := Asmall ∪ Y ∪ Z ∪ {u, v}
    have hdisj1 : Disjoint Asmall Y := Finset.disjoint_left.mpr fun x hxA hxY ↦ by
      rcases Finset.mem_biUnion.mp hxY with ⟨c, hcB, hxc⟩
      have hm := (Finset.mem_filter.mp ((hgY_spec c hcB).1 hxc)).2
      have hct := (Finset.mem_filter.mp hcB).2.1
      have hlt := (Finset.mem_filter.mp hxA).2
      rw [hm] at hlt; lia
    have hdisj2 : Disjoint (Asmall ∪ Y) Z := Finset.disjoint_left.mpr fun x hxAY hxZ ↦ by
      have hxF : GS.connectedComponentMk x = F :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZFrem hxZ)).1).2
      rcases Finset.mem_union.mp hxAY with hxA | hxY
      · have hlt := (Finset.mem_filter.mp hxA).2
        rw [hxF] at hlt; lia
      · rcases Finset.mem_biUnion.mp hxY with ⟨c, hcB, hxc⟩
        have hm := (Finset.mem_filter.mp ((hgY_spec c hcB).1 hxc)).2
        have hcneF := (Finset.mem_filter.mp hcB).2.2
        exact hcneF (hm.symm.trans hxF)
    have hdisj3 : Disjoint (Asmall ∪ Y ∪ Z) {u, v} := Finset.disjoint_left.mpr fun x hxAYZ hxuv ↦ by
      rcases Finset.mem_union.mp hxAYZ with hxAY | hxZ
      · rcases Finset.mem_union.mp hxAY with hxA | hxY
        · have hlt := (Finset.mem_filter.mp hxA).2
          have hxF : GS.connectedComponentMk x = F := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
            rcases hxuv with rfl | rfl
            · rfl
            · exact hcomp.symm
          rw [hxF] at hlt; lia
        · rcases Finset.mem_biUnion.mp hxY with ⟨c, hcB, hxc⟩
          have hm := (Finset.mem_filter.mp ((hgY_spec c hcB).1 hxc)).2
          have hcneF := (Finset.mem_filter.mp hcB).2.2
          have hxF : GS.connectedComponentMk x = F := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
            rcases hxuv with rfl | rfl
            · rfl
            · exact hcomp.symm
          exact hcneF (hm.symm.trans hxF)
      · exact (Finset.mem_sdiff.mp (hZFrem hxZ)).2 hxuv
    have hW'_card : #W' = k - r := by
      dsimp only [W']
      rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1, hAsmall_card, hY_card, hZ_card,
        Finset.card_pair huv_ne]
      have hpos_large : 1 ≤ clusterLargeCompCount GS (t - 1) := by
        rw [clusterLargeCompCount_def, Nat.card_eq_fintype_card]
        exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨⟨F, hF_large⟩⟩)
      have hmul_sub : (t - 2) * (clusterLargeCompCount GS (t - 1) - 1) + (t - 2) =
          (t - 2) * clusterLargeCompCount GS (t - 1) := by
        have : (clusterLargeCompCount GS (t - 1) - 1) + 1 = clusterLargeCompCount GS (t - 1) := by
          lia
        calc (t - 2) * (clusterLargeCompCount GS (t - 1) - 1) + (t - 2)
            = (t - 2) * ((clusterLargeCompCount GS (t - 1) - 1) + 1) := by rw [mul_add, mul_one]
          _ = (t - 2) * clusterLargeCompCount GS (t - 1) := by rw [this]
      lia
    let X' : Finset V := S ∪ W'.map (.subtype _)
    have hdisj_SW' : Disjoint S (W'.map (.subtype _)) := Finset.disjoint_left.mpr fun x hxS hxW ↦ by
      rcases Finset.mem_map.mp hxW with ⟨y, -, rfl⟩
      exact y.2 hxS
    have hX'_card : #X' = k := by
      dsimp only [X']
      rw [Finset.card_union_of_disjoint hdisj_SW', Finset.card_map, hS.card_eq, hW'_card]
      lia
    obtain ⟨C, hCX', hC⟩ := (isNKTGraph_iff.mp hG.isNKTRGraph.isNKTGraph).2 X' hX'_card
    have hCS_le : #(C ∩ S) ≤ 1 := by
      by_contra! hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      exact hS.isIndepSet (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab
        (hC.isClique (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab)
    have hsum_C : #(C ∩ S) + #(C \ S) = t := by
      rw [Finset.card_inter_add_card_sdiff, hC.card_eq]
    have hCdiff_ge : t - 1 ≤ #(C \ S) := by lia
    let Cw : Finset W := (C \ S).subtype (· ∈ (S : Set V)ᶜ)
    have hCw_map : Cw.map (.subtype _) = C \ S := by
      ext x
      simp only [Cw, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Finset.mem_sdiff]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun ⟨hxC, hxn⟩ ↦ ⟨⟨x, hxn⟩, ⟨hxC, hxn⟩, rfl⟩⟩
    have hCw_sub_W' : Cw ⊆ W' := by
      intro x hxCw
      have hxCdiff : x.1 ∈ C \ S := by
        rw [← hCw_map]; exact Finset.mem_map_of_mem _ hxCw
      have hxX' := hCX' (Finset.mem_sdiff.mp hxCdiff).1
      rcases Finset.mem_union.mp hxX' with hxS | hxMap
      · exact absurd hxS x.2
      · rcases Finset.mem_map.mp hxMap with ⟨y, hyW', hyx⟩
        exact Subtype.ext hyx ▸ hyW'
    have hCw_card : t - 1 ≤ #Cw := by
      rw [← Finset.card_map (.subtype _), hCw_map]; exact hCdiff_ge
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by lia : 0 < #Cw)
    let c₀ : GS.ConnectedComponent := GS.connectedComponentMk x₀
    have hCw_sub_c₀ : Cw ⊆ compFin c₀ := by
      intro x hxCw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain rfl | hne := eq_or_ne x x₀
      · rfl
      · have hxC : x.1 ∈ C := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hxCw)).1
        have hx₀C : x₀.1 ∈ C := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hx₀)).1
        have hadj : GS.Adj x x₀ := hC.isClique hxC hx₀C (fun h ↦ hne (Subtype.ext h))
        exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hc₀_eq_F : c₀ = F := by
      by_contra hc₀_ne
      have hsub_small_or_Y : Cw ⊆ (compFin c₀ ∩ Asmall) ∪ (compFin c₀ ∩ Y) := by
        intro x hxCw
        have hxW' := hCw_sub_W' hxCw
        have hxc₀ := hCw_sub_c₀ hxCw
        simp only [W', Finset.mem_union] at hxW'
        rcases hxW' with ((hxA | hxY) | hxZ) | hxuv
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxc₀, hxA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxc₀, hxY⟩)
        · exfalso
          have hxF : GS.connectedComponentMk x = F :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hZFrem hxZ)).1).2
          exact hc₀_ne ((Finset.mem_filter.mp hxc₀).2.symm.trans hxF)
        · exfalso
          have hxF : GS.connectedComponentMk x = F := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
            rcases hxuv with rfl | rfl
            · rfl
            · exact hcomp.symm
          exact hc₀_ne ((Finset.mem_filter.mp hxc₀).2.symm.trans hxF)
      by_cases hc₀_small : Nat.card c₀ < t - 1
      · have hle := (Finset.card_le_card hCw_sub_c₀).trans_eq (hcompFin_card c₀)
        lia
      · have hc₀_B : c₀ ∈ Bother :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hc₀_small, hc₀_ne⟩
        have hCw_sub_gY : Cw ⊆ gY c₀ := by
          intro x hxCw
          rcases Finset.mem_union.mp (hsub_small_or_Y hxCw) with hxA | hxY
          · have hlt := (Finset.mem_filter.mp (Finset.mem_inter.mp hxA).2).2
            have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp hxA).1).2
            rw [hm] at hlt; contradiction
          · rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hxY).2 with ⟨c, hcB, hxc⟩
            have hm1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hxY).1).2
            have hm2 := (Finset.mem_filter.mp ((hgY_spec c hcB).1 hxc)).2
            have hceq : c = c₀ := hm2.symm.trans hm1
            subst hceq; exact hxc
        have hle := (Finset.card_le_card hCw_sub_gY).trans_eq (hgY_spec c₀ hc₀_B).2
        lia
    have hCw_sub_Zuv : Cw ⊆ Z ∪ {u, v} := by
      intro x hxCw
      have hxW' := hCw_sub_W' hxCw
      have hxF : GS.connectedComponentMk x = F :=
        hc₀_eq_F ▸ (Finset.mem_filter.mp (hCw_sub_c₀ hxCw)).2
      simp only [W', Finset.mem_union] at hxW'
      rcases hxW' with ((hxA | hxY) | hxZ) | hxuv
      · have hlt := (Finset.mem_filter.mp hxA).2
        rw [hxF] at hlt; lia
      · rcases Finset.mem_biUnion.mp hxY with ⟨c, hcB, hxc⟩
        have hm := (Finset.mem_filter.mp ((hgY_spec c hcB).1 hxc)).2
        have hcneF := (Finset.mem_filter.mp hcB).2.2
        exact absurd (hm.symm.trans hxF) hcneF
      · exact Finset.mem_union_left _ hxZ
      · exact Finset.mem_union_right _ hxuv
    have hZuv_card : #(Z ∪ {u, v}) = t - 1 := by
      have hdisj_Zuv : Disjoint Z {u, v} := Finset.disjoint_left.mpr fun x hxZ hxuv ↦
        (Finset.mem_sdiff.mp (hZFrem hxZ)).2 hxuv
      rw [Finset.card_union_of_disjoint hdisj_Zuv, hZ_card, Finset.card_pair huv_ne]
      lia
    have hCw_eq : Cw = Z ∪ {u, v} :=
      Finset.eq_of_subset_of_card_le hCw_sub_Zuv (by rw [hZuv_card]; exact hCw_card)
    have hCdiff_eq : #(C \ S) = t - 1 := by
      rw [← hCw_map, Finset.card_map, hCw_eq, hZuv_card]
    have hCS_one : #(C ∩ S) = 1 := by lia
    obtain ⟨w, hwCS⟩ := Finset.card_eq_one.mp hCS_one
    have hw_mem : w ∈ C ∩ S := by rw [hwCS]; exact Finset.mem_singleton_self w
    have hu_mem_Cw : u ∈ Cw := by
      rw [hCw_eq]; exact Finset.mem_union_right _ (Finset.mem_insert_self u {v})
    have hv_mem_Cw : v ∈ Cw := by
      rw [hCw_eq]
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have huC : u.1 ∈ C := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hu_mem_Cw)).1
    have hvC : v.1 ∈ C := (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hv_mem_Cw)).1
    have hwC : w ∈ C := (Finset.mem_inter.mp hw_mem).1
    have hwS : w ∈ S := (Finset.mem_inter.mp hw_mem).2
    have huw_ne : u.1 ≠ w := fun h ↦ u.2 (h ▸ hwS)
    have hvw_ne : v.1 ≠ w := fun h ↦ v.2 (h ▸ hwS)
    have hadj_uw : G.Adj u.1 w := hC.isClique huC hwC huw_ne
    have hadj_vw : G.Adj v.1 w := hC.isClique hvC hwC hvw_ne
    exact hfne ((hnbr_unique u hwS hadj_uw).symm.trans (hnbr_unique v hwS hadj_vw))
  -- Combine `(♦)` and `(♥)` to verify transitivity of adjacency on distinct vertices in `G`.
  rw [SimpleGraph.isClusterGraph_iff]
  intro x y z hxy hyz hxz
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> by_cases hzS : z ∈ S
  · exact absurd hxy (hS.isIndepSet hxS hyS (G.ne_of_adj hxy))
  · exact absurd hxy (hS.isIndepSet hxS hyS (G.ne_of_adj hxy))
  · let y' : W := ⟨y, hyS⟩
    have hx_eq : x = nbr y' := hnbr_unique y' hxS hxy.symm
    have hz_eq : z = nbr y' := hnbr_unique y' hzS hyz
    exact absurd (hx_eq.trans hz_eq.symm) hxz
  · let y' : W := ⟨y, hyS⟩
    let z' : W := ⟨z, hzS⟩
    have hx_eq : x = nbr y' := hnbr_unique y' hxS hxy.symm
    have hcomp_yz : GS.connectedComponentMk y' = GS.connectedComponentMk z' :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (by exact hyz : GS.Adj y' z')
    have hnbr_eq' : nbr y' = nbr z' := hheart hcomp_yz
    rw [hx_eq, hnbr_eq']
    exact (hnbr_mem z').2.symm
  · exact absurd hyz (hS.isIndepSet hyS hzS (G.ne_of_adj hyz))
  · let x' : W := ⟨x, hxS⟩
    let z' : W := ⟨z, hzS⟩
    have hy_eq1 : y = nbr x' := hnbr_unique x' hyS hxy
    have hy_eq2 : y = nbr z' := hnbr_unique z' hyS hyz.symm
    have hcomp_xz : GS.connectedComponentMk x' = GS.connectedComponentMk z' := by
      by_contra hne_comp
      exact hdiamond hne_comp (hy_eq1.symm.trans hy_eq2)
    exact (isClusterGraph_iff_forall_reachable.mp hGS_clust)
      (ConnectedComponent.exact hcomp_xz) (fun h ↦ hxz (congrArg Subtype.val h))
  · let x' : W := ⟨x, hxS⟩
    let y' : W := ⟨y, hyS⟩
    have hz_eq : z = nbr y' := hnbr_unique y' hzS hyz
    have hcomp_xy : GS.connectedComponentMk x' = GS.connectedComponentMk y' :=
      ConnectedComponent.connectedComponentMk_eq_of_adj (by exact hxy : GS.Adj x' y')
    have hnbr_eq' : nbr x' = nbr y' := hheart hcomp_xy
    rw [hz_eq, ← hnbr_eq']
    exact (hnbr_mem x').2
  · let x' : W := ⟨x, hxS⟩
    let y' : W := ⟨y, hyS⟩
    let z' : W := ⟨z, hzS⟩
    exact (SimpleGraph.isClusterGraph_iff.mp hGS_clust) (u := x') (v := y') (w := z')
      hxy hyz (fun h ↦ hxz (congrArg Subtype.val h))

end InductiveHelpers

/-! ### 2. Main Theorems (`\label{mainthm}` and `\label{strongthm}`) -/

section MainTheorems

private lemma isClusterGraph_of_isMinEdge_indepNum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n r : ℕ}
    (hn : Fintype.card V = n) (hindep : G.indepNum = r)
    (hmin : ∀ ⦃G' : SimpleGraph V⦄ [DecidableRel G'.Adj],
      G'.indepNum = r → #G.edgeFinset ≤ #G'.edgeFinset) :
    G.IsClusterGraph := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hemp : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      have hind1 : G.IsIndepSet ({Classical.arbitrary V} : Finset V) := by simp
      have hpos : 1 ≤ G.indepNum := by simpa using hind1.card_le_indepNum
      lia
    have hbot : G = ⊥ := Subsingleton.elim _ _
    rw [hbot]; exact isClusterGraph_bot
  · have hrn : r ≤ Fintype.card V := hindep ▸ indepNum_le_card G
    obtain ⟨e⟩ := isMinEdge_indepNum_eq_imp_iso_compl_turanGraph hr1 hrn hindep hmin
    rw [hn] at e
    exact (Iso.isClusterGraph_iff e).mpr (isClusterGraph_compl_turanGraph n r)

/-- For all `n, k, t, r : ℕ`, every minimum `(n, k, t, r)`-graph is a cluster graph (a
vertex-disjoint union of cliques), covering both `1 ≤ t ≤ k ≤ n` and the relaxed regimes `k > n`
and `t > k`. -/
theorem isClusterGraph_of_isMinNKTRGraph {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k t r : ℕ} (hG : IsMinNKTRGraph G n k t r) :
    G.IsClusterGraph := by
  induction t generalizing V n k r with
  | zero =>
    refine isClusterGraph_of_isMinEdge_indepNum_eq hG.isNKTRGraph.isNKTGraph.card_eq
      hG.isNKTRGraph.indepNum_eq fun G' _ hindep' ↦ ?_
    exact (isMinNKTRGraph_iff.mp hG).2 (isNKTRGraph_iff.mpr
      ⟨isNKTGraph_zero_right.mpr hG.isNKTRGraph.isNKTGraph.card_eq, hindep'⟩)
  | succ t ih =>
    by_cases hkn : k ≤ n
    · by_cases htk : t + 1 ≤ k
      · rcases eq_or_lt_of_le (by lia : 1 ≤ t + 1) with ht1 | ht2
        · have ht0 : t = 0 := by lia
          subst ht0
          refine isClusterGraph_of_isMinEdge_indepNum_eq hG.isNKTRGraph.isNKTGraph.card_eq
            hG.isNKTRGraph.indepNum_eq fun G' _ hindep' ↦ ?_
          exact (isMinNKTRGraph_iff.mp hG).2 (isNKTRGraph_iff.mpr
            ⟨isNKTGraph_one_right.mpr ⟨hG.isNKTRGraph.isNKTGraph.card_eq, htk⟩, hindep'⟩)
        · by_cases hr_lt_bound : r < k - (t + 1) + 2
          · by_cases hr_turan : r * t < k
            · have hr1 : 1 ≤ r := by
                by_contra! hr0
                have hreq : r = 0 := by lia
                subst hreq
                have : Nonempty V := Fintype.card_pos_iff.mp
                  (by rw [hG.isNKTRGraph.isNKTGraph.card_eq]; lia)
                have hind1 : G.IsIndepSet ({Classical.arbitrary V} : Finset V) := by simp
                have hpos : 1 ≤ G.indepNum := by simpa using hind1.card_le_indepNum
                have := hG.isNKTRGraph.indepNum_eq
                lia
              have hrn : r ≤ n := by lia
              have hT_nktr : IsNKTRGraph (turanGraph n r)ᶜ n k (t + 1) r :=
                compl_turanGraph_isNKTRGraph hr1 hrn hr_turan
              have hG_le_T := hG.card_edgeFinset_le_of_isNKTRGraph hT_nktr
              refine isClusterGraph_of_isMinEdge_indepNum_eq hG.isNKTRGraph.isNKTGraph.card_eq
                hG.isNKTRGraph.indepNum_eq fun G' _ hindep' ↦ ?_
              have hfree : G'.IndepSetFree (r + 1) :=
                (indepNum_le_iff_indepSetFree G' r).mp hindep'.le
              let eV := Fintype.equivOfCardEq
                (hG.isNKTRGraph.isNKTGraph.card_eq.trans (Fintype.card_fin n).symm)
              have isoV : (turanGraph n r)ᶜ.comap eV ≃g (turanGraph n r)ᶜ := Iso.comap eV _
              have hturan := ((isMinEdge_indepSetFree_iff_iso_compl_turanGraph
                hG.isNKTRGraph.isNKTGraph.card_eq hr1).mpr ⟨isoV⟩).2 hfree
              rw [isoV.card_edgeFinset_eq] at hturan
              exact hG_le_T.trans hturan
            · exact inductive_step_of_isMinNKTRGraph
                (fun hH ↦ ih hH) ht2 htk hkn (not_lt.mp hr_turan) (by lia) hG
          · exfalso
            have hlt := hG.isNKTRGraph.isNKTGraph.indepNum_lt_of_two_le ht2 htk hkn
            rw [hG.isNKTRGraph.indepNum_eq] at hlt
            lia
      · exact absurd hG.isNKTRGraph.isNKTGraph (not_isNKTGraph_of_le_of_lt hkn (not_le.mp htk))
    · refine isClusterGraph_of_isMinEdge_indepNum_eq hG.isNKTRGraph.isNKTGraph.card_eq
        hG.isNKTRGraph.indepNum_eq fun G' _ hindep' ↦ ?_
      exact (isMinNKTRGraph_iff.mp hG).2 (isNKTRGraph_iff.mpr
        ⟨isNKTGraph_of_card_lt hG.isNKTRGraph.isNKTGraph.card_eq (not_le.mp hkn), hindep'⟩)

/-- Whenever an `(n, k, t, r)`-graph exists on `V`, there exists a minimum `(n, k, t, r)`-graph on
`V` that is a cluster graph. -/
theorem exists_isMinNKTRGraph_and_isClusterGraph {V : Type*} [Fintype V] {n k t r : ℕ}
    (h : ∃ G : SimpleGraph V, IsNKTRGraph G n k t r) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      IsMinNKTRGraph G n k t r ∧ G.IsClusterGraph := by
  obtain ⟨G, hdec, hmin⟩ := exists_isMinNKTRGraph_of_exists h
  exact ⟨G, hdec, hmin, isClusterGraph_of_isMinNKTRGraph hmin⟩

/-- For `1 ≤ t ≤ k ≤ n` and `1 ≤ r ≤ k - t + 1`, there exists a minimum `(n, k, t, r)`-graph on
`Fin n` that is a cluster graph. -/
theorem exists_isMinNKTRGraph_and_isClusterGraph_of_le {n k t r : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ k - t + 1) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      IsMinNKTRGraph G n k t r ∧ G.IsClusterGraph := by
  have hH := isNKTRGraph_bot_sum_top ht htk hkn hr1 hr
  let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hH.isNKTGraph.card_eq.symm)
  exact exists_isMinNKTRGraph_and_isClusterGraph
    ⟨_, (Iso.isNKTRGraph_iff (Iso.comap e _)).mpr hH⟩

/-- **Strong `(n, k, t)`-Conjecture**: every minimum `(n, k, t)`-graph is a cluster graph
(a vertex-disjoint union of cliques). -/
theorem isClusterGraph_of_isMinNKTGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k t : ℕ} (hG : IsMinNKTGraph G n k t) :
    G.IsClusterGraph :=
  isClusterGraph_of_isMinNKTRGraph hG.isMinNKTRGraph

/-- **Weak `(n, k, t)`-Conjecture**: whenever an `(n, k, t)`-graph exists on `V`, there exists a
minimum `(n, k, t)`-graph on `V` that is a cluster graph. -/
theorem exists_isMinNKTGraph_and_isClusterGraph {V : Type*} [Fintype V] {n k t : ℕ}
    (h : ∃ G : SimpleGraph V, IsNKTGraph G n k t) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      IsMinNKTGraph G n k t ∧ G.IsClusterGraph := by
  obtain ⟨G, hdec, hmin⟩ := exists_isMinNKTGraph_of_exists h
  exact ⟨G, hdec, hmin, isClusterGraph_of_isMinNKTGraph hmin⟩

/-- **Weak `(n, k, t)`-Conjecture on arbitrary finite vertex sets**: for any `V` with
`Fintype.card V = n` and `1 ≤ t ≤ k ≤ n`, there exists a minimum `(n, k, t)`-graph on `V` that is
a cluster graph. -/
theorem exists_isMinNKTGraph_and_isClusterGraph_of_card_eq {V : Type*} [Fintype V] {n k t : ℕ}
    (hn : Fintype.card V = n) (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      IsMinNKTGraph G n k t ∧ G.IsClusterGraph := by
  obtain ⟨G₀, hG₀⟩ := exists_isNKTGraph_of_le ht htk hkn
  let e := Fintype.equivFinOfCardEq hn
  exact exists_isMinNKTGraph_and_isClusterGraph
    ⟨G₀.comap e, (Iso.isNKTGraph_iff (Iso.comap e G₀)).mpr hG₀⟩

/-- **Weak `(n, k, t)`-Conjecture on `Fin n`**: for all `1 ≤ t ≤ k ≤ n`, there exists a minimum
`(n, k, t)`-graph on `Fin n` that is a cluster graph. -/
theorem exists_isMinNKTGraph_and_isClusterGraph_of_le {n k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      IsMinNKTGraph G n k t ∧ G.IsClusterGraph :=
  exists_isMinNKTGraph_and_isClusterGraph (exists_isNKTGraph_of_le ht htk hkn)

/-- Any two non-isomorphic minimum `(n, k, t)`-graphs (`1 ≤ t ≤ k ≤ n`) have distinct independence
numbers, without assuming upfront that either graph is a cluster graph. -/
theorem indepNum_ne_of_isMinNKTGraph_of_isEmpty_iso
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k t : ℕ}
    (h₁ : IsMinNKTGraph G₁ n k t) (h₂ : IsMinNKTGraph G₂ n k t)
    (ht : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n)
    (hiso : IsEmpty (G₁ ≃g G₂)) :
    G₁.indepNum ≠ G₂.indepNum :=
  IsMinNKTGraph.indepNum_ne_of_isEmpty_iso h₁ (isClusterGraph_of_isMinNKTGraph h₁)
    h₂ (isClusterGraph_of_isMinNKTGraph h₂) ht htk hkn hiso

end MainTheorems

end Papers.arxiv_2210_08370
