module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neethu P. K., Ullas Chandran S. V.,
   Julliano R. Nascimento, "On the monophonic convexity in complementary prisms",
   arXiv:2208.10215 (v2), https://arxiv.org/abs/2208.10215. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10215.Preliminaries
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Monophonic Convexity Number of Complementary Prisms

This module formalizes Section 3 of *On the monophonic convexity in complementary prisms*
(`arXiv:2208.10215v2`) by Neethu P. K., Ullas Chandran S. V., and Julliano R. Nascimento under
standard Lean axioms, determining `G.complementaryPrism.monophonicConvexityNum` for every finite
simple graph `G` and verifying an explicit `P₂ ⊔ P₂` witness for the statement discrepancy in
Theorem 3.2 when every component has order at least `2`.

## Main declarations

- `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_connected`:
  for connected `G` with connected complement `Gᶜ`,
  `G.complementaryPrism.monophonicConvexityNum = max G.cliqueNum G.indepNum`.
- `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_exists_isolated`:
  if `G` has an isolated vertex,
  `G.complementaryPrism.monophonicConvexityNum = 2 * Nat.card V - 1`.
- `monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet`:
  if `G` is disconnected and every vertex has nonempty neighborhood (minimum component order
  `k ≥ 2`), `G.complementaryPrism.monophonicConvexityNum = max G.cliqueNum G.indepNum`.
- `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_disconnected`:
  unified formula for disconnected `G`.
- `Papers.arxiv_2208_10215.disjointTwoEdges`,
  `Papers.arxiv_2208_10215.iInf_indepNum_component_disjointTwoEdges`,
  `Papers.arxiv_2208_10215.counterexample_thm_convexity_disconnected`:
  explicit `P₂ ⊔ P₂` witness where `min_i α(G_i) = 1` and `c_m(G\overline{G}) = 2 ≠ 3`.

## Source correspondence

- `main.tex` (`arXiv:2208.10215v2`, Section 3):
  - Theorem 3.1:
    `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_connected`, proved
    faithfully via Case 1 Claim 1 (`rightSet_eq_leftSet_of_connected`), Case 1 Claim 2 with
    Equation (1) (`compl_inter_neighborSet_subset_leftSet` and
    `isClique_or_isIndepSet_leftSet_of_connected`), Case 2
    (`isClique_leftSet_of_rightSet_eq_empty`), and Case 3
    (`isIndepSet_rightSet_of_leftSet_eq_empty`).
  - Theorem 3.2 (`k = 1` branch and repaired `k ≥ 2` branch; see `README.md` for details):
    `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_exists_isolated`,
    `monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet`,
    `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_disconnected`, and
    `Papers.arxiv_2208_10215.counterexample_thm_convexity_disconnected`.
-/

public section

namespace Papers.arxiv_2208_10215

open SimpleGraph

section SharedHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma isInducedPath_complementaryPrism_inr_inl_inl_inr {u v : V} (hadj : G.Adj u v) :
    (Walk.cons (by simp : G.complementaryPrism.Adj (.inr u) (.inl u))
      (Walk.cons (by simp [hadj] : G.complementaryPrism.Adj (.inl u) (.inl v))
        (Walk.cons (by simp :
          G.complementaryPrism.Adj (.inl v) (.inr v)) .nil))).IsInducedPath := by
  have huv : u ≠ v := hadj.ne
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [huv.symm]
  · simp only [Walk.length_cons, Walk.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [huv.symm, G.adj_comm]

private lemma isClique_leftSet_of_rightSet_eq_empty {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) (hR : rightSet S = ∅) :
    G.IsClique (leftSet S) := by
  intro u hu v hv huv
  by_contra hnadj
  let p := Walk.cons (by simp : G.complementaryPrism.Adj (.inl u) (.inr u))
    (Walk.cons (by simp [huv, hnadj] : G.complementaryPrism.Adj (.inr u) (.inr v))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v)) .nil))
  have hp : p.IsInducedPath := isInducedPath_complementaryPrism_four_of_not_adj huv hnadj
  have hinr : Sum.inr u ∈ G.complementaryPrism.monophonicInterval (.inl u) (.inl v) :=
    mem_monophonicInterval_iff.mpr ⟨p, hp, by simp [p]⟩
  have hmem : u ∈ rightSet S := hS (mem_leftSet_iff.mp hu) (mem_leftSet_iff.mp hv) hinr
  rw [hR] at hmem
  exact hmem

private lemma isIndepSet_rightSet_of_leftSet_eq_empty {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) (hL : leftSet S = ∅) :
    G.IsIndepSet (rightSet S) := by
  intro u hu v hv _ hadj
  let q := Walk.cons (by simp : G.complementaryPrism.Adj (.inr u) (.inl u))
    (Walk.cons (by simp [hadj] : G.complementaryPrism.Adj (.inl u) (.inl v))
      (Walk.cons (by simp : G.complementaryPrism.Adj (.inl v) (.inr v)) .nil))
  have hq : q.IsInducedPath := isInducedPath_complementaryPrism_inr_inl_inl_inr hadj
  have hinl : Sum.inl u ∈ G.complementaryPrism.monophonicInterval (.inr u) (.inr v) :=
    mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩
  have hmem : u ∈ leftSet S := hS (mem_rightSet_iff.mp hu) (mem_rightSet_iff.mp hv) hinl
  rw [hL] at hmem
  exact hmem

private lemma card_le_cliqueNum_of_isClique_leftSet [Finite V] {S : Finset (V ⊕ V)}
    (hR : rightSet (S : Set (V ⊕ V)) = ∅)
    (hcl : G.IsClique (leftSet (S : Set (V ⊕ V)))) : S.card ≤ G.cliqueNum := by
  classical
  let _ := Fintype.ofFinite V
  let T : Finset V := (leftSet (S : Set (V ⊕ V))).toFinset
  have hTcoe : (T : Set V) = leftSet (S : Set (V ⊕ V)) := Set.coe_toFinset _
  have hTcl : G.IsClique (T : Set V) := hTcoe ▸ hcl
  have hcard : S.card = T.card := by
    rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hR, Set.ncard_empty, add_zero,
      ← hTcoe, Set.ncard_coe_finset]
  exact hcard ▸ hTcl.card_le_cliqueNum

private lemma card_le_indepNum_of_isIndepSet_rightSet [Finite V] {S : Finset (V ⊕ V)}
    (hL : leftSet (S : Set (V ⊕ V)) = ∅)
    (hind : G.IsIndepSet (rightSet (S : Set (V ⊕ V)))) : S.card ≤ G.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  let T : Finset V := (rightSet (S : Set (V ⊕ V))).toFinset
  have hTcoe : (T : Set V) = rightSet (S : Set (V ⊕ V)) := Set.coe_toFinset _
  have hTind : G.IsIndepSet (T : Set V) := hTcoe ▸ hind
  have hcard : S.card = T.card := by
    rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hL, Set.ncard_empty, zero_add,
      ← hTcoe, Set.ncard_coe_finset]
  exact hcard ▸ hTind.card_le_indepNum

private lemma isMonophonicConvex_leftSet {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) : G.IsMonophonicConvex (leftSet S) := by
  rw [isMonophonicConvex_iff_forall_isInducedPath]
  intro u v hu hv p hp z hz
  have hq : (p.map G.complementaryPrismInl.toHom).IsInducedPath :=
    hp.map_embedding G.complementaryPrismInl
  have hsupp : Sum.inl z ∈ (p.map G.complementaryPrismInl.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨z, hz, rfl⟩
  exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hu) (mem_leftSet_iff.mp hv)
    (mem_monophonicInterval_iff.mpr ⟨_, hq, hsupp⟩)

private lemma isMonophonicConvex_compl_rightSet {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) : Gᶜ.IsMonophonicConvex (rightSet S) := by
  rw [isMonophonicConvex_iff_forall_isInducedPath]
  intro u v hu hv p hp z hz
  have hq : (p.map G.complementaryPrismInr.toHom).IsInducedPath :=
    hp.map_embedding G.complementaryPrismInr
  have hsupp : Sum.inr z ∈ (p.map G.complementaryPrismInr.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨z, hz, rfl⟩
  exact mem_rightSet_iff.mpr <| hS (mem_rightSet_iff.mp hu) (mem_rightSet_iff.mp hv)
    (mem_monophonicInterval_iff.mpr ⟨_, hq, hsupp⟩)

private lemma subsingleton_of_isIndepSet_of_isMonophonicConvex {H : SimpleGraph V}
    (hH : H.Connected) {A : Set V} (hind : H.IsIndepSet A) (hconv : H.IsMonophonicConvex A) :
    A.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨p, hp, -⟩ := hH.exists_isInducedPath_length_eq_dist x y
  have hpos : 0 < p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := Nat.eq_zero_of_not_pos h0
    exact hxy (Walk.eq_of_length_eq_zero hlen0)
  let w := p.getVert 1
  have hadj : H.Adj x w := by simpa using p.adj_getVert_succ (i := 0) hpos
  have hwA : w ∈ A := hconv hx hy (mem_monophonicInterval_iff.mpr ⟨p, hp, p.getVert_mem_support 1⟩)
  exact hind hx hwA hadj.ne hadj

private lemma two_le_cliqueNum_of_forall_nonempty_neighborSet [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hk : ∀ v : V, (G.neighborSet v).Nonempty) : 2 ≤ G.cliqueNum := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, huv⟩ := hk u
  have huv_adj : G.Adj u v := (mem_neighborSet G u v).mp huv
  let T : Finset V := {u, v}
  have hT : G.IsClique (T : Set V) := by
    intro a ha b hb hab
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact huv_adj
    · exact huv_adj.symm
    · exact (hab rfl).elim
  have hcard : T.card = 2 := Finset.card_pair huv_adj.ne
  exact hcard ▸ hT.card_le_cliqueNum

end SharedHelpers

section ConnectedCase

variable {V : Type*} {G : SimpleGraph V}

private lemma rightSet_eq_leftSet_of_connected (hG : G.Connected) (hGc : Gᶜ.Connected)
    {S : Set (V ⊕ V)} (hS : G.complementaryPrism.IsMonophonicConvex S)
    (hneL : (leftSet S).Nonempty) (hneR : (rightSet S).Nonempty) :
    rightSet S = leftSet S := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨u, hu⟩ := hneL
    obtain ⟨p, hp, -⟩ := hG.exists_isInducedPath_length_eq_dist u y
    have hq : ((p.map G.complementaryPrismInl.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl y) (.inr y)) .nil)).IsInducedPath :=
      hp.complementaryPrism_append_inr
    have hinl_supp : Sum.inl y ∈ ((p.map G.complementaryPrismInl.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl y) (.inr y)) .nil)).support :=
      (Walk.mem_support_append_iff _ _).mpr (.inr (Walk.start_mem_support _))
    exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hu) (mem_rightSet_iff.mp hy)
      (mem_monophonicInterval_iff.mpr ⟨_, hq, hinl_supp⟩)
  · intro x hx
    obtain ⟨v, hv⟩ := hneR
    obtain ⟨q, hq, -⟩ := hGc.exists_isInducedPath_length_eq_dist v x
    have hr : ((q.map G.complementaryPrismInr.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr x) (.inl x)) .nil)).IsInducedPath :=
      hq.complementaryPrism_compl_append_inl
    have hinr_supp : Sum.inr x ∈ ((q.map G.complementaryPrismInr.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr x) (.inl x)) .nil)).support :=
      (Walk.mem_support_append_iff _ _).mpr (.inr (Walk.start_mem_support _))
    exact mem_rightSet_iff.mpr <| hS (mem_rightSet_iff.mp hv) (mem_leftSet_iff.mp hx)
      (mem_monophonicInterval_iff.mpr ⟨_, hr, hinr_supp⟩)

private lemma compl_inter_neighborSet_subset_leftSet {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) (heq : rightSet S = leftSet S)
    {u v : V} (hu : u ∈ leftSet S) (hv : v ∈ leftSet S) (huv : G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v)ᶜ ⊆ leftSet S := by
  intro w hw
  rw [Set.mem_compl_iff, Set.mem_inter_iff, mem_neighborSet, mem_neighborSet, not_and] at hw
  by_cases hwu : w = u
  · exact hwu ▸ hu
  · by_cases hwv : w = v
    · exact hwv ▸ hv
    · by_cases huw : G.Adj u w
      · have hvw : ¬ G.Adj v w := hw huw
        have hwnv : ¬ G.Adj w v := fun h ↦ hvw h.symm
        let q := Walk.cons (by simp [huw] : G.complementaryPrism.Adj (.inl u) (.inl w))
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
            (Walk.cons (by simp [hwv, hwnv] :
              G.complementaryPrism.Adj (.inr w) (.inr v)) .nil))
        have hq : q.IsInducedPath :=
          isInducedPath_complementaryPrism_inl_inr_inr huw hwv hwnv
        have hvR : Sum.inr v ∈ S := mem_rightSet_iff.mp (heq ▸ hv)
        exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hu) hvR
          (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
      · by_cases hvw : G.Adj v w
        · have hwnu : ¬ G.Adj w u := fun h ↦ huw h.symm
          let q := Walk.cons (by simp [hvw] : G.complementaryPrism.Adj (.inl v) (.inl w))
            (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
              (Walk.cons (by simp [hwu, hwnu] :
                G.complementaryPrism.Adj (.inr w) (.inr u)) .nil))
          have hq : q.IsInducedPath :=
            isInducedPath_complementaryPrism_inl_inr_inr hvw hwu hwnu
          have huR : Sum.inr u ∈ S := mem_rightSet_iff.mp (heq ▸ hu)
          exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hv) huR
            (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
        · let q := Walk.cons (by simp [Ne.symm hwu, huw] :
              G.complementaryPrism.Adj (.inr u) (.inr w))
            (Walk.cons (by
                rw [complementaryPrism_adj_inr, compl_adj]
                exact ⟨hwv, fun h ↦ hvw h.symm⟩ :
              G.complementaryPrism.Adj (.inr w) (.inr v)) .nil)
          have hq : q.IsInducedPath :=
            isInducedPath_complementaryPrism_three_inr huv (Ne.symm hwu) (Ne.symm hwv) huw hvw
          have huR : Sum.inr u ∈ S := mem_rightSet_iff.mp (heq ▸ hu)
          have hvR : Sum.inr v ∈ S := mem_rightSet_iff.mp (heq ▸ hv)
          have hwR : w ∈ rightSet S :=
            mem_rightSet_iff.mpr <| hS huR hvR (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
          exact heq ▸ hwR

private lemma adj_of_mem_leftSet_of_adj {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) (hne : S ≠ Set.univ)
    (heq : rightSet S = leftSet S) {u v z : V}
    (hu : u ∈ leftSet S) (hv : v ∈ leftSet S) (huv : G.Adj u v)
    (hz : z ∈ leftSet S) (hzu : z ≠ u) : G.Adj u z := by
  by_contra hnadj
  have hinter : G.neighborSet u ∩ G.neighborSet v ⊆ leftSet S := by
    intro w ⟨huw, hvw⟩
    have huw' : G.Adj u w := (mem_neighborSet G u w).mp huw
    have hvw' : G.Adj v w := (mem_neighborSet G v w).mp hvw
    have hwz_ne : w ≠ z := fun h ↦ hnadj (h ▸ huw')
    by_cases hzw : G.Adj z w
    · have hwu : G.Adj w u := huw'.symm
      have hzn : ¬ G.Adj z u := fun h ↦ hnadj h.symm
      let p : G.Walk z u := Walk.cons hzw (Walk.cons hwu .nil)
      have hp : p.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff hzw hwu).mpr ⟨hzu, hzn⟩
      have hq : ((p.map G.complementaryPrismInl.toHom).append
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inl u) (.inr u)) .nil)).IsInducedPath :=
        hp.complementaryPrism_append_inr
      have hinl_w : Sum.inl w ∈ ((p.map G.complementaryPrismInl.toHom).append
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inl u) (.inr u)) .nil)).support := by
        refine (Walk.mem_support_append_iff _ _).mpr (.inl ?_)
        rw [Walk.support_map, List.mem_map]
        exact ⟨w, by simp [p], rfl⟩
      have huR : Sum.inr u ∈ S := mem_rightSet_iff.mp (heq ▸ hu)
      exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hz) huR
        (mem_monophonicInterval_iff.mpr ⟨_, hq, hinl_w⟩)
    · have hwz : ¬ G.Adj w z := fun h ↦ hzw h.symm
      let q := Walk.cons (by simp [hvw'] : G.complementaryPrism.Adj (.inl v) (.inl w))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
          (Walk.cons (by simp [hwz_ne, hwz] :
            G.complementaryPrism.Adj (.inr w) (.inr z)) .nil))
      have hq : q.IsInducedPath := isInducedPath_complementaryPrism_inl_inr_inr hvw' hwz_ne hwz
      have hzR : Sum.inr z ∈ S := mem_rightSet_iff.mp (heq ▸ hz)
      exact mem_leftSet_iff.mpr <| hS (mem_leftSet_iff.mp hv) hzR
        (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
  have hcompl := compl_inter_neighborSet_subset_leftSet hS heq hu hv huv
  have hL_univ : leftSet S = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    by_cases hw : w ∈ G.neighborSet u ∩ G.neighborSet v
    · exact hinter hw
    · exact hcompl hw
  have hR_univ : rightSet S = Set.univ := heq.trans hL_univ
  apply hne
  rw [← image_inl_leftSet_union_image_inr_rightSet S, hL_univ, hR_univ]
  ext (a | a) <;> simp

private lemma isClique_or_isIndepSet_leftSet_of_connected {S : Set (V ⊕ V)}
    (hS : G.complementaryPrism.IsMonophonicConvex S) (hne : S ≠ Set.univ)
    (heq : rightSet S = leftSet S) :
    G.IsClique (leftSet S) ∨ G.IsIndepSet (leftSet S) := by
  by_cases hind : G.IsIndepSet (leftSet S)
  · exact Or.inr hind
  · left
    have hex : ∃ u ∈ leftSet S, ∃ v ∈ leftSet S, G.Adj u v := by
      by_contra hno
      apply hind
      intro u hu v hv _ hadj
      exact hno ⟨u, hu, v, hv, hadj⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hex
    intro x hx y hy hxy
    by_cases hxu : x = u
    · subst hxu
      exact adj_of_mem_leftSet_of_adj hS hne heq hu hv huv hy hxy.symm
    · have hux : G.Adj u x := adj_of_mem_leftSet_of_adj hS hne heq hu hv huv hx hxu
      exact adj_of_mem_leftSet_of_adj hS hne heq hx hu hux.symm hy hxy.symm

private lemma card_eq_two_of_connected_case1 [Finite V] (hG : G.Connected) (hGc : Gᶜ.Connected)
    {S : Finset (V ⊕ V)} (hS : G.complementaryPrism.IsMonophonicConvex (S : Set (V ⊕ V)))
    (hne : (S : Set (V ⊕ V)) ≠ Set.univ)
    (hneL : (leftSet (S : Set (V ⊕ V))).Nonempty)
    (hneR : (rightSet (S : Set (V ⊕ V))).Nonempty) : S.card = 2 := by
  have heq : rightSet (S : Set (V ⊕ V)) = leftSet (S : Set (V ⊕ V)) :=
    rightSet_eq_leftSet_of_connected hG hGc hS hneL hneR
  have hsubL : (leftSet (S : Set (V ⊕ V))).Subsingleton := by
    rcases isClique_or_isIndepSet_leftSet_of_connected hS hne heq with hcl | hind
    · have hindR : Gᶜ.IsIndepSet (rightSet (S : Set (V ⊕ V))) := by
        intro a ha b hb hab hadj
        have hcl_ab := hcl (heq ▸ ha) (heq ▸ hb) hab
        exact ((compl_adj G a b).mp hadj).2 hcl_ab
      exact heq ▸ subsingleton_of_isIndepSet_of_isMonophonicConvex hGc hindR
        (isMonophonicConvex_compl_rightSet hS)
    · exact subsingleton_of_isIndepSet_of_isMonophonicConvex hG hind
        (isMonophonicConvex_leftSet hS)
  obtain ⟨u, hu⟩ := hneL
  have hLeq : leftSet (S : Set (V ⊕ V)) = {u} :=
    Set.Subset.antisymm (fun x hx ↦ hsubL hx hu) (Set.singleton_subset_iff.mpr hu)
  have hReq : rightSet (S : Set (V ⊕ V)) = {u} := heq.trans hLeq
  rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hLeq, hReq, Set.ncard_singleton]

/-- Monophonic convexity number of the complementary prism of a graph `G` when both `G` and `Gᶜ`
are connected: `c_m(G\overline{G}) = max(ω(G), α(G))`. -/
theorem monophonicConvexityNum_complementaryPrism_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hGc : Gᶜ.Connected) :
    G.complementaryPrism.monophonicConvexityNum = max G.cliqueNum G.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  have hneV : Nonempty V := hG.nonempty
  apply le_antisymm
  · by_cases hV1 : Fintype.card V ≤ 1
    · have hle1 : G.complementaryPrism.monophonicConvexityNum ≤ 1 := by
        refine G.complementaryPrism.monophonicConvexityNum_le_natCard_sub_one.trans ?_
        rw [Nat.card_eq_fintype_card, Fintype.card_sum]
        omega
      have h1cl : 1 ≤ G.cliqueNum := by
        obtain ⟨v⟩ := hneV
        have hsing : G.IsClique (({v} : Finset V) : Set V) := by simp
        exact hsing.card_le_cliqueNum
      exact hle1.trans (le_trans h1cl (le_max_left _ _))
    · have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have h2cl : 2 ≤ G.cliqueNum :=
        two_le_cliqueNum_of_forall_nonempty_neighborSet fun v ↦
          hG.preconnected.exists_adj_of_nontrivial v
      obtain ⟨S, hS, hcard⟩ := G.complementaryPrism.exists_finset_isProperMonophonicConvex_card_eq
      rw [← hcard]
      obtain ⟨hconv, hne_univ⟩ := isProperMonophonicConvex_iff.mp hS
      rcases (leftSet (S : Set (V ⊕ V))).eq_empty_or_nonempty with hL | hneL <;>
        rcases (rightSet (S : Set (V ⊕ V))).eq_empty_or_nonempty with hR | hneR
      · rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hL, hR, Set.ncard_empty]
        exact Nat.zero_le _
      · exact (card_le_indepNum_of_isIndepSet_rightSet hL
          (isIndepSet_rightSet_of_leftSet_eq_empty hconv hL)).trans (le_max_right _ _)
      · exact (card_le_cliqueNum_of_isClique_leftSet hR
          (isClique_leftSet_of_rightSet_eq_empty hconv hR)).trans (le_max_left _ _)
      · rw [card_eq_two_of_connected_case1 hG hGc hconv hne_univ hneL hneR]
        exact h2cl.trans (le_max_left _ _)
  · exact max_le G.cliqueNum_le_monophonicConvexityNum_complementaryPrism
      G.indepNum_le_monophonicConvexityNum_complementaryPrism

end ConnectedCase

section DisconnectedCase

variable {V : Type*} {G : SimpleGraph V}

private lemma card_eq_two_of_disconnected_case3 [Finite V]
    (hG : ¬ G.Connected) (hk : ∀ v : V, (G.neighborSet v).Nonempty)
    {S : Finset (V ⊕ V)} (hS : G.complementaryPrism.IsMonophonicConvex (S : Set (V ⊕ V)))
    (hne : (S : Set (V ⊕ V)) ≠ Set.univ)
    (hneL : (leftSet (S : Set (V ⊕ V))).Nonempty)
    (hneR : (rightSet (S : Set (V ⊕ V))).Nonempty) : S.card = 2 := by
  classical
  have hV : Nonempty V := ⟨hneL.choose⟩
  have hGc : Gᶜ.Connected := (SimpleGraph.connected_or_connected_compl (G := G)).resolve_left hG
  have hLR : leftSet (S : Set (V ⊕ V)) ⊆ rightSet (S : Set (V ⊕ V)) := by
    intro x hx
    obtain ⟨v, hv⟩ := hneR
    obtain ⟨q, hq, -⟩ := hGc.exists_isInducedPath_length_eq_dist v x
    have hr : ((q.map G.complementaryPrismInr.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr x) (.inl x)) .nil)).IsInducedPath :=
      hq.complementaryPrism_compl_append_inl
    have hinr_supp : Sum.inr x ∈ ((q.map G.complementaryPrismInr.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inr x) (.inl x)) .nil)).support :=
      (Walk.mem_support_append_iff _ _).mpr (.inr (Walk.start_mem_support _))
    exact mem_rightSet_iff.mpr <| hS (mem_rightSet_iff.mp hv) (mem_leftSet_iff.mp hx)
      (mem_monophonicInterval_iff.mpr ⟨_, hr, hinr_supp⟩)
  have hindL : G.IsIndepSet (leftSet (S : Set (V ⊕ V))) := by
    intro u hu w hw _ huw
    have huR : Sum.inr u ∈ (S : Set (V ⊕ V)) := mem_rightSet_iff.mp (hLR hu)
    have hwR : Sum.inr w ∈ (S : Set (V ⊕ V)) := mem_rightSet_iff.mp (hLR hw)
    have hnot_reach_R : ∀ z : V, ¬ G.Reachable u z → z ∈ rightSet (S : Set (V ⊕ V)) := by
      intro z hz
      have huz_ne : u ≠ z := fun h ↦ hz (h ▸ Reachable.rfl)
      have hwz_ne : w ≠ z := fun h ↦ hz (h ▸ huw.reachable)
      have huz : ¬ G.Adj u z := fun h ↦ hz h.reachable
      have hwz : ¬ G.Adj w z := fun h ↦ hz (huw.reachable.trans h.reachable)
      let q := Walk.cons (by simp [huz_ne, huz] : G.complementaryPrism.Adj (.inr u) (.inr z))
        (Walk.cons (by
            rw [complementaryPrism_adj_inr, compl_adj]
            exact ⟨hwz_ne.symm, fun h ↦ hwz h.symm⟩ :
          G.complementaryPrism.Adj (.inr z) (.inr w)) .nil)
      have hq : q.IsInducedPath :=
        isInducedPath_complementaryPrism_three_inr huw huz_ne hwz_ne huz hwz
      exact mem_rightSet_iff.mpr <| hS huR hwR (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : V, ¬ G.Reachable u z₀ := by
      by_contra! hall
      exact hG (@Connected.mk _ _ (fun a b ↦ (hall a).symm.trans (hall b)) hV)
    obtain ⟨z₁, hz₀₁_mem⟩ := hk z₀
    have hz₀₁ : G.Adj z₀ z₁ := (mem_neighborSet G z₀ z₁).mp hz₀₁_mem
    have hz₁ : ¬ G.Reachable u z₁ := fun hr ↦ hz₀ (hr.trans hz₀₁.symm.reachable)
    have hz₀R : Sum.inr z₀ ∈ (S : Set (V ⊕ V)) := mem_rightSet_iff.mp (hnot_reach_R z₀ hz₀)
    have hz₁R : Sum.inr z₁ ∈ (S : Set (V ⊕ V)) := mem_rightSet_iff.mp (hnot_reach_R z₁ hz₁)
    have hreach_R : ∀ y : V, G.Reachable u y → y ∈ rightSet (S : Set (V ⊕ V)) := by
      intro y hy
      have hzy : ¬ G.Reachable z₀ y := fun hr ↦ hz₀ (hy.trans hr.symm)
      have hz₀y_ne : z₀ ≠ y := fun h ↦ hzy (h ▸ Reachable.rfl)
      have hz₁y_ne : z₁ ≠ y := fun h ↦ hzy (h ▸ hz₀₁.reachable)
      have hz₀y : ¬ G.Adj z₀ y := fun h ↦ hzy h.reachable
      have hz₁y : ¬ G.Adj z₁ y := fun h ↦ hzy (hz₀₁.reachable.trans h.reachable)
      let q := Walk.cons (by simp [hz₀y_ne, hz₀y] : G.complementaryPrism.Adj (.inr z₀) (.inr y))
        (Walk.cons (by
            rw [complementaryPrism_adj_inr, compl_adj]
            exact ⟨hz₁y_ne.symm, fun h ↦ hz₁y h.symm⟩ :
          G.complementaryPrism.Adj (.inr y) (.inr z₁)) .nil)
      have hq : q.IsInducedPath :=
        isInducedPath_complementaryPrism_three_inr hz₀₁ hz₀y_ne hz₁y_ne hz₀y hz₁y
      exact mem_rightSet_iff.mpr <|
        hS hz₀R hz₁R (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
    have hR_univ : ∀ v : V, Sum.inr v ∈ (S : Set (V ⊕ V)) := fun v ↦
      if hr : G.Reachable u v then mem_rightSet_iff.mp (hreach_R v hr)
      else mem_rightSet_iff.mp (hnot_reach_R v hr)
    have hL_univ : ∀ v : V, Sum.inl v ∈ (S : Set (V ⊕ V)) := by
      intro v
      obtain ⟨v', hvv'_mem⟩ := hk v
      have hvv' : G.Adj v v' := (mem_neighborSet G v v').mp hvv'_mem
      let q := Walk.cons (by simp : G.complementaryPrism.Adj (.inr v) (.inl v))
        (Walk.cons (by simp [hvv'] : G.complementaryPrism.Adj (.inl v) (.inl v'))
          (Walk.cons (by simp : G.complementaryPrism.Adj (.inl v') (.inr v')) .nil))
      have hq : q.IsInducedPath := isInducedPath_complementaryPrism_inr_inl_inl_inr hvv'
      exact hS (hR_univ v) (hR_univ v') (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
    apply hne
    ext (v | v)
    · exact ⟨fun _ ↦ trivial, fun _ ↦ hL_univ v⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ hR_univ v⟩
  have hLR_eq : ∀ u ∈ leftSet (S : Set (V ⊕ V)), ∀ x ∈ rightSet (S : Set (V ⊕ V)), u = x := by
    intro u hu x hx
    have hreach : G.Reachable u x := by
      by_contra hnr
      obtain ⟨w, huw_mem⟩ := hk u
      have huw : G.Adj u w := (mem_neighborSet G u w).mp huw_mem
      have hwx_ne : w ≠ x := fun h ↦ hnr (h ▸ huw.reachable)
      have hwx : ¬ G.Adj w x := fun h ↦ hnr (huw.reachable.trans h.reachable)
      let q := Walk.cons (by simp [huw] : G.complementaryPrism.Adj (.inl u) (.inl w))
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl w) (.inr w))
          (Walk.cons (by simp [hwx_ne, hwx] :
            G.complementaryPrism.Adj (.inr w) (.inr x)) .nil))
      have hq : q.IsInducedPath := isInducedPath_complementaryPrism_inl_inr_inr huw hwx_ne hwx
      have hwL : w ∈ leftSet (S : Set (V ⊕ V)) := mem_leftSet_iff.mpr <|
        hS (mem_leftSet_iff.mp hu) (mem_rightSet_iff.mp hx)
          (mem_monophonicInterval_iff.mpr ⟨q, hq, by simp [q]⟩)
      exact hindL hu hwL huw.ne huw
    by_contra hux
    obtain ⟨p, hp, -⟩ := hreach.exists_isInducedPath_length_eq_dist
    have hpos : 0 < p.length := by
      by_contra h0
      exact hux (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
    let w := p.getVert 1
    have huw : G.Adj u w := by simpa using p.adj_getVert_succ (i := 0) hpos
    have hq : ((p.map G.complementaryPrismInl.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl x) (.inr x)) .nil)).IsInducedPath :=
      hp.complementaryPrism_append_inr
    have hinl_w : Sum.inl w ∈ ((p.map G.complementaryPrismInl.toHom).append
        (Walk.cons (by simp : G.complementaryPrism.Adj (.inl x) (.inr x)) .nil)).support := by
      refine (Walk.mem_support_append_iff _ _).mpr (.inl ?_)
      rw [Walk.support_map, List.mem_map]
      exact ⟨w, p.getVert_mem_support 1, rfl⟩
    have hwL : w ∈ leftSet (S : Set (V ⊕ V)) := mem_leftSet_iff.mpr <|
      hS (mem_leftSet_iff.mp hu) (mem_rightSet_iff.mp hx)
        (mem_monophonicInterval_iff.mpr ⟨_, hq, hinl_w⟩)
    exact hindL hu hwL huw.ne huw
  obtain ⟨u₀, hu₀⟩ := hneL
  obtain ⟨x₀, hx₀⟩ := hneR
  have hux₀ : u₀ = x₀ := hLR_eq u₀ hu₀ x₀ hx₀
  have hLeq : leftSet (S : Set (V ⊕ V)) = {u₀} :=
    Set.Subset.antisymm (fun u hu ↦ by rw [hLR_eq u hu x₀ hx₀, hux₀]; rfl)
      (Set.singleton_subset_iff.mpr hu₀)
  have hReq : rightSet (S : Set (V ⊕ V)) = {u₀} :=
    Set.Subset.antisymm (fun x hx ↦ by rw [← hLR_eq u₀ hu₀ x hx]; rfl)
      (Set.singleton_subset_iff.mpr (hux₀ ▸ hx₀))
  rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hLeq, hReq, Set.ncard_singleton]

/-- Monophonic convexity number of the complementary prism of a graph `G` containing an isolated
vertex: `c_m(G\overline{G}) = 2 * |V(G)| - 1`. -/
theorem monophonicConvexityNum_complementaryPrism_of_exists_isolated {V : Type*} [Finite V]
    {G : SimpleGraph V} (hiso : ∃ v : V, G.neighborSet v = ∅) :
    G.complementaryPrism.monophonicConvexityNum = 2 * Nat.card V - 1 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := hiso
  have hsimp : G.complementaryPrism.IsSimplicial (.inl v) :=
    (G.isSimplicial_complementaryPrism_inl_iff v).mpr hv
  rw [simplicial_monophonicConvexityNum hsimp, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum, two_mul]

/-- Monophonic convexity number of the complementary prism of a disconnected graph `G` in which
every vertex has at least one neighbor (equivalently every connected component has order at least
`2`): `c_m(G\overline{G}) = max(ω(G), α(G))`. -/
theorem monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) (hk : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.complementaryPrism.monophonicConvexityNum = max G.cliqueNum G.indepNum := by
  classical
  let _ := Fintype.ofFinite V
  apply le_antisymm
  · by_cases hV : Nonempty V
    · have h2cl : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_forall_nonempty_neighborSet hk
      obtain ⟨S, hS, hcard⟩ := G.complementaryPrism.exists_finset_isProperMonophonicConvex_card_eq
      rw [← hcard]
      obtain ⟨hconv, hne_univ⟩ := isProperMonophonicConvex_iff.mp hS
      rcases (leftSet (S : Set (V ⊕ V))).eq_empty_or_nonempty with hL | hneL <;>
        rcases (rightSet (S : Set (V ⊕ V))).eq_empty_or_nonempty with hR | hneR
      · rw [finset_card_eq_ncard_leftSet_add_ncard_rightSet S, hL, hR, Set.ncard_empty]
        exact Nat.zero_le _
      · exact (card_le_indepNum_of_isIndepSet_rightSet hL
          (isIndepSet_rightSet_of_leftSet_eq_empty hconv hL)).trans (le_max_right _ _)
      · exact (card_le_cliqueNum_of_isClique_leftSet hR
          (isClique_leftSet_of_rightSet_eq_empty hconv hR)).trans (le_max_left _ _)
      · rw [card_eq_two_of_disconnected_case3 hG hk hconv hne_univ hneL hneR]
        exact h2cl.trans (le_max_left _ _)
    · rw [not_nonempty_iff] at hV
      have hcard0 : Nat.card (V ⊕ V) = 0 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      have hle0 : G.complementaryPrism.monophonicConvexityNum ≤ 0 := by
        simpa [hcard0] using G.complementaryPrism.monophonicConvexityNum_le_natCard_sub_one
      exact hle0.trans (Nat.zero_le _)
  · exact max_le G.cliqueNum_le_monophonicConvexityNum_complementaryPrism
      G.indepNum_le_monophonicConvexityNum_complementaryPrism

attribute [local instance] Classical.propDecidable in
/-- Unified formula for the monophonic convexity number of the complementary prism of any
disconnected finite graph `G`. -/
theorem monophonicConvexityNum_complementaryPrism_of_disconnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : ¬ G.Connected) :
    G.complementaryPrism.monophonicConvexityNum =
      if ∃ v : V, G.neighborSet v = ∅ then 2 * Nat.card V - 1 else max G.cliqueNum G.indepNum := by
  split_ifs with hiso
  · exact monophonicConvexityNum_complementaryPrism_of_exists_isolated hiso
  · refine
      monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet hG ?_
    exact fun v ↦ Set.nonempty_iff_ne_empty.mpr fun hv ↦ hiso ⟨v, hv⟩

end DisconnectedCase

section Counterexample

/-- Disjoint union `P₂ ⊔ P₂` of two complete graphs on two vertices. -/
def disjointTwoEdges : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))

/-- Definitional equality for `disjointTwoEdges`. -/
theorem disjointTwoEdges_def :
    disjointTwoEdges = (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)) := by
  rfl

@[simp, grind =]
theorem disjointTwoEdges_adj_inl {a b : Fin 2} :
    disjointTwoEdges.Adj (.inl a) (.inl b) ↔ a ≠ b := by
  rw [disjointTwoEdges_def, sum_adj_inl, top_adj]

@[simp, grind =]
theorem disjointTwoEdges_adj_inr {a b : Fin 2} :
    disjointTwoEdges.Adj (.inr a) (.inr b) ↔ a ≠ b := by
  rw [disjointTwoEdges_def, sum_adj_inr, top_adj]

@[simp]
theorem disjointTwoEdges_not_adj_inl_inr (a b : Fin 2) :
    ¬ disjointTwoEdges.Adj (.inl a) (.inr b) := by
  rw [disjointTwoEdges_def]
  exact not_adj_sum_inl_inr a b

@[simp]
theorem disjointTwoEdges_not_adj_inr_inl (a b : Fin 2) :
    ¬ disjointTwoEdges.Adj (.inr a) (.inl b) :=
  fun h ↦ disjointTwoEdges_not_adj_inl_inr b a h.symm

/-- `disjointTwoEdges` (`P₂ ⊔ P₂`) is disconnected. -/
theorem not_connected_disjointTwoEdges : ¬ disjointTwoEdges.Connected := by
  rw [disjointTwoEdges_def]
  exact not_connected_sum

/-- Every vertex of `disjointTwoEdges` has a nonempty neighborhood (component order `k = 2`). -/
theorem forall_nonempty_neighborSet_disjointTwoEdges :
    ∀ v, (disjointTwoEdges.neighborSet v).Nonempty := by
  rintro (a | a)
  · refine ⟨.inl (a + 1), ?_⟩
    simp only [mem_neighborSet, disjointTwoEdges_adj_inl]
    fin_cases a <;> decide
  · refine ⟨.inr (a + 1), ?_⟩
    simp only [mem_neighborSet, disjointTwoEdges_adj_inr]
    fin_cases a <;> decide

/-- The clique number of `disjointTwoEdges` is `2`. -/
theorem cliqueNum_disjointTwoEdges : disjointTwoEdges.cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := disjointTwoEdges.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_cases hex : ∃ a : Fin 2, Sum.inl a ∈ S
    · obtain ⟨a, ha⟩ := hex
      have hsub : S ⊆ {.inl 0, .inl 1} := by
        rintro (x | x) hx
        · fin_cases x <;> simp
        · exact False.elim (disjointTwoEdges_not_adj_inl_inr a x
            (hS.isClique ha hx (by simp)))
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : S ⊆ {.inr 0, .inr 1} := by
        rintro (x | x) hx
        · exact False.elim (hex ⟨x, hx⟩)
        · fin_cases x <;> simp
      exact (Finset.card_le_card hsub).trans (by decide)
  · let T : Finset (Fin 2 ⊕ Fin 2) := {.inl 0, .inl 1}
    have hT : disjointTwoEdges.IsClique (T : Set (Fin 2 ⊕ Fin 2)) := by
      intro x hx y hy hxy
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · simp
      · simp
      · exact (hxy rfl).elim
    exact (by decide : 2 ≤ T.card).trans hT.card_le_cliqueNum

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] (S : Finset α) (a b : α)
    (hab : a ∈ S → b ∉ S) : (S ∩ {a, b}).card ≤ 1 := by
  by_cases ha : a ∈ S
  · have hsub : S ∩ {a, b} ⊆ {a} := fun x hx ↦ by
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.2.elim (· ▸ Finset.mem_singleton_self x) fun hxb ↦ (hab ha (hxb ▸ hx.1)).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : S ∩ {a, b} ⊆ {b} := fun x hx ↦ by
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.2.elim (fun hxa ↦ (ha (hxa ▸ hx.1)).elim) (· ▸ Finset.mem_singleton_self x)
    exact (Finset.card_le_card hsub).trans (by simp)

/-- The independence number of `disjointTwoEdges` is `2`. -/
theorem indepNum_disjointTwoEdges : disjointTwoEdges.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := disjointTwoEdges.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hc1 : (S ∩ {.inl 0, .inl 1}).card ≤ 1 :=
      card_inter_pair_le_one S (.inl 0) (.inl 1) fun h0 h1 ↦
        hS.isIndepSet h0 h1 (by simp) (by simp)
    have hc2 : (S ∩ {.inr 0, .inr 1}).card ≤ 1 :=
      card_inter_pair_le_one S (.inr 0) (.inr 1) fun h0 h1 ↦
        hS.isIndepSet h0 h1 (by simp) (by simp)
    have hS_union : S = (S ∩ {.inl 0, .inl 1}) ∪ (S ∩ {.inr 0, .inr 1}) := by
      ext (x | x) <;> fin_cases x <;> simp
    have hle := Finset.card_union_le (S ∩ {.inl 0, .inl 1}) (S ∩ {.inr 0, .inr 1})
    rw [← hS_union] at hle
    omega
  · let T : Finset (Fin 2 ⊕ Fin 2) := {.inl 0, .inr 0}
    have hT : disjointTwoEdges.IsIndepSet (T : Set (Fin 2 ⊕ Fin 2)) := by
      intro x hx y hy hxy
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · simp
      · simp
      · exact (hxy rfl).elim
    exact (by decide : 2 ≤ T.card).trans hT.card_le_indepNum

/-- The monophonic convexity number of the complementary prism of `disjointTwoEdges` is `2`. -/
theorem monophonicConvexityNum_complementaryPrism_disjointTwoEdges :
    disjointTwoEdges.complementaryPrism.monophonicConvexityNum = 2 := by
  rw [monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet
      not_connected_disjointTwoEdges forall_nonempty_neighborSet_disjointTwoEdges,
    cliqueNum_disjointTwoEdges, indepNum_disjointTwoEdges]
  simp

private lemma adj_of_reachable_disjointTwoEdges {x y : Fin 2 ⊕ Fin 2}
    (hr : disjointTwoEdges.Reachable x y) (hne : x ≠ y) : disjointTwoEdges.Adj x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · have hbc_adj := ih hbc
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
      · simp only [disjointTwoEdges_adj_inl, ne_eq, Sum.inl.injEq] at hne ⊢
        exact hne
      · exact (disjointTwoEdges_not_adj_inl_inr b c hbc_adj).elim
      · exact (disjointTwoEdges_not_adj_inl_inr a b hab).elim
      · exact (disjointTwoEdges_not_adj_inl_inr a b hab).elim
      · exact (disjointTwoEdges_not_adj_inr_inl a b hab).elim
      · exact (disjointTwoEdges_not_adj_inr_inl a b hab).elim
      · exact (disjointTwoEdges_not_adj_inr_inl b c hbc_adj).elim
      · simp only [disjointTwoEdges_adj_inr, ne_eq, Sum.inr.injEq] at hne ⊢
        exact hne

/-- Every connected component of `disjointTwoEdges` is a complete 2-vertex graph of independence
number `1`, so `min_i α(G_i) = 1`. -/
theorem iInf_indepNum_component_disjointTwoEdges :
    (⨅ C : disjointTwoEdges.ConnectedComponent, C.toSimpleGraph.indepNum) = 1 := by
  have hcomp : ∀ C : disjointTwoEdges.ConnectedComponent, C.toSimpleGraph.indepNum = 1 := by
    intro C
    have htop : C.toSimpleGraph = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [ConnectedComponent.toSimpleGraph_adj, top_adj, ne_eq, Subtype.mk.injEq]
      refine ⟨fun h ↦ h.ne, fun hne ↦ adj_of_reachable_disjointTwoEdges ?_ hne⟩
      exact C.reachable_of_mem_supp hx hy
    have hne : Nonempty C := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      exact ⟨⟨v, hv⟩⟩
    rw [htop, ← cliqueNum_compl, compl_top, cliqueNum_bot]
  have hne_cc : Nonempty disjointTwoEdges.ConnectedComponent :=
    ⟨disjointTwoEdges.connectedComponentMk (.inl 0)⟩
  simp [hcomp]

/-- Counterexample refuting the literal formula `max ω(G) (α(G) + 2 - min_i α(Gᵢ))` on
`disjointTwoEdges = P₂ ⊔ P₂` (`ω = α = 2`, `k = 2`, `min_i α(Gᵢ) = 1`, true value `2 ≠ 3`). -/
theorem counterexample_thm_convexity_disconnected :
    disjointTwoEdges.complementaryPrism.monophonicConvexityNum ≠
      max disjointTwoEdges.cliqueNum (disjointTwoEdges.indepNum + 2 -
        ⨅ C : disjointTwoEdges.ConnectedComponent, C.toSimpleGraph.indepNum) := by
  rw [monophonicConvexityNum_complementaryPrism_disjointTwoEdges, cliqueNum_disjointTwoEdges,
    indepNum_disjointTwoEdges, iInf_indepNum_component_disjointTwoEdges]
  decide

end Counterexample

end Papers.arxiv_2208_10215
