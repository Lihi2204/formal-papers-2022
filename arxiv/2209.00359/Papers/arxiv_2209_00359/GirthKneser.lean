module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Thankachy, Elias John Thomas, Ullas
   Chandran, James Tuite, Gabriele Di Stefano, Grahame Erskine, "On the Vertex Position Number
   of Graphs", arXiv:2209.00359, https://arxiv.org/abs/2209.00359. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2209_00359.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Girth Upper Bound, Petersen Witness, and Kneser Graph Vertex Position Numbers

Formalization of Section 3 (Theorem 3.7, Figure 3.1, and Theorem 3.8) of Thankachy, Thomas,
Chandran, Tuite, Di Stefano, and Erskine (`arXiv:2209.00359`) under standard Lean axioms:

1. **Girth upper bound (Theorem 3.7, )**: For a connected finite graph `G`
   of minimum degree at least `2` and girth `g`, letting `r = ⌊(g - 1) / 2⌋` and `N` be the
   number of vertices within distance `r - 1` of `u`, every `u`-position set intersects the
   closed `r`-ball in at most as many vertices as the `r`-th distance layer, yielding
   `p_u(G) ≤ |V(G)| - N`.
2. **Petersen graph tightness (Figure 3.1, )**: For the Petersen graph
   `P = K(5, 2)`, `P.girth = 5` and `\mathrm{vp}(P) = \mathrm{vp}^-(P) = \mathrm{gp}(P) = 6`,
   attaining equality `10 - (1 + 3) = 6` in Theorem 3.7.
3. **Kneser graphs (Theorem 3.8, )**: For every `k : ℕ` and all sufficiently
   large `n`, `\mathrm{vp}(K(n, k)) = \binom{n - k}{k}`.

## Main declarations

- `Papers.arxiv_2209_00359.vertexPositionNum_le_card_sub_ball_of_girth`,
  `Papers.arxiv_2209_00359.vertexPositionNum_le_card_sub_ball_of_minDegree`
- `Papers.arxiv_2209_00359.girth_kneserGraph_fin_five_two`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_kneserGraph_fin_five_two`,
  `Papers.arxiv_2209_00359.lowerVertexPositionNum_kneserGraph_fin_five_two`,
  `Papers.arxiv_2209_00359.generalPositionNum_kneserGraph_fin_five_two`,
  `Papers.arxiv_2209_00359.petersen_girth_bound_tight`
- `Papers.arxiv_2209_00359.vertexPositionNum_kneserGraph_eq`,
  `Papers.arxiv_2209_00359.connected_kneserGraph`,
  `Papers.arxiv_2209_00359.diam_kneserGraph_eq_two`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_kneserGraph_eventually`

## Source correspondence

All labels refer to `main.tex` (`arXiv:2209.00359`):
- `girth bound` (Theorem 3.7, lines 780–785): `vertexPositionNum_le_card_sub_ball_of_girth`,
  `vertexPositionNum_le_card_sub_ball_of_minDegree`.
- `fig:Petersen` (Figure 3.1, lines 786–830 & 837): `girth_kneserGraph_fin_five_two`,
  `upperVertexPositionNum_kneserGraph_fin_five_two`,
  `lowerVertexPositionNum_kneserGraph_fin_five_two`,
  `generalPositionNum_kneserGraph_fin_five_two`, `petersen_girth_bound_tight`.
- `thm:Kneser` (Theorem 3.8, lines 831–836): `vertexPositionNum_kneserGraph_eq`,
  `connected_kneserGraph`, `diam_kneserGraph_eq_two`,
  `upperVertexPositionNum_kneserGraph_eventually`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Girth Upper Bound (Theorem 3.7) -/

section GirthBound

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_eq_of_length_eq_dist_of_two_mul_lt_girth {u z : V}
    (p : G.Walk u z) (hp : p.length = G.dist u z) (hg : 2 * G.dist u z < G.girth) :
    ∀ (q : G.Walk u z), q.length = G.dist u z → p = q := by
  classical
  induction p with
  | nil =>
    intro q hq
    cases q with
    | nil => rfl
    | cons _ _ => simp at hq
  | @cons u w₁ z h₁ p' ih =>
    intro q hq
    cases q with
    | nil => simp at hp
    | @cons _ w₂ _ h₂ q' =>
      have hd₁ : p'.length = G.dist w₁ z := by
        have hadj_le : G.dist u w₁ ≤ 1 := by simpa using G.dist_le (Walk.cons h₁ .nil)
        have htri : G.dist u z ≤ G.dist u w₁ + G.dist w₁ z :=
          Reachable.dist_triangle_left ⟨Walk.cons h₁ .nil⟩ z
        have h2 : G.dist w₁ z ≤ p'.length := G.dist_le p'
        simp only [Walk.length_cons] at hp
        omega
      have hd₂ : q'.length = G.dist w₂ z := by
        have hadj_le : G.dist u w₂ ≤ 1 := by simpa using G.dist_le (Walk.cons h₂ .nil)
        have htri : G.dist u z ≤ G.dist u w₂ + G.dist w₂ z :=
          Reachable.dist_triangle_left ⟨Walk.cons h₂ .nil⟩ z
        have h2 : G.dist w₂ z ≤ q'.length := G.dist_le q'
        simp only [Walk.length_cons] at hq
        omega
      by_cases hw : w₁ = w₂
      · subst hw
        have hg' : 2 * G.dist w₁ z < G.girth := by
          simp only [Walk.length_cons] at hp
          omega
        obtain rfl := ih hd₁ hg' q' hd₂
        rfl
      · exfalso
        let r : G.Walk w₁ u := p'.append (q'.reverse.append (Walk.cons h₂.symm .nil))
        have hnot_edge : s(u, w₁) ∉ r.edges := by
          simp only [r, Walk.edges_append, List.mem_append, Walk.edges_cons, Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false]
          rintro (he1 | he2 | he3)
          · have htr : (Walk.cons h₁ p').IsTrail :=
              (Walk.isPath_of_length_eq_dist _ hp).isTrail
            exact ((Walk.isTrail_cons h₁ p').mp htr).2 he1
          · have hpa : (Walk.cons h₂ q').IsPath :=
              Walk.isPath_of_length_eq_dist _ hq
            have hu_not : u ∉ q'.support := ((Walk.cons_isPath_iff h₂ q').mp hpa).2
            have hu_mem : u ∈ q'.reverse.support :=
              q'.reverse.fst_mem_support_of_mem_edges he2
            rw [Walk.support_reverse, List.mem_reverse] at hu_mem
            exact hu_not hu_mem
          · rw [Sym2.eq_iff] at he3
            rcases he3 with ⟨_, h⟩ | ⟨_, h⟩
            · exact G.loopless.irrefl u (h ▸ h₁)
            · exact hw h
        have hcyc : (Walk.cons h₁ r.bypass).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          exact ⟨r.bypass_isPath, fun he ↦ hnot_edge (r.edges_bypass_subset_edges he)⟩
        have hle_girth : G.girth ≤ (Walk.cons h₁ r.bypass).length := hcyc.girth_le_length
        have hlen : (Walk.cons h₁ r.bypass).length ≤ 2 * G.dist u z := by
          calc (Walk.cons h₁ r.bypass).length = 1 + r.bypass.length := by simp [Nat.add_comm]
            _ ≤ 1 + r.length := Nat.add_le_add_left r.length_bypass_le_length 1
            _ = 1 + (p'.length + (q'.length + 1)) := by simp [r]
            _ = 2 * G.dist u z := by
              simp only [Walk.length_cons] at hp hq
              omega
        omega

private lemma eq_of_adj_of_dist_eq_of_two_mul_add_one_lt_girth {u x y : V}
    (hrx : G.Reachable u x) (hadj : G.Adj x y) (hdx : G.dist u x = G.dist u y)
    (hg : 2 * G.dist u x + 1 < G.girth) : False := by
  classical
  have hry : G.Reachable u y := hrx.trans hadj.reachable
  obtain ⟨p, hp⟩ := hrx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hry.exists_walk_length_eq_dist
  let r : G.Walk x y := p.reverse.append q
  have hnot_edge : s(y, x) ∉ r.edges := by
    simp only [r, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
    rintro (he1 | he2)
    · have hy_mem : y ∈ p.support := p.fst_mem_support_of_mem_edges he1
      obtain ⟨p₁, p₂, hcat⟩ := p.mem_support_iff_exists_append.mp hy_mem
      subst hcat
      have hlen1 : G.dist u y ≤ p₁.length := G.dist_le p₁
      simp only [Walk.length_append] at hp
      have hp₂_zero : p₂.length = 0 := by omega
      cases p₂ with
      | nil => exact G.loopless.irrefl _ hadj
      | cons _ _ => simp at hp₂_zero
    · have hx_mem : x ∈ q.support := q.snd_mem_support_of_mem_edges he2
      obtain ⟨q₁, q₂, hcat⟩ := q.mem_support_iff_exists_append.mp hx_mem
      subst hcat
      have hlen1 : G.dist u x ≤ q₁.length := G.dist_le q₁
      simp only [Walk.length_append] at hq
      have hq₂_zero : q₂.length = 0 := by omega
      cases q₂ with
      | nil => exact G.loopless.irrefl _ hadj
      | cons _ _ => simp at hq₂_zero
  have hcyc : (Walk.cons hadj.symm r.bypass).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨r.bypass_isPath, fun he ↦ hnot_edge (r.edges_bypass_subset_edges he)⟩
  have hle_girth : G.girth ≤ (Walk.cons hadj.symm r.bypass).length := hcyc.girth_le_length
  have hlen : (Walk.cons hadj.symm r.bypass).length ≤ 2 * G.dist u x + 1 := by
    calc (Walk.cons hadj.symm r.bypass).length = 1 + r.bypass.length := by simp [Nat.add_comm]
      _ ≤ 1 + r.length := Nat.add_le_add_left r.length_bypass_le_length 1
      _ = 1 + (p.length + q.length) := by simp [r]
      _ = 2 * G.dist u x + 1 := by omega
  omega

private lemma walk_exists_concat {u x : V} (p : G.Walk u x) (hp : 1 ≤ p.length) :
    ∃ (w : V) (p' : G.Walk u w) (hadj : G.Adj w x), p = p'.concat hadj := by
  induction p with
  | nil => simp at hp
  | @cons a b c hab q ih =>
    cases q with
    | nil => exact ⟨a, .nil, hab, rfl⟩
    | @cons _ d _ hbd q' =>
      obtain ⟨w, p', hadj, hq⟩ := ih (by simp)
      exact ⟨w, .cons hab p', hadj, by simp [hq]⟩

private lemma exists_adj_dist_eq_succ [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {r : ℕ} (hg : 2 * r + 1 ≤ G.girth) {u x : V} (hx : G.dist u x < r) :
    ∃ y : V, G.Adj x y ∧ G.dist u y = G.dist u x + 1 := by
  classical
  by_cases hd0 : G.dist u x = 0
  · obtain rfl : u = x := (hconn.dist_eq_zero_iff).mp hd0
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg u; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [mem_neighborFinset] at hy
    refine ⟨y, hy, ?_⟩
    rw [hd0, zero_add, G.dist_eq_one_iff_adj]
    exact hy
  · obtain ⟨p, hp⟩ := (hconn u x).exists_walk_length_eq_dist
    obtain ⟨w, p', hadj_wx, hcat⟩ := walk_exists_concat p (by omega)
    subst hcat
    simp only [Walk.length_concat] at hp
    have hdw : G.dist u w = p'.length := by
      have htri : G.dist u x ≤ G.dist u w + G.dist w x :=
        Reachable.dist_triangle_left ⟨p'⟩ x
      have hstep : G.dist w x ≤ 1 := by
        simpa using G.dist_le hadj_wx.toWalk
      have h2 : G.dist u w ≤ p'.length := G.dist_le p'
      omega
    have hcard_erase : 1 ≤ ((G.neighborFinset x).erase w).card := by
      have hmem : w ∈ G.neighborFinset x := by
        rw [mem_neighborFinset]
        exact hadj_wx.symm
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
      have := hdeg x
      omega
    obtain ⟨y, hy_erase⟩ := Finset.card_pos.mp hcard_erase
    obtain ⟨hyw, hy_mem⟩ := Finset.mem_erase.mp hy_erase
    have hadj_xy : G.Adj x y := by
      rw [mem_neighborFinset] at hy_mem
      exact hy_mem
    refine ⟨y, hadj_xy, ?_⟩
    rcases hadj_xy.diff_dist_adj (u := u) with heq | hsucc | hpred
    · exact (eq_of_adj_of_dist_eq_of_two_mul_add_one_lt_girth
        (hconn u x) hadj_xy heq.symm (by omega)).elim
    · exact hsucc
    · exfalso
      obtain ⟨q', hq'⟩ := (hconn u y).exists_walk_length_eq_dist
      have hwalk_eq : p'.concat hadj_wx = q'.concat hadj_xy.symm :=
        walk_eq_of_length_eq_dist_of_two_mul_lt_girth _ (by simp [hp]) (by omega) _
          (by simp [hq', hpred]; omega)
      have hpen := congrArg Walk.penultimate hwalk_eq
      simp only [Walk.penultimate_concat] at hpen
      exact hyw hpen.symm

private lemma exists_layer_geodesic [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    {r : ℕ} (hg : 2 * r + 1 ≤ G.girth) (u : V) :
    ∀ m : ℕ, ∀ x : V, G.dist u x ≤ r → r - G.dist u x = m →
      ∃ z : V, G.dist u z = r ∧ G.dist u x + G.dist x z = r := by
  intro m
  induction m with
  | zero =>
    intro x hx hm
    refine ⟨x, by omega, ?_⟩
    rw [G.dist_self]
    omega
  | succ m ih =>
    intro x hx hm
    obtain ⟨y, hadj, hdy⟩ := exists_adj_dist_eq_succ hconn hdeg hg (u := u) (x := x) (by omega)
    obtain ⟨z, hdz, hsum⟩ := ih y (by omega) (by omega)
    refine ⟨z, hdz, ?_⟩
    have htri1 : G.dist u z ≤ G.dist u x + G.dist x z :=
      (hconn u x).dist_triangle_left z
    have htri2 : G.dist x z ≤ 1 + G.dist y z := by
      have htr : G.dist x z ≤ G.dist x y + G.dist y z :=
        Reachable.dist_triangle_left ⟨Walk.cons hadj .nil⟩ z
      have hstep : G.dist x y ≤ 1 := by
        simpa using G.dist_le (Walk.cons hadj .nil)
      omega
    omega

/-- Theorem 3.7: If a connected finite graph `G` has girth `g` and
minimum degree at least `2`, and `N` is the number of vertices at distance at most
`⌊(g - 1) / 2⌋ - 1` from a vertex `u`, then `p_u(G) ≤ |V(G)| - N`. -/
theorem vertexPositionNum_le_card_sub_ball_of_girth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (u : V) :
    vertexPositionNum G u ≤
      Fintype.card V -
        (Finset.univ.filter fun v : V ↦ G.dist u v ≤ (G.girth - 1) / 2 - 1).card := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have htree : G.IsTree := ⟨hconn, hacyc⟩
    have hnt : Nontrivial V := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      have h1 : G.degree u < Fintype.card V := G.degree_lt_card_verts u
      have h2 := hdeg u
      omega
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    have := hdeg v
    omega
  have hg3 : 3 ≤ G.girth := G.three_le_girth hnot_acyc
  let r := (G.girth - 1) / 2
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    omega
  have hgr : 2 * r + 1 ≤ G.girth := by
    dsimp only [r]
    omega
  let B_prev : Finset V := Finset.univ.filter fun v : V ↦ G.dist u v ≤ r - 1
  let B_r : Finset V := Finset.univ.filter fun v : V ↦ G.dist u v ≤ r
  let L_r : Finset V := Finset.univ.filter fun v : V ↦ G.dist u v = r
  change vertexPositionNum G u ≤ Fintype.card V - B_prev.card
  have hBr_eq : B_r = B_prev ∪ L_r := by
    ext v
    simp only [B_r, B_prev, L_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj_BL : Disjoint B_prev L_r := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [B_prev, L_r, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  have hBr_card : B_r.card = B_prev.card + L_r.card := by
    rw [hBr_eq, Finset.card_union_of_disjoint hdisj_BL]
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G u
  rw [← hScard]
  have hS_inter_le : (S ∩ B_r).card ≤ L_r.card := by
    choose f hf using fun x : B_r ↦
      exists_layer_geodesic hconn hdeg hgr u (r - G.dist u x.1) x.1
        (Finset.mem_filter.mp x.2).2 rfl
    let g : {x : V // x ∈ S ∩ B_r} → L_r := fun x ↦
      ⟨f ⟨x.1, (Finset.mem_inter.mp x.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf ⟨x.1, (Finset.mem_inter.mp x.2).2⟩).1⟩⟩
    have hginj : Function.Injective g := by
      intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hgeq
      have hfz : f ⟨x₁, (Finset.mem_inter.mp hx₁).2⟩ = f ⟨x₂, (Finset.mem_inter.mp hx₂).2⟩ :=
        congrArg Subtype.val hgeq
      set z := f ⟨x₁, (Finset.mem_inter.mp hx₁).2⟩
      have hdz : G.dist u z = r := (hf ⟨x₁, (Finset.mem_inter.mp hx₁).2⟩).1
      have hsum₁ : G.dist u x₁ + G.dist x₁ z = r := (hf ⟨x₁, (Finset.mem_inter.mp hx₁).2⟩).2
      have hsum₂ : G.dist u x₂ + G.dist x₂ z = r :=
        hfz ▸ (hf ⟨x₂, (Finset.mem_inter.mp hx₂).2⟩).2
      suffices h : x₁ = x₂ from Subtype.ext h
      have hsymm_case : ∀ a b : V, a ∈ S → b ∈ S →
          G.dist u a + G.dist a z = r → G.dist u b + G.dist b z = r →
          G.dist u a ≤ G.dist u b → a = b := by
        intro a b haS hbS hsuma hsumb hle
        obtain ⟨pa, hpa⟩ := (hconn u a).exists_walk_length_eq_dist
        obtain ⟨qa, hqa⟩ := (hconn a z).exists_walk_length_eq_dist
        obtain ⟨pb, hpb⟩ := (hconn u b).exists_walk_length_eq_dist
        obtain ⟨qb, hqb⟩ := (hconn b z).exists_walk_length_eq_dist
        have hw_eq : pa.append qa = pb.append qb :=
          walk_eq_of_length_eq_dist_of_two_mul_lt_girth _
            (by simp [hpa, hqa, hsuma, hdz]) (by omega) _
            (by simp [hpb, hqb, hsumb, hdz])
        have ha_mem : a ∈ (pb.append qb).support := by
          rw [← hw_eq, Walk.support_append, List.mem_append]
          exact Or.inl pa.end_mem_support
        rw [Walk.support_append, List.mem_append] at ha_mem
        rcases ha_mem with ha_pb | ha_qb
        · have hgeo : pb.IsGeodesic :=
            (Walk.isGeodesic_iff_edist pb).mpr
              ((hconn u b).coe_dist_eq_edist ▸ congrArg Nat.cast hpb)
          exact hS hbS hgeo ha_pb haS
        · obtain ⟨q₁, q₂, hcat⟩ :=
            qb.mem_support_iff_exists_append.mp (List.mem_of_mem_tail ha_qb)
          subst hcat
          have hd_az : G.dist a z ≤ q₂.length := G.dist_le q₂
          simp only [Walk.length_append] at hqb
          have hq₁_zero : q₁.length = 0 := by omega
          cases q₁ with
          | nil => rfl
          | cons _ _ => simp at hq₁_zero
      rcases le_total (G.dist u x₁) (G.dist u x₂) with hle | hle
      · exact hsymm_case x₁ x₂ (Finset.mem_inter.mp hx₁).1 (Finset.mem_inter.mp hx₂).1
          hsum₁ hsum₂ hle
      · exact (hsymm_case x₂ x₁ (Finset.mem_inter.mp hx₂).1 (Finset.mem_inter.mp hx₁).1
          hsum₂ hsum₁ hle).symm
    have hcard_le := Fintype.card_le_of_injective g hginj
    simpa only [Fintype.card_coe] using hcard_le
  have hS_sdiff_le : (S \ B_r).card ≤ Fintype.card V - B_r.card := by
    have hsub : S \ B_r ⊆ Finset.univ \ B_r :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl
    calc (S \ B_r).card ≤ (Finset.univ \ B_r).card := Finset.card_le_card hsub
      _ = Fintype.card V - B_r.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B_r), Finset.card_univ]
  have hS_split : S.card = (S ∩ B_r).card + (S \ B_r).card :=
    (Finset.card_inter_add_card_sdiff S B_r).symm
  have hBr_le_V : B_r.card ≤ Fintype.card V := Finset.card_le_univ B_r
  omega

/-- Minimum-degree form of Theorem 3.7. -/
theorem vertexPositionNum_le_card_sub_ball_of_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hδ : 2 ≤ G.minDegree) (u : V) :
    vertexPositionNum G u ≤
      Fintype.card V -
        (Finset.univ.filter fun v : V ↦ G.dist u v ≤ (G.girth - 1) / 2 - 1).card :=
  vertexPositionNum_le_card_sub_ball_of_girth hconn
    (fun v ↦ hδ.trans (G.minDegree_le_degree v)) u

end GirthBound

/-! ### 2. Vertex-Transitivity, Diameter, and Girth of Kneser Graphs -/

section KneserGeneral

/-- For any `n, k : ℕ`, the Kneser graph `K(n, k)` is vertex-transitive via `kneserGraphIso`. -/
theorem exists_iso_kneserGraph_apply_eq (n k : ℕ)
    (s t : {s : Finset (Fin n) // s.card = k}) :
    ∃ e : Fin n ≃ Fin n, kneserGraphIso e k s = t := by
  classical
  have h1 : Fintype.card {x : Fin n // x ∈ s.1} = Fintype.card {x : Fin n // x ∈ t.1} := by
    simp [Fintype.card_coe, s.2, t.2]
  have h2 : Fintype.card {x : Fin n // x ∉ s.1} = Fintype.card {x : Fin n // x ∉ t.1} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, s.2, t.2]
  let e : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ s.1)).symm.trans
      (((Fintype.equivOfCardEq h1).sumCongr (Fintype.equivOfCardEq h2)).trans
        (Equiv.sumCompl (· ∈ t.1)))
  refine ⟨e, Subtype.ext ?_⟩
  ext y
  simp only [kneserGraphIso_apply_val, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsymm : (Equiv.sumCompl (· ∈ s.1)).symm x = Sum.inl ⟨x, hx⟩ :=
      (Equiv.sumCompl (· ∈ s.1)).symm_apply_apply (Sum.inl ⟨x, hx⟩)
    simp only [e, Equiv.trans_apply, hsymm]
    exact (Fintype.equivOfCardEq h1 ⟨x, hx⟩).2
  · intro hy
    let a := (Fintype.equivOfCardEq h1).symm ⟨y, hy⟩
    refine ⟨a.1, a.2, ?_⟩
    have hsymm : (Equiv.sumCompl (· ∈ s.1)).symm a.1 = Sum.inl a :=
      (Equiv.sumCompl (· ∈ s.1)).symm_apply_apply (Sum.inl a)
    simp only [e, Equiv.trans_apply, hsymm]
    exact congrArg Subtype.val ((Fintype.equivOfCardEq h1).apply_symm_apply ⟨y, hy⟩)

/-- Vertex-transitivity of `p_s(K(n, k))`. -/
theorem vertexPositionNum_kneserGraph_eq (n k : ℕ)
    (s t : {s : Finset (Fin n) // s.card = k}) :
    vertexPositionNum (kneserGraph (Fin n) k) s =
      vertexPositionNum (kneserGraph (Fin n) k) t := by
  obtain ⟨e, he⟩ := exists_iso_kneserGraph_apply_eq n k s t
  rw [← he]
  exact iso_vertexPositionNum_eq (kneserGraphIso e k) s

private lemma card_finset_subset_card_eq {n k : ℕ} (A : Finset (Fin n)) :
    (Finset.univ.filter fun s : {s : Finset (Fin n) // s.card = k} ↦ s.1 ⊆ A).card =
      A.card.choose k := by
  classical
  let e : {s : {s : Finset (Fin n) // s.card = k} // s.1 ⊆ A} ≃
      {w : Finset {x : Fin n // x ∈ A} // w.card = k} :=
    { toFun := fun s ↦ ⟨s.1.1.subtype (· ∈ A), by
        rw [Finset.card_subtype, Finset.filter_mem_eq_inter, Finset.inter_eq_left.mpr s.2, s.1.2]⟩
      invFun := fun w ↦ ⟨⟨w.1.map ⟨Subtype.val, Subtype.val_injective⟩, by simp [w.2]⟩, by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.2⟩
      left_inv := fun s ↦ Subtype.ext (Subtype.ext (by
        ext x
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
          exists_and_left, exists_prop, exists_eq_right_right]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, s.2 h⟩⟩))
      right_inv := fun w ↦ Subtype.ext (by
        ext ⟨x, hx⟩
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨by rintro ⟨⟨y, hy⟩, hmem, hyx⟩; cases hyx; exact hmem,
          fun hmem ↦ ⟨⟨x, hx⟩, hmem, rfl⟩⟩) }
  have h1 : (Finset.univ.filter fun s : {s : Finset (Fin n) // s.card = k} ↦ s.1 ⊆ A).card =
      Fintype.card {s : {s : Finset (Fin n) // s.card = k} // s.1 ⊆ A} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, card_finset_card_eq, Fintype.card_coe]

private lemma card_neighborFinset_kneserGraph {n k : ℕ} (hk : 1 ≤ k)
    (u : {s : Finset (Fin n) // s.card = k}) :
    ((kneserGraph (Fin n) k).neighborFinset u).card = (n - k).choose k := by
  classical
  have heq : (kneserGraph (Fin n) k).neighborFinset u =
      Finset.univ.filter fun v : {s : Finset (Fin n) // s.card = k} ↦
        v.1 ⊆ Finset.univ \ u.1 := by
    ext v
    simp only [mem_neighborFinset, kneserGraph_adj_iff_disjoint hk, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.subset_sdiff, Finset.subset_univ, disjoint_comm]
  rw [heq, card_finset_subset_card_eq, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ u.1), Finset.card_univ, Fintype.card_fin, u.2]

private lemma card_commonNeighbors_kneserGraph {n k : ℕ} (hk : 1 ≤ k)
    (u v : {s : Finset (Fin n) // s.card = k}) :
    (Finset.univ.filter fun w : {s : Finset (Fin n) // s.card = k} ↦
        (kneserGraph (Fin n) k).Adj u w ∧ (kneserGraph (Fin n) k).Adj w v).card =
      (Finset.univ \ (u.1 ∪ v.1)).card.choose k := by
  classical
  have heq : (Finset.univ.filter fun w : {s : Finset (Fin n) // s.card = k} ↦
        (kneserGraph (Fin n) k).Adj u w ∧ (kneserGraph (Fin n) k).Adj w v) =
      Finset.univ.filter fun w : {s : Finset (Fin n) // s.card = k} ↦
        w.1 ⊆ Finset.univ \ (u.1 ∪ v.1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, kneserGraph_adj_iff_disjoint hk,
      Finset.subset_sdiff, Finset.subset_univ, Finset.disjoint_union_right, disjoint_comm]
  rw [heq, card_finset_subset_card_eq]

private lemma edist_kneserGraph_eq_two_of_not_adj {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k - 1 ≤ n)
    {u v : {s : Finset (Fin n) // s.card = k}} (huv : u ≠ v)
    (hnadj : ¬ (kneserGraph (Fin n) k).Adj u v) :
    (kneserGraph (Fin n) k).edist u v = 2 := by
  classical
  rw [edist_eq_two_iff]
  refine ⟨huv, hnadj, ?_⟩
  have hndj : ¬ Disjoint u.1 v.1 := fun hdj ↦ hnadj ((kneserGraph_adj_iff_disjoint hk u v).mpr hdj)
  obtain ⟨a, hau, hav⟩ := Finset.not_disjoint_iff.mp hndj
  have hinter : 1 ≤ (u.1 ∩ v.1).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hau, hav⟩⟩
  have hle : (u.1 ∪ v.1).card ≤ 2 * k - 1 := by
    have hci := Finset.card_union_add_card_inter u.1 v.1
    rw [u.2, v.2] at hci
    omega
  have hcompl : k ≤ (Finset.univ \ (u.1 ∪ v.1)).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, hw_sub, hw_card⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨⟨w, hw_card⟩, ?_⟩
  rw [mem_commonNeighbors, kneserGraph_adj_iff_disjoint hk, kneserGraph_adj_iff_disjoint hk]
  have hdj := Finset.subset_sdiff.mp hw_sub
  rw [Finset.disjoint_union_right] at hdj
  exact ⟨hdj.2.1.symm, hdj.2.2.symm⟩

/-- For `1 ≤ k` and `3 * k - 1 ≤ n`, `K(n, k)` is connected. -/
theorem connected_kneserGraph {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k - 1 ≤ n) :
    (kneserGraph (Fin n) k).Connected := by
  classical
  let G := kneserGraph (Fin n) k
  have hadj_or_two : ∀ u v, G.edist u v ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · rw [G.edist_eq_one_iff_adj.mpr hadj]; norm_num
      · rw [edist_kneserGraph_eq_two_of_not_adj hk hn huv hadj]
  have hediam_le : G.ediam ≤ 2 := G.ediam_le_of_edist_le hadj_or_two
  have hediam_ne_top : G.ediam ≠ ⊤ := fun htop ↦ by
    rw [htop] at hediam_le
    exact absurd hediam_le (by decide)
  have hkn_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : Nonempty {s : Finset (Fin n) // s.card = k} := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hkn_univ
    exact ⟨⟨s, hs⟩⟩
  exact G.connected_of_ediam_ne_top hediam_ne_top

/-- For `2 ≤ k` and `3 * k ≤ n`, `K(n, k)` has diameter `2`. -/
theorem diam_kneserGraph_eq_two {n k : ℕ} (hk2 : 2 ≤ k) (hn : 3 * k ≤ n) :
    (kneserGraph (Fin n) k).diam = 2 := by
  classical
  have hk : 1 ≤ k := by omega
  let G := kneserGraph (Fin n) k
  have hadj_or_two : ∀ u v, G.edist u v ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · rw [G.edist_eq_one_iff_adj.mpr hadj]; norm_num
      · rw [edist_kneserGraph_eq_two_of_not_adj hk (by omega) huv hadj]
  have hediam_le : G.ediam ≤ 2 := G.ediam_le_of_edist_le hadj_or_two
  have hediam_ne_top : G.ediam ≠ ⊤ := fun htop ↦ by
    rw [htop] at hediam_le
    exact absurd hediam_le (by decide)
  have hkn_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq hkn_univ
  let u₀ : {s : Finset (Fin n) // s.card = k} := ⟨u, hu⟩
  have hcompl_card : k ≤ (Finset.univ \ u₀.1).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, u₀.2]
    omega
  obtain ⟨v, hv_sub, hv_card⟩ := Finset.exists_subset_card_eq hcompl_card
  obtain ⟨a, ha_u⟩ := Finset.card_pos.mp (by rw [u₀.2]; omega : 0 < u₀.1.card)
  obtain ⟨b, hb_v⟩ := Finset.card_pos.mp (by rw [hv_card]; omega : 0 < v.card)
  let w₀ : {s : Finset (Fin n) // s.card = k} := ⟨insert a (v.erase b), by
    have ha_not_v : a ∉ v.erase b := fun h ↦
      (Finset.mem_sdiff.mp (hv_sub (Finset.mem_of_mem_erase h))).2 ha_u
    rw [Finset.card_insert_of_notMem ha_not_v, Finset.card_erase_of_mem hb_v, hv_card]
    omega⟩
  have hne_uw : u₀ ≠ w₀ := by
    intro heq
    have hw_sub_u : w₀.1 ⊆ u₀.1 := by rw [← heq]
    have hsub_er : v.erase b ⊆ u₀.1 := fun x hx ↦ hw_sub_u (Finset.mem_insert_of_mem hx)
    have hdisj_er : Disjoint (v.erase b) u₀.1 :=
      Disjoint.mono_left (Finset.erase_subset b v) (Finset.subset_sdiff.mp hv_sub).2
    have h0 := Finset.disjoint_iff_inter_eq_empty.mp hdisj_er
    rw [Finset.inter_eq_left.mpr hsub_er] at h0
    have hc : (v.erase b).card = k - 1 := by
      rw [Finset.card_erase_of_mem hb_v, hv_card]
    rw [h0, Finset.card_empty] at hc
    omega
  have hnadj_uw : ¬ G.Adj u₀ w₀ := by
    rw [kneserGraph_adj_iff_disjoint hk, Finset.disjoint_left]
    exact fun h ↦ h ha_u (Finset.mem_insert_self a _)
  have hed2 : G.edist u₀ w₀ = 2 := edist_kneserGraph_eq_two_of_not_adj hk (by omega) hne_uw hnadj_uw
  have hediam_eq : G.ediam = 2 := le_antisymm hediam_le (hed2 ▸ G.edist_le_ediam)
  have hcast : (G.diam : ℕ∞) = 2 := (G.natCast_diam_eq_ediam_iff.mpr hediam_ne_top).trans hediam_eq
  exact Nat.cast_injective hcast

end KneserGeneral

/-! ### 3. Petersen Graph Tightness Witness (Figure 3.1) -/

section PetersenWitness

private abbrev PetersenVert := {s : Finset (Fin 5) // s.card = 2}

local instance instNonemptyPetersenVert : Nonempty {s : Finset (Fin 5) // s.card = 2} :=
  ⟨⟨{0, 1}, by decide⟩⟩

/-- Figure 3.1: The Petersen graph `P = K(5, 2)` has girth `5`. -/
theorem girth_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).girth = 5 := by
  let P := kneserGraph (Fin 5) 2
  have hle5 : P.girth ≤ 5 := by
    let v0 : PetersenVert := ⟨{0, 1}, by decide⟩
    let v1 : PetersenVert := ⟨{2, 3}, by decide⟩
    let v2 : PetersenVert := ⟨{4, 0}, by decide⟩
    let v3 : PetersenVert := ⟨{1, 2}, by decide⟩
    let v4 : PetersenVert := ⟨{3, 4}, by decide⟩
    let c : P.Walk v0 v0 :=
      Walk.cons (v := v1) (by decide) (Walk.cons (v := v2) (by decide)
        (Walk.cons (v := v3) (by decide) (Walk.cons (v := v4) (by decide)
          (Walk.cons (v := v0) (by decide) .nil))))
    have hc : c.IsCycle := ⟨⟨Walk.IsTrail.mk (by decide), by simp [c]⟩, by decide⟩
    exact hc.girth_le_length
  have hnot_acyc : ¬ P.IsAcyclic := by
    intro hacyc
    let v0 : PetersenVert := ⟨{0, 1}, by decide⟩
    let v1 : PetersenVert := ⟨{2, 3}, by decide⟩
    let v2 : PetersenVert := ⟨{4, 0}, by decide⟩
    let v3 : PetersenVert := ⟨{1, 2}, by decide⟩
    let v4 : PetersenVert := ⟨{3, 4}, by decide⟩
    let c : P.Walk v0 v0 :=
      Walk.cons (v := v1) (by decide) (Walk.cons (v := v2) (by decide)
        (Walk.cons (v := v3) (by decide) (Walk.cons (v := v4) (by decide)
          (Walk.cons (v := v0) (by decide) .nil))))
    exact hacyc c ⟨⟨Walk.IsTrail.mk (by decide), by simp [c]⟩, by decide⟩
  have hge3 : 3 ≤ P.girth := P.three_le_girth hnot_acyc
  dsimp only [P] at hle5 hge3
  refine le_antisymm hle5 ?_
  by_contra hlt5
  obtain ⟨a, w, hw_cyc, hw_len⟩ := P.exists_girth_eq_length.mpr hnot_acyc
  dsimp only [P] at hw_len
  have hw_34 : w.length = 3 ∨ w.length = 4 := by omega
  rcases hw_34 with h3 | h4
  · cases w with
    | nil => simp at h3
    | @cons _ b _ hab w1 =>
      cases w1 with
      | nil => simp at h3
      | @cons _ c _ hbc w2 =>
        cases w2 with
        | nil => simp at h3
        | @cons _ _ _ hca w3 =>
          cases w3 with
          | nil =>
            have hd1 : Disjoint a.1 b.1 := hab.2
            have hd2 : Disjoint b.1 c.1 := hbc.2
            have hd3 : Disjoint c.1 a.1 := hca.2
            have hu : ((a.1 ∪ b.1) ∪ c.1).card = 6 := by
              rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd1, a.2, b.2, c.2]
              rw [Finset.disjoint_union_left]
              exact ⟨hd3.symm, hd2⟩
            have hle : ((a.1 ∪ b.1) ∪ c.1).card ≤ 5 := by
              simpa using ((a.1 ∪ b.1) ∪ c.1).card_le_univ
            omega
          | cons _ _ => simp at h3
  · cases w with
    | nil => simp at h4
    | @cons _ b _ hab w1 =>
      cases w1 with
      | nil => simp at h4
      | @cons _ c _ hbc w2 =>
        cases w2 with
        | nil => simp at h4
        | @cons _ d _ hcd w3 =>
          cases w3 with
          | nil => simp at h4
          | @cons _ _ _ hda w4 =>
            cases w4 with
            | nil =>
              have hnodup := hw_cyc.support_nodup
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
              have hbd : b ≠ d := hnodup.1.2.1
              have hca : c ≠ a := hnodup.2.1.2
              have hsub_a : a.1 ⊆ Finset.univ \ (b.1 ∪ d.1) := by
                rw [Finset.subset_sdiff, Finset.disjoint_union_right]
                exact ⟨Finset.subset_univ _, hab.2, hda.2.symm⟩
              have hsub_c : c.1 ⊆ Finset.univ \ (b.1 ∪ d.1) := by
                rw [Finset.subset_sdiff, Finset.disjoint_union_right]
                exact ⟨Finset.subset_univ _, hbc.2.symm, hcd.2⟩
              have hbd_union : 3 ≤ (b.1 ∪ d.1).card := by
                by_contra hlt3
                have hle2 : (b.1 ∪ d.1).card ≤ 2 := by omega
                have hbeq : b.1 = b.1 ∪ d.1 :=
                  Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [b.2]; omega)
                have hdeq : d.1 = b.1 ∪ d.1 :=
                  Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [d.2]; omega)
                exact hbd (Subtype.ext (hbeq.trans hdeq.symm))
              have hcompl_card : (Finset.univ \ (b.1 ∪ d.1)).card ≤ 2 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin]
                omega
              have ha_eq : a.1 = Finset.univ \ (b.1 ∪ d.1) :=
                Finset.eq_of_subset_of_card_le hsub_a (by rw [a.2]; omega)
              have hc_eq : c.1 = Finset.univ \ (b.1 ∪ d.1) :=
                Finset.eq_of_subset_of_card_le hsub_c (by rw [c.2]; omega)
              exact hca (Subtype.ext (hc_eq.trans ha_eq.symm))
            | cons _ _ => simp at h4

private lemma vertexPositionNum_kneserGraph_fin_five_two_base :
    vertexPositionNum (kneserGraph (Fin 5) 2) ⟨{0, 1}, by decide⟩ = 6 := by
  let P := kneserGraph (Fin 5) 2
  let u0 : PetersenVert := ⟨{0, 1}, by decide⟩
  apply le_antisymm
  · have hconn : P.Connected := connected_kneserGraph (n := 5) (k := 2) (by omega) (by decide)
    have hdeg : ∀ v : PetersenVert, 2 ≤ P.degree v := by
      intro v
      rw [← card_neighborFinset_eq_degree,
        card_neighborFinset_kneserGraph (n := 5) (k := 2) (by omega)]
      decide
    have hth := vertexPositionNum_le_card_sub_ball_of_girth hconn hdeg u0
    rw [girth_kneserGraph_fin_five_two, card_finset_card_eq, Fintype.card_fin] at hth
    have hball :
        (Finset.univ.filter fun v : PetersenVert ↦ P.dist u0 v ≤ (5 - 1) / 2 - 1).card = 4 := by
      have heq : (Finset.univ.filter fun v : PetersenVert ↦ P.dist u0 v ≤ (5 - 1) / 2 - 1) =
          insert u0 (P.neighborFinset u0) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          mem_neighborFinset]
        have h1 : (5 - 1) / 2 - 1 = 1 := by decide
        have hcast : (P.dist u0 v : ℕ∞) ≤ 1 ↔ P.dist u0 v ≤ 1 :=
          Nat.cast_le (m := P.dist u0 v) (n := 1)
        rw [h1, ← hcast, (hconn u0 v).coe_dist_eq_edist, P.edist_le_one_iff_adj_or_eq,
          eq_comm, or_comm]
      rw [heq, Finset.card_insert_of_notMem (by simp),
        card_neighborFinset_kneserGraph (n := 5) (k := 2) (by omega)]
      decide
    rw [hball] at hth
    exact hth
  · let L2 : Finset PetersenVert :=
      {⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 4}, by decide⟩,
       ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 4}, by decide⟩}
    have hL2_card : L2.card = 6 := by decide
    have hL2_pos : IsVertexPositionSet P u0 (L2 : Set PetersenVert) := by
      refine (isVertexPositionSet_edist_eq P u0 2).mono fun v hv ↦ ?_
      simp only [Finset.mem_coe, L2, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp only [P, u0]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
          (by decide) (by decide)
    rw [← hL2_card]
    exact hL2_pos.card_le_vertexPositionNum

/-- Figure 3.1: `\mathrm{vp}(K(5, 2)) = 6`. -/
theorem upperVertexPositionNum_kneserGraph_fin_five_two :
    upperVertexPositionNum (kneserGraph (Fin 5) 2) = 6 := by
  let u0 : PetersenVert := ⟨{0, 1}, by decide⟩
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [vertexPositionNum_kneserGraph_eq 5 2 v u0]
    exact vertexPositionNum_kneserGraph_fin_five_two_base.le
  · rw [← vertexPositionNum_kneserGraph_fin_five_two_base]
    exact vertexPositionNum_le_upperVertexPositionNum (kneserGraph (Fin 5) 2) u0

/-- Figure 3.1: `\mathrm{vp}^-(K(5, 2)) = 6`. -/
theorem lowerVertexPositionNum_kneserGraph_fin_five_two :
    lowerVertexPositionNum (kneserGraph (Fin 5) 2) = 6 := by
  let u0 : PetersenVert := ⟨{0, 1}, by decide⟩
  apply le_antisymm
  · rw [← vertexPositionNum_kneserGraph_fin_five_two_base]
    exact lowerVertexPositionNum_le_vertexPositionNum (kneserGraph (Fin 5) 2) u0
  · obtain ⟨v, hv⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum (kneserGraph (Fin 5) 2)
    rw [← hv, vertexPositionNum_kneserGraph_eq 5 2 v u0]
    exact vertexPositionNum_kneserGraph_fin_five_two_base.ge

/-- Figure 3.1 (, line 837): `\mathrm{gp}(K(5, 2)) = 6`. -/
theorem generalPositionNum_kneserGraph_fin_five_two :
    generalPositionNum (kneserGraph (Fin 5) 2) = 6 := by
  classical
  let P := kneserGraph (Fin 5) 2
  apply le_antisymm
  · have hle7 : generalPositionNum P ≤ 7 := by
      have h1 := generalPositionNum_sub_one_le_upperVertexPositionNum P
      rw [upperVertexPositionNum_kneserGraph_fin_five_two] at h1
      omega
    change generalPositionNum P ≤ 6
    by_contra hgt6
    have hge7 : 7 ≤ generalPositionNum P := by omega
    let F := Finset.univ.powerset.filter fun S : Finset PetersenVert ↦
      IsGeneralPositionSet P (S : Set PetersenVert)
    have hFne : F.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      intro _ _ hx _ _ _ _
      simp only [Finset.coe_empty, Set.mem_empty_iff_false] at hx
    obtain ⟨S, hSF, hmax⟩ := Finset.exists_mem_eq_sup F hFne Finset.card
    have hS : IsGeneralPositionSet P (S : Set PetersenVert) := (Finset.mem_filter.mp hSF).2
    have hgp_eq : generalPositionNum P = S.card := hmax
    have hScard7 : 7 ≤ S.card := by omega
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let u0 : PetersenVert := ⟨{0, 1}, by decide⟩
    obtain ⟨e, he⟩ := exists_iso_kneserGraph_apply_eq 5 2 u u0
    let iso := kneserGraphIso e 2
    let T : Finset PetersenVert := S.map iso.toEquiv.toEmbedding
    have hu0T : u0 ∈ T := Finset.mem_map.mpr ⟨u, huS, he⟩
    have hTcard : 7 ≤ T.card := by simpa [T] using hScard7
    have hT_gp : IsGeneralPositionSet P (T : Set PetersenVert) := by
      intro x y hx hy p hp z hz hzT
      dsimp only [T] at hx hy hzT
      rw [Finset.coe_map, Equiv.coe_toEmbedding] at hx hy hzT
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      obtain ⟨z', hz', rfl⟩ := hzT
      let q : P.Walk x' y' :=
        (p.map iso.symm.toHom).copy (iso.symm_apply_apply x') (iso.symm_apply_apply y')
      have hq : q.IsGeodesic := by
        rw [Walk.isGeodesic_iff_edist] at hp ⊢
        simpa [q, iso.symm.edist_eq] using hp
      have hz'_supp : z' ∈ q.support := by
        simp only [q, Walk.support_copy, Walk.support_map]
        exact List.mem_map.mpr ⟨iso z', hz, iso.symm_apply_apply z'⟩
      rcases hS hx' hy' hq hz'_supp hz' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hTu0_pos :
        IsVertexPositionSet P u0 ((T.erase u0 : Finset PetersenVert) : Set PetersenVert) := by
      intro y hy p hp z hz hzT
      rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hy hzT
      rcases hT_gp hu0T hy.1 hp hz hzT.1 with rfl | rfl
      · exact (hzT.2 rfl).elim
      · rfl
    have herase_card : (T.erase u0).card = 6 := by
      have hle6 : (T.erase u0).card ≤ 6 := by
        rw [← vertexPositionNum_kneserGraph_fin_five_two_base]
        exact hTu0_pos.card_le_vertexPositionNum
      rw [Finset.card_erase_of_mem hu0T] at hle6 ⊢
      omega
    have hsub_u0 : T.erase u0 ⊆ Finset.univ.erase u0 :=
      Finset.erase_subset_erase u0 (Finset.subset_univ T)
    let w1 : PetersenVert := ⟨{2, 3}, by decide⟩
    let w2 : PetersenVert := ⟨{2, 4}, by decide⟩
    let w3 : PetersenVert := ⟨{3, 4}, by decide⟩
    let a1 : PetersenVert := ⟨{0, 4}, by decide⟩
    let b1 : PetersenVert := ⟨{1, 4}, by decide⟩
    let a2 : PetersenVert := ⟨{0, 3}, by decide⟩
    let b2 : PetersenVert := ⟨{1, 3}, by decide⟩
    let a3 : PetersenVert := ⟨{0, 2}, by decide⟩
    let b3 : PetersenVert := ⟨{1, 2}, by decide⟩
    let B1 : Finset PetersenVert := {w1, a1, b1}
    let B2 : Finset PetersenVert := {w2, a2, b2}
    let B3 : Finset PetersenVert := {w3, a3, b3}
    have hpart : (Finset.univ : Finset PetersenVert).erase u0 = (B1 ∪ B2) ∪ B3 := by decide
    have hdisj12 : Disjoint B1 B2 := by decide
    have hdisj123 : Disjoint (B1 ∪ B2) B3 := by decide
    have hsum_card :
        (T.erase u0).card =
          ((T.erase u0) ∩ B1).card + ((T.erase u0) ∩ B2).card + ((T.erase u0) ∩ B3).card := by
      have heq : T.erase u0 =
          (((T.erase u0) ∩ B1) ∪ ((T.erase u0) ∩ B2)) ∪ ((T.erase u0) ∩ B3) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, ← hpart,
          Finset.inter_eq_left.mpr hsub_u0]
      calc (T.erase u0).card =
            ((((T.erase u0) ∩ B1) ∪ ((T.erase u0) ∩ B2)) ∪ ((T.erase u0) ∩ B3)).card :=
              congrArg Finset.card heq
        _ = (((T.erase u0) ∩ B1) ∪ ((T.erase u0) ∩ B2)).card + ((T.erase u0) ∩ B3).card :=
              Finset.card_union_of_disjoint
                ((Disjoint.mono Finset.inter_subset_right
                  Finset.inter_subset_right hdisj123).mono_left
                  (by rw [← Finset.inter_union_distrib_left]))
        _ = ((T.erase u0) ∩ B1).card + ((T.erase u0) ∩ B2).card + ((T.erase u0) ∩ B3).card := by
              rw [Finset.card_union_of_disjoint
                (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj12)]
    have hb1_le1 : w1 ∈ T.erase u0 → ((T.erase u0) ∩ B1).card ≤ 1 := by
      intro hw1
      have ha1 : a1 ∉ T.erase u0 := fun ha ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w1)
            (Walk.cons (by decide : P.Adj w1 a1) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w1 ≠ a1) (hTu0_pos ha hp (by simp) hw1)
      have hb1 : b1 ∉ T.erase u0 := fun hb ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w1)
            (Walk.cons (by decide : P.Adj w1 b1) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w1 ≠ b1) (hTu0_pos hb hp (by simp) hw1)
      have hsub : (T.erase u0) ∩ B1 ⊆ {w1} := by
        intro x hx
        obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
        simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
        rcases hxB with rfl | rfl | rfl
        · rfl
        · exact (ha1 hxT).elim
        · exact (hb1 hxT).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    have hb2_le1 : w2 ∈ T.erase u0 → ((T.erase u0) ∩ B2).card ≤ 1 := by
      intro hw2
      have ha2 : a2 ∉ T.erase u0 := fun ha ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w2)
            (Walk.cons (by decide : P.Adj w2 a2) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w2 ≠ a2) (hTu0_pos ha hp (by simp) hw2)
      have hb2 : b2 ∉ T.erase u0 := fun hb ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w2)
            (Walk.cons (by decide : P.Adj w2 b2) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w2 ≠ b2) (hTu0_pos hb hp (by simp) hw2)
      have hsub : (T.erase u0) ∩ B2 ⊆ {w2} := by
        intro x hx
        obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
        simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
        rcases hxB with rfl | rfl | rfl
        · rfl
        · exact (ha2 hxT).elim
        · exact (hb2 hxT).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    have hb3_le1 : w3 ∈ T.erase u0 → ((T.erase u0) ∩ B3).card ≤ 1 := by
      intro hw3
      have ha3 : a3 ∉ T.erase u0 := fun ha ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w3)
            (Walk.cons (by decide : P.Adj w3 a3) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w3 ≠ a3) (hTu0_pos ha hp (by simp) hw3)
      have hb3 : b3 ∉ T.erase u0 := fun hb ↦ by
        have hp : (Walk.cons (by decide : P.Adj u0 w3)
            (Walk.cons (by decide : P.Adj w3 b3) .nil)).IsGeodesic := by
          rw [Walk.isGeodesic_iff_edist]
          exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
            (by decide) (by decide)).symm
        exact (by decide : w3 ≠ b3) (hTu0_pos hb hp (by simp) hw3)
      have hsub : (T.erase u0) ∩ B3 ⊆ {w3} := by
        intro x hx
        obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
        simp only [B3, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
        rcases hxB with rfl | rfl | rfl
        · rfl
        · exact (ha3 hxT).elim
        · exact (hb3 hxT).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    have hb1_le2 : ((T.erase u0) ∩ B1).card ≤ 2 := by
      by_cases hw1 : w1 ∈ T.erase u0
      · exact (hb1_le1 hw1).trans (by decide)
      · have hsub : (T.erase u0) ∩ B1 ⊆ {a1, b1} := by
          intro x hx
          obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
          simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
          rcases hxB with rfl | h1 | h2
          · exact (hw1 hxT).elim
          · exact Or.inl h1
          · exact Or.inr h2
        exact (Finset.card_le_card hsub).trans (by decide)
    have hb2_le2 : ((T.erase u0) ∩ B2).card ≤ 2 := by
      by_cases hw2 : w2 ∈ T.erase u0
      · exact (hb2_le1 hw2).trans (by decide)
      · have hsub : (T.erase u0) ∩ B2 ⊆ {a2, b2} := by
          intro x hx
          obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
          simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
          rcases hxB with rfl | h1 | h2
          · exact (hw2 hxT).elim
          · exact Or.inl h1
          · exact Or.inr h2
        exact (Finset.card_le_card hsub).trans (by decide)
    have hb3_le2 : ((T.erase u0) ∩ B3).card ≤ 2 := by
      by_cases hw3 : w3 ∈ T.erase u0
      · exact (hb3_le1 hw3).trans (by decide)
      · have hsub : (T.erase u0) ∩ B3 ⊆ {a3, b3} := by
          intro x hx
          obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hx
          simp only [B3, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
          rcases hxB with rfl | h1 | h2
          · exact (hw3 hxT).elim
          · exact Or.inl h1
          · exact Or.inr h2
        exact (Finset.card_le_card hsub).trans (by decide)
    have hno_w1 : w1 ∉ T.erase u0 := fun hw1 ↦ by
      have := hb1_le1 hw1; omega
    have hno_w2 : w2 ∉ T.erase u0 := fun hw2 ↦ by
      have := hb2_le1 hw2; omega
    have hno_w3 : w3 ∉ T.erase u0 := fun hw3 ↦ by
      have := hb3_le1 hw3; omega
    let L2 : Finset PetersenVert := {a1, b1, a2, b2, a3, b3}
    have hL2_filter :
        L2 = ((Finset.univ : Finset PetersenVert).erase u0).filter
          (fun x ↦ x ≠ w1 ∧ x ≠ w2 ∧ x ≠ w3) := by
      decide
    have hsub_L2 : T.erase u0 ⊆ L2 := by
      intro x hx
      rw [hL2_filter, Finset.mem_filter]
      exact ⟨hsub_u0 hx, fun h ↦ hno_w1 (h ▸ hx), fun h ↦ hno_w2 (h ▸ hx),
        fun h ↦ hno_w3 (h ▸ hx)⟩
    have heq_L2 : T.erase u0 = L2 :=
      Finset.eq_of_subset_of_card_le hsub_L2 (by rw [herase_card]; decide)
    have ha3T : a3 ∈ T := Finset.mem_of_mem_erase (heq_L2.symm ▸ (by decide : a3 ∈ L2))
    have ha2T : a2 ∈ T := Finset.mem_of_mem_erase (heq_L2.symm ▸ (by decide : a2 ∈ L2))
    have hb1T : b1 ∈ T := Finset.mem_of_mem_erase (heq_L2.symm ▸ (by decide : b1 ∈ L2))
    have hp_geod : (Walk.cons (by decide : P.Adj a3 b1)
        (Walk.cons (by decide : P.Adj b1 a2) .nil)).IsGeodesic := by
      rw [Walk.isGeodesic_iff_edist]
      exact (edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide)
        (by decide) (by decide)).symm
    have hcontra := hT_gp ha3T ha2T hp_geod (by simp) hb1T
    exact absurd hcontra (by decide)
  · let G6 : Finset PetersenVert :=
      {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
       ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩}
    have hG6_card : G6.card = 6 := by decide
    have hG6_gp : IsGeneralPositionSet P (G6 : Set PetersenVert) := by
      intro x y hx hy p hp z hz hzG6
      simp only [Finset.mem_coe, G6, Finset.mem_insert, Finset.mem_singleton] at hx hy hzG6
      by_cases hxy : x = y
      · subst hxy
        have hlen0 : p.length = 0 := hp.trans (P.dist_self)
        cases p with
        | nil => exact Or.inl (List.mem_singleton.mp hz)
        | cons _ _ => simp at hlen0
      · by_cases hadj : P.Adj x y
        · have hlen1 : p.length = 1 := hp.trans (P.dist_eq_one_iff_adj.mpr hadj)
          cases p with
          | nil => simp at hlen1
          | @cons _ w _ _ q =>
            cases q with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              exact hz
            | cons _ _ => simp at hlen1
        · have h4x : (4 : Fin 5) ∉ x.1 := by
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h4y : (4 : Fin 5) ∉ y.1 := by
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h4z : (4 : Fin 5) ∉ z.1 := by
            rcases hzG6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hed2 : P.edist x y = 2 :=
            edist_kneserGraph_eq_two_of_not_adj (n := 5) (k := 2) (by omega) (by decide) hxy hadj
          have hlen2 : p.length = 2 := by
            have := (Walk.isGeodesic_iff_edist p).mp hp
            rw [hed2] at this
            exact Nat.cast_injective this
          cases p with
          | nil => simp at hlen2
          | @cons _ w _ hxw q =>
            cases q with
            | nil => simp at hlen2
            | @cons _ _ _ hwy q' =>
              cases q' with
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hz
                rcases hz with hzx | hzw | hzy
                · exact Or.inl hzx
                · exfalso
                  have h4w : (4 : Fin 5) ∈ w.1 := by
                    have hsub_w : w.1 ⊆ Finset.univ \ (x.1 ∪ y.1) := by
                      rw [Finset.subset_sdiff, Finset.disjoint_union_right]
                      exact ⟨Finset.subset_univ _, hxw.2.symm, hwy.2⟩
                    have hunion_ge : 3 ≤ (x.1 ∪ y.1).card := by
                      by_contra hlt3
                      have hxeq : x.1 = x.1 ∪ y.1 :=
                        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [x.2]; omega)
                      have hyeq : y.1 = x.1 ∪ y.1 :=
                        Finset.eq_of_subset_of_card_le Finset.subset_union_right
                          (by rw [y.2]; omega)
                      exact hxy (Subtype.ext (hxeq.trans hyeq.symm))
                    have hcompl_le : (Finset.univ \ (x.1 ∪ y.1)).card ≤ 2 := by
                      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                        Finset.card_univ, Fintype.card_fin]
                      omega
                    have heq_w : w.1 = Finset.univ \ (x.1 ∪ y.1) :=
                      Finset.eq_of_subset_of_card_le hsub_w (by rw [w.2]; omega)
                    rw [heq_w, Finset.mem_sdiff, Finset.mem_union]
                    exact ⟨Finset.mem_univ 4, not_or.mpr ⟨h4x, h4y⟩⟩
                  exact h4z (hzw ▸ h4w)
                · exact Or.inr hzy
              | cons _ _ => simp at hlen2
    let F := Finset.univ.powerset.filter fun S : Finset PetersenVert ↦
      IsGeneralPositionSet P (S : Set PetersenVert)
    have hG6_mem : G6 ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ G6), hG6_gp⟩
    rw [← hG6_card]
    exact Finset.le_sup hG6_mem

/-- Figure 3.1 (, lines 786–830 & 837): The Petersen graph `P = K(5, 2)`
has girth `5`, `\mathrm{vp}(P) = 6`, `\mathrm{vp}^-(P) = 6`, and `\mathrm{gp}(P) = 6`, matching
equality `10 - (1 + 3) = 6` in Theorem 3.7. -/
theorem petersen_girth_bound_tight :
    (kneserGraph (Fin 5) 2).girth = 5 ∧
      upperVertexPositionNum (kneserGraph (Fin 5) 2) = 6 ∧
      lowerVertexPositionNum (kneserGraph (Fin 5) 2) = 6 ∧
      generalPositionNum (kneserGraph (Fin 5) 2) = 6 :=
  ⟨girth_kneserGraph_fin_five_two,
   upperVertexPositionNum_kneserGraph_fin_five_two,
   lowerVertexPositionNum_kneserGraph_fin_five_two,
   generalPositionNum_kneserGraph_fin_five_two⟩

end PetersenWitness

/-! ### 4. Asymptotic Vertex Position Number of Kneser Graphs (Theorem 3.8) -/

section KneserEventually

private lemma choose_le_pow (m j : ℕ) : m.choose j ≤ m ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : m.choose (j + 1) * (j + 1) ≤ (m ^ (j + 1)) * (j + 1) := by
      calc m.choose (j + 1) * (j + 1) = m.choose j * (m - j) := Nat.choose_succ_right_eq m j
        _ ≤ m ^ j * m := Nat.mul_le_mul ih (Nat.sub_le m j)
        _ = m ^ (j + 1) := by ring
        _ ≤ m ^ (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private lemma sub_pow_le_factorial_mul_choose (m j : ℕ) :
    (m - j) ^ j ≤ j.factorial * m.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (m - (j + 1)) ^ (j + 1) ≤ (m - j) ^ (j + 1) :=
          Nat.pow_le_pow_left (by omega) (j + 1)
      _ = (m - j) ^ j * (m - j) := by ring
      _ ≤ (j.factorial * m.choose j) * (m - j) := Nat.mul_le_mul_right _ ih
      _ = j.factorial * (m.choose j * (m - j)) := by ring
      _ = j.factorial * (m.choose (j + 1) * (j + 1)) := by rw [Nat.choose_succ_right_eq m j]
      _ = (j + 1).factorial * m.choose (j + 1) := by
          rw [Nat.factorial_succ]
          ring

private lemma choose_le_sub_choose_add_mul {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k ≤ (n - k).choose k + k * (n - 1).choose (k - 1) := by
  suffices h : ∀ j : ℕ, j ≤ k → n.choose k ≤ (n - j).choose k + j * (n - 1).choose (k - 1) from
    h k le_rfl
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hjk
    have hstep := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hsub : n - (j + 1) = m := by omega
    have hsubk : k - 1 = r := by omega
    have hpascal : (n - j).choose k = (n - (j + 1)).choose k + (n - (j + 1)).choose (k - 1) := by
      rw [hm, hsub, hsubk, hr, Nat.choose_succ_succ m r, add_comm]
    have hmono : (n - (j + 1)).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    rw [hpascal] at hstep
    have hmul : (j + 1) * (n - 1).choose (k - 1) =
        (n - 1).choose (k - 1) + j * (n - 1).choose (k - 1) := by ring
    omega

private lemma choose_lt_choose_add_choose_of_large {k n : ℕ} (hk : 1 ≤ k)
    (hn : max (6 * k) (2 ^ k * k * k.factorial + 1) ≤ n) :
    n.choose k < (n - k).choose k + (n - 2 * k + 1).choose k := by
  have hn6 : 6 * k ≤ n := le_trans (le_max_left _ _) hn
  have hnpow : 2 ^ k * k * k.factorial + 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : (n - 1).choose (k - 1) ≤ n ^ (k - 1) :=
    (choose_le_pow (n - 1) (k - 1)).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : (n - 3 * k) ^ k ≤ k.factorial * (n - 2 * k + 1).choose k := by
    calc (n - 3 * k) ^ k ≤ (n - 2 * k + 1 - k) ^ k :=
          Nat.pow_le_pow_left (by omega) k
      _ ≤ k.factorial * (n - 2 * k + 1).choose k :=
          sub_pow_le_factorial_mul_choose (n - 2 * k + 1) k
  have h3 : n ^ k ≤ 2 ^ k * (n - 3 * k) ^ k := by
    calc n ^ k ≤ (2 * (n - 3 * k)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 2 ^ k * (n - 3 * k) ^ k := Nat.mul_pow 2 (n - 3 * k) k
  have h4 : 2 ^ k * k * k.factorial * n ^ (k - 1) < n ^ k := by
    have hnk : n ^ k = n * n ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hnk]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have h5 :
      k.factorial * (k * (n - 1).choose (k - 1)) < k.factorial * (n - 2 * k + 1).choose k := by
    have hleft : 2 ^ k * (k.factorial * (k * (n - 1).choose (k - 1))) ≤
        2 ^ k * k * k.factorial * n ^ (k - 1) := by
      calc 2 ^ k * (k.factorial * (k * (n - 1).choose (k - 1))) =
            (2 ^ k * k * k.factorial) * (n - 1).choose (k - 1) := by ring
        _ ≤ (2 ^ k * k * k.factorial) * n ^ (k - 1) := Nat.mul_le_mul_left _ h1
    have hright : n ^ k ≤ 2 ^ k * (k.factorial * (n - 2 * k + 1).choose k) :=
      h3.trans (Nat.mul_le_mul_left _ h2)
    have hlt2 : 2 ^ k * (k.factorial * (k * (n - 1).choose (k - 1))) <
        2 ^ k * (k.factorial * (n - 2 * k + 1).choose k) :=
      (hleft.trans_lt h4).trans_le hright
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have h6 : k * (n - 1).choose (k - 1) < (n - 2 * k + 1).choose k :=
    Nat.lt_of_mul_lt_mul_left h5
  have h7 := choose_le_sub_choose_add_mul hk (by omega : k ≤ n)
  omega

/-- Theorem 3.8 (, line 831): For every `k : ℕ`, for all sufficiently large
`n`, `\mathrm{vp}(K(n, k)) = \binom{n - k}{k}`. -/
theorem upperVertexPositionNum_kneserGraph_eventually (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      upperVertexPositionNum (kneserGraph (Fin n) k) = (n - k).choose k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hcard : Fintype.card {s : Finset (Fin n) // s.card = 0} = 1 := by
      rw [card_finset_card_eq, Nat.choose_zero_right]
    apply le_antisymm
    · exact (upperVertexPositionNum_le_card _).trans
        (by rw [hcard, Nat.sub_zero, Nat.choose_zero_right])
    · let u0 : {s : Finset (Fin n) // s.card = 0} := ⟨∅, Finset.card_empty⟩
      rw [Nat.sub_zero, Nat.choose_zero_right]
      exact (one_le_vertexPositionNum _ u0).trans
        (vertexPositionNum_le_upperVertexPositionNum _ u0)
  · refine ⟨max (6 * k) (2 ^ k * k * k.factorial + 1), fun n hn ↦ ?_⟩
    have hn6 : 6 * k ≤ n := le_trans (le_max_left _ _) hn
    let G := kneserGraph (Fin n) k
    have hkn_univ : k ≤ (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u0_set, _, hu0_card⟩ := Finset.exists_subset_card_eq hkn_univ
    let u0 : {s : Finset (Fin n) // s.card = k} := ⟨u0_set, hu0_card⟩
    have hvp_eq_u0 : upperVertexPositionNum G = vertexPositionNum G u0 := by
      apply le_antisymm
      · refine Finset.sup_le fun v _ ↦ ?_
        rw [vertexPositionNum_kneserGraph_eq n k v u0]
      · exact vertexPositionNum_le_upperVertexPositionNum G u0
    rw [hvp_eq_u0]
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G u0
      rw [← hScard]
      by_cases hex : ∃ v ∈ S, v ≠ u0 ∧ 0 < (u0.1 ∩ v.1).card
      · obtain ⟨v, hvS, hvu0, hinter_pos⟩ := hex
        let C : Finset {s : Finset (Fin n) // s.card = k} :=
          Finset.univ.filter fun w ↦ G.Adj u0 w ∧ G.Adj w v
        have hdisj : Disjoint S C := by
          rw [Finset.disjoint_left]
          intro w hwS hwC
          obtain ⟨hadj1, hadj2⟩ := (Finset.mem_filter.mp hwC).2
          have hnadj_uv : ¬ G.Adj u0 v := by
            rw [kneserGraph_adj_iff_disjoint hk, Finset.disjoint_iff_inter_eq_empty]
            intro hemp
            rw [hemp, Finset.card_empty] at hinter_pos
            omega
          have hed2 : G.edist u0 v = 2 :=
            edist_kneserGraph_eq_two_of_not_adj hk (by omega) hvu0.symm hnadj_uv
          let p : G.Walk u0 v := Walk.cons hadj1 (Walk.cons hadj2 .nil)
          have hp_geo : p.IsGeodesic := by
            rw [Walk.isGeodesic_iff_edist, hed2]
            rfl
          have hwv : w = v := hS hvS hp_geo (by simp [p]) hwS
          exact G.loopless.irrefl v (hwv ▸ hadj2)
        have hC_ge : (n - 2 * k + 1).choose k ≤ C.card := by
          rw [card_commonNeighbors_kneserGraph hk u0 v]
          refine Nat.choose_le_choose k ?_
          have hunion_le : (u0.1 ∪ v.1).card ≤ 2 * k - 1 := by
            have hci := Finset.card_union_add_card_inter u0.1 v.1
            rw [u0.2, v.2] at hci
            omega
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        have huniv_card : Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
          rw [card_finset_card_eq, Fintype.card_fin]
        have hsum_le : S.card + C.card ≤ n.choose k := by
          rw [← Finset.card_union_of_disjoint hdisj, ← huniv_card]
          exact Finset.card_le_univ (S ∪ C)
        have hbin := choose_lt_choose_add_choose_of_large hk hn
        omega
      · push Not at hex
        by_cases hu0S : u0 ∈ S
        · have hconn : G.Connected := connected_kneserGraph hk (by omega)
          have hsub : S ⊆ {u0} := by
            intro v hv
            rw [Finset.mem_singleton]
            by_contra hvu0
            exact hS.not_mem_self (hconn u0 v) hv hvu0 hu0S
          have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
          have h1le : 1 ≤ (n - k).choose k :=
            Nat.choose_pos (by omega)
          omega
        · have hsubN : S ⊆ G.neighborFinset u0 := by
            intro v hv
            have hvu0 : v ≠ u0 := fun h ↦ hu0S (h ▸ hv)
            have hinter0 : (u0.1 ∩ v.1).card = 0 := by
              have := hex v hv hvu0
              omega
            rw [mem_neighborFinset, kneserGraph_adj_iff_disjoint hk,
              Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
            exact hinter0
          calc S.card ≤ (G.neighborFinset u0).card := Finset.card_le_card hsubN
            _ = (n - k).choose k := card_neighborFinset_kneserGraph hk u0
    · rw [← card_neighborFinset_kneserGraph hk u0]
      exact (coe_neighborFinset G u0 ▸
        isVertexPositionSet_neighborSet G u0).card_le_vertexPositionNum

end KneserEventually

end Papers.arxiv_2209_00359
