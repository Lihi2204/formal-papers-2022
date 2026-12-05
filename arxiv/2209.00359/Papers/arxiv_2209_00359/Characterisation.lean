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

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2209_00359.Bounds
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Tactic.FinCases

/-!
# Characterisation Results for Vertex Position Numbers

Formalization of Section 4 (, Corollaries 4.1–4.2, Lemma 4.3,
and Theorems 4.4–4.5) of Thankachy, Thomas, Chandran, Tuite, Di Stefano, and Erskine
(`arXiv:2209.00359`) under standard Lean axioms.

## Main declarations

- `vertexPositionNum_eq_card_sub_one_iff`, `upperVertexPositionNum_eq_card_sub_one_iff`,
  `lowerVertexPositionNum_eq_card_sub_one_iff`
- `vertexPositionNum_cycleGraph`,
  `lowerVertexPositionNum_eq_two_and_upperVertexPositionNum_eq_two_iff`,
  `upperVertexPositionNum_eq_two_iff`
- `vertexPositionNum_eq_card_sub_two_iff`,
  `unique_maximum_isVertexPositionSet_of_vertexPositionNum_eq_card_sub_two`,
  `lemma43_uniqueness_degree_n_sub_two_counterexample`,
  `lemma43_converse_cut_dom_counterexample`
- `lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_two_iff`,
  `IsJoinOfOneWithDisjointCliques`,
  `lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff_join`

## Source correspondence

All labels refer to `main.tex` (`arXiv:2209.00359`):
- `cor:position num n-1` (Corollary 4.1): `upperVertexPositionNum_eq_card_sub_one_iff`,
  `lowerVertexPositionNum_eq_card_sub_one_iff`.
- `cor:cycles` (Corollary 4.2):
  `lowerVertexPositionNum_eq_two_and_upperVertexPositionNum_eq_two_iff`,
  `upperVertexPositionNum_eq_two_iff`.
- `lem:vertex position n-2` (Lemma 4.3): `vertexPositionNum_eq_card_sub_two_iff`,
  `unique_maximum_isVertexPositionSet_of_vertexPositionNum_eq_card_sub_two`,
  `lemma43_uniqueness_degree_n_sub_two_counterexample`,
  `lemma43_converse_cut_dom_counterexample`.
- `thm:K_2,2,2,2` (Theorem 4.4):
  `lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_two_iff`.
- Theorem 4.5 (lines 881–888):
  `lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff`,
  `lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff_join`.

## Formalization Notes

Two refinements are required in Lemma 4.3 (, lines 863–872):
1. In case (ii), having a cutvertex neighbour `v` with `{u, v}` dominating `G` is only
   sufficient for `p_u(G) = n - 2` when no vertex of `N^2(u)` is adjacent to `N(u) \ {v}`
   (witnessed by the 5-vertex graph `lemma43ConverseCounterexampleGraph` with `u = 0, v = 1`, where
   `p_0(G) = 2 ≠ 3`; see `lemma43_converse_cut_dom_counterexample`).
2. Uniqueness of the maximum `u`-position set `S_u = V(G) \ {u, v}` holds when `d(u) ≤ n - 3`,
   but fails when `d(u) = n - 2` and `v` is a dominating cutvertex (witnessed by `u = 0, v = 1` in
   `pathGraph 3`, where both `{1}` and `{2}` are `0`-position sets of size `1`; see
   `lemma43_uniqueness_degree_n_sub_two_counterexample`).
See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

section Helpers

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

private lemma card_univ_erase_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = Fintype.card α - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega

private lemma nbrFinset_subset_erase {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) : G.neighborFinset u ⊆ Finset.univ.erase u := fun _ hz ↦
  Finset.mem_erase.mpr ⟨((mem_neighborFinset G u _).mp hz).ne', Finset.mem_univ _⟩

private lemma card_nonNbrs {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) :
    ((Finset.univ.erase u) \ G.neighborFinset u).card = Fintype.card V - 1 - G.degree u := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (nbrFinset_subset_erase G u),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_neighborFinset_eq_degree]

private lemma degree_le_card_sub_one {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (u : V) : G.degree u ≤ Fintype.card V - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card (nbrFinset_subset_erase G u)).trans
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ])

private lemma one_le_degree_of_connected {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected) (u : V) : 1 ≤ G.degree u := by
  obtain ⟨w, hwu⟩ := exists_ne u; obtain ⟨p⟩ := hconn u w
  cases p with
  | nil => exact (hwu rfl).elim
  | @cons _ v _ huv _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv⟩

private lemma degree_eq_card_sub_one_iff_univ {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (u : V) :
    G.degree u = Fintype.card V - 1 ↔ ∀ v : V, v ≠ u → G.Adj u v := by
  classical
  refine ⟨fun hdeg v hvu ↦ ?_, fun huniv ↦ ?_⟩
  · have heq := Finset.eq_of_subset_of_card_le (nbrFinset_subset_erase G u) (by
      rw [card_neighborFinset_eq_degree, hdeg, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ])
    exact (mem_neighborFinset G u v).mp (heq ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩)
  · have heq : G.neighborFinset u = Finset.univ.erase u := by
      ext v; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hadj ↦ hadj.ne', huniv v⟩
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]

private lemma eccent_ne_top_of_connected {V : Type*} {G : SimpleGraph V} [Finite V]
    (hconn : G.Connected) (x : V) : G.eccent x ≠ ⊤ := by
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite x
  rw [← hz]; exact edist_ne_top_iff_reachable.mpr (hconn x z)

private lemma dist_le_eccent_toNat {V : Type*} {G : SimpleGraph V} [Finite V]
    (hconn : G.Connected) (x w : V) : G.dist x w ≤ (G.eccent x).toNat := by
  rw [← ENat.natCast_le_natCast, (hconn x w).coe_dist_eq_edist,
    ENat.natCast_toNat (eccent_ne_top_of_connected hconn x)]; exact G.edist_le_eccent

private lemma dist_two_and_isGeodesic {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    G.dist u w = 2 ∧ (Walk.cons huv (Walk.cons hvw Walk.nil)).IsGeodesic := by
  have hd : G.dist u w = 2 := by
    apply le_antisymm ((dist_le (Walk.cons huv (Walk.cons hvw Walk.nil))).trans (by simp))
    by_contra! hlt
    have := Nat.ne_of_gt ((Walk.cons huv (Walk.cons hvw Walk.nil)).reachable.pos_dist_of_ne huw)
    exact hnadj (dist_eq_one_iff_adj.mp (by omega))
  exact ⟨hd, Walk.isGeodesic_iff.mpr (by simp [hd])⟩

private lemma not_mem_of_isVertexPositionSet_two_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u : V} {S : Finset V} (hS : IsVertexPositionSet G u (S : Set V))
    (hcard : 2 ≤ S.card) : u ∉ S := fun huS ↦ by
  classical
  have hsub : S ⊆ {u} := fun z hz ↦ Finset.mem_singleton.mpr
    (if hzu : z = u then hzu else (hS.not_mem_self (hconn u z) hz hzu huS).elim)
  have := (Finset.card_le_card hsub).trans (Finset.card_singleton u).le; omega

private lemma not_univ_of_isCutVertex {V : Type*} {G : SimpleGraph V} {v w : V}
    (hcut : G.IsCutVertex v) (hwv : w ≠ v) : ¬ ∀ z : V, z ≠ w → G.Adj w z := by
  intro huniv
  obtain ⟨a, b, hav, hbv, _, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
  have hab : a ≠ b := fun h ↦ hav (List.mem_singleton.mp (by subst h; exact hall Walk.nil)).symm
  have hwalk : ∀ x : V, x ≠ v → ∃ q : G.Walk x w, v ∉ q.support := fun x hxv ↦ by
    by_cases hxw : x = w
    · subst hxw; exact ⟨Walk.nil, by simp [Ne.symm hxv]⟩
    · exact ⟨Walk.cons (huniv x hxw).symm Walk.nil, by simp [Ne.symm hxv, Ne.symm hwv]⟩
  obtain ⟨qa, hqa⟩ := hwalk a hav; obtain ⟨qb, hqb⟩ := hwalk b hbv
  have hm := hall (qa.append qb.reverse)
  rw [Walk.support_append, List.mem_append, Walk.support_reverse] at hm
  exact hm.elim hqa (fun h ↦ hqb (List.mem_reverse.mp (List.mem_of_mem_tail h)))

end Helpers

/-! ### 1. Graphs with $\mathrm{vp}(G) = n - 1$ or $\mathrm{vp}^-(G) = n - 1$ (Corollary 4.1) -/

section OrderSubOne

variable {V : Type*}

/-- In a connected finite graph of order `n ≥ 2`, `p_u(G) = n - 1` iff `u` is universal. -/
theorem vertexPositionNum_eq_card_sub_one_iff {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    (hconn : G.Connected) (u : V) :
    vertexPositionNum G u = Fintype.card V - 1 ↔ ∀ v : V, v ≠ u → G.Adj u v := by
  classical
  refine ⟨fun h ↦ ?_, fun huniv ↦
    le_antisymm (vertexPositionNum_le_card_sub_one_of_connected hconn u)
      ((degree_eq_card_sub_one_iff_univ G u).mpr huniv ▸ degree_le_vertexPositionNum G u)⟩
  have hecc := vertexPositionNum_add_eccent_le_card hconn u
  have hne0 : (G.eccent u).toNat ≠ 0 := fun h0 ↦ G.eccent_ne_zero u
    ((ENat.toNat_eq_zero.mp h0).resolve_right (eccent_ne_top_of_connected hconn u))
  have hecc1 : (G.eccent u).toNat = 1 := by omega
  intro v hvu; have := (dist_le_eccent_toNat hconn u v).trans_eq hecc1
  have := Nat.ne_of_gt (hconn.pos_dist_of_ne hvu.symm); exact dist_eq_one_iff_adj.mp (by omega)

/-- Corollary 4.1 (, part 1): A connected finite graph `G` of order
`n ≥ 2` satisfies `\mathrm{vp}(G) = n - 1` iff `G` has a universal vertex. -/
theorem upperVertexPositionNum_eq_card_sub_one_iff {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    (hconn : G.Connected) :
    upperVertexPositionNum G = Fintype.card V - 1 ↔ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ le_antisymm
    (Finset.sup_le fun x _ ↦ vertexPositionNum_le_card_sub_one_of_connected hconn x)
    ((vertexPositionNum_eq_card_sub_one_iff hconn u).mpr hu ▸
      vertexPositionNum_le_upperVertexPositionNum G u)⟩
  obtain ⟨u, hu⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum G
  rw [h] at hu; exact ⟨u, (vertexPositionNum_eq_card_sub_one_iff hconn u).mp hu⟩

/-- Corollary 4.1 (, part 2): A connected finite graph `G` of order
`n ≥ 2` satisfies `\mathrm{vp}^-(G) = n - 1` iff `G` is complete (`G = ⊤`). -/
theorem lowerVertexPositionNum_eq_card_sub_one_iff {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    (hconn : G.Connected) :
    lowerVertexPositionNum G = Fintype.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun htop ↦ ?_⟩
  · ext u v; simp only [SimpleGraph.top_adj, ne_eq]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ (vertexPositionNum_eq_card_sub_one_iff hconn u).mp
      (le_antisymm (vertexPositionNum_le_card_sub_one_of_connected hconn u)
        (h ▸ lowerVertexPositionNum_le_vertexPositionNum G u)) v (Ne.symm huv)⟩
  · obtain ⟨u, hu⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
    rw [← hu, vertexPositionNum_eq_card_sub_one_iff hconn u]; intro v hvu; rw [htop]; exact hvu.symm

end OrderSubOne

/-! ### 2. Cycles and Paths with $\mathrm{vp}(G) = 2$ or $\mathrm{vp}^-(G) = 2$ (Corollary 4.2) -/

section CyclesAndPaths

private def cycleGraphShiftIso : (n : ℕ) → Fin n → cycleGraph n ≃g cycleGraph n
  | 0, x => x.elim0
  | 1, _ => Iso.refl
  | _ + 2, x =>
    { toFun := fun a ↦ a - x, invFun := fun a ↦ a + x
      left_inv := fun a ↦ sub_add_cancel a x, right_inv := fun a ↦ add_sub_cancel_right a x
      map_rel_iff' := by simp [cycleGraph_adj, sub_sub_sub_cancel_right] }

private def finMinDist (n : ℕ) (a b : Fin n) : ℕ := min (b - a).val (a - b).val

private lemma finAdd_val_exact {m : ℕ} (u v : Fin (m + 3)) :
    (u + v).val = u.val + v.val ∨ (u + v).val + (m + 3) = u.val + v.val := by
  rw [Fin.val_add]; have := u.isLt; have := v.isLt
  by_cases hlt : u.val + v.val < m + 3
  · left; exact Nat.mod_eq_of_lt hlt
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma finMinDist_le_walk_length {m : ℕ} {x y : Fin (m + 3)}
    (q : (cycleGraph (m + 3)).Walk x y) : finMinDist (m + 3) x y ≤ q.length := by
  induction q with
  | nil => simp [finMinDist]
  | @cons a b c hadj _ ih =>
    rcases eq_or_ne a b with rfl | hab; · exact ((cycleGraph (m + 3)).loopless.irrefl a hadj).elim
    have h1 : finMinDist (m + 3) a b ≤ 1 := by
      rw [cycleGraph_adj] at hadj; rcases hadj with h | h
      · exact (Nat.min_le_right _ _).trans (by simp [h])
      · exact (Nat.min_le_left _ _).trans (by simp [h])
    rcases eq_or_ne b c with rfl | hbc; · exact h1.trans (Nat.le_add_left 1 _)
    rcases eq_or_ne a c with rfl | hac; · simp [finMinDist]
    have he1 := finAdd_val_exact (b - a) (c - b); rw [sub_add_sub_cancel' b a c] at he1
    have he2 := finAdd_val_exact (a - b) (b - c); rw [sub_add_sub_cancel a b c] at he2
    have he3 := finAdd_val_exact (b - a) (a - c); rw [sub_add_sub_cancel b a c] at he3
    have he4 := finAdd_val_exact (c - a) (a - b); rw [sub_add_sub_cancel c a b] at he4
    have hsum : ∀ u v : Fin (m + 3), u ≠ v → (v - u).val + (u - v).val = m + 3 := by
      intro u v huv; have hex := finAdd_val_exact (v - u) (u - v)
      have h0 : ((v - u) + (u - v)).val = 0 := by simp
      have hne : (v - u).val ≠ 0 := fun h ↦ huv (sub_eq_zero.mp (Fin.ext h)).symm
      rw [h0] at hex; omega
    have := hsum a b hab; have := hsum b c hbc; have := hsum a c hac
    have := (b - a).isLt; have := (a - b).isLt; have := (c - b).isLt
    have := (b - c).isLt; have := (c - a).isLt; have := (a - c).isLt
    simp only [finMinDist, Nat.min_def, Walk.length_cons] at h1 ih ⊢; split_ifs at h1 ih ⊢ <;> omega

private def cycleArcWalk (m : ℕ) : ∀ (k : ℕ),
    (cycleGraph (m + 3)).Walk 0 ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩
  | 0 => Walk.nil.copy rfl (by ext; simp)
  | k + 1 =>
    let r := k % (m + 3)
    have hr : r < m + 3 := Nat.mod_lt k (by omega)
    let a : Fin (m + 3) := ⟨r, hr⟩
    let b : Fin (m + 3) := ⟨(k + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩
    have hadj : (cycleGraph (m + 3)).Adj a b := by
      rw [cycleGraph_adj]; right
      have hb_eq : b = if hlt : r + 1 < m + 3 then ⟨r + 1, hlt⟩ else ⟨0, by omega⟩ := by
        ext; dsimp [b, r]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hr_eq : k % (m + 3) = m + 2 := by omega
          rw [Fin.val_zero, hr_eq, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
      rw [hb_eq]; split_ifs with hlt
      · ext; dsimp [a]; rw [Fin.val_sub, show m + 3 - r + (r + 1) = (m + 3) + 1 by omega,
          Nat.add_mod_left]
      · ext; have ha_val : a.val = m + 2 := by dsimp [a]; omega
        rw [Fin.val_sub, ha_val]; simp
    (cycleArcWalk m k).concat hadj

private lemma cycleArcWalk_length (m : ℕ) : ∀ k : ℕ, (cycleArcWalk m k).length = k
  | 0 => by simp [cycleArcWalk]
  | k + 1 => by simp [cycleArcWalk, cycleArcWalk_length m k]

private lemma mem_support_cycleArcWalk (m : ℕ) : ∀ (k j : ℕ), j ≤ k →
    (⟨j % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) ∈ (cycleArcWalk m k).support
  | 0, j, hj => by obtain rfl : j = 0 := (by omega); simp [cycleArcWalk]
  | k + 1, j, hj => by
    dsimp only [cycleArcWalk]; rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (mem_support_cycleArcWalk m k j (by omega))

private lemma cycleArcWalk_isGeodesic {m : ℕ} {b : Fin (m + 3)} (hb : 2 * b.val ≤ m + 3) :
    ((cycleArcWalk m b.val).copy rfl
      (by ext; exact Nat.mod_eq_of_lt b.isLt)).IsGeodesic := by
  rw [Walk.isGeodesic_iff]; refine (le_antisymm (dist_le _) ?_).symm
  obtain ⟨q, hq⟩ := ((connected_cycleGraph_add_one (n := m + 2)) 0 b).exists_walk_length_eq_dist
  rw [← hq, Walk.length_copy, cycleArcWalk_length]
  have hfd := finMinDist_le_walk_length q; dsimp [finMinDist] at hfd; simp only [sub_zero] at hfd
  have h0b : (0 - b).val = if b.val = 0 then 0 else m + 3 - b.val := by
    rw [Fin.val_sub, Fin.val_zero]; split_ifs with hb0
    · rw [hb0]; simp
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  split_ifs at h0b with hb0 <;> omega

private lemma vertexPositionNum_cycleGraph_zero_le_two (m : ℕ) :
    vertexPositionNum (cycleGraph (m + 3)) 0 ≤ 2 := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (cycleGraph (m + 3)) 0
  rw [← hcard]
  let S₁ := S.filter fun v : Fin (m + 3) ↦ 2 * v.val ≤ m + 3
  let S₂ := S.filter fun v : Fin (m + 3) ↦ m + 3 < 2 * v.val
  have hpart : S.card = S₁.card + S₂.card := by
    simpa [S₁, S₂, not_le] using
      (card_filter_add_not S (fun v : Fin (m + 3) ↦ 2 * v.val ≤ m + 3)).symm
  have hfwd : ∀ a b : Fin (m + 3), a ∈ S → b ∈ S → 2 * b.val ≤ m + 3 → a.val ≤ b.val → a = b :=
    fun a b haS hbS hb hab ↦ hS hbS (cycleArcWalk_isGeodesic hb) (by
      have ha_eq : (⟨a.val % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = a := by
        ext; exact Nat.mod_eq_of_lt a.isLt
      rw [Walk.support_copy]; exact ha_eq ▸ mem_support_cycleArcWalk m _ _ hab) haS
  have h1 : S₁.card ≤ 1 := by
    rw [Finset.card_le_one]; intro a ha b hb; rw [Finset.mem_filter] at ha hb
    rcases le_total a.val b.val with hab | hba
    · exact hfwd a b ha.1 hb.1 hb.2 hab
    · exact (hfwd b a hb.1 ha.1 ha.2 hba).symm
  have hbwd : ∀ a b : Fin (m + 3), a ∈ S → b ∈ S → m + 3 < 2 * a.val → a.val ≤ b.val → a = b := by
    intro a b haS hbS ha hab; let iso := cycleGraphShiftIso (m + 3) a
    have h0a_val : (iso 0).val = m + 3 - a.val := by
      dsimp [iso, cycleGraphShiftIso]
      rw [Fin.val_sub, Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have h0a_le : 2 * (iso 0).val ≤ m + 3 := by omega
    have hba_le : (iso b).val ≤ (iso 0).val := by
      have : (iso b).val = b.val - a.val := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hab)
      omega
    let p0 : (cycleGraph (m + 3)).Walk 0 (iso 0) :=
      (cycleArcWalk m (iso 0).val).copy rfl (by ext; exact Nat.mod_eq_of_lt (iso 0).isLt)
    have ha0 : iso.symm 0 = a := by dsimp [iso, cycleGraphShiftIso]; simp
    let p : (cycleGraph (m + 3)).Walk a 0 :=
      (p0.map iso.symm.toHom).copy ha0 (iso.symm_apply_apply 0)
    have hp_geo : p.IsGeodesic := by
      have hgeo0 : (p0.map iso.symm.toHom).IsGeodesic := (cycleArcWalk_isGeodesic h0a_le).map_iso _
      rw [Walk.isGeodesic_iff_edist] at hgeo0 ⊢; rw [Walk.length_copy]
      exact hgeo0.trans (congrArg₂ (cycleGraph (m + 3)).edist ha0 (iso.symm_apply_apply 0))
    have hb_supp : b ∈ p.support := by
      simp only [p, Walk.support_copy, Walk.support_map, List.mem_map]
      have hib_eq : (⟨(iso b).val % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = iso b := by
        ext; exact Nat.mod_eq_of_lt (iso b).isLt
      refine ⟨iso b, ?_, iso.symm_apply_apply b⟩
      rw [Walk.support_copy]; exact hib_eq ▸ mem_support_cycleArcWalk m _ _ hba_le
    exact (hS haS hp_geo.reverse (Walk.support_reverse p ▸ List.mem_reverse.mpr hb_supp) hbS).symm
  have h2 : S₂.card ≤ 1 := by
    rw [Finset.card_le_one]; intro a ha b hb; rw [Finset.mem_filter] at ha hb
    rcases le_total a.val b.val with hab | hba
    · exact hbwd a b ha.1 hb.1 ha.2 hab
    · exact (hbwd b a hb.1 ha.1 hb.2 hba).symm
  omega

/-- For every `n ≥ 3` and every vertex `x`, `p_x(C_n) = 2`. -/
theorem vertexPositionNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    vertexPositionNum (cycleGraph n) x = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply le_antisymm
  · rw [iso_vertexPositionNum_eq (cycleGraphShiftIso (m + 3) x) x,
      show (cycleGraphShiftIso (m + 3) x) x = 0 from sub_self x]
    exact vertexPositionNum_cycleGraph_zero_le_two m
  · rw [← cycleGraph_degree_three_le (n := m) (v := x)]
    exact degree_le_vertexPositionNum (cycleGraph (m + 3)) x

private lemma upperVertexPositionNum_pathGraph_eq_two {n : ℕ} (hn : 3 ≤ n) :
    upperVertexPositionNum (pathGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (pathGraph (m + 3)) x
    rw [← hcard]
    let S₁ := S.filter fun v : Fin (m + 3) ↦ v ≤ x
    let S₂ := S.filter fun v : Fin (m + 3) ↦ ¬ v ≤ x
    have hpart : S.card = S₁.card + S₂.card :=
      (card_filter_add_not S (fun v : Fin (m + 3) ↦ v ≤ x)).symm
    have h1 : S₁.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; rw [Finset.mem_filter] at ha hb
      have hpair : ∀ u v : Fin (m + 3), u ∈ S → v ∈ S → v ≤ x → u ≤ v → u = v := by
        intro u v huS hvS hvx huv
        obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one (m + 2)) u x).exists_walk_length_eq_dist
        have hv_supp : v ∈ p.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact Walk.mem_support_hasse_of_ge_of_le (Fin (m + 3)) p huv hvx
        exact (hS huS (Walk.isGeodesic_iff.mpr hp).reverse hv_supp hvS).symm
      rcases le_total a b with hab | hba
      · exact hpair a b ha.1 hb.1 hb.2 hab
      · exact (hpair b a hb.1 ha.1 ha.2 hba).symm
    have h2 : S₂.card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb; rw [Finset.mem_filter, not_le] at ha hb
      have hpair : ∀ u v : Fin (m + 3), u ∈ S → v ∈ S → x < u → u ≤ v → u = v := by
        intro u v huS hvS hxu huv
        obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one (m + 2)) x v).exists_walk_length_eq_dist
        exact hS hvS (Walk.isGeodesic_iff.mpr hp)
          (Walk.mem_support_hasse_of_ge_of_le (Fin (m + 3)) p (le_of_lt hxu) huv) huS
      rcases le_total a b with hab | hba
      · exact hpair a b ha.1 hb.1 ha.2 hab
      · exact (hpair b a hb.1 ha.1 hb.2 hba).symm
    omega
  · classical
    let x₁ : Fin (m + 3) := ⟨1, by omega⟩
    have hsub : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (m + 3))) ⊆
        (pathGraph (m + 3)).neighborFinset x₁ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset, pathGraph_adj]; rcases hz with rfl | rfl <;> simp [x₁]
    have hdeg : 2 ≤ (pathGraph (m + 3)).degree x₁ := by
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_pair (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) :
          (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩)]
      exact Finset.card_le_card hsub
    exact hdeg.trans ((degree_le_vertexPositionNum (pathGraph (m + 3)) x₁).trans
      (vertexPositionNum_le_upperVertexPositionNum (pathGraph (m + 3)) x₁))

private lemma walk_getVert_adj_pred_and_succ {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {j : ℕ} (hj0 : 0 < j) (hjL : j < p.length) :
    G.Adj (p.getVert j) (p.getVert (j - 1)) ∧ G.Adj (p.getVert j) (p.getVert (j + 1)) := by
  refine ⟨?_, p.adj_getVert_succ hjL⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  exact (p.adj_getVert_succ (by omega : k < p.length)).symm

private lemma three_le_degree_of_three_nbrs {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {w a b c : V}
    (ha : G.Adj w a) (hb : G.Adj w b) (hc : G.Adj w c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree w := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset w := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
  rw [← card_neighborFinset_eq_degree, ← hcard]; exact Finset.card_le_card hsub

private lemma iso_cycleGraph_or_pathGraph_of_maxDegree_le_two {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hmax : G.maxDegree ≤ 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) ∨ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  have hex_max : ∃ (u v : V) (p : G.Walk u v) (hp : p.IsPath),
      ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length := by
    let lengths := (Finset.Icc 0 (Fintype.card V)).filter fun k ↦
      ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k
    have hne : lengths.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 0,
      Nat.zero_le _⟩, let ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      ⟨u, u, Walk.nil, Walk.IsPath.nil, rfl⟩⟩⟩
    obtain ⟨L, hL_mem, hL_max⟩ := Finset.exists_max_image lengths id hne
    obtain ⟨u, v, p, hp, hlen⟩ := (Finset.mem_filter.mp hL_mem).2
    refine ⟨u, v, p, hp, fun u' v' p' hp' ↦ ?_⟩; rw [hlen]
    have hle_card : p'.length ≤ Fintype.card V := by
      have h1 : p'.support.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hp'.support_nodup]; exact Finset.card_le_univ _
      rw [Walk.length_support] at h1; omega
    exact hL_max p'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle_card⟩, ⟨u', v', p', hp', rfl⟩⟩)
  obtain ⟨u, v, p, hp, hmax_len⟩ := hex_max
  let S : Finset V := p.support.toFinset
  have hS_closed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx y hadj; by_contra hyS
    rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hx; obtain ⟨j, rfl, hjL⟩ := hx
    have hnot_supp : y ∉ p.support := fun hm ↦ hyS (List.mem_toFinset.mpr hm)
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Walk.getVert_zero] at hadj
      have := hmax_len y v (Walk.cons hadj.symm p) (hp.cons hnot_supp); simp at this
    · rcases eq_or_ne j p.length with rfl | hj_top
      · rw [Walk.getVert_length] at hadj
        have := hmax_len u y (p.concat hadj) (hp.concat hnot_supp hadj); simp at this
      · obtain ⟨ha1, ha2⟩ := walk_getVert_adj_pred_and_succ p (j := j) (by omega) (by omega)
        have hne1 : p.getVert (j - 1) ≠ p.getVert (j + 1) := fun heq ↦ by
          have := (hp.support_nodup.getElem_inj_iff).mp (by
            simpa [Walk.getVert_eq_support_getElem p (by omega : j - 1 ≤ p.length),
              Walk.getVert_eq_support_getElem p (by omega : j + 1 ≤ p.length)] using heq)
          omega
        have hd3 := three_le_degree_of_three_nbrs ha1 ha2 hadj hne1
          (fun h ↦ hnot_supp (h ▸ p.getVert_mem_support (j - 1)))
          (fun h ↦ hnot_supp (h ▸ p.getVert_mem_support (j + 1)))
        exact absurd (hd3.trans ((G.degree_le_maxDegree (p.getVert j)).trans hmax)) (by decide)
  have hS_univ : S = Finset.univ := by
    ext x; simp only [Finset.mem_univ, iff_true]; obtain ⟨q⟩ := hconn u x
    suffices ∀ {a b : V} (r : G.Walk a b), a ∈ S → b ∈ S from
      this q (List.mem_toFinset.mpr p.start_mem_support)
    intro a b r ha
    induction r with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hS_closed _ ha _ hadj)
  have hplen : p.length + 1 = Fintype.card V := by
    rw [← Walk.length_support, ← List.toFinset_card_of_nodup hp.support_nodup,
      show p.support.toFinset = S from rfl, hS_univ, Finset.card_univ]
  have hp_lt : p.length < Fintype.card V := by omega
  have hinj : Function.Injective fun i : Fin (Fintype.card V) ↦ p.getVert i.val := by
    intro i j hij
    have h1 : p.support[i.val]'(by simp; omega) = p.support[j.val]'(by simp; omega) := by
      simpa [Walk.getVert_eq_support_getElem p (by omega : i.val ≤ p.length),
        Walk.getVert_eq_support_getElem p (by omega : j.val ≤ p.length)] using hij
    exact Fin.ext ((hp.support_nodup.getElem_inj_iff).mp h1)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective (fun i ↦ p.getVert i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩)
  have hadj_no_chord : ∀ {i j : Fin (Fintype.card V)}, G.Adj (e i) (e j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = p.length) ∨ (j.val = 0 ∧ i.val = p.length) := by
    intro i j hadj
    wlog hij : i.val ≤ j.val generalizing i j
    · rcases this hadj.symm (le_of_not_ge hij) with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    by_contra! hnot
    have hne_ij : i ≠ j := fun heq ↦ G.loopless.irrefl _ (heq ▸ hadj)
    have hlt2 : i.val + 2 ≤ j.val := by have := Fin.val_ne_of_ne hne_ij; omega
    have hinj_val : ∀ {k₁ k₂ : ℕ}, k₁ < Fintype.card V → k₂ < Fintype.card V →
        p.getVert k₁ = p.getVert k₂ → k₁ = k₂ := fun hk₁ hk₂ h ↦
      Fin.ext_iff.mp (@hinj ⟨_, hk₁⟩ ⟨_, hk₂⟩ h)
    have hj_le : j.val ≤ p.length := by have := j.isLt; omega
    have hmid_contra : ∀ (k m : ℕ) (hm : m < Fintype.card V), 0 < k → k < p.length →
        k + 1 ≠ m → m + 1 ≠ k → G.Adj (p.getVert k) (p.getVert m) → False := by
      intro k m hm hk0 hkL h1 h2 hadj_km
      obtain ⟨ha1, ha2⟩ := walk_getVert_adj_pred_and_succ p (j := k) hk0 hkL
      have hd3 := three_le_degree_of_three_nbrs ha1 ha2 hadj_km
        (fun h ↦ by have := hinj_val (by omega) (by omega) h; omega)
        (fun h ↦ by have := hinj_val (by omega) hm h; omega)
        (fun h ↦ by have := hinj_val (by omega) hm h; omega)
      exact absurd (hd3.trans ((G.degree_le_maxDegree (p.getVert k)).trans hmax)) (by decide)
    by_cases hi0 : i.val = 0
    · exact hmid_contra j.val i.val i.isLt (by omega)
        (Nat.lt_of_le_of_ne hj_le (hnot.2.2.1 hi0)) (by omega) (by omega) hadj.symm
    · exact hmid_contra i.val j.val j.isLt (by omega) (by omega) (by omega) (by omega) hadj
  by_cases huv : G.Adj u v
  · left; refine ⟨Iso.symm { toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    by_cases hij_eq : i = j; · subst hij_eq; simp
    have hadj_ends : G.Adj (e ⟨0, by omega⟩) (e ⟨p.length, by omega⟩) := by
      simpa [e, Walk.getVert_zero, Walk.getVert_length] using huv
    have hcyc : (cycleGraph (Fintype.card V)).Adj i j ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
          (i.val = 0 ∧ j.val = p.length) ∨ (j.val = 0 ∧ i.val = p.length) := by
      rw [cycleGraph_adj']; have := i.isLt; have := j.isLt
      have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij_eq
      rcases le_or_gt j i with hji | hij <;> rcases le_or_gt i j with hij' | hji'
      · omega
      · rw [Fin.sub_val_of_le hji, Fin.coe_sub_iff_lt.mpr hji']; omega
      · rw [Fin.coe_sub_iff_lt.mpr hij, Fin.sub_val_of_le hij']; omega
      · omega
    rw [hcyc]; refine ⟨fun h ↦ hadj_no_chord h, fun h ↦ ?_⟩
    rcases h with h1 | h2 | ⟨h0, hL⟩ | ⟨h0, hL⟩
    · have hs := p.adj_getVert_succ (by omega : i.val < p.length); rw [h1] at hs; exact hs
    · have hs := p.adj_getVert_succ (by omega : j.val < p.length); rw [h2] at hs; exact hs.symm
    · exact (congrArg₂ (fun x y ↦ G.Adj (e x) (e y))
        (Fin.ext h0 : i = ⟨0, by omega⟩) (Fin.ext hL : j = ⟨p.length, by omega⟩)).mpr hadj_ends
    · exact (congrArg₂ (fun x y ↦ G.Adj (e x) (e y))
        (Fin.ext hL : i = ⟨p.length, by omega⟩) (Fin.ext h0 : j = ⟨0, by omega⟩)).mpr
        hadj_ends.symm
  · right; refine ⟨Iso.symm { toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    rw [pathGraph_adj]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hadj_no_chord h with h1 | h2 | ⟨h0, hL⟩ | ⟨h0, hL⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · change G.Adj (p.getVert i.val) (p.getVert j.val) at h
        rw [h0, hL, Walk.getVert_zero, Walk.getVert_length] at h
        exact (huv h).elim
      · change G.Adj (p.getVert i.val) (p.getVert j.val) at h
        rw [h0, hL, Walk.getVert_zero, Walk.getVert_length] at h
        exact (huv h.symm).elim
    · rcases h with h1 | h2
      · have hs := p.adj_getVert_succ (by omega : i.val < p.length); rw [h1] at hs; exact hs
      · have hs := p.adj_getVert_succ (by omega : j.val < p.length); rw [h2] at hs; exact hs.symm

/-- Corollary 4.2 (, part 1): A nonempty connected finite graph `G` satisfies
`\mathrm{vp}^-(G) = \mathrm{vp}(G) = 2` iff `G` is isomorphic to a cycle graph `C_n` (`n ≥ 3`). -/
theorem lowerVertexPositionNum_eq_two_and_upperVertexPositionNum_eq_two_iff {V : Type*}
    {G : SimpleGraph V} [Fintype V] [Nonempty V] (hconn : G.Connected) :
    lowerVertexPositionNum G = 2 ∧ upperVertexPositionNum G = 2 ↔
      ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) := by
  classical
  refine ⟨fun ⟨hlow, hhigh⟩ ↦ ?_, fun ⟨n, hn, ⟨e⟩⟩ ↦ ?_⟩
  · have hmax : G.maxDegree ≤ 2 := hhigh ▸ maxDegree_le_upperVertexPositionNum G
    have hcard : 3 ≤ Fintype.card V := by
      by_contra! hlt; have := Fintype.card_pos (α := V)
      have := (upperVertexPositionNum_eq_one_iff hconn).mpr (by omega); omega
    rcases iso_cycleGraph_or_pathGraph_of_maxDegree_le_two hconn hcard hmax with hcyc | hpath
    · exact ⟨Fintype.card V, hcard, hcyc⟩
    · obtain ⟨epath⟩ := hpath
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
      let iso : pathGraph (Fintype.card V) ≃g pathGraph (m + 1) :=
        { toEquiv := finCongr hm, map_rel_iff' := by simp [pathGraph_adj] }
      have h1 := iso_lowerVertexPositionNum_eq (epath.trans iso)
      rw [hlow, lowerVertexPositionNum_pathGraph] at h1; omega
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    rw [iso_lowerVertexPositionNum_eq e, iso_upperVertexPositionNum_eq e]
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum (cycleGraph n)
      rw [← hx]; exact vertexPositionNum_cycleGraph hn x
    · obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum (cycleGraph n)
      rw [← hx]; exact vertexPositionNum_cycleGraph hn x

/-- Corollary 4.2 (, part 2): A nonempty connected finite graph `G` satisfies
`\mathrm{vp}(G) = 2` iff `G` is isomorphic to a cycle graph `C_n` or path graph `P_n` (`n ≥ 3`). -/
theorem upperVertexPositionNum_eq_two_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hconn : G.Connected) :
    upperVertexPositionNum G = 2 ↔
      ∃ n : ℕ, 3 ≤ n ∧ (Nonempty (G ≃g cycleGraph n) ∨ Nonempty (G ≃g pathGraph n)) := by
  classical
  refine ⟨fun hhigh ↦ ?_, fun ⟨n, hn, hiso⟩ ↦ ?_⟩
  · have hmax : G.maxDegree ≤ 2 := hhigh ▸ maxDegree_le_upperVertexPositionNum G
    have hcard : 3 ≤ Fintype.card V := by
      by_contra! hlt; have := Fintype.card_pos (α := V)
      have := (upperVertexPositionNum_eq_one_iff hconn).mpr (by omega); omega
    exact ⟨Fintype.card V, hcard, iso_cycleGraph_or_pathGraph_of_maxDegree_le_two hconn hcard hmax⟩
  · rcases hiso with hcyc | hpath
    · obtain ⟨e⟩ := hcyc; have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
      rw [iso_upperVertexPositionNum_eq e]
      obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum (cycleGraph n)
      rw [← hx]; exact vertexPositionNum_cycleGraph hn x
    · obtain ⟨e⟩ := hpath
      rw [iso_upperVertexPositionNum_eq e]; exact upperVertexPositionNum_pathGraph_eq_two hn

end CyclesAndPaths

/-! ### 3. Vertices with $p_u(G) = n - 2$ and Uniqueness (Lemma 4.3) -/

section VertexPositionSubTwo

variable {V : Type*}

private lemma isVertexPositionSet_compl_pair_of_cut_dom {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hdom : ∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w)
    (hnocross : ∀ x y : V, G.Adj u x → x ≠ v → ¬ G.Adj u y → y ≠ u → ¬ G.Adj x y) :
    IsVertexPositionSet G u (Set.univ \ {u, v}) := by
  intro y hy p hp z hz hzS
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and,
    not_or] at hy hzS
  by_cases huy : G.Adj u y
  · have hlen : p.length = 1 := hp.trans (G.dist_eq_one_iff_adj.mpr huy)
    cases p with
    | nil => simp at hlen
    | @cons _ w _ _ q => cases q with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact (hzS.1 rfl).elim
        · rfl
      | cons _ _ => simp at hlen
  · have hvy : G.Adj v y := (hdom y hy.1 hy.2).resolve_left huy
    have hlen : p.length = 2 := hp.trans (dist_two_and_isGeodesic huv hvy (Ne.symm hy.1) huy).1
    cases p with
    | nil => simp at hlen
    | @cons _ x _ hux q => cases q with
      | nil => simp at hlen
      | @cons _ w _ hxy r => cases r with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hzS.1 rfl).elim
          · exact (hnocross z y hux hzS.2 huy hy.1 hxy).elim
          · rfl
        | cons _ _ => simp at hlen

private lemma vertexPositionNum_eq_card_sub_two_forward {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected) (u : V)
    (hpu : vertexPositionNum G u = Fintype.card V - 2) :
    G.degree u = Fintype.card V - 2 ∨
      ∃ v : V, G.Adj u v ∧ G.IsCutVertex v ∧
        (∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w) ∧
        (∀ x y : V, G.Adj u x → x ≠ v → ¬ G.Adj u y → y ≠ u → ¬ G.Adj x y) := by
  classical
  have hdeg_le : G.degree u ≤ Fintype.card V - 2 := hpu ▸ degree_le_vertexPositionNum G u
  by_cases hdeg : G.degree u = Fintype.card V - 2; · exact Or.inl hdeg
  right
  have hdeg1 := one_le_degree_of_connected hconn u
  have hdeg3 : G.degree u ≤ Fintype.card V - 3 := by omega
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G u; rw [hpu] at hScard
  have hu_notMem := not_mem_of_isVertexPositionSet_two_le hconn hS (by omega)
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]; omega
  obtain ⟨v₀, hv₀u, hcompl_eq⟩ : ∃ v₀ : V, v₀ ≠ u ∧ Finset.univ \ S = {u, v₀} := by
    have hu_mem : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notMem⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_mem, hcompl_card])
    exact ⟨v₀, (Finset.mem_erase.mp (hv₀ ▸ Finset.mem_singleton_self v₀)).1,
      by rw [← Finset.insert_erase hu_mem, hv₀]⟩
  have hmem_S_iff : ∀ z : V, z ∈ S ↔ z ≠ u ∧ z ≠ v₀ := fun z ↦ by
    have : z ∈ Finset.univ \ S ↔ z = u ∨ z = v₀ := by simp [hcompl_eq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this; tauto
  let N2 : Finset V := (Finset.univ.erase u) \ G.neighborFinset u
  have hN2_card : 2 ≤ N2.card := by dsimp [N2]; rw [card_nonNbrs G u]; omega
  have hmem_N2 : ∀ {z : V}, z ≠ u → ¬ G.Adj u z → z ∈ N2 := fun hzu hnuz ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ _⟩,
      fun hm ↦ hnuz ((mem_neighborFinset G u _).mp hm)⟩
  have hN2_spec : ∀ x ∈ N2, x ≠ u ∧ ¬ G.Adj u x ∧ 2 ≤ G.dist u x := by
    intro x hx
    simp only [N2, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_neighborFinset] at hx
    refine ⟨hx.1, hx.2, ?_⟩; by_contra! hlt
    have := Nat.ne_of_gt (hconn.pos_dist_of_ne hx.1.symm)
    exact hx.2 (dist_eq_one_iff_adj.mp (by omega))
  have hN2_mem_S : ∀ x ∈ N2, x ∈ S := by
    intro x hx; by_contra hxnS; obtain ⟨hxu, hnux, _⟩ := hN2_spec x hx
    have hxv₀ : x = v₀ := by have := (hmem_S_iff x).not.mp hxnS; tauto
    obtain ⟨y, hyN2, hyx⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hN2_card) x
    obtain ⟨hyu, hnuy, _⟩ := hN2_spec y hyN2
    have hyS : y ∈ S := (hmem_S_iff y).mpr ⟨hyu, hxv₀ ▸ hyx⟩
    obtain ⟨q, hq_len⟩ := (hconn u y).exists_walk_length_eq_dist
    cases q with
    | nil => exact hyu rfl
    | @cons _ w _ huw _ =>
      have hwS : w ∈ S := (hmem_S_iff w).mpr
        ⟨huw.ne', fun hwv ↦ hnux ((hwv.trans hxv₀.symm) ▸ huw)⟩
      exact hnuy ((hS hyS (Walk.isGeodesic_iff.mpr hq_len) (by simp) hwS) ▸ huw)
  have hx_nbr_v₀ : ∀ x ∈ N2, G.Adj u v₀ ∧ G.Adj v₀ x := by
    intro x hx; obtain ⟨hxu, hnux, hdx2⟩ := hN2_spec x hx
    obtain ⟨q, hq_len⟩ := (hconn u x).exists_walk_length_eq_dist
    have hq_geo : q.IsGeodesic := Walk.isGeodesic_iff.mpr hq_len
    have hdist2 : G.dist u x = 2 := by
      by_contra hne2; have hq3 : 3 ≤ q.length := by omega
      cases q with
      | nil => simp at hq3
      | @cons _ w₁ _ huw₁ q' => cases q' with
        | nil => simp at hq3
        | @cons _ w₂ _ hw₁w₂ q'' =>
          have hsub_geo : (Walk.cons huw₁ (Walk.cons hw₁w₂ Walk.nil)).IsGeodesic :=
            hq_geo.of_isSubwalk (Walk.isSubwalk_of_append_left rfl)
          have hne_02 : u ≠ w₂ := fun h ↦ by
            have hl : (Walk.cons huw₁ (Walk.cons hw₁w₂ Walk.nil)).length = 0 := by
              rw [hsub_geo, h, SimpleGraph.dist_self]
            simp at hl
          have hne_1x : w₁ ≠ x := fun h ↦ by
            have hl : (Walk.cons huw₁ (Walk.cons hw₁w₂ q'')).length = 1 := by
              rw [hq_geo, ← h, dist_eq_one_iff_adj.mpr huw₁]
            simp only [Walk.length_cons] at hl; omega
          have hne_2x : w₂ ≠ x := fun h ↦ by
            subst h
            have heq2 : G.dist u w₂ = 2 := le_antisymm
              ((dist_le (Walk.cons huw₁ (Walk.cons hw₁w₂ Walk.nil))).trans (by simp)) hdx2
            rw [heq2] at hq_len; simp only [Walk.length_cons] at hq_len; omega
          by_cases hw₁S : w₁ ∈ S
          · have hw₂_notS : w₂ ∉ S := fun hw₂S ↦ hw₁w₂.ne (hS hw₂S hsub_geo (by simp) hw₁S)
            have hw₂v₀ : w₂ = v₀ := by have := (hmem_S_iff w₂).not.mp hw₂_notS; tauto
            have hxS : x ∈ S := (hmem_S_iff x).mpr ⟨hxu, fun hxv ↦ hne_2x (hw₂v₀.trans hxv.symm)⟩
            exact hne_1x (hS hxS hq_geo (by simp) hw₁S)
          · have hw₁v₀ : w₁ = v₀ := by
              have := (hmem_S_iff w₁).not.mp hw₁S; have := huw₁.ne'; tauto
            have hw₂S : w₂ ∈ S := (hmem_S_iff w₂).mpr
              ⟨hne_02.symm, fun hw₂v ↦ hw₁w₂.ne (hw₁v₀.trans hw₂v.symm)⟩
            have hxS : x ∈ S := (hmem_S_iff x).mpr ⟨hxu, fun hxv ↦ hne_1x (hw₁v₀.trans hxv.symm)⟩
            exact hne_2x (hS hxS hq_geo (by simp) hw₂S)
    have hq2 : q.length = 2 := hq_len.trans hdist2
    let w := q.getVert 1
    have huw : G.Adj u w := by simpa [w] using q.adj_getVert_succ (by omega : 0 < q.length)
    have hwx : G.Adj w x := by
      have := q.adj_getVert_succ (by omega : 1 < q.length)
      rw [show 1 + 1 = q.length by omega, Walk.getVert_length] at this; exact this
    have hw_eq_v₀ : w = v₀ := by
      by_contra hwv₀
      exact hwx.ne (hS (hN2_mem_S x hx) hq_geo (q.getVert_mem_support 1)
        ((hmem_S_iff w).mpr ⟨huw.ne', hwv₀⟩))
    subst hw_eq_v₀; exact ⟨huw, hwx⟩
  obtain ⟨x₀, hx₀N2⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hN2_card)
  obtain ⟨huv₀, hv₀x₀⟩ := hx_nbr_v₀ x₀ hx₀N2
  have hdom : ∀ w : V, w ≠ u → w ≠ v₀ → G.Adj u w ∨ G.Adj v₀ w := fun w hwu _ ↦
    if huw : G.Adj u w then Or.inl huw else Or.inr (hx_nbr_v₀ w (hmem_N2 hwu huw)).2
  have hnocross : ∀ x y : V, G.Adj u x → x ≠ v₀ → ¬ G.Adj u y → y ≠ u → ¬ G.Adj x y := by
    intro x y hux hxv₀ hnuy hyu hxy
    have hx_notS : x ∉ S := fun hxS ↦ hxy.ne (hS (hN2_mem_S y (hmem_N2 hyu hnuy))
      (dist_two_and_isGeodesic hux hxy hyu.symm hnuy).2 (by simp) hxS)
    have := (hmem_S_iff x).not.mp hx_notS; have := hux.ne'; tauto
  have hcut : G.IsCutVertex v₀ := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨u, x₀, hv₀u.symm, hv₀x₀.ne', hconn u x₀, fun p ↦ ?_⟩; by_contra hv₀_not
    suffices ∀ {a b : V} (q : G.Walk a b), a ∉ N2 → b ∈ N2 → v₀ ∉ q.support → False from
      this p (fun hm ↦ (hN2_spec u hm).1 rfl) hx₀N2 hv₀_not
    intro a b q ha hb hv₀q; induction q with
    | nil => exact ha hb
    | @cons c d _ hcd r ih =>
      have hcv₀ : c ≠ v₀ := fun h ↦ hv₀q (h ▸ List.mem_cons_self)
      by_cases hdN2 : d ∈ N2
      · have hcu : c ≠ u := fun hcu ↦ (hN2_spec d hdN2).2.1 (hcu ▸ hcd)
        have huc : G.Adj u c := by by_contra hnuc; exact ha (hmem_N2 hcu hnuc)
        obtain ⟨hdu, hnud, _⟩ := hN2_spec d hdN2
        exact hnocross c d huc hcv₀ hnud hdu hcd
      · exact ih hdN2 hb (fun hm ↦ hv₀q (List.mem_cons_of_mem c hm))
  exact ⟨v₀, huv₀, hcut, hdom, hnocross⟩

/-- Lemma 4.3: In a connected finite graph `G` of order
`n ≥ 2`, `p_u(G) = n - 2` iff either `d(u) = n - 2` or `u` has a cut-vertex neighbor `v` such
that `{u, v}` dominates `G` and no vertex outside `{u, v} ∪ N(u)` is adjacent to `N(u) \ {v}`. -/
theorem vertexPositionNum_eq_card_sub_two_iff {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    [DecidableRel G.Adj] (hconn : G.Connected) (u : V) :
    vertexPositionNum G u = Fintype.card V - 2 ↔
      G.degree u = Fintype.card V - 2 ∨
        ∃ v : V, G.Adj u v ∧ G.IsCutVertex v ∧
          (∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w) ∧
          (∀ x y : V, G.Adj u x → x ≠ v → ¬ G.Adj u y → y ≠ u → ¬ G.Adj x y) := by
  classical
  refine ⟨vertexPositionNum_eq_card_sub_two_forward hconn u, fun h ↦ ?_⟩
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hle1 := vertexPositionNum_le_card_sub_one_of_connected hconn u
  rcases h with hdeg | ⟨v, huv, hcut, hdom, hnocross⟩
  · have hne1 : vertexPositionNum G u ≠ Fintype.card V - 1 := by
      rw [ne_eq, vertexPositionNum_eq_card_sub_one_iff hconn u,
        ← degree_eq_card_sub_one_iff_univ G u]; omega
    have := hdeg ▸ degree_le_vertexPositionNum G u; omega
  · have hpos := isVertexPositionSet_compl_pair_of_cut_dom huv hdom hnocross
    let S : Finset V := (Finset.univ.erase u).erase v
    have hpos_S : IsVertexPositionSet G u (S : Set V) :=
      (by ext w; simp [S] : (S : Set V) = Set.univ \ {u, v}).symm ▸ hpos
    have hge2 : Fintype.card V - 2 ≤ vertexPositionNum G u := by
      rw [← card_univ_erase_two huv.ne]; exact hpos_S.card_le_vertexPositionNum
    have hne1 : vertexPositionNum G u ≠ Fintype.card V - 1 := by
      rw [ne_eq, vertexPositionNum_eq_card_sub_one_iff hconn u]
      exact not_univ_of_isCutVertex hcut huv.ne
    omega

/-- Uniqueness part of Lemma 4.3: When `d(u) ≤ n - 3` and
`p_u(G) = n - 2`, there is a unique cut-vertex neighbor `v` of `u` with `{u, v}` dominating `G`,
and `V(G) \ {u, v}` is the unique `u`-position set of cardinality `n - 2`. -/
theorem unique_maximum_isVertexPositionSet_of_vertexPositionNum_eq_card_sub_two
    {G : SimpleGraph V} [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (hconn : G.Connected) (u : V) (hdeg : G.degree u ≤ Fintype.card V - 3)
    (hpu : vertexPositionNum G u = Fintype.card V - 2) :
    ∃! v : V, G.Adj u v ∧ G.IsCutVertex v ∧
      (∀ w : V, w ≠ u → w ≠ v → G.Adj u w ∨ G.Adj v w) ∧
      ∀ S : Finset V, IsVertexPositionSet G u (S : Set V) → S.card = Fintype.card V - 2 →
        (S : Set V) = Set.univ \ {u, v} := by
  classical
  have hdeg1 := one_le_degree_of_connected hconn u
  rcases (vertexPositionNum_eq_card_sub_two_iff hconn u).mp hpu with hdeg_eq |
    ⟨v, huv, hcut, hdom, hnocross⟩
  · omega
  · let N2 : Finset V := (Finset.univ.erase u) \ G.neighborFinset u
    have hN2_card : 2 ≤ N2.card := by dsimp [N2]; rw [card_nonNbrs G u]; omega
    have hN2_props : ∀ y ∈ N2, y ≠ u ∧ ¬ G.Adj u y := fun y hy ↦
      ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1,
        fun hadj ↦ (Finset.mem_sdiff.mp hy).2 ((mem_neighborFinset G u y).mpr hadj)⟩
    have huniq_S : ∀ S : Finset V, IsVertexPositionSet G u (S : Set V) →
        S.card = Fintype.card V - 2 → (S : Set V) = Set.univ \ {u, v} := by
      intro S hS hScard
      have hu_notMem := not_mem_of_isVertexPositionSet_two_le hconn hS (by omega)
      have hv_notMem : v ∉ S := by
        intro hvS
        have hv_not_N2 : v ∉ N2 := fun hm ↦ (hN2_props v hm).2 huv
        have hex_y : ∃ y ∈ N2, y ∈ S := by
          by_contra! hdisj
          have hsub : S ⊆ (Finset.univ.erase u) \ N2 := fun z hz ↦ Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨fun hzu ↦ hu_notMem (hzu ▸ hz), Finset.mem_univ z⟩,
              fun hzN2 ↦ hdisj z hzN2 hz⟩
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.sdiff_subset,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, card_nonNbrs G u]
            at hcard_le; omega
        obtain ⟨y, hyN2, hyS⟩ := hex_y
        obtain ⟨hyu, hnuy⟩ := hN2_props y hyN2
        have hvy : G.Adj v y := (hdom y hyu (fun hyv ↦ hv_not_N2 (hyv ▸ hyN2))).resolve_left hnuy
        exact hvy.ne (hS hyS (dist_two_and_isGeodesic huv hvy hyu.symm hnuy).2 (by simp) hvS)
      have hsub : S ⊆ (Finset.univ.erase u).erase v := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzv ↦ hv_notMem (hzv ▸ hz),
          Finset.mem_erase.mpr ⟨fun hzu ↦ hu_notMem (hzu ▸ hz), Finset.mem_univ z⟩⟩
      have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [card_univ_erase_two huv.ne]; omega)
      ext w; rw [hEq]; simp
    refine ⟨v, ⟨huv, hcut, hdom, huniq_S⟩, ?_⟩
    rintro v' ⟨huv', _, hdom', _⟩; by_contra hv'v
    obtain ⟨y, hyN2, hyv⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two hN2_card) v
    obtain ⟨hyu, hnuy⟩ := hN2_props y hyN2
    have hv'y : G.Adj v' y := (hdom' y hyu (fun hyv' ↦ hnuy (hyv' ▸ huv'))).resolve_left hnuy
    have hpos := isVertexPositionSet_compl_pair_of_cut_dom huv hdom hnocross
    exact hv'y.ne (hpos (by simp [hyu, hyv]) (dist_two_and_isGeodesic huv' hv'y hyu.symm hnuy).2
      (by simp) (by simp [huv'.ne', hv'v]))

/-- Counterexample showing why `G.degree u ≤ Fintype.card V - 3` is required for uniqueness in
Lemma 4.3: in `pathGraph 3` (`n = 3`), `u = 0` has `p_0(P_3) = 1 = 3 - 2` and cut-vertex neighbor
`v = 1` with `{0, 1}` dominating `P_3`, yet both `{1}` and `{2}` are `0`-position sets of size `1`.
-/
theorem lemma43_uniqueness_degree_n_sub_two_counterexample :
    (pathGraph 3).Connected ∧
      vertexPositionNum (pathGraph 3) 0 = Fintype.card (Fin 3) - 2 ∧
      (pathGraph 3).Adj 0 1 ∧ (pathGraph 3).IsCutVertex (1 : Fin 3) ∧
      (∀ w : Fin 3, w ≠ 0 → w ≠ 1 → (pathGraph 3).Adj 0 w ∨ (pathGraph 3).Adj 1 w) ∧
      IsVertexPositionSet (pathGraph 3) 0 ({1} : Set (Fin 3)) ∧
      IsVertexPositionSet (pathGraph 3) 0 ({2} : Set (Fin 3)) ∧
      ({1} : Finset (Fin 3)).card = Fintype.card (Fin 3) - 2 ∧
      ({2} : Finset (Fin 3)).card = Fintype.card (Fin 3) - 2 := by
  refine ⟨connected_pathGraph_add_one 2, ?_, by simp [pathGraph_adj], ?_, ?_,
    isVertexPositionSet_singleton _ 0 1, isVertexPositionSet_singleton _ 0 2, by simp, by simp⟩
  · have hecc_bound := vertexPositionNum_add_eccent_le_card (connected_pathGraph_add_one 2) 0
    have hdist2 : (pathGraph 3).dist 0 2 = 2 :=
      (dist_two_and_isGeodesic (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)
        (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2) (by decide)
        (by simp [pathGraph_adj])).1
    have hecc_ge : 2 ≤ ((pathGraph 3).eccent 0).toNat :=
      calc 2 = (pathGraph 3).dist 0 2 := hdist2.symm
        _ ≤ ((pathGraph 3).eccent 0).toNat :=
          dist_le_eccent_toNat (connected_pathGraph_add_one 2) 0 2
    have := one_le_vertexPositionNum (pathGraph 3) 0
    change vertexPositionNum (pathGraph 3) 0 + ((pathGraph 3).eccent 0).toNat ≤ 3 at hecc_bound
    change vertexPositionNum (pathGraph 3) 0 = 1; omega
  · rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨0, 2, by decide, by decide, (connected_pathGraph_add_one 2) 0 2, fun p ↦ ?_⟩
    cases p with
    | @cons _ w _ h0w q =>
      fin_cases w
      · simp at h0w
      · exact List.mem_cons_of_mem _ q.start_mem_support
      · simp [pathGraph_adj] at h0w
  · intro w hw0 hw1; fin_cases w <;> simp_all [pathGraph_adj]

/-- Five-vertex graph on `Fin 5` with edges `{0, 1}, {0, 2}, {1, 3}, {2, 3}, {1, 4}`: `v = 1` is a
cutvertex neighbor of `u = 0` and `{0, 1}` dominates `V`, yet `3 ∈ N^2(0)` is adjacent to
`2 ∈ N(0)`. -/
def lemma43ConverseCounterexampleGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    let p := if a.val < b.val then (a.val, b.val) else (b.val, a.val)
    p ∈ ([(0, 1), (0, 2), (1, 3), (2, 3), (1, 4)] : List (ℕ × ℕ))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel lemma43ConverseCounterexampleGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∈ _))

/-- Counterexample showing why case (ii) in Lemma 4.3 requires that no vertex of `N^2(u)` is
adjacent to `N(u) \ {v}`: in `lemma43ConverseCounterexampleGraph` (`n = 5`), `u = 0` has
cut-vertex neighbor `v = 1` and `{0, 1}` dominates the graph, yet `p_0(G) = 2 ≠ 3 = 5 - 2`. -/
theorem lemma43_converse_cut_dom_counterexample :
    lemma43ConverseCounterexampleGraph.Connected ∧
      lemma43ConverseCounterexampleGraph.Adj 0 1 ∧
      lemma43ConverseCounterexampleGraph.IsCutVertex (1 : Fin 5) ∧
      (∀ w : Fin 5, w ≠ 0 → w ≠ 1 →
        lemma43ConverseCounterexampleGraph.Adj 0 w ∨ lemma43ConverseCounterexampleGraph.Adj 1 w) ∧
      vertexPositionNum lemma43ConverseCounterexampleGraph 0 = 2 ∧
      vertexPositionNum lemma43ConverseCounterexampleGraph 0 ≠ Fintype.card (Fin 5) - 2 := by
  let G := lemma43ConverseCounterexampleGraph
  have h01 : G.Adj 0 1 := by decide
  have h02 : G.Adj 0 2 := by decide
  have h23 : G.Adj 2 3 := by decide
  have h14 : G.Adj 1 4 := by decide
  have hconn : G.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact h01.reachable.trans h14.reachable
  have hp0 : vertexPositionNum G 0 = 2 := by
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G 0; rw [← hScard]
      by_cases hS2 : S.card ≤ 1; · omega
      have h0_not : (0 : Fin 5) ∉ S := not_mem_of_isVertexPositionSet_two_le hconn hS (by omega)
      have hpair : ∀ {a b : Fin 5}, G.Adj 0 a → G.Adj a b → (0 : Fin 5) ≠ b → ¬ G.Adj 0 b →
          (S ∩ ({a, b} : Finset (Fin 5))).card ≤ 1 := by
        intro a b h0a hab h0b hn0b
        have hgeo := (dist_two_and_isGeodesic h0a hab h0b hn0b).2
        rw [Finset.card_le_one]; intro x hx y hy; by_contra hxy
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
        · exact hxy rfl
        · exact hxy (hS hy.1 hgeo (by simp) hx.1)
        · exact hxy (hS hx.1 hgeo (by simp) hy.1).symm
        · exact hxy rfl
      have hsub : S ⊆ (S ∩ ({1, 4} : Finset (Fin 5))) ∪ (S ∩ ({2, 3} : Finset (Fin 5))) := by
        intro w hw; fin_cases w; · exact (h0_not hw).elim
        all_goals simp_all
      have h1 := hpair h01 h14 (by decide) (by decide)
      have h2 := hpair h02 h23 (by decide) (by decide)
      have hu := Finset.card_union_le (S ∩ ({1, 4} : Finset (Fin 5)))
        (S ∩ ({2, 3} : Finset (Fin 5)))
      have hc := Finset.card_le_card hsub; omega
    · exact (by decide : 2 ≤ G.degree 0).trans (degree_le_vertexPositionNum G 0)
  refine ⟨hconn, h01, ?_, fun w hw0 hw1 ↦ by
      fin_cases w <;> first | exact (hw0 rfl).elim | exact (hw1 rfl).elim | decide,
    hp0, by rw [hp0]; decide⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨0, 4, by decide, by decide, hconn 0 4, fun p ↦ ?_⟩
  suffices ∀ {u w : Fin 5} (q : G.Walk u w), u ≠ 4 → w = 4 → (1 : Fin 5) ∈ q.support from
    this p (by decide) rfl
  intro u w q hu4 hw4; induction q with
  | nil => exact (hu4 hw4).elim
  | @cons u' v' w' hadj _ ih =>
    by_cases hu1 : u' = 1; · exact hu1 ▸ List.mem_cons_self
    by_cases hv1 : v' = 1; · exact List.mem_cons_of_mem _ (hv1 ▸ Walk.start_mem_support _)
    have hv4 : v' ≠ 4 := fun h ↦ by
      subst h; fin_cases u' <;> first | exact hu1 rfl | exact absurd hadj (by decide)
    exact List.mem_cons_of_mem _ (ih hv4 hw4)

end VertexPositionSubTwo

/-! ### 4. Graphs with $\mathrm{vp}^-(G) = \mathrm{vp}(G) = n - 2$ (Theorem 4.4) -/

section EquipartiteTwo

variable {V : Type*}

private lemma dist_ge_three_of_cut_dom {G : SimpleGraph V} {u v w x : V}
    (huv : G.Adj u v) (hdom : ∀ z : V, z ≠ u → z ≠ v → G.Adj u z ∨ G.Adj v z)
    (hnocross : ∀ a b : V, G.Adj u a → a ≠ v → ¬ G.Adj u b → b ≠ u → ¬ G.Adj a b)
    (huw : G.Adj u w) (hwv : w ≠ v) (hnvw : ¬ G.Adj v w) (hxu : x ≠ u) (hnux : ¬ G.Adj u x) :
    3 ≤ G.dist x w := by
  have hxw : x ≠ w := fun h ↦ hnux (h ▸ huw)
  have hnxw : ¬ G.Adj x w := fun h ↦ hnocross w x huw hwv hnux hxu h.symm
  have hvx : G.Adj v x := (hdom x hxu (fun h ↦ hnux (h ▸ huv))).resolve_left hnux
  have hreach : G.Reachable x w :=
    (Walk.cons hvx.symm (Walk.cons huv.symm (Walk.cons huw Walk.nil))).reachable
  by_contra! hlt
  have := Nat.ne_of_gt (hreach.pos_dist_of_ne hxw)
  have hd2 : G.dist x w = 2 := by
    have : G.dist x w ≠ 1 := fun h1 ↦ hnxw (dist_eq_one_iff_adj.mp h1); omega
  obtain ⟨q, hq_len⟩ := hreach.exists_walk_length_eq_dist; rw [hd2] at hq_len
  cases q with
  | nil => simp at hq_len
  | @cons _ y _ hxy q' => cases q' with
    | nil => simp at hq_len
    | @cons _ z _ hyw r => cases r with
      | nil =>
        have hyu : y ≠ u := fun h ↦ hnux (h ▸ hxy).symm
        have hyv : y ≠ v := fun h ↦ hnvw (h ▸ hyw)
        rcases hdom y hyu hyv with huy | hvy
        · exact hnocross y x huy hyv hnux hxu hxy.symm
        · exact hnocross w y huw hwv
            (fun huy ↦ hnocross y x huy hyv hnux hxu hxy.symm) hyu hyw.symm
      | cons _ _ => simp at hq_len

/-- Theorem 4.4 (, degree characterization): For a connected finite graph
`G` of order `n ≥ 4`, `\mathrm{vp}^-(G) = \mathrm{vp}(G) = n - 2` iff `G` is `(n - 2)`-regular. -/
theorem lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_two_iff_deg
    {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 4 ≤ Fintype.card V) :
    lowerVertexPositionNum G = Fintype.card V - 2 ∧
        upperVertexPositionNum G = Fintype.card V - 2 ↔
      ∀ u : V, G.degree u = Fintype.card V - 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun ⟨hlow, hhigh⟩ u ↦ ?_, fun hdeg ↦ ?_⟩
  · have hpu : vertexPositionNum G u = Fintype.card V - 2 := le_antisymm
      ((vertexPositionNum_le_upperVertexPositionNum G u).trans_eq hhigh)
      (hlow ▸ lowerVertexPositionNum_le_vertexPositionNum G u)
    rcases (vertexPositionNum_eq_card_sub_two_iff hconn u).mp hpu with hdeg |
      ⟨v, huv, _, hdom, hnocross⟩
    · exact hdeg
    · exfalso
      have hno_univ : ¬ ∃ z : V, ∀ y : V, y ≠ z → G.Adj z y := by
        rw [← upperVertexPositionNum_eq_card_sub_one_iff hconn]; omega
      push Not at hno_univ
      obtain ⟨w, hwv, hnvw⟩ := hno_univ v
      have huw : G.Adj u w := (hdom w (fun h ↦ hnvw (h ▸ huv.symm)) hwv).resolve_right hnvw
      obtain ⟨x, hxu, hnux⟩ := hno_univ u
      have hd3 := dist_ge_three_of_cut_dom huv hdom hnocross huw hwv hnvw hxu hnux
      have hecc_ge : 3 ≤ (G.eccent x).toNat := hd3.trans (dist_le_eccent_toNat hconn x w)
      have hecc_bound := vertexPositionNum_add_eccent_le_card hconn x
      have hpx_ge := hlow ▸ lowerVertexPositionNum_le_vertexPositionNum G x; omega
  · have hall : ∀ u : V, vertexPositionNum G u = Fintype.card V - 2 := fun u ↦
      (vertexPositionNum_eq_card_sub_two_iff hconn u).mpr (Or.inl (hdeg u))
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G; rw [← hu, hall u]
    · obtain ⟨u, hu⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum G; rw [← hu, hall u]

private lemma fixed_point_free_involution_decomp :
    ∀ (m : ℕ) (W : Type*) [Fintype W], Fintype.card W = m →
      ∀ (σ : W → W), (∀ w : W, σ (σ w) = w) → (∀ w : W, σ w ≠ w) →
        ∃ (r : ℕ) (e : W ≃ Σ _ : Fin r, Fin 2),
          Fintype.card W = 2 * r ∧ ∀ w : W, (e (σ w)).1 = (e w).1
  | 0, W, _, hcard, _, _, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨0, Equiv.equivOfIsEmpty W (Σ _ : Fin 0, Fin 2), by omega,
      fun w ↦ IsEmpty.elim' inferInstance w⟩
  | 1, W, _, hcard, _, _, hne => by
    obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    have : Unique W := ⟨⟨w₀⟩, fun w ↦ Fintype.card_le_one_iff.mp (by omega) w w₀⟩
    exact (hne w₀ (Subsingleton.elim _ _)).elim
  | m + 2, W, _, hcard, σ, hinv, hne => by
    classical
    obtain ⟨w₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let W' := {w : W // w ≠ w₀ ∧ w ≠ σ w₀}
    have hcard' : Fintype.card W' = m := by
      have h2 : (Finset.univ.filter fun w : W ↦ w ≠ w₀ ∧ w ≠ σ w₀) =
          (Finset.univ.erase w₀).erase (σ w₀) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
      rw [Fintype.card_subtype, h2, card_univ_erase_two (hne w₀).symm]; omega
    let σ' : W' → W' := fun w ↦ ⟨σ w.1,
      ⟨fun h ↦ w.2.2 (by rw [← hinv w.1, h]), fun h ↦ w.2.1 (by rw [← hinv w.1, h, hinv w₀])⟩⟩
    obtain ⟨r', e', hcard_r', he'_symm⟩ := fixed_point_free_involution_decomp m W' hcard' σ'
      (fun w ↦ Subtype.ext (hinv w.1)) (fun w h ↦ hne w.1 (congrArg Subtype.val h))
    refine ⟨r' + 1, ?_, by omega, ?_⟩
    · refine
      { toFun := fun w ↦ if h1 : w = w₀ then ⟨0, 0⟩ else if h2 : w = σ w₀ then ⟨0, 1⟩
          else ⟨(e' ⟨w, h1, h2⟩).1.succ, (e' ⟨w, h1, h2⟩).2⟩
        invFun := fun p ↦ if hk : p.1.val = 0 then (if p.2.val = 0 then w₀ else σ w₀)
          else (e'.symm ⟨⟨p.1.val - 1, by omega⟩, p.2⟩).1
        left_inv := fun w ↦ by
          by_cases h1 : w = w₀; · simp [h1]
          by_cases h2 : w = σ w₀; · rw [h2]; simp [hne w₀]
          have hne0 : ((e' ⟨w, h1, h2⟩).1.succ).val ≠ 0 := Nat.succ_ne_zero _
          simp only [h1, h2, ↓reduceDIte, hne0]
          exact congrArg Subtype.val (e'.symm_apply_apply ⟨w, h1, h2⟩)
        right_inv := fun ⟨⟨k, hk⟩, b⟩ ↦ by
          cases k with
          | zero => fin_cases b <;> simp [hne w₀]
          | succ k =>
            have h1 := (e'.symm ⟨⟨k, Nat.succ_lt_succ_iff.mp hk⟩, b⟩).2.1
            have h2 := (e'.symm ⟨⟨k, Nat.succ_lt_succ_iff.mp hk⟩, b⟩).2.2
            simp [h1, h2] }
    · intro w; dsimp only [Equiv.coe_fn_mk]
      by_cases h1 : w = w₀; · rw [h1]; simp [hne w₀]
      by_cases h2 : w = σ w₀; · rw [h2]; simp [hinv w₀, hne w₀]
      have hs1 : σ w ≠ w₀ := fun h ↦ h2 (by rw [← hinv w, h])
      have hs2 : σ w ≠ σ w₀ := fun h ↦ h1 (by rw [← hinv w, h, hinv w₀])
      simp only [h1, h2, hs1, hs2, ↓reduceDIte, Fin.succ_inj]; exact he'_symm ⟨w, h1, h2⟩

/-- Theorem 4.4 (, multipartite characterization): A connected finite graph
`G` of order `n ≥ 4` satisfies `\mathrm{vp}^-(G) = \mathrm{vp}(G) = n - 2` iff `G` is isomorphic to
a cocktail-party graph `K_{2,2,...,2}` (`r ≥ 2` parts of size `2`). -/
theorem lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_two_iff
    {G : SimpleGraph V} [Fintype V] [Nonempty V] (hconn : G.Connected)
    (hcard : 4 ≤ Fintype.card V) :
    lowerVertexPositionNum G = Fintype.card V - 2 ∧
        upperVertexPositionNum G = Fintype.card V - 2 ↔
      ∃ r : ℕ, 2 ≤ r ∧ Fintype.card V = 2 * r ∧
        Nonempty (G ≃g completeMultipartiteGraph (fun _ : Fin r ↦ Fin 2)) := by
  classical
  rw [lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_two_iff_deg
    hconn hcard]
  refine ⟨fun hdeg ↦ ?_, fun ⟨r, _, hcard_eq, ⟨e⟩⟩ u ↦ ?_⟩
  · have hex_non : ∀ u : V, ∃! v : V, v ≠ u ∧ ¬ G.Adj u v := by
      intro u; let nonNbrs := (Finset.univ.erase u) \ G.neighborFinset u
      have hcard1 : nonNbrs.card = 1 := by dsimp [nonNbrs]; rw [card_nonNbrs G u, hdeg u]; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      have hv_mem : v ∈ nonNbrs := hv ▸ Finset.mem_singleton_self v
      simp only [nonNbrs, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_neighborFinset] at hv_mem
      refine ⟨v, hv_mem, fun w hw ↦ ?_⟩
      have hw_mem : w ∈ nonNbrs := Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hw.1, Finset.mem_univ w⟩,
          fun hm ↦ hw.2 ((mem_neighborFinset G u w).mp hm)⟩
      rw [hv] at hw_mem; exact Finset.mem_singleton.mp hw_mem
    choose σ hσ_spec hσ_uniq using hex_non
    have hσ_inv : ∀ u : V, σ (σ u) = u := fun u ↦
      (hσ_uniq (σ u) u ⟨(hσ_spec u).1.symm, fun h ↦ (hσ_spec u).2 h.symm⟩).symm
    obtain ⟨r, e, hcard_eq, he_part⟩ := fixed_point_free_involution_decomp (Fintype.card V) V rfl
      σ hσ_inv (fun u ↦ (hσ_spec u).1)
    refine ⟨r, by omega, hcard_eq, ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
    change (e a).1 ≠ (e b).1 ↔ G.Adj a b
    refine ⟨fun hne ↦ ?_, fun hadj heq ↦ ?_⟩
    · by_contra hnad; by_cases hab : b = a
      · exact hne (hab ▸ rfl)
      · exact hne ((hσ_uniq a b ⟨hab, hnad⟩) ▸ (he_part a).symm)
    · have h2 : (e b).2 = (e a).2 ∨ (e b).2 = (e (σ a)).2 := by
        have := (e a).2.isLt; have := (e b).2.isLt; have := (e (σ a)).2.isLt
        have hne2 : (e (σ a)).2 ≠ (e a).2 := fun h ↦
          (hσ_spec a).1 (e.injective (Sigma.ext (he_part a) (heq_of_eq h)))
        simp only [Fin.ext_iff] at hne2 ⊢; omega
      rcases h2 with h2 | h2
      · exact G.loopless.irrefl a ((e.injective (Sigma.ext heq.symm (heq_of_eq h2))) ▸ hadj)
      · exact (hσ_spec a).2 ((e.injective
          (Sigma.ext (heq.symm.trans (he_part a).symm) (heq_of_eq h2))) ▸ hadj)
  · have hdeg_eq : G.degree u =
        (completeMultipartiteGraph (fun _ : Fin r ↦ Fin 2)).degree (e u) := by
      simp only [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
      · rw [mem_neighborFinset] at hw ⊢; exact e.map_rel_iff.mpr hw
      · rw [mem_neighborFinset] at hy ⊢; simpa using e.symm.map_rel_iff.mpr hy
    rw [hdeg_eq, hcard_eq]; obtain ⟨i, b⟩ := e u
    have hnbr : (completeMultipartiteGraph (fun _ : Fin r ↦ Fin 2)).neighborFinset ⟨i, b⟩ =
        Finset.univ.filter fun x : Σ _ : Fin r, Fin 2 ↦ x.1 ≠ i := by
      ext x; rw [mem_neighborFinset]; change i ≠ x.1 ↔ _; simp [ne_comm]
    have hcompl : (Finset.univ.filter fun x : Σ _ : Fin r, Fin 2 ↦ ¬ x.1 ≠ i).card = 2 := by
      have : (Finset.univ.filter fun x : Σ _ : Fin r, Fin 2 ↦ ¬ x.1 ≠ i) =
          Finset.univ.map ⟨fun c : Fin 2 ↦ (⟨i, c⟩ : Σ _ : Fin r, Fin 2),
            fun c₁ c₂ h ↦ by cases h; rfl⟩ := by
        ext ⟨j, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, ne_eq, not_not, true_and, Finset.mem_map]
        exact ⟨fun hji ↦ ⟨c, by subst hji; rfl⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum := card_filter_add_not
      (Finset.univ : Finset (Σ _ : Fin r, Fin 2)) (fun x : Σ _ : Fin r, Fin 2 ↦ x.1 ≠ i)
    simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_const, smul_eq_mul] at hsum hcompl
    rw [← card_neighborFinset_eq_degree, hnbr]; omega

end EquipartiteTwo

/-! ### 5. Graphs with $\mathrm{vp}^-(G) = n - 2$ and $\mathrm{vp}(G) = n - 1$ (Theorem 4.5) -/

section JoinOfCliques

universe u
variable {V : Type*}

/-- Predicate expressing that `G` has a universal cut vertex `v` whose deletion `G - {v}` is a
disjoint union of cliques (equivalently, `G` is the join of `K_1` with a disjoint union of at
least two cliques). -/
def IsJoinOfOneWithDisjointCliques (G : SimpleGraph V) : Prop :=
  ∃ v : V, G.IsCutVertex v ∧ (∀ w : V, w ≠ v → G.Adj v w) ∧
    ∀ a b c : V, a ≠ v → b ≠ v → c ≠ v → G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c

/-- Theorem 4.5 (lines 881–888): A connected finite graph `G` of order `n ≥ 4` satisfies
`\mathrm{vp}^-(G) = n - 2` and `\mathrm{vp}(G) = n - 1` iff either (i) every vertex has degree
`n - 1` or `n - 2` with at least one vertex of each degree, or (ii) `G` is the join of `K_1` with
a disjoint union of at least two cliques. -/
theorem lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff
    {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 4 ≤ Fintype.card V) :
    lowerVertexPositionNum G = Fintype.card V - 2 ∧
        upperVertexPositionNum G = Fintype.card V - 1 ↔
      ((∀ u : V, G.degree u = Fintype.card V - 1 ∨ G.degree u = Fintype.card V - 2) ∧
        (∃ u : V, G.degree u = Fintype.card V - 1) ∧
        (∃ u : V, G.degree u = Fintype.card V - 2)) ∨
      IsJoinOfOneWithDisjointCliques G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun ⟨hlow, hhigh⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hdeg_all : ∀ u : V, Fintype.card V - 2 ≤ G.degree u
    · left
      obtain ⟨v_univ, hv_univ⟩ := (upperVertexPositionNum_eq_card_sub_one_iff hconn).mp hhigh
      obtain ⟨u₀, hu₀⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G; rw [hlow] at hu₀
      refine ⟨fun w ↦ ?_, ⟨v_univ, (degree_eq_card_sub_one_iff_univ G v_univ).mpr hv_univ⟩,
        ⟨u₀, le_antisymm (hu₀ ▸ degree_le_vertexPositionNum G u₀) (hdeg_all u₀)⟩⟩
      have := degree_le_card_sub_one G w; have := hdeg_all w; omega
    · right; push Not at hdeg_all
      obtain ⟨u, hu_deg⟩ := hdeg_all
      have hpu_ne1 : vertexPositionNum G u ≠ Fintype.card V - 1 := fun heq ↦ by
        rw [vertexPositionNum_eq_card_sub_one_iff hconn u,
          ← degree_eq_card_sub_one_iff_univ G u] at heq; omega
      have hpu : vertexPositionNum G u = Fintype.card V - 2 := by
        have := vertexPositionNum_le_card_sub_one_of_connected hconn u
        have := hlow ▸ lowerVertexPositionNum_le_vertexPositionNum G u; omega
      rcases (vertexPositionNum_eq_card_sub_two_iff hconn u).mp hpu with hdeg_eq |
        ⟨v, huv, hcut, hdom, hnocross⟩
      · omega
      · have hv_univ : ∀ w : V, w ≠ v → G.Adj v w := by
          intro w hwv; by_contra hnvw
          have huw : G.Adj u w := (hdom w (fun h ↦ hnvw (h ▸ huv.symm)) hwv).resolve_right hnvw
          have hu_not_univ : ¬ ∀ z : V, z ≠ u → G.Adj u z := by
            rw [← degree_eq_card_sub_one_iff_univ G u]; omega
          push Not at hu_not_univ; obtain ⟨x, hxu, hnux⟩ := hu_not_univ
          have hd3 := dist_ge_three_of_cut_dom huv hdom hnocross huw hwv hnvw hxu hnux
          have hecc_ge : 3 ≤ (G.eccent x).toNat := hd3.trans (dist_le_eccent_toNat hconn x w)
          have hecc_bound := vertexPositionNum_add_eccent_le_card hconn x
          have hpx_ge := hlow ▸ lowerVertexPositionNum_le_vertexPositionNum G x; omega
        refine ⟨v, hcut, hv_univ, fun a b c hav hbv hcv hab hbc hac ↦ ?_⟩; by_contra hnac
        obtain ⟨x, y, hxv, hyv, _, hall⟩ :=
          SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
        have hex_sep : ∃ z : V, z ≠ v ∧ ∀ q : G.Walk a z, v ∈ q.support := by
          by_cases hax_sep : ∀ q : G.Walk a x, v ∈ q.support
          · exact ⟨x, hxv, hax_sep⟩
          · push Not at hax_sep; obtain ⟨qa, hqa⟩ := hax_sep
            refine ⟨y, hyv, fun qy ↦ by_contra fun hvqy ↦ ?_⟩
            have hcomb := hall (qa.reverse.append qy)
            rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse]
              at hcomb
            rcases hcomb with h1 | h2
            · exact hqa h1
            · exact hvqy (List.mem_of_mem_tail h2)
        obtain ⟨z, hzv, haz_sep⟩ := hex_sep
        have hza : z ≠ a := fun hza ↦ by
          subst hza; have := haz_sep Walk.nil
          rw [Walk.support_nil, List.mem_singleton] at this; exact hzv this.symm
        have hnza : ¬ G.Adj a z := fun hadj ↦ by
          have hmem := haz_sep (Walk.cons hadj Walk.nil)
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hmem
          rcases hmem with rfl | rfl <;> contradiction
        have hzc : z ≠ c := fun hzc ↦ by
          subst hzc; have hmem := haz_sep (Walk.cons hab (Walk.cons hbc Walk.nil))
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hmem
          rcases hmem with rfl | rfl | rfl <;> contradiction
        have ha_deg3 : G.degree a ≤ Fintype.card V - 3 := by
          have hsub : G.neighborFinset a ⊆ ((Finset.univ.erase a).erase c).erase z := fun w hw ↦ by
            have haw : G.Adj a w := (mem_neighborFinset G a w).mp hw
            exact Finset.mem_erase.mpr ⟨fun hwz ↦ hnza (hwz ▸ haw), Finset.mem_erase.mpr
              ⟨fun hwc ↦ hnac (hwc ▸ haw), Finset.mem_erase.mpr ⟨haw.ne', Finset.mem_univ w⟩⟩⟩
          rw [← card_neighborFinset_eq_degree]
          refine (Finset.card_le_card hsub).trans ?_
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨hzc, Finset.mem_erase.mpr ⟨hza, Finset.mem_univ z⟩⟩), card_univ_erase_two hac]; omega
        have hpa : vertexPositionNum G a = Fintype.card V - 2 := by
          have := vertexPositionNum_le_card_sub_one_of_connected hconn a
          have hne1 : vertexPositionNum G a ≠ Fintype.card V - 1 := fun heq ↦ by
            rw [vertexPositionNum_eq_card_sub_one_iff hconn a] at heq
            exact not_univ_of_isCutVertex hcut hav heq
          have := hlow ▸ lowerVertexPositionNum_le_vertexPositionNum G a; omega
        obtain ⟨v₁, ⟨_, _, _, huniq_S⟩, _⟩ :=
          unique_maximum_isVertexPositionSet_of_vertexPositionNum_eq_card_sub_two hconn a
            ha_deg3 hpa
        obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G a
        have hpos_av₁ : IsVertexPositionSet G a (Set.univ \ {a, v₁}) :=
          (huniq_S S hS (hScard.trans hpa)) ▸ hS
        have hv₁_eq : v₁ = v := by
          by_contra hv₁v
          have hv_mem : v ∈ Set.univ \ {a, v₁} := by simp [Ne.symm hav, Ne.symm hv₁v]
          have hc_mem : c ∈ Set.univ \ {a, v₁} := by
            refine ⟨trivial, ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨hac.symm, fun hcv₁ ↦ hzv (hpos_av₁ (by simp [hza, hcv₁ ▸ hzc])
              (dist_two_and_isGeodesic (hv_univ a hav).symm (hv_univ z hzv) hza.symm hnza).2
              (by simp) hv_mem).symm⟩
          exact hcv (hpos_av₁ hc_mem
            (dist_two_and_isGeodesic (hv_univ a hav).symm (hv_univ c hcv) hac hnac).2
            (by simp) hv_mem).symm
        subst hv₁_eq
        exact hbc.ne (hpos_av₁ (by simp [hac.symm, hcv])
          (dist_two_and_isGeodesic hab hbc hac hnac).2 (by simp) (by simp [hab.ne', hbv]))
  · have hlow_of : ∀ (w₀ : V), vertexPositionNum G w₀ ≠ Fintype.card V - 1 →
        (∀ w : V, Fintype.card V - 2 ≤ vertexPositionNum G w) →
        lowerVertexPositionNum G = Fintype.card V - 2 := by
      intro w₀ hw₀ hall; apply le_antisymm
      · refine (lowerVertexPositionNum_le_vertexPositionNum G w₀).trans ?_
        have := vertexPositionNum_le_card_sub_one_of_connected hconn w₀; omega
      · obtain ⟨w, hw⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
        rw [← hw]; exact hall w
    rcases h with ⟨hdeg_or, ⟨u_hi, hu_hi⟩, ⟨u_lo, hu_lo⟩⟩ | ⟨v, hcut, hv_univ, hcliques⟩
    · have hhigh : upperVertexPositionNum G = Fintype.card V - 1 := le_antisymm
        (Finset.sup_le fun x _ ↦ vertexPositionNum_le_card_sub_one_of_connected hconn x)
        ((hu_hi ▸ degree_le_vertexPositionNum G u_hi).trans
          (vertexPositionNum_le_upperVertexPositionNum G u_hi))
      have hall_ge2 : ∀ w : V, Fintype.card V - 2 ≤ vertexPositionNum G w := fun w ↦ by
        rcases hdeg_or w with h1 | h2
        · have := h1 ▸ degree_le_vertexPositionNum G w; omega
        · exact h2 ▸ degree_le_vertexPositionNum G w
      have hne1 : vertexPositionNum G u_lo ≠ Fintype.card V - 1 := fun heq ↦ by
        rw [vertexPositionNum_eq_card_sub_one_iff hconn u_lo,
          ← degree_eq_card_sub_one_iff_univ G u_lo] at heq; omega
      exact ⟨hlow_of u_lo hne1 hall_ge2, hhigh⟩
    · have hhigh : upperVertexPositionNum G = Fintype.card V - 1 :=
        (upperVertexPositionNum_eq_card_sub_one_iff hconn).mpr ⟨v, hv_univ⟩
      have hall_ge2 : ∀ w : V, Fintype.card V - 2 ≤ vertexPositionNum G w := by
        intro w; by_cases hwv : w = v
        · subst hwv; have := (vertexPositionNum_eq_card_sub_one_iff hconn w).mpr hv_univ; omega
        · have hpos := isVertexPositionSet_compl_pair_of_cut_dom (hv_univ w hwv).symm
            (fun z _ hzv ↦ Or.inr (hv_univ z hzv))
            (fun x y hwx hxv hnwy hyw hxy ↦ hnwy (hcliques y x w
              (fun hyv ↦ hnwy (hyv ▸ hv_univ w hwv).symm) hxv hwv hxy.symm hwx.symm hyw).symm)
          let S : Finset V := (Finset.univ.erase w).erase v
          have hpos_S : IsVertexPositionSet G w (S : Set V) :=
            (by ext z; simp [S] : (S : Set V) = Set.univ \ {w, v}).symm ▸ hpos
          rw [← card_univ_erase_two hwv]; exact hpos_S.card_le_vertexPositionNum
      obtain ⟨a, _, hav, _, _, _⟩ :=
        SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
      have hpa_ne1 : vertexPositionNum G a ≠ Fintype.card V - 1 := fun heq ↦ by
        rw [vertexPositionNum_eq_card_sub_one_iff hconn a] at heq
        exact not_univ_of_isCutVertex hcut hav heq
      exact ⟨hlow_of a hpa_ne1 hall_ge2, hhigh⟩

/-- Explicit join realization of Case (ii) in Theorem 4.5: `G` satisfies
`IsJoinOfOneWithDisjointCliques G` iff `G` is isomorphic to the join of `K_1`
(`⊤ : SimpleGraph Unit`) with a disjoint union of at least two nonempty cliques. -/
theorem isJoinOfOneWithDisjointCliques_iff_iso_completeJoin {V : Type u} {G : SimpleGraph V}
    [Finite V] :
    IsJoinOfOneWithDisjointCliques G ↔
      ∃ (ι : Type u) (_ : Fintype ι) (W : ι → Type u) (_ : ∀ i, Fintype (W i)),
        2 ≤ Fintype.card ι ∧ (∀ i, Nonempty (W i)) ∧
          Nonempty (G ≃g (⊤ : SimpleGraph Unit).completeJoin
            (disjointUnion fun i : ι ↦ (⊤ : SimpleGraph (W i)))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun ⟨v, hcut, hv_univ, hcliques⟩ ↦ ?_, fun ⟨ι, _, W, _, hι2, hW_ne, ⟨e⟩⟩ ↦ ?_⟩
  · let V' := {w : V // w ≠ v}
    let G' : SimpleGraph V' := G.induce {w : V | w ≠ v}
    let ι := G'.ConnectedComponent
    let W : ι → Type u := fun C ↦ C.supp
    have hW_ne : ∀ C : ι, Nonempty (W C) := fun C ↦
      ⟨⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩⟩
    have hι2 : 2 ≤ Fintype.card ι := by
      obtain ⟨a, b, hav, hbv, _, hall⟩ :=
        SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
      have hcab : G'.connectedComponentMk ⟨a, hav⟩ ≠ G'.connectedComponentMk ⟨b, hbv⟩ :=
        fun heq ↦ by
          obtain ⟨q⟩ := ConnectedComponent.exact heq
          have hv_mem := hall (q.map (SimpleGraph.Embedding.induce {w : V | w ≠ v}).toHom)
          have hv_mem' :
              v ∈ List.map (SimpleGraph.Embedding.induce (G := G) {w : V | w ≠ v}).toHom
                q.support := by rw [← Walk.support_map]; exact hv_mem
          obtain ⟨z, _, hzv⟩ := List.mem_map.mp hv_mem'; exact z.2 hzv
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hcab⟩⟩
    refine ⟨ι, inferInstance, W, fun _ ↦ inferInstance, hι2, hW_ne, ⟨?_⟩⟩
    refine
      { toEquiv :=
          { toFun := fun w ↦ if hwv : w = v then Sum.inl ()
              else Sum.inr ⟨G'.connectedComponentMk ⟨w, hwv⟩, ⟨⟨w, hwv⟩, rfl⟩⟩
            invFun := fun | Sum.inl () => v | Sum.inr ⟨_, w⟩ => w.1.1
            left_inv := fun w ↦ by dsimp only; split_ifs with hwv <;> simp [hwv]
            right_inv := fun
              | Sum.inl () => dite_eq_left_iff.mpr fun h ↦ (h rfl).elim
              | Sum.inr ⟨C, ⟨w, hwC⟩⟩ => by
                dsimp only; split_ifs with hwv; · exact (w.2 hwv).elim
                exact congrArg Sum.inr (Sigma.ext hwC (by subst hwC; exact HEq.rfl)) }
        map_rel_iff' := fun {a b} ↦ ?_ }
    by_cases hav : a = v <;> by_cases hbv : b = v
    · subst hav hbv; simp
    · subst hav; simp [hbv, hv_univ b hbv]
    · subst hbv; simp [hav, (hv_univ a hav).symm]
    · dsimp only [Equiv.coe_fn_mk]
      simp only [hav, hbv, ↓reduceDIte, completeJoin_adj_inr, disjointUnion_adj, top_adj, ne_eq]
      refine ⟨fun ⟨heq, hne⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · obtain ⟨q⟩ := ConnectedComponent.exact heq
        have hab_ne : (⟨a, hav⟩ : V') ≠ ⟨b, hbv⟩ := fun hab ↦ hne (by cases hab; rfl)
        suffices ∀ {x y : V'} (r : G'.Walk x y), x ≠ y → G.Adj x.1 y.1 from this q hab_ne
        intro x y r; induction r with
        | nil => intro h; exact (h rfl).elim
        | @cons x₁ x₂ x₃ hx12 _ ih =>
          intro hx13; rcases eq_or_ne x₂ x₃ with rfl | hx23; · exact hx12
          exact hcliques x₁.1 x₂.1 x₃.1 x₁.2 x₂.2 x₃.2 hx12 (ih hx23)
            (fun h ↦ hx13 (Subtype.ext h))
      · have hadj' : G'.Adj ⟨a, hav⟩ ⟨b, hbv⟩ := hadj
        refine ⟨ConnectedComponent.sound hadj'.reachable, fun h ↦ hadj.ne ?_⟩
        have hconst : ∀ {C₁ C₂ : ι} (hC : C₁ = C₂) (x : W C₂), (hC ▸ x).1.1 = x.1.1 := by
          intro C₁ C₂ hC x; subst hC; rfl
        exact (congrArg (fun x : W _ ↦ x.1.1) h).trans
          (hconst (ConnectedComponent.sound hadj'.reachable) _)
  · let v := e.symm (Sum.inl ())
    have hnot_inl : ∀ {w : V}, w ≠ v → e w ≠ Sum.inl () := fun hwv h ↦
      hwv (e.injective (h.trans (e.apply_symm_apply _).symm))
    have hv_univ : ∀ w : V, w ≠ v → G.Adj v w := fun w hwv ↦ by
      rw [← e.map_rel_iff, show e v = Sum.inl () from e.apply_symm_apply _]
      cases h : e w with
      | inl _ => exact ((hnot_inl hwv) h).elim
      | inr x => exact completeJoin_adj_inl_inr _ _ () x
    have hcut : G.IsCutVertex v := by
      rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
      obtain ⟨i₁, i₂, hi12⟩ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι2
      obtain ⟨w₁⟩ := hW_ne i₁; obtain ⟨w₂⟩ := hW_ne i₂
      let a := e.symm (Sum.inr ⟨i₁, w₁⟩); let b := e.symm (Sum.inr ⟨i₂, w₂⟩)
      have hav : a ≠ v := fun h ↦ by have := congrArg e h; simp [a, v] at this
      have hbv : b ≠ v := fun h ↦ by have := congrArg e h; simp [b, v] at this
      refine ⟨a, b, hav, hbv, (hv_univ a hav).symm.reachable.trans (hv_univ b hbv).reachable,
        fun p ↦ ?_⟩; by_contra hv_not
      let p' := p.map e.toHom
      have hp'_not : Sum.inl () ∉ p'.support := by
        simp only [p', Walk.support_map, List.mem_map]; rintro ⟨z, hz, hze⟩
        have hzv : z = v := e.injective (hze.trans (e.apply_symm_apply _).symm)
        exact hv_not (hzv ▸ hz)
      have ha' : e.toHom a = Sum.inr ⟨i₁, w₁⟩ := e.apply_symm_apply _
      have hb' : e.toHom b = Sum.inr ⟨i₂, w₂⟩ := e.apply_symm_apply _
      suffices ∀ {x y : Unit ⊕ Σ i, W i} (q : ((⊤ : SimpleGraph Unit).completeJoin
          (disjointUnion fun i : ι ↦ (⊤ : SimpleGraph (W i)))).Walk x y),
          Sum.inl () ∉ q.support → ∀ {ix iy : Σ i, W i},
            x = Sum.inr ix → y = Sum.inr iy → ix.1 = iy.1 from hi12 (this p' hp'_not ha' hb')
      intro x y q hnot; induction q with
      | nil => intro ix iy hx hy; rw [hx] at hy; cases hy; rfl
      | @cons _ x₂ _ hadj _ ih =>
        intro ix iy hx hy; subst hx; cases x₂ with
        | inl _ => exact (hnot (by simp)).elim
        | inr _ =>
          simp only [completeJoin_adj_inr, disjointUnion_adj] at hadj
          exact hadj.1.trans (ih (fun hm ↦ hnot (List.mem_cons_of_mem _ hm)) rfl hy)
    refine ⟨v, hcut, hv_univ, fun a b c hav hbv hcv hab hbc hac ↦ ?_⟩
    rw [← e.map_rel_iff] at hab hbc ⊢
    rcases ha : e a with _ | ⟨i₁, w₁⟩; · exact ((hnot_inl hav) ha).elim
    rcases hb : e b with _ | ib; · exact ((hnot_inl hbv) hb).elim
    rcases hc : e c with _ | ⟨i₃, w₃⟩; · exact ((hnot_inl hcv) hc).elim
    rw [ha, hb] at hab; rw [hb, hc] at hbc
    simp only [completeJoin_adj_inr, disjointUnion_adj, top_adj, ne_eq] at hab hbc ⊢
    have hi13 : i₁ = i₃ := hab.1.trans hbc.1; subst hi13
    refine ⟨rfl, fun hw ↦ hac (e.injective ?_)⟩
    rw [ha, hc]; exact congrArg (fun w : W i₁ ↦ Sum.inr (⟨i₁, w⟩ : Σ i, W i)) hw

/-- Join form of Theorem 4.5: A connected finite graph `G` of order `n ≥ 4` satisfies
`\mathrm{vp}^-(G) = n - 2` and `\mathrm{vp}(G) = n - 1` iff either (i) every vertex has degree
`n - 1` or `n - 2` with at least one of each, or (ii) `G` is isomorphic to `K_1` joined with a
disjoint union of at least two nonempty cliques. -/
theorem lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff_join
    {V : Type u} {G : SimpleGraph V} [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V) :
    lowerVertexPositionNum G = Fintype.card V - 2 ∧
        upperVertexPositionNum G = Fintype.card V - 1 ↔
      ((∀ u : V, G.degree u = Fintype.card V - 1 ∨ G.degree u = Fintype.card V - 2) ∧
        (∃ u : V, G.degree u = Fintype.card V - 1) ∧
        (∃ u : V, G.degree u = Fintype.card V - 2)) ∨
      ∃ (ι : Type u) (_ : Fintype ι) (W : ι → Type u) (_ : ∀ i, Fintype (W i)),
        2 ≤ Fintype.card ι ∧ (∀ i, Nonempty (W i)) ∧
          Nonempty (G ≃g (⊤ : SimpleGraph Unit).completeJoin
            (disjointUnion fun i : ι ↦ (⊤ : SimpleGraph (W i)))) := by
  rw [lowerVertexPositionNum_eq_card_sub_two_and_upperVertexPositionNum_eq_card_sub_one_iff
    hconn hcard, isJoinOfOneWithDisjointCliques_iff_iso_completeJoin]

end JoinOfCliques

end Papers.arxiv_2209_00359
