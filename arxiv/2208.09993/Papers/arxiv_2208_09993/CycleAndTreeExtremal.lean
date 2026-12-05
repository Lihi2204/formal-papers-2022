module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2208_09993.GraphOperations
public import Papers.arxiv_2208_09993.Lollipop
import Papers.arxiv_2208_09993.BridgeExtremal

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum Sombor Index of Bridgeless Graphs and Trees

Formalizes Theorems 2 and 5 (`CycleThm` and `TreeThm`, including `Claim \ref{claim0}`) of
Sakander Hayat, Muhammad Arshad, and Kinkar Chandra Das,
*On the Sombor index of graphs with given connectivity and number of bridges*
(`arXiv:2208.09993`):

- `nonempty_iso_cycleGraph_of_connected_two_regular`: every finite connected `2`-regular simple
  graph of order `n ≥ 3` is isomorphic to `cycleGraph n`.
- `somborIndex_ge_of_bridgeless` (`Theorem \ref{CycleThm}`): $SO(\Gamma) \ge \sqrt{8}\,n$ for
  $\Gamma \in \mathbb{B}_n^0$ ($n \ge 3$) with equality iff $\Gamma \cong C_n$.
- `somborIndex_ge_of_isTree` (`Theorem \ref{TreeThm}`): $SO(T) \ge 2(n - 3)\sqrt{2} + 2\sqrt{5}$
  for an $n$-vertex tree ($n \ge 3$) with equality iff $T \cong P_n \cong \mathbb{P}_n^{n-1}$.

## Main declarations

- `Papers.arxiv_2208_09993.nonempty_iso_cycleGraph_of_connected_two_regular`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_bridgeless`
- `Papers.arxiv_2208_09993.somborIndex_ge_of_isTree`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 4: `nonempty_iso_cycleGraph_of_connected_two_regular`,
  `somborIndex_ge_of_bridgeless`.
- Section 4: `somborIndex_ge_of_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Minimum Sombor Index of Bridgeless Graphs (Theorem 2) -/

section CycleTheorem

/-- A finite connected `2`-regular simple graph on `n ≥ 3` vertices is isomorphic to
`cycleGraph n`. -/
theorem nonempty_iso_cycleGraph_of_connected_two_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hreg : ∀ v : V, G.degree v = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hu0_pos : 0 < (G.neighborFinset u₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg u₀]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hu0_pos
  rw [G.mem_neighborFinset] at hv₀
  let P := G.deleteEdges {s(u₀, v₀)}
  have hP_deg_u0 : P.degree u₀ = 1 := by
    rw [← P.card_neighborFinset_eq_degree]
    have hset : P.neighborFinset u₀ = (G.neighborFinset u₀).erase v₀ := by
      ext w
      simp only [P, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      refine ⟨fun ⟨hw, hnot⟩ ↦ ⟨fun hwv ↦ hnot (Or.inl ⟨trivial, hwv⟩), hw⟩,
        fun ⟨hwv, hw⟩ ↦ ⟨hw, ?_⟩⟩
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hwv h2
      · exact G.ne_of_adj hv₀ h1
    rw [hset, Finset.card_erase_of_mem ((G.mem_neighborFinset u₀ v₀).mpr hv₀),
      G.card_neighborFinset_eq_degree, hreg u₀]
  have hP_deg_v0 : P.degree v₀ = 1 := by
    rw [← P.card_neighborFinset_eq_degree]
    have hset : P.neighborFinset v₀ = (G.neighborFinset v₀).erase u₀ := by
      ext w
      simp only [P, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_erase, Sym2.eq_iff]
      refine ⟨fun ⟨hw, hnot⟩ ↦ ⟨fun hwu ↦ hnot (Or.inr ⟨trivial, hwu⟩), hw⟩,
        fun ⟨hwu, hw⟩ ↦ ⟨hw, ?_⟩⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact G.ne_of_adj hv₀ h1.symm
      · exact hwu h2
    rw [hset, Finset.card_erase_of_mem ((G.mem_neighborFinset v₀ u₀).mpr hv₀.symm),
      G.card_neighborFinset_eq_degree, hreg v₀]
  have hP_deg_other : ∀ x : V, x ≠ u₀ → x ≠ v₀ → P.degree x = 2 := by
    intro x hxu hxv
    rw [← P.card_neighborFinset_eq_degree]
    have hset : P.neighborFinset x = G.neighborFinset x := by
      ext w
      simp only [P, mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, ?_⟩⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hxu h1
      · exact hxv h1
    rw [hset, G.card_neighborFinset_eq_degree, hreg x]
  have hP_deg_le2 : ∀ x : V, P.degree x ≤ 2 := by
    intro x
    by_cases hxu : x = u₀
    · subst hxu; omega
    · by_cases hxv : x = v₀
      · subst hxv; omega
      · rw [hP_deg_other x hxu hxv]
  have hP_edge_card : P.edgeFinset.card = Fintype.card V - 1 := by
    have hG_card : G.edgeFinset.card = Fintype.card V := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp only [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      omega
    have hP_edges : P.edgeFinset = G.edgeFinset.erase s(u₀, v₀) := by
      ext e
      simp only [P, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_erase, and_comm]
    rw [hP_edges, Finset.card_erase_of_mem (G.mem_edgeFinset.mpr hv₀), hG_card]
  have hP_conn : P.Connected := by
    refine (connected_iff_exists_forall_reachable P).mpr ⟨u₀, fun x ↦ ?_⟩
    by_contra hnot_reach
    let S : Finset V := Finset.univ.filter fun w ↦ ¬ P.Reachable u₀ w
    have hxS : x ∈ S := by simp [S, hnot_reach]
    have hu0_notS : u₀ ∉ S := by simp [S]
    have hv0_reach : P.Reachable u₀ v₀ := by
      by_contra hnot_v0
      have hv0S : v₀ ∈ S := by simp [S, hnot_v0]
      have hdegS : ∀ w ∈ S, w ≠ v₀ → P.degree w = 2 := by
        intro w hw hwv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact hP_deg_other w (fun h ↦ (h ▸ hw) Reachable.rfl) hwv
      have hsplit : ∑ w ∈ S, P.degree w = P.degree v₀ + ∑ w ∈ S.erase v₀, P.degree w :=
        (Finset.add_sum_erase S (fun w ↦ P.degree w) hv0S).symm
      have hsum_erase : ∑ w ∈ S.erase v₀, P.degree w = 2 * (S.erase v₀).card := by
        have hcongr : ∀ w ∈ S.erase v₀, P.degree w = 2 := fun w hw ↦
          hdegS w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      let H := P.induce (S : Set V)
      have hH_deg : ∀ w : S, H.degree w = P.degree w.1 := by
        intro ⟨w, hw⟩
        rw [← H.card_neighborFinset_eq_degree, ← P.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ?_)
        · rw [mem_neighborFinset] at hz ⊢; exact hz
        · rw [mem_neighborFinset] at hz
          have hzS : z ∈ S := by
            have hw' : ¬ P.Reachable u₀ w := by
              simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hw
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun hreach ↦ hw' (hreach.trans (Adj.reachable hz).symm)
          exact ⟨⟨z, hzS⟩, (H.mem_neighborFinset ⟨w, hw⟩ ⟨z, hzS⟩).mpr hz, rfl⟩
      have hhand := H.sum_degrees_eq_twice_card_edges
      have hsum_eq : ∑ w ∈ S, P.degree w = ∑ w : S, H.degree w := by
        rw [← Finset.sum_coe_sort S (fun w ↦ P.degree w)]
        exact Finset.sum_congr rfl fun w _ ↦ (hH_deg w).symm
      rw [hsplit, hP_deg_v0, hsum_erase] at hsum_eq
      have h2 : 1 + 2 * (S.erase v₀).card = 2 * H.edgeFinset.card := hsum_eq.trans hhand
      omega
    have hclosed : ∀ w ∈ S, ∀ z, G.Adj w z → z ∈ S := by
      intro w hw z hwz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hwu : w ≠ u₀ := fun h ↦ (h ▸ hw) Reachable.rfl
      have hwv : w ≠ v₀ := fun h ↦ hw (h ▸ hv0_reach)
      have hPadj : P.Adj w z := by
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hwz, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hwu rfl
        · exact hwv rfl
      exact fun hreach ↦ hw (hreach.trans (Adj.reachable hPadj).symm)
    obtain ⟨p⟩ := hconn.preconnected x u₀
    have hwalk_S : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
    exact hu0_notS (hwalk_S p hxS)
  have hP_tree : P.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hP_conn, ?_⟩
    simp only [Nat.card_eq_fintype_card, ← edgeFinset_card, hP_edge_card]
    omega
  obtain ⟨ep⟩ := hP_tree.nonempty_iso_pathGraph_of_degree_le_two hP_deg_le2
  set n := Fintype.card V
  have hep_deg : ∀ x : V, (pathGraph n).degree (ep x) = P.degree x := fun x ↦ by
    rw [ep.degree_eq x]
  have h_ends : (ep u₀ = ⟨0, by omega⟩ ∧ ep v₀ = ⟨n - 1, by omega⟩) ∨
      (ep u₀ = ⟨n - 1, by omega⟩ ∧ ep v₀ = ⟨0, by omega⟩) := by
    have h_is_end : ∀ x : V, P.degree x = 1 →
        ep x = ⟨0, by omega⟩ ∨ ep x = ⟨n - 1, by omega⟩ := by
      intro x hx1
      by_contra hnot
      push Not at hnot
      have hdeg_ep := hep_deg x
      rw [hx1] at hdeg_ep
      have hx_val0 : (ep x : ℕ) ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have hx_valn : (ep x : ℕ) ≠ n - 1 := fun h ↦ hnot.2 (Fin.ext h)
      let a1 : Fin n := ⟨(ep x : ℕ) - 1, by omega⟩
      let a2 : Fin n := ⟨(ep x : ℕ) + 1, by omega⟩
      have hmem1 : a1 ∈ (pathGraph n).neighborFinset (ep x) := by
        simp [mem_neighborFinset, pathGraph_adj, a1]; omega
      have hmem2 : a2 ∈ (pathGraph n).neighborFinset (ep x) := by
        simp [mem_neighborFinset, pathGraph_adj, a2]
      have hne12 : a1 ≠ a2 := by simp [Fin.ext_iff, a1, a2]
      have h2le : 2 ≤ (pathGraph n).degree (ep x) := by
        rw [← (pathGraph n).card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr ⟨a1, hmem1, a2, hmem2, hne12⟩
      omega
    rcases h_is_end u₀ hP_deg_u0 with hu | hu <;> rcases h_is_end v₀ hP_deg_v0 with hv | hv
    · exact absurd (ep.injective (hu.trans hv.symm)) (G.ne_of_adj hv₀)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd (ep.injective (hu.trans hv.symm)) (G.ne_of_adj hv₀)
  let e : V ≃ Fin n :=
    if h : ep u₀ = ⟨0, by omega⟩ then ep.toEquiv
    else ep.toEquiv.trans Fin.revPerm
  have he_u0 : e u₀ = ⟨0, by omega⟩ := by
    simp only [e]
    split
    · next h => exact h
    · next h =>
      rcases h_ends with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h
      · ext; simp [h1, Fin.rev]; omega
  have he_v0 : e v₀ = ⟨n - 1, by omega⟩ := by
    simp only [e]
    split
    · next h =>
      rcases h_ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; rw [h] at h1; exact absurd (congrArg Fin.val h1) (by simp; omega)
    · next h =>
      rcases h_ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h
      · ext; simp [h2, Fin.rev]
  have he_path : ∀ x y : V, P.Adj x y ↔ (pathGraph n).Adj (e x) (e y) := by
    intro x y
    simp only [e]
    split
    · exact ep.map_adj_iff.symm
    · rw [← ep.map_adj_iff]
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, pathGraph_adj, Fin.revPerm_apply,
        Fin.val_rev]
      omega
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  have hG_adj : G.Adj x y ↔ P.Adj x y ∨ s(x, y) = s(u₀, v₀) := by
    simp only [P, deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left fun hs ↦ ?_⟩
    · by_cases hs : s(x, y) = s(u₀, v₀)
      · exact Or.inr hs
      · exact Or.inl ⟨h, hs⟩
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hv₀
    · exact hv₀.symm
  rw [hG_adj, he_path]
  have hcyc_iff : ∀ a b : Fin n,
      (cycleGraph n).Adj a b ↔
        (pathGraph n).Adj a b ∨ s(a, b) = s(⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
    intro a b
    have hsub1 : ∀ x y : Fin n, (x - y).val = 1 ↔ (x : ℕ) = ((y : ℕ) + 1) % n := by
      intro x y
      have h1 : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt (by dsimp only [n] at hn ⊢; omega)
      conv_lhs => rw [← h1]
      rw [← Fin.ext_iff, sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, h1]
    simp only [cycleGraph_adj', pathGraph_adj, hsub1, Sym2.eq_iff, Fin.ext_iff]
    constructor
    · rintro (hab | hba)
      · by_cases hb_top : (b : ℕ) = n - 1
        · rw [hb_top, show n - 1 + 1 = n by omega, Nat.mod_self] at hab
          right; left; exact ⟨hab, hb_top⟩
        · left; right
          have := b.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hab; omega
      · by_cases ha_top : (a : ℕ) = n - 1
        · rw [ha_top, show n - 1 + 1 = n by omega, Nat.mod_self] at hba
          right; right; exact ⟨ha_top, hba⟩
        · left; left
          have := a.isLt
          rw [Nat.mod_eq_of_lt (by omega)] at hba; omega
    · rintro ((hab | hba) | (⟨ha0, hb_top⟩ | ⟨hb0, ha_top⟩))
      · right; have := a.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left; have := b.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left; rw [ha0, hb_top, show n - 1 + 1 = n by omega, Nat.mod_self]
      · right; rw [hb0, ha_top, show n - 1 + 1 = n by omega, Nat.mod_self]
  rw [hcyc_iff, ← he_u0, ← he_v0]
  change (pathGraph n).Adj (e x) (e y) ∨ Sym2.map e s(x, y) = Sym2.map e s(u₀, v₀) ↔
    (pathGraph n).Adj (e x) (e y) ∨ s(x, y) = s(u₀, v₀)
  rw [(Sym2.map.injective e.injective).eq_iff]

/-- **Theorem 2**: if `G` is a bridgeless connected simple graph of order
`n ≥ 3` (`InBridgeClass G n 0`), then $SO(G) \ge \sqrt{8}\,n$, with equality if and only if
$G \cong C_n$. -/
theorem somborIndex_ge_of_bridgeless {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n) (hG : InBridgeClass G n 0) :
    Real.sqrt 8 * (n : ℝ) ≤ G.somborIndex ∧
    (G.somborIndex = Real.sqrt 8 * (n : ℝ) ↔ Nonempty (G ≃g cycleGraph n)) := by
  classical
  have hcard := hG.card_eq
  have hconn := hG.connected
  have hbr0 : bridgeFinset G = ∅ := by
    rw [← Finset.card_eq_zero, ← bridgeCount_def, hG.bridgeCount_eq]
  have h_no_bridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
    intro e he hbr
    have hmem : e ∈ bridgeFinset G := mem_bridgeFinset.mpr ⟨he, hbr⟩
    rw [hbr0] at hmem
    exact Finset.notMem_empty e hmem
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_contra hlt2
    have hv_pos : 1 ≤ G.degree v := by
      obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      obtain ⟨p⟩ := hconn.preconnected v w
      cases p with
      | nil => exact absurd rfl hwv
      | @cons _ z _ hadj _ =>
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨z, (G.mem_neighborFinset v z).mpr hadj⟩
    have hv1 : G.degree v = 1 := by omega
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv1
    obtain ⟨w, hw⟩ := hv1
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (hw ▸ Finset.mem_singleton_self w)
    refine h_no_bridge s(v, w) hvw ?_
    rw [isBridge_iff]
    rintro ⟨p⟩
    cases p with
    | nil => exact G.ne_of_adj hvw rfl
    | @cons _ z _ hadj _ =>
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
      have hz_mem : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hadj.1
      rw [hw, Finset.mem_singleton] at hz_mem
      exact hadj.2 (Or.inl ⟨rfl, hz_mem⟩)
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    obtain ⟨v0⟩ := hconn.nonempty
    have hv0_pos : 0 < (G.neighborFinset v0).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg2 v0; omega
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hv0_pos
    have hvw0 : G.Adj v0 w0 := (G.mem_neighborFinset v0 w0).mp hw0
    exact h_no_bridge s(v0, w0) hvw0 ((isAcyclic_iff_forall_isBridge.mp hacyc) hvw0)
  have hedge_ge_n : n ≤ G.edgeFinset.card := by
    rw [← hcard]
    exact card_verts_le_card_edgeFinset_of_not_isAcyclic G hconn hnot_acyc
  have hmin_ge2 : 2 ≤ G.minDegree := by
    have : Nonempty V := hconn.nonempty
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact hdeg2 v
  have hlb1 := G.card_mul_sqrt_two_mul_minDegree_le_somborIndex
  have h8 : Real.sqrt 8 = Real.sqrt 2 * 2 := by
    rw [show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hlb2 :
      Real.sqrt 8 * (n : ℝ) ≤ (G.edgeFinset.card : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) := by
    have hn_r : (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_le.mpr hedge_ge_n
    have hm_r : (2 : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_le.mpr hmin_ge2
    calc Real.sqrt 8 * (n : ℝ)
        = (n : ℝ) * (Real.sqrt 2 * 2) := by rw [h8]; ring
      _ ≤ (G.edgeFinset.card : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) := by gcongr
  refine ⟨hlb2.trans hlb1, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hedge_eq_n : G.edgeFinset.card = n := by
      by_contra hne_n
      have hgt : (n : ℝ) + 1 ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast (show n + 1 ≤ G.edgeFinset.card by omega)
      have hm_r : (2 : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_le.mpr hmin_ge2
      have hstrict : Real.sqrt 8 * (n : ℝ) <
          (G.edgeFinset.card : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) := by
        calc Real.sqrt 8 * (n : ℝ)
            < ((n : ℝ) + 1) * (Real.sqrt 2 * 2) := by
              rw [h8]
              have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
              nlinarith
          _ ≤ (G.edgeFinset.card : ℝ) * (Real.sqrt 2 * (G.minDegree : ℝ)) := by gcongr
      linarith
    have hreg : ∀ v : V, G.degree v = 2 := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [hedge_eq_n] at hsum
      intro v
      by_contra hv_ne
      have hv3 : 3 ≤ G.degree v := by have := hdeg2 v; omega
      have hstrict_sum : ∑ u : V, 2 < ∑ u : V, G.degree u := by
        refine Finset.sum_lt_sum (fun u _ ↦ hdeg2 u) ⟨v, Finset.mem_univ v, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hstrict_sum
      omega
    obtain ⟨e⟩ :=
      nonempty_iso_cycleGraph_of_connected_two_regular G hconn (by rw [hcard]; exact hn) hreg
    rw [← hcard]
    exact ⟨e⟩
  · rw [e.somborIndex_eq, somborIndex_cycleGraph hn]

end CycleTheorem

/-! ### 2. Minimum Sombor Index of Trees (Theorem 5) -/

section TreeTheorem

theorem tauSwitch_isTree {V : Type*} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) {u_r u_l x_1 : V} (hadj : T.Adj u_r x_1)
    (p : T.Walk u_r u_l) (hx1_not_p : x_1 ∉ p.support)
    (h_ul_x1 : u_l ≠ x_1) (h_not_ul_x1 : ¬ T.Adj u_l x_1) :
    (tauSwitch T u_r u_l x_1).IsTree := by
  classical
  let _ := Fintype.ofFinite V
  let T' := tauSwitch T u_r u_l x_1
  have hadj'_iff : ∀ a b, T'.Adj a b ↔
      (T.Adj a b ∧ s(a, b) ≠ s(u_r, x_1)) ∨ (s(a, b) = s(u_l, x_1) ∧ a ≠ b) :=
    fun a b ↦ by simp only [T', tauSwitch_adj, pendantTransferSwitch_adj]
  have hp_in_T' : T'.Reachable u_r u_l := by
    refine (p.transfer T' fun d hd ↦ ?_).reachable
    induction d using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, hadj'_iff]
      refine Or.inl ⟨p.adj_of_mem_edges hd, ?_⟩
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hx1_not_p (Walk.snd_mem_support_of_mem_edges p hd)
      · exact hx1_not_p (Walk.fst_mem_support_of_mem_edges p hd)
  have h_del_reach : ∀ a b : V, (T.deleteEdges {s(u_r, x_1)}).Reachable a b → T'.Reachable a b := by
    intro a b hr
    refine hr.mono fun u v huv ↦ ?_
    rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
    exact (hadj'_iff u v).mpr (Or.inl huv)
  have hT'_conn : T'.Connected := by
    refine (connected_iff_exists_forall_reachable T').mpr ⟨u_r, fun z ↦ ?_⟩
    obtain ⟨q, hq, -⟩ := hT.existsUnique_path u_r z
    by_cases hmem : s(u_r, x_1) ∈ q.edges
    · cases q with
      | nil => simp at hmem
      | @cons _ w _ hadj_w q' =>
        rw [Walk.edges_cons, List.mem_cons] at hmem
        have h_ur_not_q' : u_r ∉ q'.support := ((Walk.cons_isPath_iff hadj_w q').mp hq).2
        have hq'_not_edge : s(u_r, x_1) ∉ q'.edges := fun he ↦
          h_ur_not_q' (Walk.fst_mem_support_of_mem_edges q' he)
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · have hq'_reach : (T.deleteEdges {s(u_r, x_1)}).Reachable x_1 z := by
              refine ⟨q'.transfer _ fun d hd ↦ ?_⟩
              induction d using Sym2.ind with
              | _ a b =>
                rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
                exact ⟨q'.adj_of_mem_edges hd, fun h ↦ hq'_not_edge (h ▸ hd)⟩
            have h_ul_x1_adj : T'.Adj u_l x_1 := (hadj'_iff u_l x_1).mpr (Or.inr ⟨rfl, h_ul_x1⟩)
            exact hp_in_T'.trans ((Adj.reachable h_ul_x1_adj).trans (h_del_reach x_1 z hq'_reach))
          · exact absurd h1 (T.ne_of_adj hadj_w)
        · exact absurd hmem' hq'_not_edge
    · refine h_del_reach u_r z ⟨q.transfer _ fun d hd ↦ ?_⟩
      induction d using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨q.adj_of_mem_edges hd, fun heq ↦ hmem (heq ▸ hd)⟩
  have hT'_card : T'.edgeFinset.card = Fintype.card V - 1 := by
    have hedge : T'.edgeFinset = insert s(u_l, x_1) (T.edgeFinset.erase s(u_r, x_1)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, hadj'_iff, Finset.mem_insert, Finset.mem_erase,
          mem_edgeFinset, mem_edgeSet, Sym2.eq_iff]
        constructor
        · rintro (⟨hab, hnot⟩ | ⟨heq, _⟩)
          · exact Or.inr ⟨hnot, hab⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hnot, hab⟩)
          · refine Or.inr ⟨heq, ?_⟩
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h_ul_x1
            · exact h_ul_x1.symm
          · exact Or.inl ⟨hab, hnot⟩
    have hnot_mem : s(u_l, x_1) ∉ T.edgeFinset.erase s(u_r, x_1) := by
      simp only [Finset.mem_erase, mem_edgeFinset, not_and]
      exact fun _ h ↦ h_not_ul_x1 h
    rw [hedge, Finset.card_insert_of_notMem hnot_mem,
      Finset.card_erase_of_mem (T.mem_edgeFinset.mpr hadj)]
    have hT_card := hT.card_edgeFinset
    have hedge_pos : 1 ≤ T.edgeFinset.card :=
      Finset.one_le_card.mpr ⟨s(u_r, x_1), T.mem_edgeFinset.mpr hadj⟩
    have : Nonempty V := hT.connected.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  rw [isTree_iff_connected_and_card]
  refine ⟨hT'_conn, ?_⟩
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card]
  rw [hT'_card]
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.sublist (List.tail_sublist _),
    fun x hx1 y hy heq ↦ ?_⟩
  subst heq
  have hx2' : x ∈ q.support := List.tail_subset _ hy
  have hxv : x = v := hdisj x hx1 hx2'
  have hnd := hq.support_nodup
  cases q with
  | nil => simp at hy
  | cons _ q' =>
    subst hxv
    rw [Walk.support_cons, List.tail_cons] at hy
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hy

private lemma exists_tree_lt_of_exists_three_le_degree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hy : ∃ y : V, 3 ≤ T.degree y) :
    ∃ (T' : SimpleGraph V) (_ : DecidableRel T'.Adj),
      T'.IsTree ∧ T'.somborIndex < T.somborIndex := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨y0, hy0_deg3⟩ := hy
  have hcard2 : 2 ≤ Fintype.card V := by
    have := T.degree_lt_card_verts y0; omega
  have hdeg_pos : ∀ x : V, 1 ≤ T.degree x := by
    intro x
    obtain ⟨z, hzx⟩ := Fintype.exists_ne_of_one_lt_card hcard2 x
    obtain ⟨w⟩ := hT.connected.preconnected x z
    cases w with
    | nil => exact absurd rfl hzx
    | @cons _ w0 _ hadj _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨w0, (T.mem_neighborFinset x w0).mpr hadj⟩
  have h_dist_eq_len : ∀ {a b : V} (q : T.Walk a b), q.IsPath → T.dist a b = q.length := by
    intro a b q hq
    obtain ⟨q', hq', hq'_len⟩ := (hT.connected.preconnected a b).exists_path_of_dist
    rw [← hq'_len, (hT.existsUnique_path a b).unique hq' hq]
  obtain ⟨u0, u0_end, p0, hp0, hmax0⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have hu0_deg1 : T.degree u0 = 1 := by
    by_contra hne1
    have ha2 : 1 < (T.neighborFinset u0).card := by
      rw [T.card_neighborFinset_eq_degree]
      have := hdeg_pos u0; omega
    obtain ⟨z₁, z₂, hz₁, hz₂, hz12⟩ := Finset.one_lt_card_iff.mp ha2
    rw [T.mem_neighborFinset] at hz₁ hz₂
    have hmem_supp : ∀ {z : V}, T.Adj u0 z → z ∈ p0.support := by
      intro z haz
      by_contra hz_not
      have hle := hmax0 z u0_end (Walk.cons haz.symm p0)
        ((Walk.cons_isPath_iff haz.symm p0).mpr ⟨hp0, hz_not⟩)
      rw [Walk.length_cons] at hle; omega
    cases p0 with
    | nil =>
      obtain ⟨z, hza⟩ := Fintype.exists_ne_of_one_lt_card hcard2 u0
      obtain ⟨r, hr, -⟩ := hT.existsUnique_path u0 z
      have hle := hmax0 u0 z r hr
      simp only [Walk.length_nil] at hle
      have hlen0 : r.length = 0 := by omega
      cases r with
      | nil => exact hza rfl
      | cons _ _ => simp at hlen0
    | @cons _ w _ hadj q' =>
      have h_eq_w : ∀ {z : V}, T.Adj u0 z → z = w := by
        intro z haz
        have hzmem := hmem_supp haz
        rw [Walk.support_cons, List.mem_cons] at hzmem
        rcases hzmem with hz_eq | hz_tail
        · exact absurd hz_eq (T.ne_of_adj haz).symm
        · have hq'_path : q'.IsPath := ((Walk.cons_isPath_iff hadj q').mp hp0).1
          let r := q'.takeUntil z hz_tail
          have ha_not_r : u0 ∉ r.support := fun ha_r ↦
            ((Walk.cons_isPath_iff hadj q').mp hp0).2
              (Walk.support_takeUntil_subset_support q' hz_tail ha_r)
          have hpath1 : (Walk.cons hadj r).IsPath :=
            (Walk.cons_isPath_iff hadj r).mpr ⟨hq'_path.takeUntil hz_tail, ha_not_r⟩
          have hpath2 : (Walk.cons haz Walk.nil).IsPath := by
            simp [Walk.cons_isPath_iff, T.ne_of_adj haz]
          have heq_paths := (hT.existsUnique_path u0 z).unique hpath1 hpath2
          have hlen_eq := congrArg Walk.length heq_paths
          simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
          have hlen0 : r.length = 0 := by omega
          generalize h_r : r = r0 at hlen0
          cases r0 with
          | nil => rfl
          | cons _ _ => simp at hlen0
      exact hz12 ((h_eq_w hz₁).trans (h_eq_w hz₂).symm)
  let S : Finset V := Finset.univ.filter fun w ↦ 3 ≤ T.degree w
  have hS_ne : S.Nonempty := ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ y0, hy0_deg3⟩⟩
  obtain ⟨u_r, hu_r_mem, hu_r_max⟩ := Finset.exists_max_image S (fun w ↦ T.dist u0 w) hS_ne
  have hu_r_deg3 : 3 ≤ T.degree u_r := (Finset.mem_filter.mp hu_r_mem).2
  have hu_r_ne_u0 : u_r ≠ u0 := by
    rintro rfl; omega
  obtain ⟨q0, hq0_path, -⟩ := hT.existsUnique_path u0 u_r
  have hq0_rev_path : q0.reverse.IsPath := hq0_path.reverse
  rcases hq0r : q0.reverse with _ | @⟨_, prev, _, hadj_prev, q0r'⟩
  · exact absurd rfl hu_r_ne_u0
  rw [hq0r] at hq0_rev_path
  obtain ⟨hq0r'_path, hur_not_q0r'⟩ := (Walk.cons_isPath_iff hadj_prev q0r').mp hq0_rev_path
  have hdist_ur : T.dist u0 u_r = q0r'.length + 1 := by
    rw [T.dist_comm, h_dist_eq_len _ hq0_rev_path, Walk.length_cons]
  have h_branch_deg2 : ∀ {z : V} (r : T.Walk u_r z), r.IsPath → prev ∉ r.support → z ≠ u_r →
      T.degree z ≤ 2 := by
    intro z r hr_path hprev_not hzne
    have hdisj : ∀ x ∈ (Walk.cons hadj_prev.symm r).reverse.support,
        x ∈ q0r'.support → x = prev := by
      intro x hx1 hx2
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hx1
      rcases hx1 with rfl | hxr
      · rfl
      · exfalso
        have hpath1 : (q0r'.takeUntil x hx2).IsPath := hq0r'_path.takeUntil hx2
        have hprev_not_tu : prev ∉ (r.takeUntil x hxr).support := fun hm ↦
          hprev_not (Walk.support_takeUntil_subset_support r hxr hm)
        have hpath2 : (Walk.cons hadj_prev.symm (r.takeUntil x hxr)).IsPath :=
          (Walk.cons_isPath_iff hadj_prev.symm _).mpr ⟨hr_path.takeUntil hxr, hprev_not_tu⟩
        have heq_p := (hT.existsUnique_path prev x).unique hpath1 hpath2
        have hur_mem : u_r ∈ (Walk.cons hadj_prev.symm (r.takeUntil x hxr)).support := by
          simp [Walk.support_cons]
        rw [← heq_p] at hur_mem
        exact hur_not_q0r' (Walk.support_takeUntil_subset_support q0r' hx2 hur_mem)
    have hfull_path : ((Walk.cons hadj_prev.symm r).reverse.append q0r').IsPath :=
      isPath_append_of_disjoint
        ((Walk.cons_isPath_iff hadj_prev.symm r).mpr ⟨hr_path, hprev_not⟩).reverse
        hq0r'_path hdisj
    have hdist_z : T.dist u0 z = r.length + 1 + q0r'.length := by
      rw [T.dist_comm, h_dist_eq_len _ hfull_path, Walk.length_append, Walk.length_reverse,
        Walk.length_cons]
    have hr_pos : 1 ≤ r.length := by
      cases r with
      | nil => exact absurd rfl hzne
      | cons _ _ => simp
    by_contra hdeg3
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
    have hle := hu_r_max z hzS
    omega
  have hnb_erase : 1 < ((T.neighborFinset u_r).erase prev).card := by
    have hmem_prev : prev ∈ T.neighborFinset u_r := (T.mem_neighborFinset u_r prev).mpr hadj_prev
    rw [Finset.card_erase_of_mem hmem_prev, T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨x_1, y_1, hx1_mem, hy1_mem, hx1_ne_y1⟩ := Finset.one_lt_card_iff.mp hnb_erase
  rw [Finset.mem_erase, T.mem_neighborFinset] at hx1_mem hy1_mem
  obtain ⟨hx1_ne_prev, hadj_x1⟩ := hx1_mem
  obtain ⟨hy1_ne_prev, hadj_y1⟩ := hy1_mem
  have hx1_ne_ur : x_1 ≠ u_r := (T.ne_of_adj hadj_x1).symm
  have hy1_ne_ur : y_1 ≠ u_r := (T.ne_of_adj hadj_y1).symm
  have hx1_deg2 : T.degree x_1 ≤ 2 := by
    refine h_branch_deg2 (Walk.cons hadj_x1 Walk.nil)
      ((Walk.cons_isPath_iff hadj_x1 Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hx1_ne_ur.symm]⟩)
      ?_ hx1_ne_ur
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    exact ⟨(T.ne_of_adj hadj_prev).symm, hx1_ne_prev.symm⟩
  let B : Finset V := Finset.univ.filter fun w ↦ ∃ (r : T.Walk y_1 w), r.IsPath ∧ u_r ∉ r.support
  have hB_ne : B.Nonempty := ⟨y_1, Finset.mem_filter.mpr ⟨Finset.mem_univ y_1, Walk.nil,
    Walk.IsPath.nil, by simp [hy1_ne_ur.symm]⟩⟩
  obtain ⟨u_l, hul_mem, hul_max⟩ := Finset.exists_max_image B (fun w ↦ T.dist y_1 w) hB_ne
  obtain ⟨r_l, hr_l_path, hur_not_rl⟩ := (Finset.mem_filter.mp hul_mem).2
  let q_full : T.Walk u_r u_l := Walk.cons hadj_y1 r_l
  have hq_full_path : q_full.IsPath :=
    (Walk.cons_isPath_iff hadj_y1 r_l).mpr ⟨hr_l_path, hur_not_rl⟩
  have hprev_not_qfull : prev ∉ q_full.support := by
    intro hmem
    simp only [q_full, Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with h_eq | h_rl
    · exact T.ne_of_adj hadj_prev h_eq.symm
    · have hpath1 : (Walk.cons hadj_prev.symm Walk.nil).IsPath := by
        simp [Walk.cons_isPath_iff, (T.ne_of_adj hadj_prev).symm]
      let p2 := Walk.cons hadj_y1 (r_l.takeUntil prev h_rl)
      have hpath2 : p2.reverse.IsPath := by
        refine Walk.IsPath.reverse
          ((Walk.cons_isPath_iff hadj_y1 _).mpr ⟨hr_l_path.takeUntil h_rl, ?_⟩)
        exact fun hm ↦ hur_not_rl (Walk.support_takeUntil_subset_support r_l h_rl hm)
      have heq_p := (hT.existsUnique_path prev u_r).unique hpath1 hpath2
      have hlen_eq : 1 = (r_l.takeUntil prev h_rl).length + 1 := by
        simpa [p2] using congrArg Walk.length heq_p
      generalize h_tu : r_l.takeUntil prev h_rl = r0 at hlen_eq
      cases r0 with
      | nil => exact hy1_ne_prev rfl
      | cons _ _ => simp at hlen_eq
  have hul_ne_ur : u_l ≠ u_r := fun h ↦ hur_not_rl (h ▸ Walk.end_mem_support r_l)
  have hul_deg2 : T.degree u_l ≤ 2 := h_branch_deg2 q_full hq_full_path hprev_not_qfull hul_ne_ur
  have hx1_not_qfull : x_1 ∉ q_full.support := by
    intro hmem
    simp only [q_full, Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | h_rl
    · exact hx1_ne_ur rfl
    · have hpath1 : (Walk.cons hadj_y1 Walk.nil).IsPath := by
        simp [Walk.cons_isPath_iff, hy1_ne_ur.symm]
      have hpath2 : (Walk.cons hadj_x1 (r_l.takeUntil x_1 h_rl).reverse).IsPath := by
        refine (Walk.cons_isPath_iff hadj_x1 _).mpr ⟨(hr_l_path.takeUntil h_rl).reverse, ?_⟩
        rw [Walk.support_reverse, List.mem_reverse]
        exact fun hm ↦ hur_not_rl (Walk.support_takeUntil_subset_support r_l h_rl hm)
      have heq_p := (hT.existsUnique_path u_r y_1).unique hpath1 hpath2
      have hlen_eq := congrArg Walk.length heq_p
      rw [Walk.length_cons, Walk.length_nil, Walk.length_cons, Walk.length_reverse] at hlen_eq
      have hlen0 : (r_l.takeUntil x_1 h_rl).length = 0 := by omega
      generalize h_tu : r_l.takeUntil x_1 h_rl = r0 at hlen0
      cases r0 with
      | nil => exact hx1_ne_y1 rfl
      | cons _ _ => simp at hlen0
  have hul_ne_x1 : u_l ≠ x_1 := fun h ↦ hx1_not_qfull (h ▸ Walk.end_mem_support q_full)
  generalize hrl_rev : r_l.reverse = r_rev
  rcases r_rev with _ | @⟨_, u_l_prev, _, hadj_ulp, rl'⟩
  · have hul_deg1 : T.degree y_1 = 1 := by
      by_contra hne1
      have hnb2 : 1 < (T.neighborFinset y_1).card := by
        rw [T.card_neighborFinset_eq_degree]
        have := hdeg_pos y_1; omega
      obtain ⟨w1, w2, hw1, hw2, hw12⟩ := Finset.one_lt_card_iff.mp hnb2
      rw [T.mem_neighborFinset] at hw1 hw2
      have hex_w : ∃ w, T.Adj y_1 w ∧ w ≠ u_r := by
        by_cases h1 : w1 = u_r
        · exact ⟨w2, hw2, fun h ↦ hw12 (h1.trans h.symm)⟩
        · exact ⟨w1, hw1, h1⟩
      obtain ⟨w, hadj_w, hw_ne_ur⟩ := hex_w
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Walk.cons hadj_w Walk.nil,
        (Walk.cons_isPath_iff hadj_w Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hadj_w]⟩,
        by simp [hy1_ne_ur.symm, hw_ne_ur.symm]⟩
      have hdist_w : T.dist y_1 w = 1 := by
        rw [h_dist_eq_len (Walk.cons hadj_w Walk.nil)
          ((Walk.cons_isPath_iff hadj_w Walk.nil).mpr
            ⟨Walk.IsPath.nil, by simp [T.ne_of_adj hadj_w]⟩)]
        simp
      have hdist_ul : T.dist y_1 y_1 = 0 := T.dist_self
      have hle := hul_max w hwB
      omega
    have hul_only : ∀ w, T.Adj y_1 w → w = u_r := by
      intro w hadj_w
      by_contra hne
      have hcard2 : 2 ≤ (T.neighborFinset y_1).card := Finset.one_lt_card.mpr
        ⟨u_r, (T.mem_neighborFinset y_1 u_r).mpr hadj_y1.symm,
         w, (T.mem_neighborFinset y_1 w).mpr hadj_w, Ne.symm hne⟩
      rw [T.card_neighborFinset_eq_degree] at hcard2
      omega
    have hnot_ul_x1 : ¬ T.Adj y_1 x_1 := fun h ↦ hx1_ne_ur (hul_only x_1 h)
    refine ⟨tauSwitch T u_r y_1 x_1, inferInstance,
      tauSwitch_isTree T hT hadj_x1 q_full hx1_not_qfull hul_ne_x1 hnot_ul_x1, ?_⟩
    exact somborIndex_pendantTransferSwitch_adj_leaf_lt T hadj_x1 hadj_y1
      hu_r_deg3 hul_deg1 hnot_ul_x1 hy1_ne_ur.symm hx1_ne_ur.symm hx1_ne_y1.symm hul_only
  · have hrl_rev_path : (Walk.cons hadj_ulp rl').IsPath := by
      rw [← hrl_rev]; exact hr_l_path.reverse
    obtain ⟨hrl'_path, hul_not_rl'⟩ := (Walk.cons_isPath_iff hadj_ulp rl').mp hrl_rev_path
    have hulp_mem_rl : u_l_prev ∈ r_l.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hrl_rev]
      simp [Walk.support_cons]
    have hulp_ne_ur : u_l_prev ≠ u_r := fun h ↦ hur_not_rl (h ▸ hulp_mem_rl)
    have hulp_ne_ul : u_l_prev ≠ u_l := (T.ne_of_adj hadj_ulp).symm
    have hulp_not_qfull_end : u_l_prev ∈ q_full.support := by
      simp [q_full, Walk.support_cons, hulp_mem_rl]
    have hul_deg1 : T.degree u_l = 1 := by
      by_contra hne1
      have hnb2 : 1 < (T.neighborFinset u_l).card := by
        rw [T.card_neighborFinset_eq_degree]
        have := hdeg_pos u_l; omega
      obtain ⟨w1, w2, hw1, hw2, hw12⟩ := Finset.one_lt_card_iff.mp hnb2
      rw [T.mem_neighborFinset] at hw1 hw2
      have hex_w : ∃ w, T.Adj u_l w ∧ w ≠ u_l_prev := by
        by_cases h1 : w1 = u_l_prev
        · exact ⟨w2, hw2, fun h ↦ hw12 (h1.trans h.symm)⟩
        · exact ⟨w1, hw1, h1⟩
      obtain ⟨w, hadj_w, hw_ne_ulp⟩ := hex_w
      have hw_not_rl : w ∉ r_l.support := by
        intro hw_mem
        have hw_rl' : w ∈ rl'.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hrl_rev,
            Walk.support_cons, List.mem_cons] at hw_mem
          rcases hw_mem with rfl | h
          · exact absurd rfl (T.ne_of_adj hadj_w)
          · exact h
        have h1 : (Walk.cons hadj_ulp (rl'.takeUntil w hw_rl')).IsPath := by
          refine (Walk.cons_isPath_iff hadj_ulp _).mpr ⟨hrl'_path.takeUntil hw_rl', fun hm ↦
            hul_not_rl' (Walk.support_takeUntil_subset_support rl' hw_rl' hm)⟩
        have h2 : (Walk.cons hadj_w Walk.nil).IsPath := by
          simp [Walk.cons_isPath_iff, T.ne_of_adj hadj_w]
        have heq_p := (hT.existsUnique_path u_l w).unique h1 h2
        have hlen_eq := congrArg Walk.length heq_p
        simp only [Walk.length_cons, Walk.length_nil] at hlen_eq
        have hlen0 : (rl'.takeUntil w hw_rl').length = 0 := by omega
        rcases h_tu : rl'.takeUntil w hw_rl' with _ | _
        · exact hw_ne_ulp rfl
        · rw [h_tu] at hlen0; simp at hlen0
      have hw_ne_ur : w ≠ u_r := by
        rintro rfl
        have h1 : q_full.IsPath := hq_full_path
        have h2 : (Walk.cons hadj_w.symm Walk.nil).IsPath := by
          simp [Walk.cons_isPath_iff, hul_ne_ur.symm]
        have heq_p := (hT.existsUnique_path w u_l).unique h1 h2
        have hlen_eq := congrArg Walk.length heq_p
        simp only [q_full, Walk.length_cons, Walk.length_nil] at hlen_eq
        have hrev_len := congrArg Walk.length hrl_rev
        simp only [Walk.length_reverse, Walk.length_cons] at hrev_len
        omega
      let rw_path : T.Walk y_1 w := (Walk.cons hadj_w.symm r_l.reverse).reverse
      have hrw_isPath : rw_path.IsPath := by
        refine Walk.IsPath.reverse ((Walk.cons_isPath_iff hadj_w.symm r_l.reverse).mpr
          ⟨hr_l_path.reverse, ?_⟩)
        rw [Walk.support_reverse, List.mem_reverse]
        exact hw_not_rl
      have hur_not_rw : u_r ∉ rw_path.support := by
        simp only [rw_path, Walk.support_reverse, Walk.support_cons, List.mem_reverse,
          List.mem_cons, not_or]
        exact ⟨hw_ne_ur.symm, hur_not_rl⟩
      have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, rw_path, hrw_isPath, hur_not_rw⟩
      have hdist_w : T.dist y_1 w = r_l.length + 1 := by
        rw [h_dist_eq_len rw_path hrw_isPath]
        simp [rw_path]
      have hdist_ul : T.dist y_1 u_l = r_l.length := h_dist_eq_len r_l hr_l_path
      have hle := hul_max w hwB
      omega
    have hul_only : ∀ w, T.Adj u_l w → w = u_l_prev := by
      intro w hadj_w
      by_contra hne
      have hcard2 : 2 ≤ (T.neighborFinset u_l).card := Finset.one_lt_card.mpr
        ⟨u_l_prev, (T.mem_neighborFinset u_l u_l_prev).mpr hadj_ulp,
         w, (T.mem_neighborFinset u_l w).mpr hadj_w, Ne.symm hne⟩
      rw [T.card_neighborFinset_eq_degree] at hcard2
      omega
    have hnot_ul_x1 : ¬ T.Adj u_l x_1 := fun h ↦ hx1_not_qfull (hul_only x_1 h ▸ hulp_not_qfull_end)
    have hulp_deg2 : 2 ≤ T.degree u_l_prev := by
      cases rl' with
      | nil =>
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨u_l, (T.mem_neighborFinset y_1 u_l).mpr hadj_ulp.symm,
           u_r, (T.mem_neighborFinset y_1 u_r).mpr hadj_y1.symm,
           hul_ne_ur⟩
      | @cons _ w_prev2 _ hadj_prev2 rl'' =>
        have hne_w : u_l ≠ w_prev2 := by
          rintro rfl
          exact hul_not_rl' (Walk.snd_mem_support_of_mem_edges
            (Walk.cons hadj_prev2 rl'') List.mem_cons_self)
        rw [← T.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨u_l, (T.mem_neighborFinset u_l_prev u_l).mpr hadj_ulp.symm,
           w_prev2, (T.mem_neighborFinset u_l_prev w_prev2).mpr hadj_prev2, hne_w⟩
    refine ⟨tauSwitch T u_r u_l x_1, inferInstance,
      tauSwitch_isTree T hT hadj_x1 q_full hx1_not_qfull hul_ne_x1 hnot_ul_x1, ?_⟩
    exact somborIndex_pendantTransferSwitch_of_deg_le_two_lt T hadj_x1 hadj_ulp.symm
      hu_r_deg3 hul_deg1 hulp_deg2 hx1_deg2 hnot_ul_x1 hul_ne_ur.symm hx1_ne_ur.symm hul_ne_x1
      hulp_ne_ur hul_only

/-- **Theorem 5**: For any finite tree `T` on `n ≥ 3`
vertices, $SO(T) \ge 2(n - 3)\sqrt{2} + 2\sqrt{5}$, with equality if and only if $T \cong P_n$
(equivalently $T \cong \mathbb{P}_n^{n-1}$). -/
theorem somborIndex_ge_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n) :
    2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 ≤ T.somborIndex ∧
      (T.somborIndex = 2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 ↔
        Nonempty (T ≃g pathGraph n)) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hdeg2 : ∀ u : V, T.degree u ≤ 2 := by
      intro u
      have := T.degree_lt_card_verts u
      omega
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2
    rw [hcard] at e
    have hval : T.somborIndex = 2 * (((3 : ℕ) : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 := by
      rw [e.somborIndex_eq, somborIndex_pathGraph (by omega)]
      norm_num
    exact ⟨by linarith [hval], ⟨fun _ ↦ ⟨e⟩, fun _ ↦ hval⟩⟩
  have h_min_exists : ∃ T0 : SimpleGraph V, T0.IsTree ∧
      ∀ T' : SimpleGraph V, T'.IsTree → T0.somborIndex ≤ T'.somborIndex := by
    let TreesFin : Finset (SimpleGraph V) := Finset.univ.filter fun G ↦ G.IsTree
    have hTrees_ne : TreesFin.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
    obtain ⟨T0, hT0_mem, hT0_min⟩ := Finset.exists_min_image TreesFin
      (fun G ↦ @SimpleGraph.somborIndex V _ G (Classical.decRel G.Adj)) hTrees_ne
    refine ⟨T0, (Finset.mem_filter.mp hT0_mem).2, fun T' hT' ↦ ?_⟩
    have hle := hT0_min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'⟩)
    convert hle using 2
  obtain ⟨T0, hT0_tree, hT0_min⟩ := h_min_exists
  have hT0_deg2 : ∀ u : V, T0.degree u ≤ 2 := by
    intro u
    by_contra hu3
    obtain ⟨T1, _, hT1_tree, hT1_lt⟩ := exists_tree_lt_of_exists_three_le_degree T0 hT0_tree
      ⟨u, by omega⟩
    have hle := hT0_min T1 hT1_tree
    have hge' : T0.somborIndex ≤ T1.somborIndex := by convert hle using 2
    linarith
  obtain ⟨e0⟩ := hT0_tree.nonempty_iso_pathGraph_of_degree_le_two hT0_deg2
  have hT0_val : T0.somborIndex = 2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 := by
    rw [e0.somborIndex_eq, hcard, somborIndex_pathGraph (by omega),
      Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hlb : 2 * ((n : ℝ) - 3) * Real.sqrt 2 + 2 * Real.sqrt 5 ≤ T.somborIndex := by
    rw [← hT0_val]
    convert hT0_min T hT using 2
  refine ⟨hlb, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · have hT_deg2 : ∀ u : V, T.degree u ≤ 2 := by
      intro u
      by_contra hu3
      obtain ⟨T1, _, hT1_tree, hT1_lt⟩ := exists_tree_lt_of_exists_three_le_degree T hT
        ⟨u, by omega⟩
      have hle := hT0_min T1 hT1_tree
      have hge' : T0.somborIndex ≤ T1.somborIndex := by convert hle using 2
      linarith
    obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hT_deg2
    rw [← hcard]
    exact ⟨e⟩
  · rw [e.somborIndex_eq, somborIndex_pathGraph (by omega),
      Nat.cast_sub (by omega), Nat.cast_ofNat]

end TreeTheorem

end Papers.arxiv_2208_09993
