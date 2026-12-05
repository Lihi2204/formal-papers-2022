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

public import Papers.arxiv_2208_09993.GraphOperations
public import Papers.arxiv_2208_09993.Lollipop

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lollipop Class Membership, Pendant Transfer Bound, and Cycle-Rerouting Helpers

Provides foundational membership, degree-2 pendant transfer, and cycle-rerouting bridge-preservation
lemmas used to characterize minimum-Sombor-index graphs in $\mathbb{B}_n^k$ (`arXiv:2208.09993`,
Sections 3 and 4):

- `lollipopGraph_inBridgeClass`: verifies $\mathbb{P}_n^k \in \mathbb{B}_n^k$ for all $n \ge 3$
  and $k \in \{0, 1, \dots, n - 3, n - 1\}$.
- `somborIndex_pendantTransferSwitch_of_deg_le_two_lt`: unified strict Sombor index decrease
  under `pendantTransferSwitch G u_r u_l x_1` whenever $\mathrm{deg}_G(u_r) \ge 3$,
  $\mathrm{deg}_G(u_l) = 1$, $\mathrm{deg}_G(u_{l,\mathrm{prev}}) \ge 2$, and
  $\mathrm{deg}_G(x_1) \le 2$.
- `rotate_isCycle`, `exists_path_along_cycle_avoiding_edge`, `exists_path_along_cycle_between`, and
  `inBridgeClass_switchEdges_of_cycle_reroute`: cycle-rotation and edge-switching invariance of
  $\mathbb{B}_n^k$.

## Main declarations

- `Papers.arxiv_2208_09993.lollipopGraph_inBridgeClass`
- `Papers.arxiv_2208_09993.somborIndex_pendantTransferSwitch_of_deg_le_two_lt`
- `Papers.arxiv_2208_09993.somborIndex_triangle_switch_lt`
- `Papers.arxiv_2208_09993.rotate_isCycle`
- `Papers.arxiv_2208_09993.exists_path_along_cycle_avoiding_edge`
- `Papers.arxiv_2208_09993.exists_path_along_cycle_between`
- `Papers.arxiv_2208_09993.inBridgeClass_switchEdges_of_cycle_reroute`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3:
  `somborIndex_pendantTransferSwitch_of_deg_le_two_lt`,
  `inBridgeClass_switchEdges_of_cycle_reroute`.
- Section 4: `lollipopGraph_inBridgeClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Membership $\mathbb{P}_n^k \in \mathbb{B}_n^k$ -/

section LollipopMembership

private def lollipop_cycle_walk {n k : ℕ} (_hk : k ≤ n - 3) :
    ∀ m (hm : m < n - k),
      (lollipopGraph n k).Walk ⟨0, by omega⟩ ⟨m, by omega⟩ :=
  Nat.rec (fun _ ↦ Walk.nil) fun m ih hm ↦
    have hadj : (lollipopGraph n k).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
      simp only [lollipopGraph_adj, show k ≠ n - 1 by omega, ↓reduceIte, lollipopCyclicAdj_iff]
      left
      refine ⟨by omega, by omega, Or.inl ?_⟩
      simp only [Nat.mod_eq_of_lt hm]
    (ih (by omega)).append (Walk.cons hadj Walk.nil)

private lemma lollipop_cycle_walk_support {n k : ℕ} (_hk : k ≤ n - 3) :
    ∀ m (hm : m < n - k),
      (lollipop_cycle_walk _hk m hm).support =
        (List.range (m + 1)).map fun j ↦ (⟨j % n, Nat.mod_lt j (by omega)⟩ : Fin n)
  | 0, _ => by simp [lollipop_cycle_walk, Nat.mod_eq_of_lt (show 0 < n by omega)]
  | m + 1, hm => by
    change ((lollipop_cycle_walk _hk m (by omega)).append (Walk.cons _ Walk.nil)).support = _
    simp only [Walk.support_append, Walk.support_cons, Walk.support_nil,
      List.tail_cons, List.range_succ, List.map_append, List.map_singleton]
    rw [lollipop_cycle_walk_support _hk m (by omega)]
    simp only [List.range_succ, List.map_append, List.map_singleton]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt (show m + 1 < n by omega)).symm

private lemma lollipop_cycle_walk_edges {n k : ℕ} (_hk : k ≤ n - 3) :
    ∀ m (hm : m < n - k),
      (lollipop_cycle_walk _hk m hm).edges =
        (List.range m).map fun j ↦
          s((⟨j % n, Nat.mod_lt j (by omega)⟩ : Fin n),
            (⟨(j + 1) % n, Nat.mod_lt (j + 1) (by omega)⟩ : Fin n))
  | 0, _ => rfl
  | m + 1, hm => by
    change ((lollipop_cycle_walk _hk m (by omega)).append (Walk.cons _ Walk.nil)).edges = _
    simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
      List.range_succ, List.map_append, List.map_singleton]
    rw [lollipop_cycle_walk_edges _hk m (by omega)]
    congr 2
    congr 1 <;> ext <;>
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma lollipop_main_cycle_isCycle {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 3) :
    ∃ C : (lollipopGraph n k).Walk ⟨0, by omega⟩ ⟨0, by omega⟩,
      C.IsCycle ∧
      ∀ i : Fin n, (i : ℕ) < n - k →
        s(i, ⟨((i : ℕ) + 1) % (n - k),
          lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩) ∈ C.edges := by
  let c := n - k
  have hc_le : n - k ≤ n := Nat.sub_le n k
  have hk1_le : k + 1 ≤ n := by omega
  have hsub_add : n - (k + 1) + k + 1 = n := by
    have h1 := Nat.sub_add_cancel hk1_le
    omega
  have hc3 : 3 ≤ c := by omega
  let p := lollipop_cycle_walk hk (c - 1) (by omega)
  have hclose : (lollipopGraph n k).Adj ⟨c - 1, by omega⟩ ⟨0, by omega⟩ := by
    simp only [lollipopGraph_adj, show k ≠ n - 1 by omega, ↓reduceIte, lollipopCyclicAdj_iff]
    left
    refine ⟨by omega, by omega, Or.inl ?_⟩
    simp only [show c - 1 + 1 = n - k by omega, Nat.mod_self]
  let C := p.append (Walk.cons hclose Walk.nil)
  have hC_edges : C.edges =
      ((List.range (c - 1)).map fun j ↦
        s((⟨j % n, Nat.mod_lt j (by omega)⟩ : Fin n),
          (⟨(j + 1) % n, Nat.mod_lt (j + 1) (by omega)⟩ : Fin n))) ++
      [s((⟨c - 1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))] := by
    simp only [C, Walk.edges_append, Walk.edges_cons, Walk.edges_nil]
    rw [lollipop_cycle_walk_edges hk (c - 1) (by omega)]
  have hC_len : C.length = c := by
    rw [← Walk.length_edges, hC_edges, List.length_append, List.length_map, List.length_range]
    simp only [List.length_cons, List.length_nil]
    omega
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, lollipop_cycle_walk_support hk (c - 1) (by omega)]
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    injection hab with hval
    rw [Nat.mod_eq_of_lt (show a < n by omega), Nat.mod_eq_of_lt (show b < n by omega)] at hval
    exact hval
  have hC_tail : C.support.tail =
      ((List.range (c - 1)).map fun j ↦
        (⟨(j + 1) % n, Nat.mod_lt (j + 1) (by omega)⟩ : Fin n)) ++ [⟨0, by omega⟩] := by
    have hsupp : C.support =
        ((List.range c).map fun j ↦ (⟨j % n, Nat.mod_lt j (by omega)⟩ : Fin n)) ++
          [⟨0, by omega⟩] := by
      simp only [C, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
      rw [lollipop_cycle_walk_support hk (c - 1) (by omega), show c - 1 + 1 = c by omega]
    rw [hsupp]
    obtain ⟨m, hm⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, List.tail_cons]
    rfl
  have hC_cyc : C.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, hC_edges, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
        rw [List.mem_range] at ha hb
        dsimp only [c] at ha hb
        have hc_le : n - k ≤ n := Nat.sub_le n k
        have ha_lt : a < n := lt_of_lt_of_le ha (by omega)
        have hb_lt : b < n := lt_of_lt_of_le hb (by omega)
        have hb1_lt : b + 1 < n := by
          have h1 : b + 1 < c - 1 + 1 := Nat.add_lt_add_right hb 1
          have h2 : c - 1 + 1 ≤ n := by dsimp only [c]; omega
          exact lt_of_lt_of_le h1 h2
        simp only [Sym2.eq_iff, Fin.ext_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1
          omega
        · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb1_lt] at h1
          have ha1_lt : a + 1 < n := by
            have h1' : a + 1 < c - 1 + 1 := Nat.add_lt_add_right ha 1
            have h2' : c - 1 + 1 ≤ n := by dsimp only [c]; omega
            exact lt_of_lt_of_le h1' h2'
          rw [Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt hb_lt] at h2
          omega
      · intro e1 he1 e2 he2 heq
        rw [List.mem_map] at he1
        rw [List.mem_singleton] at he2
        obtain ⟨j, hj, rfl⟩ := he1
        rw [List.mem_range] at hj
        have hj_lt : j < n := lt_of_lt_of_le hj (by dsimp only [c]; omega)
        subst he2
        simp only [Sym2.eq_iff, Fin.ext_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [Nat.mod_eq_of_lt hj_lt] at h1
          dsimp only [c] at hj h1
          omega
        · rw [Nat.mod_eq_of_lt hj_lt] at h1
          rw [h1, zero_add, Nat.mod_eq_of_lt (show 1 < n by omega)] at h2
          dsimp only [c] at h2
          omega
    · intro hnil
      have := congrArg Walk.length hnil
      rw [hC_len, Walk.length_nil] at this
      omega
    · rw [hC_tail, List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
        rw [List.mem_range] at ha hb
        injection hab with hval
        rw [Nat.mod_eq_of_lt (show a + 1 < n by omega),
          Nat.mod_eq_of_lt (show b + 1 < n by omega)] at hval
        omega
      · intro x hx y hy heq
        rw [List.mem_map] at hx
        rw [List.mem_singleton] at hy
        obtain ⟨j, hj, rfl⟩ := hx
        rw [List.mem_range] at hj
        subst hy
        injection heq with hval
        rw [Nat.mod_eq_of_lt (show j + 1 < n by omega)] at hval
        omega
  refine ⟨C, hC_cyc, fun i hi ↦ ?_⟩
  rw [hC_edges, List.mem_append, List.mem_map, List.mem_singleton]
  rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ c by omega) with heq | hlt
  · right
    have hmod : ((i : ℕ) + 1) % (n - k) = 0 := by
      change ((i : ℕ) + 1) % c = 0; rw [heq, Nat.mod_self]
    congr 1
    · ext; simp only [c] at *; omega
    · ext; simp [hmod]
  · left
    refine ⟨(i : ℕ), List.mem_range.mpr (by omega), ?_⟩
    have hmod : ((i : ℕ) + 1) % (n - k) = (i : ℕ) + 1 := Nat.mod_eq_of_lt hlt
    congr 1
    · ext; exact Nat.mod_eq_of_lt i.isLt
    · ext; simp [hmod, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < n by omega)]

/-- For all $n \ge 3$ and $k \in \{0, 1, \dots, n - 3, n - 1\}$, the lollipop graph
$\mathbb{P}_n^k$ belongs to $\mathbb{B}_n^k$. -/
theorem lollipopGraph_inBridgeClass {n k : ℕ} (hn : 3 ≤ n) (hk : k = n - 1 ∨ k ≤ n - 3) :
    InBridgeClass (lollipopGraph n k) n k := by
  rcases hk with rfl | hkn3
  · rw [lollipopGraph_sub_one_eq_pathGraph]
    have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
    refine ⟨Fintype.card_fin n, hT.connected, ?_⟩
    rw [(isTree_iff_bridgeCount_eq_sub_one (pathGraph n) (by simp; omega)).mp hT, Fintype.card_fin]
  · classical
    let G := lollipopGraph n k
    have hk_ne : k ≠ n - 1 := by omega
    let c := n - k
    have hc3 : 3 ≤ c := by omega
    have hreach0 : ∀ m (hm : m < n), G.Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact Reachable.refl _
        · by_cases hmc : m < c
          · have hadj : G.Adj ⟨m - 1, by omega⟩ ⟨m, hm⟩ := by
              simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff]
              left; refine ⟨by omega, hmc, Or.inl ?_⟩
              rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt hmc]
            exact (ih (m - 1) (by omega) (by omega)).trans hadj.reachable
          · by_cases hmc_eq : m = c
            · have hadj : G.Adj ⟨0, by omega⟩ ⟨m, hm⟩ := by
                simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff]
                right; left; exact ⟨by omega, Or.inl ⟨trivial, hmc_eq⟩⟩
              exact hadj.reachable
            · have hadj : G.Adj ⟨m - 1, by omega⟩ ⟨m, hm⟩ := by
                simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff]
                right; right; exact ⟨by omega, by omega, Or.inl (by omega)⟩
              exact (ih (m - 1) (by omega) (by omega)).trans hadj.reachable
    have hconn : G.Connected := by
      refine (connected_iff_exists_forall_reachable G).mpr ⟨⟨0, by omega⟩, fun x ↦ ?_⟩
      exact hreach0 (x : ℕ) x.isLt
    let pedge : ℕ → Sym2 (Fin n) := fun t ↦
      if ht : t = 0 then s(⟨0, by omega⟩, ⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩)
      else s(⟨(n - k + t - 1) % n, Nat.mod_lt _ (by omega)⟩,
        ⟨(n - k + t) % n, Nat.mod_lt _ (by omega)⟩)
    let P : Finset (Sym2 (Fin n)) := (Finset.range k).image pedge
    have hP_card : P.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro t1 ht1 t2 ht2 heq
      rw [Finset.coe_range, Set.mem_Iio] at ht1 ht2
      dsimp only [pedge] at heq
      split_ifs at heq with h1 h2 h2
      · omega
      · simp only [Sym2.eq_iff, Fin.ext_iff] at heq
        rw [Nat.mod_eq_of_lt (show n - k < n by omega),
          Nat.mod_eq_of_lt (show n - k + t2 - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t2 < n by omega)] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      · simp only [Sym2.eq_iff, Fin.ext_iff] at heq
        rw [Nat.mod_eq_of_lt (show n - k + t1 - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t1 < n by omega),
          Nat.mod_eq_of_lt (show n - k < n by omega)] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · simp only [Sym2.eq_iff, Fin.ext_iff] at heq
        rw [Nat.mod_eq_of_lt (show n - k + t1 - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t2 - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t2 < n by omega)] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hP_edge : ∀ t < k, pedge t ∈ G.edgeSet := by
      intro t ht
      dsimp only [pedge]
      split_ifs with ht0
      · simp only [mem_edgeSet, G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff,
          Nat.mod_eq_of_lt (show n - k < n by omega)]
        right; left; exact ⟨by omega, Or.inl ⟨trivial, trivial⟩⟩
      · simp only [mem_edgeSet, G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff,
          Nat.mod_eq_of_lt (show n - k + t - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t < n by omega)]
        right; right; exact ⟨by omega, by omega, Or.inl (by omega)⟩
    have hP_isBridge : ∀ t < k, G.IsBridge (pedge t) := by
      intro t ht
      dsimp only [pedge]
      split_ifs with ht0
      · rw [isBridge_iff]
        intro hreach
        have hcomp : ∀ a b : Fin n,
            (G.deleteEdges {s(⟨0, by omega⟩, ⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩)}).Reachable
              a b → ((a : ℕ) < n - k ↔ (b : ℕ) < n - k) := by
          intro a b hr
          obtain ⟨w⟩ := hr
          induction w with
          | nil => rfl
          | @cons x y _ hadj _ ih =>
            rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
            obtain ⟨hadjG, hnot_e⟩ := hadj
            simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff] at hadjG
            rcases hadjG with ⟨hxc, hyc, _⟩ | ⟨_, ⟨hx0, hyc⟩ | ⟨hy0, hxc⟩⟩ | ⟨hxc, hyc, _⟩
            · exact Iff.trans ⟨fun _ ↦ hyc, fun _ ↦ hxc⟩ ih
            · exfalso; apply hnot_e
              have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
              have hy_eq : y = ⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hyc.trans (Nat.mod_eq_of_lt (show n - k < n by omega)).symm)
              rw [hx_eq, hy_eq]
            · exfalso; apply hnot_e
              have hx_eq : x = ⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩ :=
                Fin.ext (hxc.trans (Nat.mod_eq_of_lt (show n - k < n by omega)).symm)
              have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
              rw [hx_eq, hy_eq, Sym2.eq_swap]
            · exact Iff.trans ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩ ih
        have h0c := hcomp ⟨0, by omega⟩ ⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩ hreach
        simp only [Nat.mod_eq_of_lt (show n - k < n by omega), lt_irrefl, iff_false, not_lt] at h0c
        omega
      · rw [isBridge_iff]
        intro hreach
        let e0 : Sym2 (Fin n) :=
          s(⟨(n - k + t - 1) % n, Nat.mod_lt _ (by omega)⟩,
            ⟨(n - k + t) % n, Nat.mod_lt _ (by omega)⟩)
        have hcomp : ∀ a b : Fin n, (G.deleteEdges {e0}).Reachable a b →
            ((a : ℕ) ≤ n - k + t - 1 ↔ (b : ℕ) ≤ n - k + t - 1) := by
          intro a b hr
          obtain ⟨w⟩ := hr
          induction w with
          | nil => rfl
          | @cons x y _ hadj _ ih =>
            rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
            obtain ⟨hadjG, hnot_e⟩ := hadj
            simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff] at hadjG
            rcases hadjG with ⟨hxc, hyc, _⟩ | ⟨_, ⟨hx0, hyc⟩ | ⟨hy0, hxc⟩⟩ | ⟨hxc, hyc, h1 | h1⟩
            · exact Iff.trans ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ ih
            · exact Iff.trans ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ ih
            · exact Iff.trans ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ ih
            · by_cases hxt : (x : ℕ) = n - k + t - 1
              · exfalso; apply hnot_e
                have hx_eq : x = ⟨(n - k + t - 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                  Fin.ext (hxt.trans (Nat.mod_eq_of_lt (show n - k + t - 1 < n by omega)).symm)
                have hy_eq : y = ⟨(n - k + t) % n, Nat.mod_lt _ (by omega)⟩ :=
                  Fin.ext ((by omega : (y : ℕ) = n - k + t).trans
                    (Nat.mod_eq_of_lt (show n - k + t < n by omega)).symm)
                rw [hx_eq, hy_eq]
              · exact Iff.trans ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ ih
            · by_cases hyt : (y : ℕ) = n - k + t - 1
              · exfalso; apply hnot_e
                have hx_eq : x = ⟨(n - k + t) % n, Nat.mod_lt _ (by omega)⟩ :=
                  Fin.ext ((by omega : (x : ℕ) = n - k + t).trans
                    (Nat.mod_eq_of_lt (show n - k + t < n by omega)).symm)
                have hy_eq : y = ⟨(n - k + t - 1) % n, Nat.mod_lt _ (by omega)⟩ :=
                  Fin.ext (hyt.trans (Nat.mod_eq_of_lt (show n - k + t - 1 < n by omega)).symm)
                rw [hx_eq, hy_eq, Sym2.eq_swap]
              · exact Iff.trans ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩ ih
        have hxy := hcomp ⟨(n - k + t - 1) % n, Nat.mod_lt _ (by omega)⟩
          ⟨(n - k + t) % n, Nat.mod_lt _ (by omega)⟩ hreach
        simp only [Nat.mod_eq_of_lt (show n - k + t - 1 < n by omega),
          Nat.mod_eq_of_lt (show n - k + t < n by omega), le_refl, true_iff] at hxy
        omega
    obtain ⟨C, hC_cyc, hC_mem⟩ := lollipop_main_cycle_isCycle hn hkn3
    have hbr_eq : bridgeFinset G = P := by
      ext e
      induction e using Sym2.ind with
      | _ u w =>
        simp only [mem_bridgeFinset, mem_edgeSet, P, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hadj, hbr⟩
          have hadj' := hadj
          simp only [G, lollipopGraph_adj_of_ne hk_ne, lollipopCyclicAdj_iff] at hadj'
          rcases hadj' with ⟨huc, hwc, hmod⟩ | ⟨_, h0c⟩ | ⟨huc, hwc, h1⟩
          · exfalso
            have hadj_mem : s(u, w) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
            have hnot_br := (isBridge_iff_not_mem_cycle hadj_mem).mp hbr C hC_cyc
            apply hnot_br
            rcases hmod with hmod1 | hmod2
            · have hw_eq : w = ⟨((u : ℕ) + 1) % (n - k),
                  lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := Fin.ext hmod1.symm
              rw [hw_eq]; exact hC_mem u huc
            · have hu_eq : u = ⟨((w : ℕ) + 1) % (n - k),
                  lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩ := Fin.ext hmod2.symm
              rw [hu_eq, Sym2.eq_swap]; exact hC_mem w hwc
          · rcases h0c with ⟨hu0, hwc⟩ | ⟨hw0, huc⟩
            · refine ⟨0, by omega, ?_⟩
              dsimp only [pedge]; rw [dite_eq_left (rfl : 0 = 0)]
              congr 1
              · ext; exact hu0.symm
              · ext; simp only [Nat.mod_eq_of_lt (show n - k < n by omega), hwc]
            · refine ⟨0, by omega, ?_⟩
              dsimp only [pedge]; rw [dite_eq_left (rfl : 0 = 0), Sym2.eq_swap]
              congr 1
              · ext; simp only [Nat.mod_eq_of_lt (show n - k < n by omega), huc]
              · ext; exact hw0.symm
          · rcases h1 with h1 | h1
            · refine ⟨(w : ℕ) - (n - k), by omega, ?_⟩
              dsimp only [pedge]; rw [dite_eq_right (by omega : ¬ (w : ℕ) - (n - k) = 0)]
              have hm1 : n - k + ((w : ℕ) - (n - k)) - 1 < n := by omega
              have hm2 : n - k + ((w : ℕ) - (n - k)) < n := by omega
              congr 1
              · ext; simp only [Nat.mod_eq_of_lt hm1]; omega
              · ext; simp only [Nat.mod_eq_of_lt hm2]; omega
            · refine ⟨(u : ℕ) - (n - k), by omega, ?_⟩
              dsimp only [pedge]
              rw [dite_eq_right (by omega : ¬ (u : ℕ) - (n - k) = 0), Sym2.eq_swap]
              have hm1 : n - k + ((u : ℕ) - (n - k)) - 1 < n := by omega
              have hm2 : n - k + ((u : ℕ) - (n - k)) < n := by omega
              congr 1
              · ext; simp only [Nat.mod_eq_of_lt hm2]; omega
              · ext; simp only [Nat.mod_eq_of_lt hm1]; omega
        · rintro ⟨t, ht, heq⟩
          refine ⟨?_, heq ▸ hP_isBridge t ht⟩
          rw [← SimpleGraph.mem_edgeSet, ← heq]
          exact hP_edge t ht
    refine ⟨Fintype.card_fin n, hconn, ?_⟩
    rw [bridgeCount_def, hbr_eq, hP_card]

end LollipopMembership

/-! ### 2. Unified Pendant-Transfer Inequality -/

section PendantTransferBound

private lemma sqrt_add_four_sub_sqrt_add_one_le {x : ℝ} (hx : 4 ≤ x) :
    Real.sqrt (x + 4) - Real.sqrt (x + 1) ≤ Real.sqrt 8 - Real.sqrt 5 := by
  have h1 :
      (Real.sqrt (x + 4) - Real.sqrt (x + 1)) * (Real.sqrt (x + 4) + Real.sqrt (x + 1)) = 3 := by
    have ha := Real.sq_sqrt (show 0 ≤ x + 4 by linarith)
    have hb := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
    nlinarith
  have h2 : (Real.sqrt 8 - Real.sqrt 5) * (Real.sqrt 8 + Real.sqrt 5) = 3 := by
    have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
    have hb := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith
  have hden_pos : 0 < Real.sqrt 8 + Real.sqrt 5 := by
    have : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hden_le : Real.sqrt 8 + Real.sqrt 5 ≤ Real.sqrt (x + 4) + Real.sqrt (x + 1) := by
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hden_x_pos : 0 < Real.sqrt (x + 4) + Real.sqrt (x + 1) := by linarith
  have hdiv : 3 / (Real.sqrt (x + 4) + Real.sqrt (x + 1)) ≤ 3 / (Real.sqrt 8 + Real.sqrt 5) :=
    div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  have h_eq1 : Real.sqrt (x + 4) - Real.sqrt (x + 1) =
      3 / (Real.sqrt (x + 4) + Real.sqrt (x + 1)) := by
    rw [eq_div_iff (ne_of_gt hden_x_pos)]; exact h1
  have h_eq2 : Real.sqrt 8 - Real.sqrt 5 = 3 / (Real.sqrt 8 + Real.sqrt 5) := by
    rw [eq_div_iff (ne_of_gt hden_pos)]; exact h2
  linarith

private lemma sqrt_step_ge_thirteen_sub_eight {d dx : ℕ}
    (hd : 3 ≤ d) (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 2) :
    Real.sqrt 13 - Real.sqrt 8 ≤
      Real.sqrt ((d : ℝ) ^ 2 + (dx : ℝ) ^ 2) - Real.sqrt ((2 : ℝ) ^ 2 + (dx : ℝ) ^ 2) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  rcases eq_or_lt_of_le hdx1 with rfl | hdx_gt
  · norm_num only [Nat.cast_one]
    have hge3 : Real.sqrt (10 : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2 + 1) := by
      refine Real.sqrt_le_sqrt ?_; nlinarith
    have h10 : (316 / 100 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h5 : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h13 : Real.sqrt 13 < 361 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h8 : (282 / 100 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have hdx_eq : dx = 2 := by omega
    subst hdx_eq
    norm_num only [Nat.cast_ofNat]
    have hge3 : Real.sqrt (13 : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2 + 4) := by
      refine Real.sqrt_le_sqrt ?_; nlinarith
    linarith

/-- Unified strict Sombor decrease under `pendantTransferSwitch G u_r u_l x_1` whenever
`3 ≤ G.degree u_r`, `G.degree u_l = 1`, `G.degree x_1 ≤ 2`, and `u_l`'s unique neighbor
`u_l_prev ≠ u_r` has `2 ≤ G.degree u_l_prev`. -/
theorem somborIndex_pendantTransferSwitch_of_deg_le_two_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_r u_l u_l_prev x_1 : V}
    [DecidableRel (pendantTransferSwitch G u_r u_l x_1).Adj]
    (h_adj_x1 : G.Adj u_r x_1) (h_adj_ul : G.Adj u_l_prev u_l)
    (h_deg_ur : 3 ≤ G.degree u_r) (h_deg_ul : G.degree u_l = 1)
    (h_deg_ul_prev : 2 ≤ G.degree u_l_prev) (h_deg_x1 : G.degree x_1 ≤ 2)
    (h_not_ul_x1 : ¬ G.Adj u_l x_1)
    (h_ur_ul : u_r ≠ u_l) (h_ur_x1 : u_r ≠ x_1) (h_ul_x1 : u_l ≠ x_1)
    (h_prev_ne_ur : u_l_prev ≠ u_r)
    (h_ul_only : ∀ w, G.Adj u_l w → w = u_l_prev) :
    (pendantTransferSwitch G u_r u_l x_1).somborIndex < G.somborIndex := by
  classical
  let G' := pendantTransferSwitch G u_r u_l x_1
  obtain ⟨hd_ur, hd_ul, hd_x1, hd_other⟩ :=
    pendantTransferSwitch_degrees G h_ur_ul h_ur_x1 h_ul_x1 h_adj_x1 h_not_ul_x1
  have h_prev_ne_ul : u_l_prev ≠ u_l := G.ne_of_adj h_adj_ul
  have h_prev_ne_x1 : u_l_prev ≠ x_1 := by
    rintro rfl
    exact h_not_ul_x1 h_adj_ul.symm
  have hd_prev : G'.degree u_l_prev = G.degree u_l_prev :=
    hd_other u_l_prev h_prev_ne_ur h_prev_ne_ul h_prev_ne_x1
  have hdx1_pos : 1 ≤ G.degree x_1 := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u_r, (G.mem_neighborFinset x_1 u_r).mpr h_adj_x1.symm⟩
  let KG : Finset (Sym2 V) := {s(u_r, x_1), s(u_l_prev, u_l)}
  let KG' : Finset (Sym2 V) := {s(u_l, x_1), s(u_l_prev, u_l)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he; simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he; simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact G'.mem_edgeFinset.mpr (Or.inr ⟨Set.mem_singleton _, h_ul_x1⟩)
    · refine G'.mem_edgeFinset.mpr (Or.inl ⟨h_adj_ul, ?_⟩)
      simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq, not_and]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩) _
      · exact h_prev_ne_ur h1
      · exact h_ur_ul h2.symm
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
        mem_edgeSet, mem_edgeSet]
      dsimp only [G']
      rw [pendantTransferSwitch_adj]
      simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hadj, hnot1, hnot2⟩
        refine ⟨Or.inl ⟨hadj, hnot1⟩, ?_, hnot2⟩
        rw [Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h_not_ul_x1 hadj
        · exact h_not_ul_x1 hadj.symm
      · rintro ⟨hadj', hnot1', hnot2'⟩
        rcases hadj' with ⟨hadj, hnot1⟩ | ⟨heq, _⟩
        · exact ⟨hadj, hnot1, hnot2'⟩
        · exact absurd heq hnot1'
  have hdeg_le : ∀ v, v ≠ u_l → G'.degree v ≤ G.degree v := by
    intro v hvl
    by_cases hvr : v = u_r
    · subst hvr; change G'.degree v = G.degree v - 1 at hd_ur; omega
    · by_cases hvx : v = x_1
      · subst hvx; change G'.degree v = G.degree v at hd_x1; omega
      · rw [hd_other v hvr hvl hvx]
  have hout_deg : ∀ u v, s(u, v) ∈ G.edgeFinset \ KG →
      G'.degree u ≤ G.degree u ∧ G'.degree v ≤ G.degree v := by
    intro u v huv
    dsimp only [KG] at huv
    rw [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at huv
    refine ⟨hdeg_le u ?_, hdeg_le v ?_⟩
    · rintro rfl
      have := h_ul_only v huv.1
      subst this
      exact huv.2.2 Sym2.eq_swap
    · rintro rfl
      have := h_ul_only u huv.1.symm
      subst this
      exact huv.2.2 rfl
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq hout_deg ?_
  have h12 : s(u_r, x_1) ≠ s(u_l_prev, u_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h_prev_ne_ur h.symm
    · exact h_ur_ul h
  have h12' : s(u_l, x_1) ≠ s(u_l_prev, u_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h_prev_ne_ul h.symm
    · exact h_prev_ne_x1 h.symm
  have hsum_KG :
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G.degree u_r : ℝ) ^ 2 + (G.degree x_1 : ℝ) ^ 2) +
      Real.sqrt ((G.degree u_l_prev : ℝ) ^ 2 + (G.degree u_l : ℝ) ^ 2) := by
    simp only [KG]
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_l : ℝ) ^ 2 + (G'.degree x_1 : ℝ) ^ 2) +
      Real.sqrt ((G'.degree u_l_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) := by
    simp only [KG']
    rw [Finset.sum_insert (by simp [h12']), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  rw [hsum_KG, hsum_KG', hd_ul, hd_x1, hd_prev, h_deg_ul]
  norm_num only [Nat.cast_one]
  have h_gain := sqrt_step_ge_thirteen_sub_eight h_deg_ur hdx1_pos h_deg_x1
  have h_loss : Real.sqrt ((G.degree u_l_prev : ℝ) ^ 2 + 2 ^ 2) -
      Real.sqrt ((G.degree u_l_prev : ℝ) ^ 2 + 1 ^ 2) ≤ Real.sqrt 8 - Real.sqrt 5 := by
    have hp2 : (4 : ℝ) ≤ (G.degree u_l_prev : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (G.degree u_l_prev : ℝ) := Nat.cast_le.mpr h_deg_ul_prev
      nlinarith
    have h4 : (G.degree u_l_prev : ℝ) ^ 2 + 2 ^ 2 = (G.degree u_l_prev : ℝ) ^ 2 + 4 := by ring
    have h1 : (G.degree u_l_prev : ℝ) ^ 2 + 1 ^ 2 = (G.degree u_l_prev : ℝ) ^ 2 + 1 := by ring
    rw [h4, h1]
    exact sqrt_add_four_sub_sqrt_add_one_le hp2
  have h_num : (0 : ℝ) < (Real.sqrt 13 - Real.sqrt 8) - (Real.sqrt 8 - Real.sqrt 5) := by
    have h13 : (360 / 100 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h5 : (223 / 100 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h8 : Real.sqrt 8 < 283 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  norm_num at h_gain h_loss ⊢
  linarith

end PendantTransferBound

/-! ### 3. Unicyclic Structure of Minimizers in $\mathbb{B}_n^k$ (Lemma 1 & Claim 1) -/

section UniqueCycleLemma

/-- Triangle-inequality bound $\sqrt{a^2 + b^2} < \sqrt{a^2 + c^2} + \sqrt{d^2 + b^2}$ for
$c, d \ge 1$. -/
theorem somborIndex_triangle_switch_lt {a b c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) <
      Real.sqrt ((a : ℝ) ^ 2 + (c : ℝ) ^ 2) + Real.sqrt ((d : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have htri : Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ (a : ℝ) + (b : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have ha_lt : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
    rw [Real.lt_sqrt ha0]
    nlinarith
  have hb_lt : (b : ℝ) < Real.sqrt ((d : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
    rw [Real.lt_sqrt hb0]
    nlinarith
  linarith

private lemma edges_takeUntil_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support)
    (e : Sym2 V) (he : e ∈ (p.takeUntil x hx).edges) : e ∈ p.edges := by
  have hspec := Walk.take_spec p hx
  rw [← hspec, Walk.edges_append, List.mem_append]
  exact Or.inl he

private lemma edges_dropUntil_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {x : V} (hx : x ∈ p.support)
    (e : Sym2 V) (he : e ∈ (p.dropUntil x hx).edges) : e ∈ p.edges := by
  have hspec := Walk.take_spec p hx
  rw [← hspec, Walk.edges_append, List.mem_append]
  exact Or.inr he

/-- Rotating a cycle `C` to start at any vertex `a ∈ C.support` yields a cycle with the same edge
set. -/
theorem rotate_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₀ a : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (ha : a ∈ C.support) :
    let C' : G.Walk a a := (C.dropUntil a ha).append (C.takeUntil a ha)
    C'.IsCycle ∧ ∀ e, e ∈ C'.edges ↔ e ∈ C.edges := by
  intro C'
  have hspec : (C.takeUntil a ha).append (C.dropUntil a ha) = C := Walk.take_spec C ha
  have hedges_perm : C'.edges.Perm C.edges := by
    have h1 : C'.edges = (C.dropUntil a ha).edges ++ (C.takeUntil a ha).edges :=
      Walk.edges_append _ _
    have h2 : C.edges = (C.takeUntil a ha).edges ++ (C.dropUntil a ha).edges := by
      have h2' := congrArg Walk.edges hspec.symm
      rwa [Walk.edges_append] at h2'
    rw [h1, h2]
    exact List.perm_append_comm
  have htrail : C'.IsTrail := by
    rw [Walk.isTrail_def]
    exact hedges_perm.nodup_iff.mpr hC.isTrail.edges_nodup
  have hne_nil : C' ≠ Walk.nil := by
    intro hnil
    have hlen_eq : C'.length = C.length := by
      rw [← Walk.length_edges, ← Walk.length_edges]
      exact hedges_perm.length_eq
    rw [hnil, Walk.length_nil] at hlen_eq
    rcases C with _ | _
    · exact hC.ne_nil rfl
    · simp at hlen_eq
  have hsupp_tail : C'.support.tail.Nodup := by
    have hC_supp : C.support =
        (C.takeUntil a ha).support ++ (C.dropUntil a ha).support.tail := by
      have hs := congrArg Walk.support hspec.symm
      rwa [Walk.support_append] at hs
    have hC'_supp : C'.support =
        (C.dropUntil a ha).support ++ (C.takeUntil a ha).support.tail :=
      Walk.support_append _ _
    rcases h1 : C.takeUntil a ha with _ | @⟨_, x1, _, hadj1, p1⟩
    · have hC'_eq : C' = C := by simp [C']
      rw [hC'_eq]
      exact hC.support_nodup
    · have htail_C : C.support.tail =
          p1.support ++ (C.dropUntil a ha).support.tail := by
        rw [hC_supp, h1, Walk.support_cons, List.cons_append, List.tail_cons]
      have hnodup_C : (p1.support ++ (C.dropUntil a ha).support.tail).Nodup := by
        rw [← htail_C]
        exact hC.support_nodup
      rcases h2 : C.dropUntil a ha with _ | @⟨_, x2, _, hadj2, p2⟩
      · have hC'_eq : C' = C := by simp [C']
        rw [hC'_eq]
        exact hC.support_nodup
      · have htail_C' : C'.support.tail = p2.support ++ p1.support := by
          rw [hC'_supp, h1, h2, Walk.support_cons, Walk.support_cons, List.cons_append,
            List.tail_cons, List.tail_cons]
        have hC_full : C.support = u₀ :: (p1.support ++ p2.support) := by
          rw [hC_supp, h1, h2, Walk.support_cons, Walk.support_cons, List.tail_cons,
            List.cons_append]
        have hC_tail_full : C.support.tail = p1.support ++ p2.support := by
          rw [hC_full, List.tail_cons]
        have hnodup_12 : (p1.support ++ p2.support).Nodup := by
          rw [← hC_tail_full]
          exact hC.support_nodup
        rw [htail_C']
        exact List.nodup_append_comm.mp hnodup_12
  exact ⟨{ edges_nodup := htrail.edges_nodup, ne_nil := hne_nil, support_nodup := hsupp_tail },
    fun e ↦ hedges_perm.mem_iff⟩

/-- Deleting an edge `s(a, b)` from a cycle `C` leaves a path `p : G.Walk a b` along `C`
avoiding `s(a, b)`. -/
theorem exists_path_along_cycle_avoiding_edge {V : Type*}
    {G : SimpleGraph V} {u₀ a b : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle)
    (he : s(a, b) ∈ C.edges) :
    ∃ p : G.Walk a b, p.IsPath ∧ (∀ f ∈ p.edges, f ∈ C.edges) ∧ s(a, b) ∉ p.edges := by
  classical
  have ha : a ∈ C.support := Walk.fst_mem_support_of_mem_edges C he
  let C' : G.Walk a a := (C.dropUntil a ha).append (C.takeUntil a ha)
  obtain ⟨hC', hedges_iff⟩ := rotate_isCycle hC ha
  change C'.IsCycle at hC'
  change ∀ e, e ∈ C'.edges ↔ e ∈ C.edges at hedges_iff
  have he' : s(a, b) ∈ C'.edges := (hedges_iff _).mpr he
  rcases hC'_eq : C' with _ | @⟨_, w, _, hadj, q⟩
  · exfalso; rw [hC'_eq] at he'; simp at he'
  rw [hC'_eq] at hC' he' hedges_iff
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simpa [Walk.support_cons] using hC'.support_nodup
  have hq_nodup_e : s(a, w) ∉ q.edges := by
    have htr := hC'.isTrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at htr
    exact htr.1
  by_cases hwb : w = b
  · subst hwb
    refine ⟨q.reverse, hq_path.reverse, fun f hf ↦ ?_, fun hmem ↦ ?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse] at hf
      exact (hedges_iff f).mp (by simp [Walk.edges_cons, hf])
    · rw [Walk.edges_reverse, List.mem_reverse] at hmem
      exact hq_nodup_e hmem
  · rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he'
    have hmem_q : s(a, b) ∈ q.edges := by
      rcases he' with (⟨_, rfl⟩ | ⟨h1, _⟩) | hmem
      · exact absurd rfl hwb
      · exact absurd h1 (G.ne_of_adj hadj)
      · exact hmem
    have hb_q : b ∈ q.support := Walk.snd_mem_support_of_mem_edges q hmem_q
    let q1 : G.Walk w b := q.takeUntil b hb_q
    have hq1_path : q1.IsPath := hq_path.takeUntil hb_q
    have ha_not_q1 : a ∉ q1.support := by
      intro ha_mem
      have ha_q : a ∈ q.support := Walk.support_takeUntil_subset_support q hb_q ha_mem
      have hq_supp : q.support = q.support.dropLast ++ [a] := by
        have hne_q : q.support ≠ [] := Walk.support_ne_nil q
        have hlast : q.support.getLast hne_q = a := Walk.getLast_support q
        have hdl := List.dropLast_append_getLast hne_q
        rw [hlast] at hdl
        exact hdl.symm
      have hnodup_q : (q.support.dropLast ++ [a]).Nodup := by
        rw [← hq_supp]; exact hq_path.support_nodup
      rw [List.nodup_append] at hnodup_q
      have hsub_dl : q1.support ⊆ q.support.dropLast := by
        have hspec_q : q1.append (q.dropUntil b hb_q) = q := Walk.take_spec q hb_q
        have hsupp_split : q.support = q1.support ++ (q.dropUntil b hb_q).support.tail := by
          have hs := congrArg Walk.support hspec_q.symm
          rwa [Walk.support_append] at hs
        have hne_drop : (q.dropUntil b hb_q).support ≠ [] := Walk.support_ne_nil _
        have hne_tail : (q.dropUntil b hb_q).support.tail ≠ [] := by
          intro hnil
          have hlen_t : (q.dropUntil b hb_q).support.tail.length = 0 := by rw [hnil]; rfl
          rw [List.length_tail] at hlen_t
          have hlen1 : (q.dropUntil b hb_q).support.length = 1 := by
            have := List.length_pos_iff.mpr hne_drop; omega
          have hfirst : (q.dropUntil b hb_q).support.head hne_drop = b := Walk.head_support _
          have hlast : (q.dropUntil b hb_q).support.getLast hne_drop = a := Walk.getLast_support _
          rcases hL : (q.dropUntil b hb_q).support with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · rw [hL] at hlen1; simp at hlen1
          · have hfirst' : [x].head (by simp) = b := by simp only [← hL, hfirst]
            have hlast' : [x].getLast (by simp) = a := by simp only [← hL, hlast]
            simp only [List.head_cons, List.getLast_singleton] at hfirst' hlast'
            exact G.ne_of_adj (q.adj_of_mem_edges hmem_q) (hlast'.symm.trans hfirst')
          · rw [hL] at hlen1; simp at hlen1
        have hlen_q :
            q.support.length = q1.support.length + (q.dropUntil b hb_q).support.tail.length := by
          rw [hsupp_split, List.length_append]
        have hle_dl : q1.support.length ≤ q.support.dropLast.length := by
          rw [List.length_dropLast]; have := List.length_pos_iff.mpr hne_tail; omega
        intro z hz
        have htake : q.support.take q1.support.length = q1.support := by
          rw [hsupp_split, List.take_left]
        have htake_sub : (q.support.take q1.support.length).Sublist q.support.dropLast := by
          rw [List.dropLast_eq_take]
          rw [List.length_dropLast] at hle_dl
          exact List.take_sublist_take_left hle_dl
        rw [← htake] at hz
        exact htake_sub.subset hz
      exact hnodup_q.2.2 a (hsub_dl ha_mem) a (List.mem_singleton.mpr rfl) rfl
    refine ⟨Walk.cons hadj q1, (Walk.cons_isPath_iff hadj q1).mpr ⟨hq1_path, ha_not_q1⟩,
      fun f hf ↦ ?_, fun hmem ↦ ?_⟩
    · rw [Walk.edges_cons, List.mem_cons] at hf
      rcases hf with rfl | hf'
      · exact (hedges_iff _).mp (by simp [Walk.edges_cons])
      · have hf_q : f ∈ q.edges := edges_takeUntil_subset q hb_q f hf'
        exact (hedges_iff f).mp (by simp [Walk.edges_cons, hf_q])
    · rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
      rcases hmem with (⟨_, rfl⟩ | ⟨h1, _⟩) | hmem'
      · exact hwb rfl
      · exact G.ne_of_adj hadj h1
      · exact ha_not_q1 (Walk.fst_mem_support_of_mem_edges q1 hmem')

/-- Any two vertices on a cycle `C` are joined by a path whose edges lie in `C.edges`. -/
theorem exists_path_along_cycle_between {V : Type*}
    {G : SimpleGraph V} {u₀ x y : V} {C : G.Walk u₀ u₀} (_hC : C.IsCycle)
    (hx : x ∈ C.support) (hy : y ∈ C.support) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ f ∈ p.edges, f ∈ C.edges := by
  classical
  let p1 := C.takeUntil x hx
  let p2 := C.takeUntil y hy
  let q := p1.reverse.append p2
  refine ⟨q.bypass, q.bypass_isPath, fun f hf ↦ ?_⟩
  have hf_q : f ∈ q.edges := Walk.edges_bypass_subset_edges q hf
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hf_q
  rcases hf_q with hf1 | hf2
  · exact edges_takeUntil_subset C hx f hf1
  · exact edges_takeUntil_subset C hy f hf2

/-- Unified cycle-rerouting bridge preservation: if `switchEdges G D A` admits a cycle `C'`
containing `A` and rerouting `D` and `A` into `G`, then `InBridgeClass G n k` is preserved. -/
theorem inBridgeClass_switchEdges_of_cycle_reroute {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hG : InBridgeClass G n k)
    (D A : Finset (Sym2 V))
    {u₀ : V} {C' : (switchEdges G D A).Walk u₀ u₀} (hC' : C'.IsCycle)
    (hA_sub : ∀ e ∈ A, e ∈ C'.edges)
    (_hA_disj : ∀ e ∈ A, e ∉ G.edgeSet)
    (_hD_not_C' : ∀ e ∈ D, e ∉ C'.edges)
    (hD_not_bridge : ∀ e ∈ D, ¬ G.IsBridge e)
    (hD_endpoints : ∀ a b, s(a, b) ∈ D → a ∈ C'.support ∧ b ∈ C'.support)
    (hC'_no_G_bridge : ∀ e ∈ C'.edges, e ∈ G.edgeSet → ¬ G.IsBridge e)
    (hA_reroute : ∀ a b, s(a, b) ∈ A →
      ∃ q : G.Walk a b, ∀ e ∈ q.edges, e ∈ C'.edges ∨ e ∈ D) :
    InBridgeClass (switchEdges G D A) n k := by
  classical
  let G' := switchEdges G D A
  have hC'_reach : ∀ x ∈ C'.support, ∀ y ∈ C'.support, G'.Reachable x y := by
    intro x hx y hy
    obtain ⟨p, _, _⟩ := exists_path_along_cycle_between hC' hx hy
    exact p.reachable
  have hD_reach_G' : ∀ a b, s(a, b) ∈ D → G'.Reachable a b := by
    intro a b hab
    obtain ⟨ha, hb⟩ := hD_endpoints a b hab
    exact hC'_reach a ha b hb
  have hG'_conn : G'.Connected := by
    have hreach_G' : ∀ {a b : V} (q : G.Walk a b), G'.Reachable a b := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons x y w hadj _ ih =>
        have hxy : G'.Reachable x y := by
          by_cases hD : s(x, y) ∈ D
          · exact hD_reach_G' x y hD
          · exact Adj.reachable (by simp [G', switchEdges_adj, hadj, hD])
        exact hxy.trans ih
    refine (connected_iff_exists_forall_reachable G').mpr ⟨u₀, fun z ↦ ?_⟩
    obtain ⟨q⟩ := hG.connected.preconnected u₀ z
    exact hreach_G' q
  have hreroute_to_G : ∀ {a b : V} (p : G'.Walk a b) (f₀ : Sym2 V),
      f₀ ∉ C'.edges → f₀ ∉ D → f₀ ∉ p.edges →
      ∃ r : G.Walk a b, f₀ ∉ r.edges := by
    intro a b p f₀ hfC' hfD
    induction p with
    | nil => intro _; exact ⟨Walk.nil, by simp⟩
    | @cons u v w hadj_uv p' ih =>
      intro hnot_p
      rw [Walk.edges_cons, List.mem_cons, not_or] at hnot_p
      obtain ⟨r', hr'⟩ := ih hnot_p.2
      by_cases huv_A : s(u, v) ∈ A
      · obtain ⟨q_uv, hquv⟩ := hA_reroute u v huv_A
        refine ⟨q_uv.append r', fun hmem ↦ ?_⟩
        rw [Walk.edges_append, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · rcases hquv f₀ h1 with hC | hD
          · exact hfC' hC
          · exact hfD hD
        · exact hr' h2
      · have huv_G : G.Adj u v := by
          have h1 := hadj_uv
          simp only [G', switchEdges_adj, Finset.mem_coe] at h1
          rcases h1 with ⟨hG_uv, _⟩ | ⟨hA_uv, _⟩
          · exact hG_uv
          · exact absurd hA_uv huv_A
        refine ⟨Walk.cons huv_G r', fun hmem ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with rfl | h2
        · exact hnot_p.1 rfl
        · exact hr' h2
  have hreroute_to_G' : ∀ {a b : V} (q : G.Walk a b) (f₀ : Sym2 V),
      f₀ ∉ C'.edges → f₀ ∉ q.edges →
      ∃ p : G'.Walk a b, f₀ ∉ p.edges := by
    intro a b q f₀ hfC'
    induction q with
    | nil => intro _; exact ⟨Walk.nil, by simp⟩
    | @cons u v w hadj_uv q' ih =>
      intro hnot_q
      rw [Walk.edges_cons, List.mem_cons, not_or] at hnot_q
      obtain ⟨p', hp'⟩ := ih hnot_q.2
      by_cases huv_D : s(u, v) ∈ D
      · obtain ⟨hu, hv⟩ := hD_endpoints u v huv_D
        obtain ⟨p_uv, _, hpuv_edges⟩ := exists_path_along_cycle_between hC' hu hv
        refine ⟨p_uv.append p', fun hmem ↦ ?_⟩
        rw [Walk.edges_append, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact hfC' (hpuv_edges f₀ h1)
        · exact hp' h2
      · have huv_G' : G'.Adj u v := by
          simp only [G', switchEdges_adj, Finset.mem_coe]
          exact Or.inl ⟨hadj_uv, huv_D⟩
        refine ⟨Walk.cons huv_G' p', fun hmem ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with rfl | h2
        · exact hnot_q.1 rfl
        · exact hp' h2
  have hbr_eq : bridgeFinset G' = bridgeFinset G := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_bridgeFinset, mem_edgeSet]
      by_cases heC' : s(x, y) ∈ C'.edges
      · have hadj' : G'.Adj x y := C'.adj_of_mem_edges heC'
        have hnot_br' : ¬ G'.IsBridge s(x, y) :=
          (isBridge_iff_not_mem_cycle hadj').not.mpr (by
            push Not; exact ⟨u₀, C', hC', heC'⟩)
        simp only [hadj', hnot_br', true_and, false_iff, not_and]
        intro hadjG hbrG
        exact hC'_no_G_bridge s(x, y) heC' (G.mem_edgeSet.mpr hadjG) hbrG
      · by_cases hD : s(x, y) ∈ D
        · have hnot_adj' : ¬ G'.Adj x y := by
            simp only [G', switchEdges_adj, Finset.mem_coe, not_or, not_and]
            refine ⟨fun _ hnotD ↦ hnotD hD, fun hA _ ↦ heC' (hA_sub _ hA)⟩
          simp only [hnot_adj', false_and, false_iff, not_and]
          intro hadjG hbrG
          exact hD_not_bridge s(x, y) hD hbrG
        · have hadj_iff : G'.Adj x y ↔ G.Adj x y := by
            simp only [G', switchEdges_adj, Finset.mem_coe]
            refine ⟨?_, fun h ↦ Or.inl ⟨h, hD⟩⟩
            rintro (⟨h, _⟩ | ⟨hA, _⟩)
            · exact h
            · exact absurd (hA_sub _ hA) heC'
          by_cases hadjG : G.Adj x y
          · have hadj' : G'.Adj x y := hadj_iff.mpr hadjG
            simp only [hadj', hadjG, true_and]
            rw [isBridge_iff_forall_walk_mem_edges, isBridge_iff_forall_walk_mem_edges]
            refine ⟨fun hbr' q ↦ ?_, fun hbrG p ↦ ?_⟩
            · by_contra hnot_q
              obtain ⟨p, hp⟩ := hreroute_to_G' q s(x, y) heC' hnot_q
              exact hp (hbr' p)
            · by_contra hnot_p
              obtain ⟨q, hq⟩ := hreroute_to_G p s(x, y) heC' hD hnot_p
              exact hq (hbrG q)
          · have hnot' : ¬ G'.Adj x y := fun h ↦ hadjG (hadj_iff.mp h)
            simp [hadjG, hnot']
  refine ⟨hG.card_eq, hG'_conn, ?_⟩
  rw [bridgeCount_def, hbr_eq, ← bridgeCount_def, hG.bridgeCount_eq]

end UniqueCycleLemma

end Papers.arxiv_2208_09993
