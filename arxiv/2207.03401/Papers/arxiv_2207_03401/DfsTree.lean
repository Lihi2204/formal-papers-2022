module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import Papers.arxiv_2207_03401.MinimalTwoEdgeConnected
public import Cslib.Algorithms.Lean.TimeM

/-!
# Linear-Time Directed DFS Spanning Out-Tree

This file implements `dfsTreeM`, a verified linear-time directed depth-first search on `Fin n`
in the `Cslib.Algorithms.Lean.TimeM ℕ` cost monad. Given adjacency lists
`adj : Fin n → List (Fin n)` and a root `r : Fin n`, `dfsTreeM adj r` returns the set of
reachable vertices, parent pointers, and spanning out-arborescence edges in time
`≤ 1 + 2 * n + 2 * outDegreeSum adj`.

## Cost Model (`Cslib.Algorithms.Lean.TimeM ℕ`)

Every recursive call entry, every adjacency-list iteration step, and every loop exit charges `1`
tick (`TimeM.tick 1`). Array-style reads/updates on `Fin n` (modeled as functions `Fin n → α`) and
scalar comparisons are accounted inside each charged step (`O(1)` unit-cost RAM).

## Main definitions

* `outDegreeSum`: sum of adjacency list lengths across all vertices of `Fin n`.
* `DfsTreeState`, `dfsTreeLoopM`, `dfsTreeVisitM`, `dfsTreeM`: linear-time directed DFS.

## Main results

* `dfsTreeM_time_le`: `(dfsTreeM adj r).time ≤ 1 + 2 * n + 2 * outDegreeSum adj`.
* `dfsTreeM_mem_visited_iff`: exact reachability characterization.
* `dfsTreeM_isSpanningOutArborescence`: spanning out-arborescence certificate when all vertices
  are reachable from `r`.

## References

* R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM J. Comput. 1(2) (1972),
  146–160.
* Raed Jaberi, *Minimum 2-edge strongly biconnected spanning directed subgraph problem*,
  arXiv:2207.03401 (2022), Section 2.
-/

open Relation TauCeti Cslib.Algorithms.Lean

namespace Papers.arxiv_2207_03401

public section

/-- Sum of adjacency list lengths across all vertices of `Fin n`. -/
def outDegreeSum {n : ℕ} (adj : Fin n → List (Fin n)) : ℕ :=
  ∑ v : Fin n, (adj v).length

/-- Characterization of `outDegreeSum`. -/
theorem outDegreeSum_eq_sum {n : ℕ} (adj : Fin n → List (Fin n)) :
    outDegreeSum adj = ∑ v : Fin n, (adj v).length := by rfl

/-- State of directed DFS computing reachability and a spanning out-arborescence. -/
@[ext]
structure DfsTreeState (n : ℕ) where
  /-- Discovered vertices. -/
  visited : Finset (Fin n)
  /-- DFS tree parent pointer (`none` for the root and undiscovered vertices). -/
  parent : Fin n → Option (Fin n)
  /-- Tree arcs `(p, u)` collected during DFS. -/
  edges : List (Fin n × Fin n)

/-- Loop over a vertex's outgoing neighbors in `dfsTreeM`, charging `1` tick per step. -/
def dfsTreeLoopM {n : ℕ} (visit : Fin n → DfsTreeState n → TimeM ℕ (DfsTreeState n)) :
    List (Fin n) → DfsTreeState n → TimeM ℕ (DfsTreeState n)
  | [], s => TimeM.tick 1 >>= fun _ ↦ pure s
  | v :: vs, s =>
    TimeM.tick 1 >>= fun _ ↦
      if v ∈ s.visited then
        dfsTreeLoopM visit vs s
      else
        visit v s >>= fun s1 ↦ dfsTreeLoopM visit vs s1

/-- Structural recursion for directed DFS with fuel `k`. -/
def dfsTreeVisitM {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → Option (Fin n) → Fin n → DfsTreeState n → TimeM ℕ (DfsTreeState n)
  | 0, _, _, s => TimeM.tick 1 >>= fun _ ↦ pure s
  | k + 1, p, u, s =>
    TimeM.tick 1 >>= fun _ ↦
      if u ∈ s.visited then
        pure s
      else
        let edges' := match p with
          | none => s.edges
          | some pu => (pu, u) :: s.edges
        let s0 : DfsTreeState n := ⟨insert u s.visited, Function.update s.parent u p, edges'⟩
        dfsTreeLoopM (dfsTreeVisitM adj k (some u)) (adj u) s0

/-- Run directed DFS from root `r` on `Fin n`. -/
def dfsTreeM {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) : TimeM ℕ (DfsTreeState n) :=
  dfsTreeVisitM adj n none r ⟨∅, fun _ ↦ none, []⟩

private theorem dfsTreeVisitM_visited_subset {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (s : DfsTreeState n),
      s.visited ⊆ (dfsTreeVisitM adj k p u s).ret.visited
  | 0, _, _, _ => Finset.Subset.refl _
  | k + 1, p, u, s => by
    simp only [dfsTreeVisitM, TimeM.ret_bind]
    split_ifs
    · exact Finset.Subset.refl _
    · have hloop : ∀ (l : List (Fin n)) (t : DfsTreeState n),
          t.visited ⊆ (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) l t).ret.visited := by
        intro l
        induction l with
        | nil => intro t; exact Finset.Subset.refl _
        | cons v vs ih =>
          intro t
          simp only [dfsTreeLoopM, TimeM.ret_bind]
          split_ifs
          · exact ih t
          · simp only [TimeM.ret_bind]
            exact (dfsTreeVisitM_visited_subset adj k (some u) v t).trans (ih _)
      exact (Finset.subset_insert u s.visited).trans (hloop (adj u) ⟨insert u s.visited, _, _⟩)

private theorem dfsTreeVisitM_time_bound {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (s : DfsTreeState n),
      (dfsTreeVisitM adj k p u s).time ≤
        1 + ∑ x ∈ (dfsTreeVisitM adj k p u s).ret.visited \ s.visited,
          (2 + 2 * (adj x).length)
  | 0, _, _, _ => by simp [dfsTreeVisitM]
  | k + 1, p, u, s => by
    simp only [dfsTreeVisitM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    split_ifs with hu
    · simp
    · let edges' := match p with | none => s.edges | some pu => (pu, u) :: s.edges
      let s0 : DfsTreeState n := ⟨insert u s.visited, Function.update s.parent u p, edges'⟩
      have hloop : ∀ (l : List (Fin n)) (t : DfsTreeState n),
          t.visited ⊆ (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) l t).ret.visited ∧
          (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) l t).time ≤
            1 + 2 * l.length +
              ∑ x ∈ (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) l t).ret.visited \ t.visited,
                (2 + 2 * (adj x).length) := by
        intro l
        induction l with
        | nil =>
          intro t
          simp [dfsTreeLoopM]
        | cons v vs ih =>
          intro t
          simp only [dfsTreeLoopM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick,
            List.length_cons]
          split_ifs with hv
          · obtain ⟨hsub, htime⟩ := ih t
            exact ⟨hsub, by omega⟩
          · simp only [TimeM.time_bind, TimeM.ret_bind]
            have hsub1 : t.visited ⊆ (dfsTreeVisitM adj k (some u) v t).ret.visited :=
              dfsTreeVisitM_visited_subset adj k (some u) v t
            have htime1 := dfsTreeVisitM_time_bound adj k (some u) v t
            set s1 := (dfsTreeVisitM adj k (some u) v t).ret
            obtain ⟨hsub2, htime2⟩ := ih s1
            refine ⟨hsub1.trans hsub2, ?_⟩
            set s2 := (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) vs s1).ret
            have hunion : s2.visited \ t.visited =
                (s1.visited \ t.visited) ∪ (s2.visited \ s1.visited) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · intro ⟨hx2, hxt⟩
                by_cases hx1 : x ∈ s1.visited
                · exact Or.inl ⟨hx1, hxt⟩
                · exact Or.inr ⟨hx2, hx1⟩
              · rintro (⟨hx1, hxt⟩ | ⟨hx2, hx1⟩)
                · exact ⟨hsub2 hx1, hxt⟩
                · exact ⟨hx2, fun hxt ↦ hx1 (hsub1 hxt)⟩
            have hdisj : Disjoint (s1.visited \ t.visited) (s2.visited \ s1.visited) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
            rw [hunion, Finset.sum_union hdisj]
            omega
      obtain ⟨hsub0, htime0⟩ := hloop (adj u) s0
      set s' := (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) (adj u) s0).ret
      have hsplit : s'.visited \ s.visited = insert u (s'.visited \ s0.visited) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, s0]
        constructor
        · intro ⟨hx', hxs⟩
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hx', by simp [hxu, hxs]⟩
        · intro h
          rcases h with rfl | ⟨hx', hxs0⟩
          · exact ⟨hsub0 (Finset.mem_insert_self _ _), hu⟩
          · exact ⟨hx', fun hxs ↦ hxs0 (Or.inr hxs)⟩
      have hunot : u ∉ s'.visited \ s0.visited := by
        simp [s0]
      change 1 + (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) (adj u) s0).time ≤
        1 + ∑ x ∈ s'.visited \ s.visited, (2 + 2 * (adj x).length)
      rw [hsplit, Finset.sum_insert hunot]
      omega

/-- Linear time bound for `dfsTreeM`: `≤ 1 + 2 * n + 2 * outDegreeSum adj`. -/
theorem dfsTreeM_time_le {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) :
    (dfsTreeM adj r).time ≤ 1 + 2 * n + 2 * outDegreeSum adj := by
  have h1 := dfsTreeVisitM_time_bound adj n none r ⟨∅, fun _ ↦ none, []⟩
  have h2 : ∑ x ∈ (dfsTreeM adj r).ret.visited \ ∅, (2 + 2 * (adj x).length) ≤
      ∑ x : Fin n, (2 + 2 * (adj x).length) :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have hsum : ∑ x : Fin n, (2 + 2 * (adj x).length) = 2 * n + 2 * outDegreeSum adj := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm n 2, ← Finset.mul_sum, outDegreeSum_eq_sum]
  exact h1.trans (by
    change 1 + ∑ x ∈ (dfsTreeM adj r).ret.visited \ ∅, (2 + 2 * (adj x).length) ≤ _
    rw [add_assoc, ← hsum]
    omega)

/-- Structural invariant preserved by `dfsTreeVisitM` on a digraph `D` matching `adj`. -/
private structure DfsTreeInv {n : ℕ} (D : Digraph (Fin n)) (r : Fin n)
    (s : DfsTreeState n) : Prop where
  edges_nodup : s.edges.Nodup
  edges_adj : ∀ e ∈ s.edges, D.Adj e.1 e.2 ∧ e.1 ∈ s.visited ∧ e.2 ∈ s.visited ∧
    s.parent e.2 = some e.1
  parent_mem : ∀ u v : Fin n, s.parent v = some u → (u, v) ∈ s.edges
  parent_root : r ∈ s.visited → s.parent r = none
  reach_tree : ∀ v ∈ s.visited, ReflTransGen (fun a b ↦ (a, b) ∈ s.edges) r v
  card_edges : r ∈ s.visited → s.edges.length + 1 = s.visited.card

private theorem dfsTreeVisitM_spec {n : ℕ} {D : Digraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : ∀ u v : Fin n, v ∈ adj u ↔ D.Adj u v) (r : Fin n) :
    ∀ (k : ℕ) (p : Option (Fin n)) (u : Fin n) (s : DfsTreeState n),
      DfsTreeInv D r s →
      n - s.visited.card ≤ k →
      (match p with
        | none => u = r ∧ r ∉ s.visited
        | some pu => pu ∈ s.visited ∧ D.Adj pu u ∧ r ∈ s.visited) →
      let s' := (dfsTreeVisitM adj k p u s).ret
      DfsTreeInv D r s' ∧
      s.visited ⊆ s'.visited ∧
      u ∈ s'.visited ∧
      (∀ x ∈ s'.visited \ s.visited, ∀ y ∈ adj x, y ∈ s'.visited)
  | 0, _, u, s, hinv, hk, _ => by
    have huniv : s.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by
        rw [Fintype.card_fin]; omega))
    refine ⟨hinv, Finset.Subset.refl _, huniv ▸ Finset.mem_univ u, ?_⟩
    simp [dfsTreeVisitM, huniv]
  | k + 1, p, u, s, hinv, hk, hp => by
    simp only [dfsTreeVisitM, TimeM.ret_bind]
    split_ifs with hu
    · refine ⟨hinv, Finset.Subset.refl _, hu, ?_⟩
      simp
    · let edges' := match p with | none => s.edges | some pu => (pu, u) :: s.edges
      let s0 : DfsTreeState n := ⟨insert u s.visited, Function.update s.parent u p, edges'⟩
      have hr0 : r ∈ s0.visited := by
        cases p with
        | none =>
          rw [← hp.1]
          exact Finset.mem_insert_self u s.visited
        | some pu => exact Finset.mem_insert_of_mem hp.2.2
      have hinv0 : DfsTreeInv D r s0 := by
        cases p with
        | none =>
          rcases hp with ⟨rfl, _⟩
          refine ⟨hinv.edges_nodup, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he
            obtain ⟨h1, h2, h3, h4⟩ := hinv.edges_adj e he
            have hne : e.2 ≠ u := fun h ↦ hu (h ▸ h3)
            exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3, by
              rw [show s0.parent e.2 = s.parent e.2 by simp [s0, Function.update, hne]]
              exact h4⟩
          · intro a b hab
            by_cases hbu : b = u
            · subst hbu
              simp [s0] at hab
            · rw [show s0.parent b = s.parent b by simp [s0, Function.update, hbu]] at hab
              exact hinv.parent_mem a b hab
          · intro _
            simp [s0]
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact ReflTransGen.refl
            · exact hinv.reach_tree v hv'
          · intro _
            have hempty : s.visited = ∅ := by
              ext x
              simp only [Finset.notMem_empty, iff_false]
              intro hx
              have hrx := hinv.reach_tree x hx
              have hhead : ∀ y, ReflTransGen (fun a b ↦ (a, b) ∈ s.edges) u y →
                  y ≠ u → u ∈ s.visited := by
                intro y hy hne
                induction hy with
                | refl => exact absurd rfl hne
                | @tail a b _ hbc ih =>
                  by_cases hau : a = u
                  · exact hau ▸ (hinv.edges_adj _ hbc).2.1
                  · exact ih hau
              by_cases hxu : x = u
              · exact hu (hxu ▸ hx)
              · exact hu (hhead x hrx hxu)
            have hedges : s.edges = [] := by
              cases he : s.edges with
              | nil => rfl
              | cons e es =>
                have hmem := (hinv.edges_adj e (he ▸ List.mem_cons_self ..)).2.1
                simp [hempty] at hmem
            simp [s0, edges', hempty, hedges]
        | some pu =>
          rcases hp with ⟨hpu, hDpu, hr⟩
          have hne_ur : u ≠ r := fun h ↦ hu (h ▸ hr)
          have hnotmem : (pu, u) ∉ s.edges := fun h ↦ hu (hinv.edges_adj _ h).2.2.1
          refine ⟨List.nodup_cons.mpr ⟨hnotmem, hinv.edges_nodup⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hDpu, Finset.mem_insert_of_mem hpu, Finset.mem_insert_self u _, by
                simp [s0]⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hinv.edges_adj e he'
              have hne : e.2 ≠ u := fun h ↦ hu (h ▸ h3)
              exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3, by
                simpa [s0, Function.update, hne] using h4⟩
          · intro a b hab
            by_cases hbu : b = u
            · subst hbu
              simp only [s0, Function.update_self, Option.some.injEq] at hab
              subst hab
              exact List.mem_cons_self ..
            · simp only [s0, Function.update, hbu, ↓reduceDIte] at hab
              exact List.mem_cons_of_mem _ (hinv.parent_mem a b hab)
          · intro _
            simp only [s0, Function.update, hne_ur.symm, ↓reduceDIte]
            exact hinv.parent_root hr
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · have hreach := hinv.reach_tree pu hpu
              exact (ReflTransGen.mono (fun _ _ h ↦ List.mem_cons_of_mem _ h) r pu hreach).tail
                (List.mem_cons_self ..)
            · exact ReflTransGen.mono (fun _ _ h ↦ List.mem_cons_of_mem _ h) r v
                (hinv.reach_tree v hv')
          · intro _
            simp only [s0, edges', List.length_cons, Finset.card_insert_of_notMem hu]
            have := hinv.card_edges hr
            omega
      have hk0 : n - s0.visited.card ≤ k := by
        simp only [s0, Finset.card_insert_of_notMem hu]
        have hlt : s.visited.card < n := by
          have := Finset.card_le_univ (insert u s.visited)
          rw [Finset.card_insert_of_notMem hu, Fintype.card_fin] at this
          omega
        omega
      have hloop : ∀ (l : List (Fin n)) (t : DfsTreeState n),
          (∀ v ∈ l, D.Adj u v) →
          DfsTreeInv D r t →
          u ∈ t.visited →
          r ∈ t.visited →
          n - t.visited.card ≤ k →
          let t' := (dfsTreeLoopM (dfsTreeVisitM adj k (some u)) l t).ret
          DfsTreeInv D r t' ∧
          t.visited ⊆ t'.visited ∧
          (∀ v ∈ l, v ∈ t'.visited) ∧
          (∀ x ∈ t'.visited \ t.visited, ∀ y ∈ adj x, y ∈ t'.visited) := by
        intro l
        induction l with
        | nil =>
          intro t _ hinvt _ _ _
          simp only [dfsTreeLoopM, TimeM.ret_bind, TimeM.ret_pure]
          exact ⟨hinvt, Finset.Subset.refl _, by simp, by simp⟩
        | cons v vs ih =>
          intro t hl hinvt hut hrt hkt
          simp only [dfsTreeLoopM, TimeM.ret_bind]
          have hDuv : D.Adj u v := hl v (List.mem_cons_self ..)
          have hl' : ∀ w ∈ vs, D.Adj u w := fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
          split_ifs with hv
          · obtain ⟨hinv', hsub', hvs', hcl'⟩ := ih t hl' hinvt hut hrt hkt
            refine ⟨hinv', hsub', ?_, hcl'⟩
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hsub' hv
            · exact hvs' w hw'
          · simp only [TimeM.ret_bind]
            obtain ⟨hinv1, hsub1, hv1, hcl1⟩ :=
              dfsTreeVisitM_spec hadj r k (some u) v t hinvt hkt ⟨hut, hDuv, hrt⟩
            set t1 := (dfsTreeVisitM adj k (some u) v t).ret
            have hkt1 : n - t1.visited.card ≤ k := by
              have := Finset.card_le_card hsub1
              omega
            obtain ⟨hinv2, hsub2, hvs2, hcl2⟩ :=
              ih t1 hl' hinv1 (hsub1 hut) (hsub1 hrt) hkt1
            refine ⟨hinv2, hsub1.trans hsub2, ?_, ?_⟩
            · intro w hw
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hsub2 hv1
              · exact hvs2 w hw'
            · intro x hx y hy
              rcases Finset.mem_sdiff.mp hx with ⟨hx2, hxt⟩
              by_cases hx1 : x ∈ t1.visited
              · exact hsub2 (hcl1 x (Finset.mem_sdiff.mpr ⟨hx1, hxt⟩) y hy)
              · exact hcl2 x (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩) y hy
      obtain ⟨hinv', hsub0, hneis, hcl0⟩ := hloop (adj u) s0
        (fun v hv ↦ (hadj u v).mp hv) hinv0 (Finset.mem_insert_self u s.visited) hr0 hk0
      refine ⟨hinv', (Finset.subset_insert u s.visited).trans hsub0,
        hsub0 (Finset.mem_insert_self u s.visited), ?_⟩
      intro x hx y hy
      rcases Finset.mem_sdiff.mp hx with ⟨hx', hxs⟩
      by_cases hxu : x = u
      · subst hxu
        exact hneis y hy
      · exact hcl0 x (Finset.mem_sdiff.mpr ⟨hx', by simp [s0, hxu, hxs]⟩) y hy

/-- `dfsTreeM adj r` visits exactly the vertices reachable from `r` in `D`. -/
theorem dfsTreeM_mem_visited_iff {n : ℕ} {D : Digraph (Fin n)} {adj : Fin n → List (Fin n)}
    (hadj : ∀ u v : Fin n, v ∈ adj u ↔ D.Adj u v) (r v : Fin n) :
    v ∈ (dfsTreeM adj r).ret.visited ↔ ReflTransGen D.Adj r v := by
  have hinv_init : DfsTreeInv D r ⟨∅, fun _ ↦ none, []⟩ :=
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨hinv, -, hr, hcl⟩ :=
    dfsTreeVisitM_spec hadj r n none r ⟨∅, fun _ ↦ none, []⟩ hinv_init (by simp) ⟨rfl, by simp⟩
  dsimp only [dfsTreeM]
  constructor
  · intro hv
    have htree := hinv.reach_tree v hv
    exact ReflTransGen.mono (fun a b h ↦ (hinv.edges_adj (a, b) h).1) r v htree
  · intro hreach
    induction hreach with
    | refl => exact hr
    | @tail a b _ hab ih =>
      exact hcl a (by simpa using ih) b ((hadj a b).mpr hab)

/-- When every vertex is reachable from `r` in `D`, the edges of `dfsTreeM adj r` form a spanning
out-arborescence rooted at `r`, and `parent v = some u ↔ (u, v) ∈ edges`. -/
theorem dfsTreeM_isSpanningOutArborescence {n : ℕ} {D : Digraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : ∀ u v : Fin n, v ∈ adj u ↔ D.Adj u v) (r : Fin n)
    (hreach : ∀ v : Fin n, ReflTransGen D.Adj r v) :
    let s := (dfsTreeM adj r).ret
    IsSpanningOutArborescence D r s.edges.toFinset ∧
    s.edges.length + 1 = n ∧
    ∀ u v : Fin n, s.parent v = some u ↔ (u, v) ∈ s.edges := by
  have hinv_init : DfsTreeInv D r ⟨∅, fun _ ↦ none, []⟩ :=
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨hinv, -, hr, -⟩ :=
    dfsTreeVisitM_spec hadj r n none r ⟨∅, fun _ ↦ none, []⟩ hinv_init (by simp) ⟨rfl, by simp⟩
  dsimp only [dfsTreeM]
  set s := (dfsTreeVisitM adj n none r ⟨∅, fun _ ↦ none, []⟩).ret
  have huniv : s.visited = Finset.univ := by
    ext v
    simpa [s, dfsTreeM] using (dfsTreeM_mem_visited_iff hadj r v).trans (iff_true_intro (hreach v))
  have hlen : s.edges.length + 1 = n := by
    have := hinv.card_edges hr
    rw [huniv, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hcard : s.edges.toFinset.card + 1 = (Finset.univ : Finset (Fin n)).card := by
    rw [List.toFinset_card_of_nodup hinv.edges_nodup, Finset.card_univ, Fintype.card_fin]
    exact hlen
  refine ⟨?_, hlen, fun u v ↦ ⟨hinv.parent_mem u v, fun h ↦ (hinv.edges_adj (u, v) h).2.2.2⟩⟩
  rw [isSpanningOutArborescence_iff, isPartialOutArborescence_iff]
  refine ⟨Finset.mem_univ r, ?_, hcard, fun v _ ↦ ?_⟩
  · intro e he
    have he' : e ∈ s.edges := List.mem_toFinset.mp he
    exact ⟨(hinv.edges_adj e he').1, Finset.mem_univ _, Finset.mem_univ _⟩
  · have htr := hinv.reach_tree v (huniv ▸ Finset.mem_univ v)
    exact ReflTransGen.mono (fun a b h ↦ List.mem_toFinset.mpr h) r v htr

end

end Papers.arxiv_2207_03401
