module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.Defs
public import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TSP Cycle Cost, Eulerian Shortcutting, and Karp's Boundary Patching

Unconditional proofs under standard Lean axioms of closed TSP cycle shortcutting, Euclidean
Eulerian circuit shortcutting via `Cslib.Algorithms.Lean.Euler`, and Karp's (1977) boundary
patching lemma used in `lem:W` (`main.tex:512`) and `lem:bounded-distance`.

## Main results

* `Papers.arxiv_2209_05520.cycleCostPoints` and
  `Papers.arxiv_2209_05520.cycleCostPoints_sublist_le`: closed TSP tour length and shortcutting.
* `Papers.arxiv_2209_05520.eulerian_shortcut_tourCost_le` and
  `Papers.arxiv_2209_05520.eulerian_shortcut_cycleCost_le`: shortcutting Eulerian multigraphs
  in `Plane` via `Cslib.Algorithms.Lean.Euler.isEulerCircuit_eulerCircuit`.
* `Papers.arxiv_2209_05520.karp_patching_of_boundary_param`: Karp's (1977) patching bound
  `∑ len(P_i) + (3/2) * L` for any 1-Lipschitz closed boundary curve of length `L`.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

private theorem sum_consecutivePairs_sub :
    ∀ (l : List ℝ) (x₀ x₁ : ℝ), l.head? = some x₀ → l.getLast? = some x₁ →
      (l.consecutivePairs.map fun e => e.2 - e.1).sum = x₁ - x₀
  | [], _, _, h, _ => by simp at h
  | [x], x₀, x₁, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    simp only [List.getLast?_singleton, Option.some.injEq] at h2
    subst h1; subst h2
    simp [List.consecutivePairs]
  | x :: y :: rest, x₀, x₁, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have ih := sum_consecutivePairs_sub (y :: rest) y x₁ rfl
      (by simpa [List.getLast?_cons_cons] using h2)
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.map_cons, List.sum_cons, ih]
    ring

private theorem consecutivePairs_le_of_pairwise :
    ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → ∀ e ∈ l.consecutivePairs, e.1 ≤ e.2
  | [], _, _, he => by simp [List.consecutivePairs] at he
  | [_], _, _, he => by simp [List.consecutivePairs] at he
  | x :: y :: rest, hpw, e, he => by
    have hcp : (x :: y :: rest).consecutivePairs = (x, y) :: (y :: rest).consecutivePairs := rfl
    rw [hcp, List.mem_cons] at he
    rcases he with rfl | he'
    · exact (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    · exact consecutivePairs_le_of_pairwise (List.pairwise_cons.mp hpw).2 e he'

private theorem getD_eq_get {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem even_degree_flatMap_pathEdges (γ : ℝ → Plane)
    (paths : List (ℝ × List Plane × ℝ)) (x : Plane) :
    Even (degree (paths.flatMap fun p => (γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs) x +
      ((paths.flatMap fun p => [p.1, p.2.2]).map γ).count x) := by
  classical
  induction paths with
  | nil => simp [degree_nil]
  | cons p ps ih =>
    simp only [List.flatMap_cons, degree_append, List.map_append, List.count_append]
    have hsingle :
        Even (degree ((γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs) x +
          ([p.1, p.2.2].map γ).count x) := by
      have hd := degree_consecutivePairs_cons (γ p.1) (p.2.1 ++ [γ p.2.2]) x
      have hlast : (γ p.1 :: (p.2.1 ++ [γ p.2.2])).getLast (List.cons_ne_nil _ _) =
          γ p.2.2 := by simp
      rw [hlast] at hd
      have hcnt : ([p.1, p.2.2].map γ).count x =
          (if x = γ p.1 then 1 else 0) + (if x = γ p.2.2 then 1 else 0) := by
        simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil, beq_iff_eq,
          eq_comm (a := γ p.1), eq_comm (a := γ p.2.2)]
        split_ifs <;> omega
      have hpe : (γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs =
          (γ p.1 :: (p.2.1 ++ [γ p.2.2])).consecutivePairs := rfl
      rw [hcnt, ← Nat.add_assoc, hpe, hd]
      exact ⟨List.count x (γ p.1 :: (p.2.1 ++ [γ p.2.2])), by omega⟩
    obtain ⟨a, ha⟩ := hsingle
    obtain ⟨b, hb⟩ := ih
    exact ⟨a + b, by omega⟩

private theorem sum_flatMap_pathEdges_eq (γ : ℝ → Plane)
    (paths : List (ℝ × List Plane × ℝ)) :
    ((paths.flatMap fun p => (γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs).map
        fun e => dist e.1 e.2).sum =
      (paths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum := by
  have hsingle : ∀ p : ℝ × List Plane × ℝ,
      (((γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs).map fun e => dist e.1 e.2).sum =
        walkCostPoints (γ p.1) p.2.1 (γ p.2.2) := by
    intro p
    have h : ∀ (a b : Plane) (l : List Plane),
        (((a :: l) ++ [b]).consecutivePairs.map fun e => dist e.1 e.2).sum =
          walkCostPoints a l b := by
      intro a b l
      induction l generalizing a with
      | nil => simp [List.consecutivePairs]
      | cons x xs ih =>
        have hcp : ((a :: x :: xs) ++ [b]).consecutivePairs =
            (a, x) :: ((x :: xs) ++ [b]).consecutivePairs := rfl
        rw [hcp, List.map_cons, List.sum_cons, ih x, walkCostPoints_cons]
    exact h (γ p.1) (γ p.2.2) p.2.1
  induction paths with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, hsingle p, ih]

/-- Length of a closed TSP tour on a list of points `pts` (`0` for `0` or `1` point). -/
noncomputable def cycleCostPoints : List Plane → ℝ
  | [] => 0
  | [_] => 0
  | p :: ps => walkCostPoints p ps p

theorem cycleCostPoints_nonneg (pts : List Plane) : 0 ≤ cycleCostPoints pts := by
  cases pts with
  | nil => simp [cycleCostPoints]
  | cons p ps =>
    cases ps with
    | nil => simp [cycleCostPoints]
    | cons q qs =>
      change 0 ≤ walkCostPoints p (q :: qs) p
      exact walkCostPoints_nonneg p (q :: qs) p

theorem cycleCostPoints_cons_eq (p : Plane) (ps : List Plane) :
    cycleCostPoints (p :: ps) = walkCostPoints p ps p := by
  cases ps with
  | nil => simp [cycleCostPoints]
  | cons q qs => unfold cycleCostPoints; rfl

/-- Cyclic rotation invariance of `walkCostPoints`. -/
theorem walkCostPoints_cycle_rotate (a x : Plane) (l₁ l₂ : List Plane) :
    walkCostPoints a (l₁ ++ x :: l₂) a = walkCostPoints x (l₂ ++ a :: l₁) x := by
  rw [walkCostPoints_append, walkCostPoints_append, add_comm]

private theorem sublist_cons_split {α : Type*} {p : α} {ps l : List α}
    (h : (p :: ps).Sublist l) : ∃ A B : List α, l = A ++ p :: B ∧ ps.Sublist B := by
  generalize hq : p :: ps = q at h
  induction h generalizing p ps with
  | slnil => simp at hq
  | @cons l₁ l₂ a hsub ih =>
    obtain ⟨A, B, hAB, hps⟩ := ih hq
    exact ⟨a :: A, B, by simp [hAB], hps⟩
  | @cons_cons l₁ l₂ a hsub _ =>
    injection hq with h1 h2
    subst h1; subst h2
    exact ⟨[], l₂, rfl, hsub⟩

/-- Shortcutting a closed TSP cycle to any sublist does not increase its length. -/
theorem cycleCostPoints_sublist_le {l₁ l₂ : List Plane} (h : l₁.Sublist l₂) :
    cycleCostPoints l₁ ≤ cycleCostPoints l₂ := by
  cases l₁ with
  | nil =>
    have h0 : cycleCostPoints [] = 0 := by simp [cycleCostPoints]
    rw [h0]; exact cycleCostPoints_nonneg l₂
  | cons p ps =>
    obtain ⟨A, B, rfl, hps⟩ := sublist_cons_split h
    rw [cycleCostPoints_cons_eq]
    cases A with
    | nil =>
      rw [List.nil_append, cycleCostPoints_cons_eq]
      exact walkCostPoints_sublist_le hps p p
    | cons a as =>
      rw [List.cons_append, cycleCostPoints_cons_eq, walkCostPoints_cycle_rotate]
      exact walkCostPoints_sublist_le (hps.trans (List.sublist_append_left B (a :: as))) p p

private theorem sum_consecutivePairs_eq_walkCostPoints {α : Type*} (pos : α → Plane) :
    ∀ (a b : α) (l : List α),
      (((a :: l) ++ [b]).consecutivePairs.map fun e => dist (pos e.1) (pos e.2)).sum =
        walkCostPoints (pos a) (l.map pos) (pos b)
  | a, b, [] => by simp [List.consecutivePairs]
  | a, b, x :: xs => by
    have ih := sum_consecutivePairs_eq_walkCostPoints pos x b xs
    have hcp : ((a :: x :: xs) ++ [b]).consecutivePairs =
        (a, x) :: ((x :: xs) ++ [b]).consecutivePairs := rfl
    rw [hcp, List.map_cons, List.sum_cons, ih]
    simp

/-- Given an Eulerian connected multigraph `H` on vertex type `α` with coordinates
`pos : α → Plane`, and a nodup list `Q` of vertices all connected to `u` in `H`, there exists a
permutation `t` of `Q` whose depot-tour cost from `pos u` is at most the total Euclidean edge
weight of `H`. -/
theorem eulerian_shortcut_tourCost_le {α : Type*} [DecidableEq α]
    (pos : α → Plane) (H : List (α × α)) (u : α)
    (heven : ∀ x, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u)
    (Q : List α) (hQnd : Q.Nodup)
    (hQconn : ∀ q ∈ Q, Relation.EqvGen (fun a b => (a, b) ∈ H) q u) :
    ∃ t : List α, t.Perm Q ∧
      tourCostPoints (pos u) (t.map pos) ≤ (H.map fun e => dist (pos e.1) (pos e.2)).sum := by
  classical
  have heul := isEulerCircuit_eulerCircuit heven hconn
  let w := eulerCircuit H u
  have hcost_w :
      (w.consecutivePairs.map fun e => dist (pos e.1) (pos e.2)).sum =
        (H.map fun e => dist (pos e.1) (pos e.2)).sum :=
    sum_map_consecutivePairs_eq (fun a b => dist_comm (pos a) (pos b)) heul
  let t : List α := (w.dedup).filter (· ∈ Q)
  have ht_nd : t.Nodup := (List.nodup_dedup w).filter _
  have ht_sub_w : t.Sublist w := (List.filter_sublist).trans (List.dedup_sublist w)
  have ht_perm : t.Perm Q := by
    refine (List.perm_ext_iff_of_nodup ht_nd hQnd).mpr fun x => ?_
    simp only [t, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨mem_of_isEulerCircuit heul (hQconn x hx), hx⟩⟩
  refine ⟨t, ht_perm, ?_⟩
  cases ht_eq : t with
  | nil =>
    rw [List.map_nil, tourCostPoints_nil]
    exact List.sum_nonneg fun r hr => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
  | cons q qs =>
    have hw_ne : w ≠ [] := by
      intro hnil
      have := heul.head; simp [w, hnil] at this
    cases hw_eq : w with
    | nil => exact absurd hw_eq hw_ne
    | cons a as =>
      have ha : a = u := by
        have hhd := heul.head
        change w.head? = some u at hhd
        rw [hw_eq] at hhd
        simpa using hhd
      subst a
      cases as with
      | nil =>
        have hsub' : (q :: qs).Sublist [u] := ht_eq ▸ hw_eq ▸ ht_sub_w
        have hlen : qs.length + 1 ≤ 1 := by simpa using hsub'.length_le
        have hq_eq : q = u := by
          have := hsub'.subset List.mem_cons_self; simpa using this
        have hqs_nil : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hq_eq; subst hqs_nil
        simp only [List.map_singleton, tourCostPoints_singleton, dist_self, mul_zero]
        exact List.sum_nonneg fun r hr => by
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
      | cons b bs =>
        have hlast_ne : b :: bs ≠ [] := List.cons_ne_nil b bs
        have hlast_eq : (b :: bs).getLast hlast_ne = u := by
          have hgl := heul.getLast
          change w.getLast? = some u at hgl
          rw [hw_eq, List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast hlast_ne] at hgl
          exact Option.some.inj hgl
        let mid := (b :: bs).dropLast
        have hw_split : w = (u :: mid) ++ [u] := by
          rw [hw_eq, ← hlast_eq]
          simp [mid, List.dropLast_append_getLast hlast_ne]
        have hwalk_eq :
            walkCostPoints (pos u) (mid.map pos) (pos u) =
              (H.map fun e => dist (pos e.1) (pos e.2)).sum := by
          rw [← hcost_w, hw_split, sum_consecutivePairs_eq_walkCostPoints pos u u mid]
        have hsub_full : (q :: qs).Sublist (u :: mid ++ [u]) := by
          simpa [ht_eq, hw_split] using ht_sub_w
        have hwalk_ext :
            walkCostPoints (pos u) ((u :: mid ++ [u]).map pos) (pos u) =
              walkCostPoints (pos u) (mid.map pos) (pos u) := by
          have hcons : (u :: mid ++ [u]).map pos = pos u :: (mid.map pos ++ pos u :: []) := by
            simp
          rw [hcons, walkCostPoints_cons, dist_self, zero_add, walkCostPoints_append,
            walkCostPoints_nil, dist_self, add_zero]
        rw [List.map_cons, tourCostPoints_cons, ← hwalk_eq, ← hwalk_ext]
        exact walkCostPoints_sublist_le (hsub_full.map pos) (pos u) (pos u)

/-- Closed-cycle version of `eulerian_shortcut_tourCost_le` for TSP tours on `Q` without a depot. -/
theorem eulerian_shortcut_cycleCost_le {α : Type*} [DecidableEq α]
    (pos : α → Plane) (H : List (α × α)) (u : α)
    (heven : ∀ x, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u)
    (Q : List α) (hQnd : Q.Nodup)
    (hQconn : ∀ q ∈ Q, Relation.EqvGen (fun a b => (a, b) ∈ H) q u) :
    ∃ t : List α, t.Perm Q ∧
      cycleCostPoints (t.map pos) ≤ (H.map fun e => dist (pos e.1) (pos e.2)).sum := by
  obtain ⟨t, hperm, hcost⟩ :=
    eulerian_shortcut_tourCost_le pos H u heven hconn Q hQnd hQconn
  refine ⟨t, hperm, ?_⟩
  cases t with
  | nil =>
    rw [List.map_nil]
    have h0 : cycleCostPoints [] = 0 := by simp [cycleCostPoints]
    rw [h0]
    exact List.sum_nonneg fun r hr => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr; exact dist_nonneg
  | cons q qs =>
    have hle : cycleCostPoints ((q :: qs).map pos) ≤
        tourCostPoints (pos u) ((q :: qs).map pos) := by
      rw [List.map_cons, cycleCostPoints_cons_eq, tourCostPoints_cons, walkCostPoints_cons]
      have hstep : ∀ (a : Plane) (l : List Plane) (b : Plane),
          walkCostPoints a l a ≤ dist b a + walkCostPoints a l b := by
        intro a l b
        cases l with
        | nil =>
          simp only [walkCostPoints_nil, dist_self]
          linarith [dist_nonneg (x := b) (y := a), dist_nonneg (x := a) (y := b)]
        | cons x xs =>
          have htri : ∀ (y : Plane) (ys : List Plane),
              walkCostPoints y ys a ≤ walkCostPoints y ys b + dist b a := by
            intro y ys
            induction ys generalizing y with
            | nil =>
              simp only [walkCostPoints_nil]
              exact dist_triangle y b a
            | cons z zs ih2 =>
              simp only [walkCostPoints_cons]
              linarith [ih2 z]
          simp only [walkCostPoints_cons]
          linarith [htri x xs]
      exact hstep (pos q) (qs.map pos) (pos u)
    exact hle.trans hcost

/-- **Karp's Boundary Patching Lemma** (Karp 1977; used in `lem:W`, `main.tex:512`, and
`lem:bounded-distance`):
Given a `1`-Lipschitz closed boundary curve `γ : ℝ → Plane` of length `L ≥ 0` (`γ 0 = γ L`,
`∀ s t ∈ [0, L], dist (γ s) (γ t) ≤ |s - t|`), a finite collection of polygonal paths
`P_1, ..., P_m` whose endpoints lie on `γ '' [0, L]`, and a nodup list of target points `Q`
contained in the vertices of the paths, there exists a permutation `tour` of `Q` with
`cycleCostPoints tour ≤ (∑ len(P_i)) + (3 / 2) * L`. -/
theorem karp_patching_of_boundary_param {L : ℝ} (hL : 0 ≤ L) (γ : ℝ → Plane)
    (hγ_closed : γ 0 = γ L)
    (hγ_lip : ∀ s t : ℝ, 0 ≤ s → s ≤ L → 0 ≤ t → t ≤ L → dist (γ s) (γ t) ≤ |s - t|)
    (paths : List (ℝ × List Plane × ℝ))
    (hpaths_param : ∀ p ∈ paths, 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ L)
    (Q : List Plane) (hQnd : Q.Nodup)
    (hQcov : ∀ q ∈ Q, ∃ p ∈ paths, q ∈ p.2.1) :
    ∃ tour : List Plane, tour.Perm Q ∧
      cycleCostPoints tour ≤
        (paths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum + (3 / 2) * L := by
  classical
  cases hpaths_eq : paths with
  | nil =>
    have hQnil : Q = [] := by
      cases hQ : Q with
      | nil => rfl
      | cons q qs =>
        obtain ⟨p, hp, _⟩ := hQcov q (hQ ▸ List.mem_cons_self)
        simp [hpaths_eq] at hp
    subst hQnil
    exact ⟨[], List.Perm.nil, by simp [cycleCostPoints]; linarith⟩
  | cons p0 ps =>
    let allParams : List ℝ := paths.flatMap fun p => [p.1, p.2.2]
    have hall_len : allParams.length = 2 * paths.length := by
      simp only [allParams]
      clear hpaths_eq hpaths_param hQcov
      induction paths with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    let sorted : List ℝ := allParams.mergeSort (· ≤ ·)
    have hsorted_perm : sorted.Perm allParams := List.mergeSort_perm allParams (· ≤ ·)
    have hsorted_pw : sorted.Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
        (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b => by rcases le_total a b with h | h <;> simp [h])
        allParams).imp (fun h => of_decide_eq_true h)
    have hsorted_len : sorted.length = allParams.length := hsorted_perm.length_eq
    have hsorted_even : sorted.length % 2 = 0 := by omega
    have hsorted_pos : 2 ≤ sorted.length := by
      have : 1 ≤ paths.length := by simp [hpaths_eq]
      omega
    have hsorted_rng : ∀ t ∈ sorted, 0 ≤ t ∧ t ≤ L := by
      intro t ht
      have ht' := hsorted_perm.subset ht
      simp only [allParams, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht'
      obtain ⟨p, hp, rfl | rfl⟩ := ht'
      · exact ⟨(hpaths_param p hp).1, (hpaths_param p hp).2.1⟩
      · exact ⟨(hpaths_param p hp).2.2.1, (hpaths_param p hp).2.2.2⟩
    let k := sorted.length
    have hk_pos : 0 < k := by omega
    let cycEdge (i : ℕ) : Plane × Plane :=
      (γ (sorted.getD i 0), γ (sorted.getD ((i + 1) % k) 0))
    let H_cyc : List (Plane × Plane) := (List.range k).map cycEdge
    let H_even : List (Plane × Plane) := (List.range (k / 2)).map fun j => cycEdge (2 * j)
    let H_odd : List (Plane × Plane) := (List.range (k / 2)).map fun j => cycEdge (2 * j + 1)
    have hcyc_cost : (H_cyc.map fun e => dist e.1 e.2).sum ≤ L := by
      have hsplit_cyc :
          (H_cyc.map fun e => dist e.1 e.2).sum =
            (sorted.consecutivePairs.map fun e => dist (γ e.1) (γ e.2)).sum +
              dist (γ (sorted[k - 1]'(by omega))) (γ (sorted[0]'(by omega))) := by
        have hrk : List.range k = List.range (k - 1) ++ [k - 1] := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, List.range_succ]
        rw [show H_cyc = (List.range k).map cycEdge from rfl, hrk, List.map_append,
          List.map_append, List.sum_append, List.map_singleton, List.map_singleton,
          List.sum_singleton]
        congr 1
        · have hcp_eq : sorted.consecutivePairs =
              (List.range (k - 1)).map fun i => (sorted.getD i 0, sorted.getD (i + 1) 0) := by
            apply List.ext_getElem
            · have hlen_cp : ∀ l : List ℝ, l.consecutivePairs.length = l.length - 1 := by
                intro l; simp [List.consecutivePairs]
              simp [hlen_cp, k]
            · intro i h1 h2
              have hcp_get : ∀ (l : List ℝ) (j : ℕ) (hj : j < l.consecutivePairs.length),
                  l.consecutivePairs[j]'hj = (l.getD j 0, l.getD (j + 1) 0) := by
                intro l
                induction l with
                | nil => intro j hj; simp [List.consecutivePairs] at hj
                | cons a as ihl =>
                  cases as with
                  | nil => intro j hj; simp [List.consecutivePairs] at hj
                  | cons b bs =>
                    intro j hj
                    cases j with
                    | zero => rfl
                    | succ j =>
                      change (b :: bs).consecutivePairs[j]'(by
                        simpa [List.consecutivePairs] using hj) = _
                      rw [ihl]; rfl
              rw [hcp_get sorted i h1]; simp
          rw [hcp_eq, List.map_map, List.map_map]
          congr 1
          refine List.map_congr_left fun i hi => ?_
          have hilt : i + 1 < k := by simp at hi; omega
          simp [cycEdge, Nat.mod_eq_of_lt hilt]
        · have hmod : (k - 1 + 1) % k = 0 := by
            have : k - 1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          simp only [cycEdge, hmod]
          rw [getD_eq_get sorted 0 (by omega : k - 1 < k), getD_eq_get sorted 0 hk_pos]
      rw [hsplit_cyc]
      have hlin : (sorted.consecutivePairs.map fun e => dist (γ e.1) (γ e.2)).sum ≤
          (sorted.consecutivePairs.map fun e => e.2 - e.1).sum := by
        refine List.sum_le_sum fun e he => ?_
        have h1 := hsorted_rng e.1 (mem_of_mem_consecutivePairs he).1
        have h2 := hsorted_rng e.2 (mem_of_mem_consecutivePairs he).2
        have hle := consecutivePairs_le_of_pairwise hsorted_pw e he
        calc
          dist (γ e.1) (γ e.2) ≤ |e.1 - e.2| := hγ_lip e.1 e.2 h1.1 h1.2 h2.1 h2.2
          _ = e.2 - e.1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have htel : (sorted.consecutivePairs.map fun e => e.2 - e.1).sum =
          sorted[k - 1]'(by omega) - sorted[0]'(by omega) := by
        refine sum_consecutivePairs_sub sorted (sorted[0]'(by omega))
          (sorted[k - 1]'(by omega)) ?_ ?_
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk_pos]
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have hwrap : dist (γ (sorted[k - 1]'(by omega))) (γ (sorted[0]'(by omega))) ≤
          (L - sorted[k - 1]'(by omega)) + sorted[0]'(by omega) := by
        have h0 := hsorted_rng (sorted[0]'(by omega)) (List.getElem_mem _)
        have h1 := hsorted_rng (sorted[k - 1]'(by omega)) (List.getElem_mem _)
        have hd1 : dist (γ (sorted[k - 1]'(by omega))) (γ L) ≤ L - sorted[k - 1]'(by omega) := by
          calc
            dist (γ (sorted[k - 1]'(by omega))) (γ L) ≤ |sorted[k - 1]'(by omega) - L| :=
              hγ_lip _ L h1.1 h1.2 hL le_rfl
            _ = L - sorted[k - 1]'(by omega) := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have hd2 : dist (γ 0) (γ (sorted[0]'(by omega))) ≤ sorted[0]'(by omega) := by
          calc
            dist (γ 0) (γ (sorted[0]'(by omega))) ≤ |(0 : ℝ) - sorted[0]'(by omega)| :=
              hγ_lip 0 _ le_rfl hL h0.1 h0.2
            _ = sorted[0]'(by omega) := by rw [zero_sub, abs_neg, abs_of_nonneg h0.1]
        have htri := dist_triangle (γ (sorted[k - 1]'(by omega))) (γ L) (γ (sorted[0]'(by omega)))
        have hd2' : dist (γ L) (γ (sorted[0]'(by omega))) ≤ sorted[0]'(by omega) := by
          rwa [← hγ_closed]
        linarith [htri, hd1, hd2']
      linarith [hlin, htel, hwrap]
    have hsplit_eo :
        (H_even.map fun e => dist e.1 e.2).sum + (H_odd.map fun e => dist e.1 e.2).sum =
          (H_cyc.map fun e => dist e.1 e.2).sum := by
      have hperm_eo : (H_even ++ H_odd).Perm H_cyc := by
        have hrange_eo :
            ((List.range (k / 2)).map (2 * ·) ++
              (List.range (k / 2)).map fun j => 2 * j + 1).Perm (List.range k) := by
          have hk2 : k = 2 * (k / 2) := by omega
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
          · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.nodup_range.map fun a b h => by omega
            · exact List.nodup_range.map fun a b h => by omega
            · intro a ha b hb heq; subst heq
              simp only [List.mem_map, List.mem_range] at ha hb
              obtain ⟨i, _, rfl⟩ := ha
              obtain ⟨j, _, hEq⟩ := hb
              omega
          · intro x
            simp only [List.mem_append, List.mem_map, List.mem_range]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
            · intro hx
              by_cases hpar : x % 2 = 0
              · exact Or.inl ⟨x / 2, by omega, by omega⟩
              · exact Or.inr ⟨x / 2, by omega, by omega⟩
        simpa [H_even, H_odd, H_cyc, List.map_append, List.map_map, Function.comp_def] using
          hrange_eo.map cycEdge
      rw [← List.sum_append, ← List.map_append]
      exact (hperm_eo.map fun e => dist e.1 e.2).sum_eq
    let H_match : List (Plane × Plane) :=
      if (H_even.map fun e => dist e.1 e.2).sum ≤ (H_odd.map fun e => dist e.1 e.2).sum
      then H_even else H_odd
    have hmatch_cost : (H_match.map fun e => dist e.1 e.2).sum ≤ L / 2 := by
      unfold H_match
      split_ifs with hle <;> linarith
    let pathEdges (p : ℝ × List Plane × ℝ) : List (Plane × Plane) :=
      (γ p.1 :: p.2.1 ++ [γ p.2.2]).consecutivePairs
    let H_paths : List (Plane × Plane) := paths.flatMap pathEdges
    have hpaths_cost :
        (H_paths.map fun e => dist e.1 e.2).sum =
          (paths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum :=
      sum_flatMap_pathEdges_eq γ paths
    let H : List (Plane × Plane) := H_paths ++ H_cyc ++ H_match
    let u₀ : Plane := γ (sorted[0]'(by omega))
    have hdeg_split : ∀ (L : List (Plane × Plane)) (x : Plane),
        degree L x = (L.map Prod.fst).count x + (L.map Prod.snd).count x := by
      intro L x
      induction L with
      | nil => simp [degree_nil]
      | cons e es ih =>
        rw [degree_cons, ih]
        simp only [ends, List.map_cons, List.count_cons, beq_iff_eq]
        by_cases h1 : x = e.1 <;> by_cases h2 : x = e.2 <;>
          simp [h1, h2, eq_comm] <;> omega
    have hrange_sorted : ((List.range k).map fun j => γ (sorted.getD j 0)) = sorted.map γ := by
      apply List.ext_getElem
      · simp [k]
      · intro i h1 h2
        simp only [List.length_map] at h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getD_eq_get sorted 0 h2]
    have hdeg_cyc : ∀ x : Plane, degree H_cyc x = 2 * (sorted.map γ).count x := by
      intro x
      rw [hdeg_split]
      have hfst : H_cyc.map Prod.fst = sorted.map γ := by
        rw [← hrange_sorted]; simp [H_cyc, cycEdge, List.map_map, Function.comp_def]
      have hsnd_perm : (H_cyc.map Prod.snd).Perm (sorted.map γ) := by
        have hrot : (H_cyc.map Prod.snd) =
            ((List.range k).map fun i => (i + 1) % k).map fun j => γ (sorted.getD j 0) := by
          simp [H_cyc, cycEdge, List.map_map, Function.comp_def]
        have hperm_idx : ((List.range k).map fun i => (i + 1) % k).Perm (List.range k) := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
          · rw [List.nodup_map_iff_inj_on List.nodup_range]
            intro a ha b hb heq
            simp only [List.mem_range] at ha hb
            by_cases ha1 : a + 1 < k <;> by_cases hb1 : b + 1 < k
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
            · have hb' : b + 1 = k := by omega
              rw [Nat.mod_eq_of_lt ha1, hb', Nat.mod_self] at heq; omega
            · have ha' : a + 1 = k := by omega
              rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
            · omega
          · intro j
            simp only [List.mem_map, List.mem_range]
            constructor
            · rintro ⟨i, _, rfl⟩; exact Nat.mod_lt _ hk_pos
            · intro hj
              by_cases hj0 : j = 0
              · exact ⟨k - 1, by omega, by
                  have : k - 1 + 1 = k := by omega
                  rw [this, Nat.mod_self, hj0]⟩
              · exact ⟨j - 1, by omega, by
                  have : j - 1 + 1 = j := by omega
                  rw [this, Nat.mod_eq_of_lt hj]⟩
        rw [hrot, ← hrange_sorted]
        exact hperm_idx.map fun j => γ (sorted.getD j 0)
      rw [hfst, hsnd_perm.count_eq]; omega
    have hdeg_match : ∀ x : Plane, degree H_match x = (sorted.map γ).count x := by
      intro x
      have hk2 : k = 2 * (k / 2) := by omega
      have hdeg_even : degree H_even x = (sorted.map γ).count x := by
        rw [hdeg_split, ← List.count_append]
        have hperm_idx :
            ((List.range (k / 2)).map (2 * ·) ++
              (List.range (k / 2)).map fun j => (2 * j + 1) % k).Perm (List.range k) := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
          · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.nodup_range.map fun a b h => by omega
            · rw [List.nodup_map_iff_inj_on List.nodup_range]
              intro a ha b hb heq
              simp only [List.mem_range] at ha hb
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
              omega
            · intro a ha b hb heq; subst heq
              simp only [List.mem_map, List.mem_range] at ha hb
              obtain ⟨i, hi, rfl⟩ := ha
              obtain ⟨j, hj, hEq⟩ := hb
              rw [Nat.mod_eq_of_lt (by omega)] at hEq; omega
          · intro i
            simp only [List.mem_append, List.mem_map, List.mem_range]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
              · omega
              · exact Nat.mod_lt _ hk_pos
            · intro hi
              by_cases hp : i % 2 = 0
              · exact Or.inl ⟨i / 2, by omega, by omega⟩
              · exact Or.inr ⟨i / 2, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
        have hmap : (H_even.map Prod.fst ++ H_even.map Prod.snd) =
            ((List.range (k / 2)).map (2 * ·) ++
              (List.range (k / 2)).map fun j => (2 * j + 1) % k).map
                fun j => γ (sorted.getD j 0) := by
          simp [H_even, cycEdge, List.map_append, List.map_map, Function.comp_def]
        rw [hmap, (hperm_idx.map fun j => γ (sorted.getD j 0)).count_eq, hrange_sorted]
      have hdeg_odd : degree H_odd x = (sorted.map γ).count x := by
        rw [hdeg_split, ← List.count_append]
        have hperm_idx :
            ((List.range (k / 2)).map (fun j => 2 * j + 1) ++
              (List.range (k / 2)).map fun j => (2 * j + 1 + 1) % k).Perm (List.range k) := by
          refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
          · refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
            · exact List.nodup_range.map fun a b h => by omega
            · rw [List.nodup_map_iff_inj_on List.nodup_range]
              intro a ha b hb heq
              simp only [List.mem_range] at ha hb
              by_cases ha1 : 2 * a + 2 < k <;> by_cases hb1 : 2 * b + 2 < k
              · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq; omega
              · have hb' : 2 * b + 2 = k := by omega
                rw [Nat.mod_eq_of_lt ha1, hb', Nat.mod_self] at heq; omega
              · have ha' : 2 * a + 2 = k := by omega
                rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq; omega
              · omega
            · intro a ha b hb heq; subst heq
              simp only [List.mem_map, List.mem_range] at ha hb
              obtain ⟨i, hi, rfl⟩ := ha
              obtain ⟨j, hj, hEq⟩ := hb
              by_cases hj1 : 2 * j + 2 < k
              · rw [Nat.mod_eq_of_lt hj1] at hEq; omega
              · have hj' : 2 * j + 2 = k := by omega
                rw [hj', Nat.mod_self] at hEq; omega
          · intro i
            simp only [List.mem_append, List.mem_map, List.mem_range]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
              · omega
              · exact Nat.mod_lt _ hk_pos
            · intro hi
              by_cases hp : i % 2 = 1
              · exact Or.inl ⟨i / 2, by omega, by omega⟩
              · by_cases hi0 : i = 0
                · exact Or.inr ⟨k / 2 - 1, by omega, by
                    have : 2 * (k / 2 - 1) + 1 + 1 = k := by omega
                    rw [this, Nat.mod_self, hi0]⟩
                · exact Or.inr ⟨i / 2 - 1, by omega, by
                    have : 2 * (i / 2 - 1) + 1 + 1 = i := by omega
                    rw [this, Nat.mod_eq_of_lt hi]⟩
        have hmap : (H_odd.map Prod.fst ++ H_odd.map Prod.snd) =
            ((List.range (k / 2)).map (fun j => 2 * j + 1) ++
              (List.range (k / 2)).map fun j => (2 * j + 1 + 1) % k).map
                fun j => γ (sorted.getD j 0) := by
          simp [H_odd, cycEdge, List.map_append, List.map_map, Function.comp_def]
        rw [hmap, (hperm_idx.map fun j => γ (sorted.getD j 0)).count_eq, hrange_sorted]
      unfold H_match
      split_ifs
      · exact hdeg_even
      · exact hdeg_odd
    have hdeg_paths : ∀ x : Plane,
        Even (degree H_paths x + (sorted.map γ).count x) := by
      intro x
      have hcount_eq : (sorted.map γ).count x = (allParams.map γ).count x :=
        (hsorted_perm.map γ).count_eq x
      rw [hcount_eq]
      exact even_degree_flatMap_pathEdges γ paths x
    have heven_H : ∀ x : Plane, Even (degree H x) := by
      intro x
      simp only [H, degree_append, hdeg_cyc x, hdeg_match x]
      obtain ⟨a, ha⟩ := hdeg_paths x
      exact ⟨a + (sorted.map γ).count x, by omega⟩
    have hcyc_conn : ∀ i : ℕ, (hi : i < k) →
        Relation.EqvGen (fun a b => (a, b) ∈ H) (γ (sorted[i]'hi)) u₀ := by
      intro i
      induction i with
      | zero => intro _; exact Relation.EqvGen.refl u₀
      | succ i ih =>
        intro hi
        have hedge : (γ (sorted[i]'(by omega)), γ (sorted[i + 1]'hi)) ∈ H := by
          have hmem : cycEdge i ∈ H_cyc :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
          have heq : cycEdge i = (γ (sorted[i]'(by omega)), γ (sorted[i + 1]'hi)) := by
            simp only [cycEdge, Nat.mod_eq_of_lt hi]
            rw [getD_eq_get sorted 0 (by omega : i < k), getD_eq_get sorted 0 hi]
          rw [← heq]
          exact List.mem_append_left H_match (List.mem_append_right H_paths hmem)
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge)) (ih (by omega))
    have hparam_conn : ∀ t ∈ sorted, Relation.EqvGen (fun a b => (a, b) ∈ H) (γ t) u₀ := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact hcyc_conn i hi
    have hpath_vert_conn : ∀ p ∈ paths, ∀ x ∈ γ p.1 :: (p.2.1 ++ [γ p.2.2]),
        Relation.EqvGen (fun a b => (a, b) ∈ H) x u₀ := by
      intro p hp x hx
      have hstart : Relation.EqvGen (fun a b => (a, b) ∈ H) (γ p.1) u₀ := by
        refine hparam_conn p.1 (hsorted_perm.symm.subset ?_)
        simp only [allParams, List.mem_flatMap, List.mem_cons]
        exact ⟨p, hp, Or.inl rfl⟩
      have hwalk := eqvGen_of_mem_cons (r := fun a b => (a, b) ∈ H)
        (a := γ p.1) (l := p.2.1 ++ [γ p.2.2]) (fun e he => by
          refine Relation.EqvGen.rel _ _ ?_
          have hmem : e ∈ H_paths := List.mem_flatMap.mpr ⟨p, hp, he⟩
          exact List.mem_append_left H_match (List.mem_append_left H_cyc hmem))
        x hx
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hwalk) hstart
    have hconn_H : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u₀ := by
      intro e he
      simp only [H, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp h1
        exact hpath_vert_conn p hp e.1 (mem_of_mem_consecutivePairs hep).1
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
        have hilt : i < k := List.mem_range.mp hi
        dsimp only [cycEdge]
        rw [getD_eq_get sorted 0 hilt]
        exact hcyc_conn i hilt
      · have hmem_cyc : e ∈ H_cyc := by
          unfold H_match at h3
          split_ifs at h3
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h3
            have hjlt : 2 * j < k := by simp at hj; omega
            exact List.mem_map.mpr ⟨2 * j, List.mem_range.mpr hjlt, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h3
            have hjlt : 2 * j + 1 < k := by simp at hj; omega
            exact List.mem_map.mpr ⟨2 * j + 1, List.mem_range.mpr hjlt, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem_cyc
        have hilt : i < k := List.mem_range.mp hi
        dsimp only [cycEdge]
        rw [getD_eq_get sorted 0 hilt]
        exact hcyc_conn i hilt
    have hQconn : ∀ q ∈ Q, Relation.EqvGen (fun a b => (a, b) ∈ H) q u₀ := by
      intro q hq
      obtain ⟨p, hp, hqp⟩ := hQcov q hq
      exact hpath_vert_conn p hp q (List.mem_cons_of_mem _ (List.mem_append_left _ hqp))
    obtain ⟨tour, hperm, hcost⟩ :=
      eulerian_shortcut_cycleCost_le id H u₀ heven_H hconn_H Q hQnd hQconn
    refine ⟨tour, hperm, ?_⟩
    simp only [List.map_id, id_eq] at hcost
    have hH_sum :
        (H.map fun e => dist e.1 e.2).sum =
          (H_paths.map fun e => dist e.1 e.2).sum +
            (H_cyc.map fun e => dist e.1 e.2).sum +
            (H_match.map fun e => dist e.1 e.2).sum := by
      simp [H, List.map_append, List.sum_append, add_assoc]
    rw [← hpaths_eq]
    linarith [hcost, hH_sum, hpaths_cost, hcyc_cost, hmatch_cost]

end Papers.arxiv_2209_05520
