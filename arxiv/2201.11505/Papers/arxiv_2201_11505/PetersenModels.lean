module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2201_11505.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases

/-!
# Petersen Graph Models and Small Subgraph Properties

Combinatorial properties of `SimpleGraph.petersenGraph`, `petersenZero`, `petersenOne`, and
`petersenTwo`: pentagraph verification, $3$-vertex-connectivity of the Petersen graph, extended
distance bounds, linkage and odd-linkage characterizations, extension isomorphisms, and embedding
$\mathcal{P}^2$ from two short local jumps sharing a stem over a $5$-hole (`arXiv:2201.11505`,
Theorems `Petersen`, `P-0`, `P-1`, `P-2`, and `localjumps`).
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

section Helpers

variable {V : Type*}

private def isWalkList (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    V → List V → V → Bool
  | u, [], v => decide (u = v)
  | u, x :: xs, v => decide (G.Adj u x) && isWalkList G x xs v

private def walkOfTail (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    ∀ (u : V) (l : List V) (v : V), isWalkList G u l v = true → G.Walk u v
  | u, [], v, h =>
    have heq : u = v := of_decide_eq_true (by simpa [isWalkList] using h)
    heq ▸ .nil
  | u, x :: xs, v, h =>
    have h' : G.Adj u x ∧ isWalkList G x xs v = true := by simpa [isWalkList] using h
    .cons h'.1 (walkOfTail G x xs v h'.2)

private lemma walkOfTail_support (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (u : V) (l : List V) (v : V) (h : isWalkList G u l v = true) :
    (walkOfTail G u l v h).support = u :: l := by
  induction l generalizing u with
  | nil => rcases of_decide_eq_true (by simpa [isWalkList] using h) with rfl; rfl
  | cons x _ ih => simp only [walkOfTail, Walk.support_cons, ih x]

private lemma walkOfTail_length (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (u : V) (l : List V) (v : V) (h : isWalkList G u l v = true) :
    (walkOfTail G u l v h).length = l.length := by
  induction l generalizing u with
  | nil => rcases of_decide_eq_true (by simpa [isWalkList] using h) with rfl; rfl
  | cons x _ ih => simp only [walkOfTail, Walk.length_cons, List.length_cons, ih x]

private def nodupBool [DecidableEq V] : List V → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupBool xs

private lemma nodup_of_nodupBool [DecidableEq V] {l : List V} (h : nodupBool l = true) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def noChordsList (G : SimpleGraph V) [DecidableRel G.Adj] : V → List V → Bool
  | _, [] => true
  | u, a :: rest => rest.all (fun y ↦ !decide (G.Adj u y)) && noChordsList G a rest

private lemma isChordless_walkOfTail (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (u : V) (l : List V) (v : V)
    (hw : isWalkList G u l v = true) (hnc : noChordsList G u l = true) :
    (walkOfTail G u l v hw).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  induction l generalizing u with
  | nil =>
    rcases of_decide_eq_true (by simpa [isWalkList] using hw) with rfl
    intro a b ha hb hadj
    simp only [walkOfTail, Walk.support_nil, List.mem_singleton] at ha hb
    subst ha hb; exact absurd hadj (G.loopless.irrefl _)
  | cons x xs ih =>
    simp only [noChordsList, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hnc
    have hw' : G.Adj u x ∧ isWalkList G x xs v = true := by simpa [isWalkList] using hw
    intro a b ha hb hadj
    rw [walkOfTail_support] at ha hb
    simp only [walkOfTail, Walk.edges_cons, List.mem_cons]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd hadj (G.loopless.irrefl _)
    · rcases List.mem_cons.mp hb' with rfl | hb'' <;>
        [exact Or.inl rfl; exact absurd hadj (hnc.1 b hb'')]
    · rcases List.mem_cons.mp ha' with rfl | ha'' <;>
        [exact Or.inl Sym2.eq_swap; exact absurd hadj.symm (hnc.1 a ha'')]
    · exact Or.inr (ih x hw'.2 hnc.2 (by rwa [walkOfTail_support])
        (by rwa [walkOfTail_support]) hadj)

private def checkInducedTail (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (minLen : ℕ) (wantOdd : Bool) (u v : V) (tail : List V) : Bool :=
  isWalkList G u tail v && nodupBool (u :: tail) && noChordsList G u tail &&
    decide (minLen ≤ tail.length) && (tail.length % 2 == 1) == wantOdd

private lemma exists_isInducedPath_of_checkInducedTail (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] {minLen : ℕ} {wantOdd : Bool} {u v : V} {tail : List V}
    (h : checkInducedTail G minLen wantOdd u v tail = true) :
    ∃ p : G.Walk u v, IsInducedPath p ∧ minLen ≤ p.length ∧
      (if wantOdd then Odd p.length else Even p.length) := by
  simp only [checkInducedTail, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hw, hnd⟩, hnc⟩, hlen⟩, hpar⟩
  refine ⟨walkOfTail G u tail v hw, ?_, ?_, ?_⟩
  · rw [isInducedPath_iff]
    exact ⟨Walk.IsPath.mk' (by rw [walkOfTail_support]; exact nodup_of_nodupBool hnd),
      isChordless_walkOfTail G u tail v hw hnc⟩
  · rwa [walkOfTail_length]
  · rw [walkOfTail_length]
    cases wantOdd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : tail.length % 2 ≠ 1 := by simp_all
      exact Nat.even_iff.mpr (by omega)
    · simp only [↓reduceIte]; exact Nat.odd_iff.mpr (by simp_all)

private def findInducedPathAux (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (verts : List V) (minLen : ℕ) (wantOdd : Bool) (target : V) :
    ℕ → List V → V → ℕ → Option (List V)
  | fuel, revPath, curr, len =>
    if curr == target then
      if minLen ≤ len && ((len % 2 == 1) == wantOdd) then some revPath.reverse.tail else none
    else match fuel with
      | 0 => none
      | fuel + 1 => verts.findSome? fun nxt ↦
        if decide (G.Adj curr nxt) && !revPath.contains nxt &&
            revPath.tail.all (fun w ↦ !decide (G.Adj nxt w)) then
          findInducedPathAux G verts minLen wantOdd target fuel (nxt :: revPath) nxt (len + 1)
        else none

private def hasInducedTail (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (verts : List V) (minLen : ℕ) (wantOdd : Bool) (u v : V) : Bool :=
  match findInducedPathAux G verts minLen wantOdd v 8 [u] u 0 with
  | some l => checkInducedTail G minLen wantOdd u v l
  | none => false

private lemma exists_isInducedPath_of_hasInducedTail (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (verts : List V) {minLen : ℕ} {wantOdd : Bool} {u v : V}
    (h : hasInducedTail G verts minLen wantOdd u v = true) :
    ∃ p : G.Walk u v, IsInducedPath p ∧ minLen ≤ p.length ∧
      (if wantOdd then Odd p.length else Even p.length) := by
  unfold hasInducedTail at h
  cases h1 : findInducedPathAux G verts minLen wantOdd v 8 [u] u 0 with
  | none => simp [h1] at h
  | some l => simp only [h1] at h; exact exists_isInducedPath_of_checkInducedTail G h

private lemma isLinked_of_hasInducedTails (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (verts : List V) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (he : hasInducedTail G verts 3 false u v = true)
    (ho : hasInducedTail G verts 3 true u v = true) : IsLinked G u v := by
  obtain ⟨p1, hp1, hl1, he1⟩ := exists_isInducedPath_of_hasInducedTail G verts he
  obtain ⟨p2, hp2, hl2, ho2⟩ := exists_isInducedPath_of_hasInducedTail G verts ho
  rw [isLinked_iff]
  exact ⟨hne, hnadj, p1, p2, hp1, hp2, hl1, hl2, by simpa using he1, by simpa using ho2⟩

private lemma isInducedCycle_deg_two_finset [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {c : G.Walk u u} (hc : IsInducedCycle c) :
    c.support.tail.toFinset.card = c.length ∧
      ∀ x ∈ c.support.tail.toFinset,
        (c.support.tail.toFinset.filter (G.Adj x)).card = 2 := by
  rw [isInducedCycle_iff] at hc
  let S := c.support.tail.toFinset
  have hcard : S.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.1.support_nodup, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel]
  refine ⟨hcard, fun x hx ↦ ?_⟩
  have hmem_iff : ∀ y, y ∈ S ↔ y ∈ c.support := fun y ↦ by
    simp only [S, List.mem_toFinset]
    refine ⟨List.mem_of_mem_tail, fun hy ↦ ?_⟩
    rcases List.eq_or_mem_of_mem_cons (c.head_support ▸ List.cons_head_tail c.support_ne_nil ▸ hy)
      with rfl | hy'
    · exact c.end_mem_tail_support hc.1.not_nil
    · exact hy'
  have hx_s : x ∈ c.support := (hmem_iff x).mp hx
  let c' := c.rotate x hx_s
  have hc'_cyc : c'.IsCycle := hc.1.rotate hx_s
  have hc'_ch : c'.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    rw [c.mem_support_rotate_iff x hx_s] at ha hb
    rw [(c.rotate_edges x hx_s).mem_iff]
    exact hc.2.mem_edges ha hb hadj
  have hfilter : S.filter (G.Adj x) = {c'.snd, c'.penultimate} := by
    ext y; simp only [Finset.mem_filter, hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hy, hadj⟩ ↦ Walk.IsPath.eq_snd_or_eq_penultimate_of_end_mem_edges
      hc'_cyc.isPath_tail (hc'_ch.mem_edges (Walk.start_mem_support c')
        ((c.mem_support_rotate_iff x hx_s).mpr hy) hadj), ?_⟩
    rintro (rfl | rfl)
    · exact ⟨(c.mem_support_rotate_iff x hx_s).mp
        (List.mem_of_mem_tail (Walk.snd_mem_tail_support hc'_cyc.not_nil)),
        Walk.adj_snd hc'_cyc.not_nil⟩
    · exact ⟨(c.mem_support_rotate_iff x hx_s).mp
        (List.dropLast_subset _ (Walk.penultimate_mem_dropLast_support hc'_cyc.not_nil)),
        (Walk.adj_penultimate hc'_cyc.not_nil).symm⟩
  rw [hfilter, Finset.card_pair hc'_cyc.snd_ne_penultimate]

private def noTri (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 10).all fun u ↦ (List.finRange 10).all fun v ↦
    !decide (G.Adj u v) ||
      (List.finRange 10).countP (fun w ↦ decide (G.Adj u w) && decide (G.Adj v w)) == 0

private def atMostOneCN (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 10).all fun u ↦ (List.finRange 10).all fun v ↦
    u == v || decide (G.Adj u v) ||
      (List.finRange 10).countP (fun w ↦ decide (G.Adj u w) && decide (G.Adj v w)) ≤ 1

private def noInd7 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 10).all fun a ↦ (List.finRange 10).all fun b ↦ (List.finRange 10).all fun d ↦
    !(a != b && a != d && b != d) || (List.finRange 10).any fun x ↦
      x != a && x != b && x != d &&
        ((List.finRange 10).countP
          (fun y ↦ y != a && y != b && y != d && decide (G.Adj x y)) != 2)

private def noInd9 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 10).all fun a ↦ (List.finRange 10).any fun x ↦
    x != a && ((List.finRange 10).countP (fun y ↦ y != a && decide (G.Adj x y)) != 2)

private lemma isPentagraph_of_fin10_checks (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (h3 : noTri G = true) (h4 : atMostOneCN G = true)
    (h7 : noInd7 G = true) (h9 : noInd9 G = true) : IsPentagraph G := by
  have h3' : ∀ u v w : Fin 10, G.Adj u v → ¬ (G.Adj u w ∧ G.Adj v w) := by
    simp only [noTri, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, List.countP_eq_zero,
      Bool.and_eq_true, decide_eq_true_eq, not_and] at h3
    intro u v w huv ⟨huw, hvw⟩
    exact (h3 u v).elim (fun hn ↦ hn huv) (fun hc ↦ hc w huw hvw)
  have h4' : ∀ u v : Fin 10, u ≠ v → ¬ G.Adj u v →
      (List.finRange 10).countP (fun w ↦ decide (G.Adj u w) && decide (G.Adj v w)) ≤ 1 := by
    simp only [atMostOneCN, List.all_eq_true, List.mem_finRange, forall_true_left,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
    intro u v hne hnadj
    rcases h4 u v with (rfl | hadj) | hle
    · exact absurd rfl hne
    · exact absurd hadj hnadj
    · exact hle
  have hgirth : ∀ ⦃u : Fin 10⦄ (c : G.Walk u u), c.IsCycle → 5 ≤ c.length := by
    intro u c hc
    have h3le := hc.three_le_length
    by_contra! hlt
    have h01 : G.Adj u (c.getVert 1) := by simpa using c.adj_getVert_succ (i := 0) (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (i := 1) (by omega)
    rcases (by omega : c.length = 3 ∨ c.length = 4) with hlen3 | hlen4
    · have h20 : G.Adj (c.getVert 2) u := by
        have h := c.adj_getVert_succ (i := 2) (by omega)
        rwa [show 2 + 1 = c.length from hlen3.symm, Walk.getVert_length] at h
      exact h3' u (c.getVert 1) (c.getVert 2) h01 ⟨h20.symm, h12⟩
    · have h23 : G.Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (i := 2) (by omega)
      have h30 : G.Adj (c.getVert 3) u := by
        have h := c.adj_getVert_succ (i := 3) (by omega)
        rwa [show 3 + 1 = c.length from hlen4.symm, Walk.getVert_length] at h
      have hne02 : u ≠ c.getVert 2 := fun heq ↦ by
        have := hc.getVert_injOn' (show (0 : ℕ) ≤ c.length - 1 by omega)
          (show (2 : ℕ) ≤ c.length - 1 by omega) (by simpa [Walk.getVert_zero] using heq)
        omega
      have hnadj02 : ¬ G.Adj u (c.getVert 2) := fun hadj ↦
        h3' u (c.getVert 2) (c.getVert 1) hadj ⟨h01, h12.symm⟩
      have hne13 : c.getVert 1 ≠ c.getVert 3 := fun heq ↦ by
        have := hc.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq; omega
      have hsub : {c.getVert 1, c.getVert 3} ⊆ ((List.finRange 10).filter
          (fun w ↦ decide (G.Adj u w) && decide (G.Adj (c.getVert 2) w))).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and] at hx ⊢
        rcases hx with rfl | rfl
        · exact ⟨h01, h12.symm⟩
        · exact ⟨h30.symm, h23⟩
      have hcnt2 : 2 ≤ (List.finRange 10).countP
          (fun w ↦ decide (G.Adj u w) && decide (G.Adj (c.getVert 2) w)) := by
        rw [List.countP_eq_length_filter]
        exact ((Finset.card_pair hne13) ▸ Finset.card_le_card hsub).trans
          (List.toFinset_card_le _)
      have := h4' u (c.getVert 2) hne02 hnadj02; omega
  rw [isPentagraph_iff]
  refine ⟨hgirth, fun u c hc hodd ↦ ?_⟩
  rw [isInducedCycle_iff] at hc
  have h5le : 5 ≤ c.length := hgirth c hc.1
  have hle10 : c.length ≤ 10 := by
    have hl := hc.1.support_nodup.length_le_card
    rwa [List.length_tail, Walk.length_support, Nat.add_sub_cancel, Fintype.card_fin] at hl
  rcases hodd with ⟨k, hk⟩
  rcases (by omega : c.length = 5 ∨ c.length = 7 ∨ c.length = 9) with h5 | h7eq | h9eq
  · exact h5
  · obtain ⟨hscard, hsdeg⟩ := isInducedCycle_deg_two_finset (isInducedCycle_iff.mpr hc)
    let S := c.support.tail.toFinset
    have hcomp : Sᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hscard, h7eq]
    rcases Finset.card_eq_three.mp hcomp with ⟨a, b, d, hab, had, hbd, hScomp⟩
    have hmemS : ∀ w, w ∈ S ↔ w ≠ a ∧ w ≠ b ∧ w ≠ d := fun w ↦ by
      rw [← Finset.notMem_compl, hScomp]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    simp only [noInd7, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_imp, bne_iff_ne, List.any_eq_true, Bool.and_eq_true,
      true_and] at h7
    obtain ⟨x, ⟨⟨hxa, hxb⟩, hxd⟩, hcnt⟩ :=
      (h7 a b d).resolve_left (fun h ↦ by simp [hab, had, hbd] at h)
    have hcnt_eq : (List.finRange 10).countP
        (fun y ↦ y != a && y != b && y != d && decide (G.Adj x y)) = (S.filter (G.Adj x)).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
      congr 1; ext y
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
        bne_iff_ne, decide_eq_true_eq, true_and, Finset.mem_filter, hmemS]; tauto
    exact absurd (hcnt_eq.symm ▸ hsdeg x ((hmemS x).mpr ⟨hxa, hxb, hxd⟩)) (by simpa using hcnt)
  · obtain ⟨hscard, hsdeg⟩ := isInducedCycle_deg_two_finset (isInducedCycle_iff.mpr hc)
    let S := c.support.tail.toFinset
    have hcomp : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hscard, h9eq]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcomp
    have hmemS : ∀ w, w ∈ S ↔ w ≠ a := fun w ↦ by
      rw [← Finset.notMem_compl, ha, Finset.mem_singleton]
    simp only [noInd9, List.all_eq_true, List.mem_finRange, forall_true_left, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, true_and] at h9
    obtain ⟨x, hxa, hcnt⟩ := h9 a
    have hcnt_eq : (List.finRange 10).countP (fun y ↦ y != a && decide (G.Adj x y)) =
        (S.filter (G.Adj x)).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)]
      congr 1; ext y
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
        bne_iff_ne, decide_eq_true_eq, true_and, Finset.mem_filter, hmemS]
    exact absurd (hcnt_eq.symm ▸ hsdeg x ((hmemS x).mpr hxa)) (by simpa using hcnt)

private def reachStep (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (a b : Fin 10) (reached : List (Fin 10)) : List (Fin 10) :=
  (List.finRange 10).filter fun v ↦
    v != a && v != b && (reached.contains v || reached.any fun u ↦ decide (G.Adj u v))

private def reachFlood (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (a b : Fin 10) : ℕ → List (Fin 10) → List (Fin 10)
  | 0, r => r
  | k + 1, r => reachFlood G a b k (reachStep G a b r)

private def seed10 (a b : Fin 10) : Fin 10 :=
  if a != 0 && b != 0 then 0 else if a != 1 && b != 1 then 1 else 2

private def isConnectedAvoiding10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (a b : Fin 10) : Bool :=
  let reached := reachFlood G a b 8 [seed10 a b]
  (List.finRange 10).all fun v ↦ v == a || v == b || reached.contains v

private lemma preconnected_avoiding_of_isConnectedAvoiding10 (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] {a b : Fin 10} (h : isConnectedAvoiding10 G a b = true) :
    (G.induce ({a, b} : Set (Fin 10))ᶜ).Preconnected := by
  dsimp only [isConnectedAvoiding10] at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq, forall_true_left] at h
  set r := seed10 a b
  have hne : r ≠ a ∧ r ≠ b := by dsimp [r, seed10]; split_ifs <;> simp_all <;> omega
  have hr : r ∈ ({a, b} : Set (Fin 10))ᶜ := by simp [hne.1, hne.2]
  let H := G.induce ({a, b} : Set (Fin 10))ᶜ
  have hstep : ∀ (L : List (Fin 10)),
      (∀ x ∈ L, ∃ hx : x ∈ ({a, b} : Set (Fin 10))ᶜ, H.Reachable ⟨r, hr⟩ ⟨x, hx⟩) →
      ∀ x ∈ reachStep G a b L,
        ∃ hx : x ∈ ({a, b} : Set (Fin 10))ᶜ, H.Reachable ⟨r, hr⟩ ⟨x, hx⟩ := by
    intro L hL x hx
    simp only [reachStep, List.mem_filter, List.mem_finRange, Bool.and_eq_true, bne_iff_ne,
      Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true, decide_eq_true_eq,
      true_and] at hx
    rcases hx with ⟨⟨hxa, hxb⟩, hxL | ⟨u, huL, hadj⟩⟩
    · exact hL x hxL
    · exact ⟨by simp [hxa, hxb], (hL u huL).2.trans (SimpleGraph.Adj.reachable hadj)⟩
  have hflood : ∀ (k : ℕ) (L : List (Fin 10)),
      (∀ x ∈ L, ∃ hx : x ∈ ({a, b} : Set (Fin 10))ᶜ, H.Reachable ⟨r, hr⟩ ⟨x, hx⟩) →
      ∀ x ∈ reachFlood G a b k L,
        ∃ hx : x ∈ ({a, b} : Set (Fin 10))ᶜ, H.Reachable ⟨r, hr⟩ ⟨x, hx⟩ := by
    intro k; induction k with
    | zero => exact fun L hL ↦ hL
    | succ k ih => exact fun L hL ↦ ih _ (hstep L hL)
  have hreach := hflood 8 [r] fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx; exact ⟨hr, SimpleGraph.Reachable.refl _⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hmem : ∀ {w : Fin 10}, w ∈ ({a, b} : Set (Fin 10))ᶜ → w ∈ reachFlood G a b 8 [r] := by
    intro w hw; rcases h w with (rfl | rfl) | hm
    · exact absurd (Set.mem_insert w _) hw
    · exact absurd (Set.mem_insert_of_mem _ rfl) hw
    · exact hm
  exact (hreach u (hmem hu)).2.symm.trans (hreach v (hmem hv)).2

private lemma not_adj_of_common_neighbor_of_pentagraph {V : Type*} {G : SimpleGraph V}
    (hG : IsPentagraph G) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) : ¬ G.Adj y z := by
  intro hyz
  have hcl : G.IsClique ({x, y, z} : Set V) := by
    intro a ha b hb hab
    have ha' : a = x ∨ a = y ∨ a = z := by simpa using ha
    have hb' : b = x ∨ b = y ∨ b = z := by simpa using hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact hxy | exact hxz | exact hxy.symm | exact hyz |
        exact hxz.symm | exact hyz.symm
  rcases hG.eq_or_eq_or_eq_of_isClique hcl (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) with h | h | h
  · exact hxy.ne h
  · exact hyz.ne h
  · exact hxz.ne h.symm

private lemma isCycle_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (Walk.cons hab (.cons hbc (.cons hcd (.cons hda .nil)))).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, true_and, and_true,
      not_or, Sym2.eq_iff]
    exact ⟨⟨⟨fun ⟨h, _⟩ ↦ hab.ne h, hac⟩, ⟨fun ⟨h, _⟩ ↦ hac h, fun ⟨h, _⟩ ↦ hda.ne h.symm⟩,
        ⟨fun ⟨h, _⟩ ↦ hda.ne h.symm, hbd⟩⟩,
      ⟨⟨fun ⟨h, _⟩ ↦ hbc.ne h, hbd⟩, ⟨fun ⟨h, _⟩ ↦ hbd h, fun ⟨h, _⟩ ↦ hab.ne h.symm⟩⟩,
      ⟨fun ⟨h, _⟩ ↦ hcd.ne h, hac.symm⟩⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true,
      not_or]
    exact ⟨⟨hbc.ne, hbd, hab.ne.symm⟩, ⟨hcd.ne, hac.symm⟩, hda.ne⟩

private lemma range_comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : H ≃g H) (f : H ↪g G) : Set.range (g.toEmbedding.trans f) = Set.range f := by
  ext w
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨g x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨g.symm x, by simp [hx]⟩⟩

end Helpers

/-! ### 1. Properties of `SimpleGraph.petersenGraph` -/

section PetersenGraphProps

private def fin5BoolEquivFin10 : Fin 5 × Bool ≃ Fin 10 where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩
  invFun n := (⟨n.val / 2, by omega⟩, n.val % 2 == 1)
  left_inv p := by rcases p with ⟨i, b⟩; cases b <;> fin_cases i <;> decide
  right_inv n := by fin_cases n <;> decide

private def petersenFin10 : SimpleGraph (Fin 10) := petersenGraph.map fin5BoolEquivFin10

private instance instDecidableRelPetersenFin10Adj : DecidableRel petersenFin10.Adj := by
  intro x y; dsimp [petersenFin10, SimpleGraph.map]; infer_instance

private def petersenVerts : List (Fin 5 × Bool) :=
  (List.finRange 5).flatMap fun i ↦ [(i, false), (i, true)]

/-- The Petersen graph is a pentagraph. -/
theorem isPentagraph_petersenGraph : IsPentagraph petersenGraph :=
  (isPentagraph_iff_of_iso (Iso.map fin5BoolEquivFin10 petersenGraph)).mpr
    (isPentagraph_of_fin10_checks petersenFin10 (by decide) (by decide) (by decide) (by decide))

private def petersenColor3 : Fin 5 × Bool → Fin 3
  | (0, false) => 0 | (1, false) => 1 | (2, false) => 0 | (3, false) => 1 | (4, false) => 2
  | (0, true) => 1  | (1, true) => 2  | (2, true) => 2  | (3, true) => 0  | (4, true) => 0

/-- The Petersen graph is $3$-colourable. -/
theorem colorable_three_petersenGraph : petersenGraph.Colorable 3 :=
  ⟨Coloring.mk petersenColor3 (by decide)⟩

/-- The Petersen graph is not bipartite, as it contains the outer $5$-cycle. -/
theorem not_isBipartite_petersenGraph : ¬ petersenGraph.IsBipartite := by
  rintro ⟨c⟩
  have h2 : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a = d := by decide
  have h02 := h2 _ _ _
    (c.valid (by decide : petersenGraph.Adj ((0 : Fin 5), false) ((1 : Fin 5), false)))
    (c.valid (by decide : petersenGraph.Adj ((1 : Fin 5), false) ((2 : Fin 5), false)))
  have h24 := h2 _ _ _
    (c.valid (by decide : petersenGraph.Adj ((2 : Fin 5), false) ((3 : Fin 5), false)))
    (c.valid (by decide : petersenGraph.Adj ((3 : Fin 5), false) ((4 : Fin 5), false)))
  exact c.valid (by decide : petersenGraph.Adj ((4 : Fin 5), false) ((0 : Fin 5), false))
    (h24.symm.trans h02.symm)

/-- Every pair of vertices in `SimpleGraph.petersenGraph` has extended distance at most $2$. -/
theorem edist_le_two_petersenGraph :
    ∀ u v : Fin 5 × Bool, petersenGraph.edist u v ≤ 2 := by
  have hwalk : ∀ u v : Fin 5 × Bool, u = v ∨ petersenGraph.Adj u v ∨
      ∃ w : Fin 5 × Bool, petersenGraph.Adj u w ∧ petersenGraph.Adj w v := by decide
  intro u v
  rcases hwalk u v with rfl | hadj | ⟨w, huw, hwv⟩
  · simp
  · exact hadj.toWalk.edist_le.trans (by simp)
  · exact (Walk.cons huw (.cons hwv .nil)).edist_le.trans (by simp)

/-- The Petersen graph is $3$-vertex-connected. -/
theorem isVertexConnected_three_petersenGraph : petersenGraph.IsVertexConnected 3 := by
  classical
  have hiso : petersenGraph ≃g petersenFin10 := Iso.map fin5BoolEquivFin10 petersenGraph
  rw [← hiso.isVertexConnected_iff, isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, ?_⟩
  have hpair : ∀ a b : Fin 10, isConnectedAvoiding10 petersenFin10 a b = true := by decide
  have hpre0 : petersenFin10.Preconnected := by
    intro u v
    have hed : petersenFin10.edist u v ≤ 2 := by
      rw [← hiso.symm.edist_eq u v]
      exact edist_le_two_petersenGraph _ _
    exact reachable_of_edist_ne_top (ne_of_lt (lt_of_le_of_lt hed (by decide)))
  intro s hs
  have hcard : s.toFinset.card < 3 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact ENat.natCast_lt_natCast.mp (by simpa using hs)
  rcases (by omega : s.toFinset.card = 0 ∨ s.toFinset.card = 1 ∨ s.toFinset.card = 2)
    with h0 | h1 | h2
  · have hs0 : s = ∅ := by simpa using Finset.card_eq_zero.mp h0
    subst hs0
    intro ⟨u, _⟩ ⟨v, _⟩
    obtain ⟨p⟩ := hpre0 u v
    exact ⟨p.induce (∅ : Set (Fin 10))ᶜ fun _ _ hw ↦ hw⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [show s = {a, a} by ext x; rw [← Set.mem_toFinset, ha]; simp]
    exact preconnected_avoiding_of_isConnectedAvoiding10 petersenFin10 (hpair a a)
  · obtain ⟨a, b, _, hs2⟩ := Finset.card_eq_two.mp h2
    rw [show s = {a, b} by ext x; rw [← Set.mem_toFinset, hs2]; simp]
    exact preconnected_avoiding_of_isConnectedAvoiding10 petersenFin10 (hpair a b)

/-- Every two distinct nonadjacent vertices of `SimpleGraph.petersenGraph` are linked. -/
theorem isLinked_petersenGraph :
    ∀ {u v : Fin 5 × Bool}, u ≠ v → ¬ petersenGraph.Adj u v → IsLinked petersenGraph u v := by
  have he : ∀ u v : Fin 5 × Bool, u ≠ v → ¬ petersenGraph.Adj u v →
      hasInducedTail petersenGraph petersenVerts 3 false u v = true := by decide
  have ho : ∀ u v : Fin 5 × Bool, u ≠ v → ¬ petersenGraph.Adj u v →
      hasInducedTail petersenGraph petersenVerts 3 true u v = true := by decide
  intro u v hne hnadj
  exact isLinked_of_hasInducedTails petersenGraph petersenVerts hne hnadj
    (he u v hne hnadj) (ho u v hne hnadj)

end PetersenGraphProps

/-! ### 2. Properties of `petersenZero` -/

section PetersenZeroProps

private def petersenZeroRaw : SimpleGraph (Fin 5 × Bool) where
  Adj x y := petersenGraph.Adj x y ∧
    ¬ ((x = ((0 : Fin 5), false) ∧ y = ((0 : Fin 5), true)) ∨
       (x = ((0 : Fin 5), true) ∧ y = ((0 : Fin 5), false)))
  symm.symm _ _ := fun ⟨hadj, hnot⟩ ↦ ⟨hadj.symm, fun h ↦ hnot (by tauto)⟩
  loopless.irrefl x := fun ⟨hadj, _⟩ ↦ petersenGraph.loopless.irrefl x hadj

private instance instDecidableRelPetersenZeroRawAdj : DecidableRel petersenZeroRaw.Adj := by
  intro x y; dsimp [petersenZeroRaw]; infer_instance

private lemma petersenZero_eq_raw : petersenZero = petersenZeroRaw := by
  ext x y; rw [petersenZero_def]
  simp only [deleteEdges_adj, Set.mem_singleton_iff, petersenZeroRaw, Sym2.eq_iff]

/-- Decidable adjacency instance for `petersenZero`. -/
instance instDecidableRelPetersenZeroAdj : DecidableRel petersenZero.Adj :=
  fun x y ↦ decidable_of_iff
    (petersenGraph.Adj x y ∧
      ¬ ((x = ((0 : Fin 5), false) ∧ y = ((0 : Fin 5), true)) ∨
         (x = ((0 : Fin 5), true) ∧ y = ((0 : Fin 5), false))))
    (by have h : petersenZero.Adj x y ↔ petersenZeroRaw.Adj x y := by rw [petersenZero_eq_raw]
        exact h.symm)

private def petersenZeroFin10 : SimpleGraph (Fin 10) :=
  petersenZeroRaw.map fin5BoolEquivFin10

private instance instDecidableRelPetersenZeroFin10Adj : DecidableRel petersenZeroFin10.Adj := by
  intro x y; dsimp [petersenZeroFin10, SimpleGraph.map]; infer_instance

/-- $\mathcal{P}^0$ (`petersenZero`) is a pentagraph. -/
theorem isPentagraph_petersenZero : IsPentagraph petersenZero := by
  rw [petersenZero_eq_raw]
  exact (isPentagraph_iff_of_iso (Iso.map fin5BoolEquivFin10 petersenZeroRaw)).mpr
    (isPentagraph_of_fin10_checks petersenZeroFin10 (by decide) (by decide) (by decide) (by decide))

/-- $\mathcal{P}^0$ (`petersenZero`) has a vertex of degree at most $2$. -/
theorem exists_degree_le_two_petersenZero : ∃ v, petersenZero.degree v ≤ 2 := by
  refine ⟨((0 : Fin 5), false), ?_⟩
  let e : petersenZero ≃g petersenZeroRaw :=
    ⟨Equiv.refl _, fun {x y} ↦ by rw [petersenZero_eq_raw]; rfl⟩
  have hdeg : petersenZero.degree ((0 : Fin 5), false) =
      petersenZeroRaw.degree ((0 : Fin 5), false) := (e.degree_eq _).symm
  rw [hdeg]; decide

/-- Classification of vertex pairs at distance greater than $2$ in $\mathcal{P}^0$ (`petersenZero`).
-/
theorem two_lt_edist_petersenZero_iff (u v : Fin 5 × Bool) :
    2 < petersenZero.edist u v ↔
      (u = (0, false) ∧ (v = (0, true) ∨ v = (2, true) ∨ v = (3, true))) ∨
      (u = (0, true) ∧ (v = (0, false) ∨ v = (1, false) ∨ v = (4, false))) ∨
      (v = (0, false) ∧ (u = (2, true) ∨ u = (3, true))) ∨
      (v = (0, true) ∧ (u = (1, false) ∨ u = (4, false))) := by
  rw [two_lt_edist_iff, petersenZero_eq_raw]
  have hcn : ∀ a b : Fin 5 × Bool,
      (a ≠ b ∧ ¬ petersenZeroRaw.Adj a b ∧
        ∀ w : Fin 5 × Bool, ¬ (petersenZeroRaw.Adj a w ∧ petersenZeroRaw.Adj b w)) ↔
      (a = (0, false) ∧ (b = (0, true) ∨ b = (2, true) ∨ b = (3, true))) ∨
      (a = (0, true) ∧ (b = (0, false) ∨ b = (1, false) ∨ b = (4, false))) ∨
      (b = (0, false) ∧ (a = (2, true) ∨ a = (3, true))) ∨
      (b = (0, true) ∧ (a = (1, false) ∨ a = (4, false))) := by decide
  rw [← hcn u v]
  simp only [commonNeighbors, Set.ext_iff, Set.mem_inter_iff, mem_neighborSet,
    Set.mem_empty_iff_false, iff_false]

/-- No three pairwise distinct vertices of $\mathcal{P}^0$ (`petersenZero`) pairwise have distance
greater than $2$. -/
theorem not_three_pairwise_far_petersenZero :
    ∀ u v w : Fin 5 × Bool, u ≠ v → v ≠ w → w ≠ u →
      2 < petersenZero.edist u v → 2 < petersenZero.edist v w →
      ¬ (2 < petersenZero.edist w u) := by
  intro u v w huv hvw hwu h1 h2 h3
  have hsym : ∀ {a b : Fin 5 × Bool}, 2 < petersenZero.edist a b → 2 < petersenZero.edist b a :=
    fun h ↦ by rwa [edist_comm]
  have hhit : ∀ {a b : Fin 5 × Bool}, 2 < petersenZero.edist a b →
      (a = (0, false) ∨ a = (0, true)) ∨ (b = (0, false) ∨ b = (0, true)) := fun h ↦ by
    rcases (two_lt_edist_petersenZero_iff _ _).mp h with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  have hboth : ∀ x : Fin 5 × Bool,
      ¬ (2 < petersenZero.edist x (0, false) ∧ 2 < petersenZero.edist x (0, true)) := by
    intro x ⟨hx0, hx1⟩; rw [two_lt_edist_petersenZero_iff] at hx0 hx1
    fin_cases x <;> simp at hx0 hx1
  by_cases hu : u = (0, false) ∨ u = (0, true)
  · by_cases hv : v = (0, false) ∨ v = (0, true)
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact huv rfl | exact hboth w ⟨h3, hsym h2⟩ | exact hboth w ⟨hsym h2, h3⟩
    · rcases hu with rfl | rfl <;> rcases (hhit h2).resolve_left hv with rfl | rfl <;>
        first | exact hwu rfl | exact hboth v ⟨hsym h1, h2⟩ | exact hboth v ⟨h2, hsym h1⟩
  · rcases (hhit h1).resolve_left hu with rfl | rfl <;>
      rcases (hhit h3).resolve_right hu with rfl | rfl <;>
        first | exact hvw rfl | exact hboth u ⟨h1, hsym h3⟩ | exact hboth u ⟨hsym h3, h1⟩

/-- Every pair of vertices at distance greater than $2$ in $\mathcal{P}^0$ (`petersenZero`) is
odd-linked. -/
theorem isOddLinked_of_two_lt_edist_petersenZero :
    ∀ {u v : Fin 5 × Bool}, 2 < petersenZero.edist u v → IsOddLinked petersenZero u v := by
  have hdec : ∀ u v : Fin 5 × Bool,
      ((u = (0, false) ∧ (v = (0, true) ∨ v = (2, true) ∨ v = (3, true))) ∨
       (u = (0, true) ∧ (v = (0, false) ∨ v = (1, false) ∨ v = (4, false))) ∨
       (v = (0, false) ∧ (u = (2, true) ∨ u = (3, true))) ∨
       (v = (0, true) ∧ (u = (1, false) ∨ u = (4, false)))) →
      hasInducedTail petersenZeroRaw petersenVerts 5 true u v = true := by decide
  intro u v hed
  have hpair := (two_lt_edist_petersenZero_iff u v).mp hed
  obtain ⟨hne, hnadj, _⟩ := two_lt_edist_iff.mp hed
  rw [petersenZero_eq_raw] at hnadj ⊢
  obtain ⟨p, hp, hl, hodd⟩ := exists_isInducedPath_of_hasInducedTail petersenZeroRaw petersenVerts
    (hdec u v hpair)
  rw [isOddLinked_iff]
  exact ⟨hne, hnadj, p, hp, hl, by simpa using hodd⟩

/-- Every two distinct nonadjacent vertices of $\mathcal{P}^0$ (`petersenZero`) are linked. -/
theorem isLinked_petersenZero :
    ∀ {u v : Fin 5 × Bool}, u ≠ v → ¬ petersenZero.Adj u v → IsLinked petersenZero u v := by
  have he : ∀ u v : Fin 5 × Bool, u ≠ v → ¬ petersenZeroRaw.Adj u v →
      hasInducedTail petersenZeroRaw petersenVerts 3 false u v = true := by decide
  have ho : ∀ u v : Fin 5 × Bool, u ≠ v → ¬ petersenZeroRaw.Adj u v →
      hasInducedTail petersenZeroRaw petersenVerts 3 true u v = true := by decide
  intro u v hne hnadj
  rw [petersenZero_eq_raw] at hnadj ⊢
  exact isLinked_of_hasInducedTails petersenZeroRaw petersenVerts hne hnadj
    (he u v hne hnadj) (ho u v hne hnadj)

end PetersenZeroProps

/-! ### 3. Properties of `petersenOne` and Extensions -/

section PetersenOneProps

private lemma isLinked_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} (h : IsLinked H (e u) (e v)) : IsLinked G u v := by
  have hcopy : ∀ {a a' b b' : V} (ha : a = a') (hb : b = b') (p : G.Walk a b),
      IsInducedPath (p.copy ha hb) ↔ IsInducedPath p := by
    intro _ _ _ _ ha hb _; subst ha hb; rfl
  rw [isLinked_iff] at h ⊢
  rcases h with ⟨hne, hnadj, Q₁, Q₂, hQ₁, hQ₂, hl₁, hl₂, hev, hodd⟩
  exact ⟨fun heq ↦ hne (congrArg e heq), fun hadj ↦ hnadj (e.map_adj_iff.mpr hadj),
    (Q₁.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
    (Q₂.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
    (hcopy _ _ _).mpr (isInducedPath_map_embedding e.symm.toEmbedding hQ₁),
    (hcopy _ _ _).mpr (isInducedPath_map_embedding e.symm.toEmbedding hQ₂),
    by simpa using hl₁, by simpa using hl₂, by simpa using hev, by simpa using hodd⟩

private def fin9ToP1 : Fin 9 → {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}
  | 0 => ⟨(0, false), by decide⟩ | 1 => ⟨(1, false), by decide⟩
  | 2 => ⟨(2, false), by decide⟩ | 3 => ⟨(3, false), by decide⟩
  | 4 => ⟨(4, false), by decide⟩ | 5 => ⟨(1, true), by decide⟩
  | 6 => ⟨(2, true), by decide⟩  | 7 => ⟨(3, true), by decide⟩
  | 8 => ⟨(4, true), by decide⟩

private def p1ToFin9 : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} → Fin 9
  | ⟨(0, false), _⟩ => 0 | ⟨(1, false), _⟩ => 1 | ⟨(2, false), _⟩ => 2
  | ⟨(3, false), _⟩ => 3 | ⟨(4, false), _⟩ => 4 | ⟨(0, true), h⟩ => absurd rfl h
  | ⟨(1, true), _⟩ => 5  | ⟨(2, true), _⟩ => 6  | ⟨(3, true), _⟩ => 7
  | ⟨(4, true), _⟩ => 8

private def fin9EquivP1 : Fin 9 ≃ {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} where
  toFun := fin9ToP1
  invFun := p1ToFin9
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨i, b⟩, hx⟩; cases b <;> fin_cases i <;> first | exact absurd rfl hx | rfl

private def petersenOneFin9 : SimpleGraph (Fin 9) :=
  petersenGraph.comap (fun i ↦ (fin9EquivP1 i).1)

private instance instDecidableRelPetersenOneFin9Adj : DecidableRel petersenOneFin9.Adj := by
  intro x y; dsimp [petersenOneFin9, SimpleGraph.comap]; infer_instance

private def petersenOneEquivFin9 : petersenOne ≃g petersenOneFin9 where
  toEquiv := fin9EquivP1.symm
  map_rel_iff' := by
    intro x y; rw [petersenOne_def]
    change petersenOneFin9.Adj (fin9EquivP1.symm x) (fin9EquivP1.symm y) ↔ petersenGraph.Adj x.1 y.1
    simp only [petersenOneFin9, comap_adj, fin9EquivP1.apply_symm_apply]

/-- Decidable adjacency instance for `petersenOne`. -/
instance instDecidableRelPetersenOneAdj : DecidableRel petersenOne.Adj :=
  fun x y ↦ decidable_of_iff (petersenGraph.Adj x.1 y.1) (by rw [petersenOne_def]; rfl)

/-- $\mathcal{P}^1$ (`petersenOne`) is a pentagraph. -/
theorem isPentagraph_petersenOne : IsPentagraph petersenOne := by
  rw [petersenOne_def]; exact isPentagraph_petersenGraph.induce _

/-- $\mathcal{P}^1$ (`petersenOne`) has a vertex of degree at most $2$. -/
theorem exists_degree_le_two_petersenOne : ∃ v, petersenOne.degree v ≤ 2 := by
  refine ⟨⟨((0 : Fin 5), false), by decide⟩, ?_⟩
  have hdeg : petersenOne.degree ⟨((0 : Fin 5), false), by decide⟩ =
      petersenOneFin9.degree (petersenOneEquivFin9 ⟨((0 : Fin 5), false), by decide⟩) :=
    (petersenOneEquivFin9.degree_eq _).symm
  rw [hdeg]; decide

/-- The set of three vertices of degree $2$ in $\mathcal{P}^1$ (`petersenOne`):
`{(0, false), (2, true), (3, true)}`. -/
def petersenOneDegTwo : Set {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} :=
  {⟨((0 : Fin 5), false), by decide⟩,
   ⟨((2 : Fin 5), true), by decide⟩,
   ⟨((3 : Fin 5), true), by decide⟩}

lemma petersenOneDegTwo_def :
    petersenOneDegTwo =
      {⟨((0 : Fin 5), false), by decide⟩,
       ⟨((2 : Fin 5), true), by decide⟩,
       ⟨((3 : Fin 5), true), by decide⟩} := by rfl

@[simp, grind =]
lemma mem_petersenOneDegTwo_iff (x : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) :
    x ∈ petersenOneDegTwo ↔
      x.1 = ((0 : Fin 5), false) ∨ x.1 = ((2 : Fin 5), true) ∨ x.1 = ((3 : Fin 5), true) := by
  simp only [petersenOneDegTwo_def, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]

/-- The set `petersenOneDegTwo` has cardinality $3$. -/
theorem petersenOneDegTwo_ncard : petersenOneDegTwo.ncard = 3 := by
  rw [petersenOneDegTwo_def, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton] <;> simp [Subtype.ext_iff]

/-- The three vertices of `petersenOneDegTwo` are pairwise nonadjacent in `petersenOne`. -/
theorem petersenOneDegTwo_pairwise_not_adj :
    ∀ x ∈ petersenOneDegTwo, ∀ y ∈ petersenOneDegTwo, ¬ petersenOne.Adj x y := by
  intro x hx y hy
  rw [mem_petersenOneDegTwo_iff] at hx hy
  rw [petersenOne_def]; change ¬ petersenGraph.Adj x.1 y.1
  rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 <;> rw [h1, h2] <;> decide

/-- Exact characterization of pairs at distance greater than $2$ in `petersenOne`. -/
theorem two_lt_edist_petersenOne_iff
    (u v : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}) :
    2 < petersenOne.edist u v ↔ u ∈ petersenOneDegTwo ∧ v ∈ petersenOneDegTwo ∧ u ≠ v := by
  rw [← petersenOneEquivFin9.edist_eq u v]
  have hcn : ∀ a b : Fin 9,
      (a ≠ b ∧ ¬ petersenOneFin9.Adj a b ∧
        ∀ w : Fin 9, ¬ (petersenOneFin9.Adj a w ∧ petersenOneFin9.Adj b w)) ↔
      ((a = 0 ∨ a = 6 ∨ a = 7) ∧ (b = 0 ∨ b = 6 ∨ b = 7) ∧ a ≠ b) := by decide
  have hiff : ∀ a b : Fin 9, 2 < petersenOneFin9.edist a b ↔
      ((a = 0 ∨ a = 6 ∨ a = 7) ∧ (b = 0 ∨ b = 6 ∨ b = 7) ∧ a ≠ b) := by
    intro a b; rw [two_lt_edist_iff, ← hcn a b]
    simp only [commonNeighbors, Set.ext_iff, Set.mem_inter_iff, mem_neighborSet,
      Set.mem_empty_iff_false, iff_false]
  rw [hiff]
  have hmem : ∀ x : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)},
      (petersenOneEquivFin9 x = 0 ∨ petersenOneEquivFin9 x = 6 ∨ petersenOneEquivFin9 x = 7) ↔
        x ∈ petersenOneDegTwo := by
    rintro ⟨⟨i, b⟩, hx⟩; rw [mem_petersenOneDegTwo_iff]
    change (p1ToFin9 ⟨(i, b), hx⟩ = 0 ∨ p1ToFin9 ⟨(i, b), hx⟩ = 6 ∨
      p1ToFin9 ⟨(i, b), hx⟩ = 7) ↔ _
    cases b <;> fin_cases i <;> first | exact absurd rfl hx | simp [p1ToFin9]
  rw [hmem u, hmem v, ne_eq, petersenOneEquivFin9.injective.eq_iff]

/-- Every pair of vertices at distance greater than $2$ in `petersenOne` consists of two distinct
vertices from the degree-$2$ triple `petersenOneDegTwo`. -/
theorem two_lt_edist_petersenOne_subset
    {u v : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}} (h : 2 < petersenOne.edist u v) :
    u ∈ petersenOneDegTwo ∧ v ∈ petersenOneDegTwo ∧ u ≠ v :=
  (two_lt_edist_petersenOne_iff u v).mp h

/-- Every two distinct nonadjacent vertices of `petersenOne` are linked. -/
theorem isLinked_petersenOne :
    ∀ {u v : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}},
      u ≠ v → ¬ petersenOne.Adj u v → IsLinked petersenOne u v := by
  have he : ∀ a b : Fin 9, a ≠ b → ¬ petersenOneFin9.Adj a b →
      hasInducedTail petersenOneFin9 (List.finRange 9) 3 false a b = true := by decide
  have ho : ∀ a b : Fin 9, a ≠ b → ¬ petersenOneFin9.Adj a b →
      hasInducedTail petersenOneFin9 (List.finRange 9) 3 true a b = true := by decide
  intro u v hne hnadj
  have hne' := petersenOneEquivFin9.injective.ne hne
  have hnadj' : ¬ petersenOneFin9.Adj (petersenOneEquivFin9 u) (petersenOneEquivFin9 v) :=
    fun h ↦ hnadj (petersenOneEquivFin9.map_adj_iff.mp h)
  exact isLinked_of_iso petersenOneEquivFin9
    (isLinked_of_hasInducedTails petersenOneFin9 (List.finRange 9) hne' hnadj'
      (he _ _ hne' hnadj') (ho _ _ hne' hnadj'))

private def pRotFun : Fin 5 × Bool → Fin 5 × Bool
  | (0, true) => (0, true)  | (0, false) => (2, true) | (2, true) => (3, true)
  | (3, true) => (0, false) | (1, false) => (2, false)| (2, false) => (3, false)
  | (3, false) => (4, false)| (4, false) => (4, true) | (4, true) => (1, true)
  | (1, true) => (1, false)

private def pRotInv : Fin 5 × Bool → Fin 5 × Bool
  | (0, true) => (0, true)  | (2, true) => (0, false) | (3, true) => (2, true)
  | (0, false) => (3, true) | (2, false) => (1, false)| (3, false) => (2, false)
  | (4, false) => (3, false)| (4, true) => (4, false) | (1, true) => (4, true)
  | (1, false) => (1, true)

private lemma pRotFun_ne : ∀ x : Fin 5 × Bool, x ≠ ((0 : Fin 5), true) →
    pRotFun x ≠ ((0 : Fin 5), true) := by decide

private lemma pRotInv_ne : ∀ x : Fin 5 × Bool, x ≠ ((0 : Fin 5), true) →
    pRotInv x ≠ ((0 : Fin 5), true) := by decide

private lemma pRot_left : ∀ x : Fin 5 × Bool, pRotInv (pRotFun x) = x := by decide

private lemma pRot_right : ∀ x : Fin 5 × Bool, pRotFun (pRotInv x) = x := by decide

private def petersenOneRot : petersenOne ≃g petersenOne where
  toFun x := ⟨pRotFun x.1, pRotFun_ne x.1 x.2⟩
  invFun x := ⟨pRotInv x.1, pRotInv_ne x.1 x.2⟩
  left_inv x := Subtype.ext (pRot_left x.1)
  right_inv x := Subtype.ext (pRot_right x.1)
  map_rel_iff' := by
    have h : ∀ a b : Fin 5 × Bool, petersenGraph.Adj (pRotFun a) (pRotFun b) ↔
        petersenGraph.Adj a b := by decide
    intro x y; rw [petersenOne_def]
    change petersenGraph.Adj (pRotFun x.1) (pRotFun y.1) ↔ petersenGraph.Adj x.1 y.1
    exact h x.1 y.1

private lemma iso_extend_petersenOne_of_adj {V : Type*} {G : SimpleGraph V}
    {H : SimpleGraph (Fin 5 × Bool)} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    (hv_adj : ∀ y (hy : y ≠ ((0 : Fin 5), true)),
      G.Adj v (f ⟨y, hy⟩) ↔ H.Adj ((0 : Fin 5), true) y)
    (hrest : ∀ a b, a ≠ ((0 : Fin 5), true) → b ≠ ((0 : Fin 5), true) →
      (petersenGraph.Adj a b ↔ H.Adj a b)) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g H) := by
  let toV : Fin 5 × Bool → ↥(Set.range f ∪ {v}) := fun y ↦
    if hy : y = ((0 : Fin 5), true) then ⟨v, Or.inr rfl⟩
    else ⟨f ⟨y, hy⟩, Or.inl ⟨⟨y, hy⟩, rfl⟩⟩
  have hbij : Function.Bijective toV := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · dsimp [toV] at hab
      split_ifs at hab with ha hb hb
      · exact ha.trans hb.symm
      · exact absurd ⟨⟨b, hb⟩, (Subtype.ext_iff.mp hab).symm⟩ hv
      · exact absurd ⟨⟨a, ha⟩, Subtype.ext_iff.mp hab⟩ hv
      · exact congrArg Subtype.val (f.injective (Subtype.ext_iff.mp hab))
    · rcases hw with ⟨x, rfl⟩ | rfl
      · have hx : x.1 ≠ ((0 : Fin 5), true) := x.2
        exact ⟨x.1, by simp [toV, hx]⟩
      · exact ⟨((0 : Fin 5), true), by simp [toV]⟩
  let eqv := Equiv.ofBijective toV hbij
  refine ⟨⟨eqv.symm, fun {w₁ w₂} ↦ ?_⟩⟩
  suffices hrel : ∀ a b : Fin 5 × Bool,
      (G.induce (Set.range f ∪ {v})).Adj (eqv a) (eqv b) ↔ H.Adj a b by
    simpa using (hrel (eqv.symm w₁) (eqv.symm w₂)).symm
  intro a b; change G.Adj (toV a).1 (toV b).1 ↔ H.Adj a b; dsimp [toV]
  split_ifs with ha hb hb
  · subst ha hb; simp
  · subst ha; exact hv_adj b hb
  · subst hb; rw [adj_comm, H.adj_comm]; exact hv_adj a ha
  · rw [f.map_adj_iff, petersenOne_def]; exact hrest a b ha hb

/-- Extending an induced copy of `petersenOne` in `G` by a vertex `v` having at least three
neighbors in the copy, pairwise at distance at least $3$ in `petersenOne`, yields an induced copy
of `SimpleGraph.petersenGraph`. -/
theorem iso_petersenGraph_of_extend_petersenOne
    {V : Type*} {G : SimpleGraph V} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    (h3 : ∃ x₁ x₂ x₃, x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃ ∧
      G.Adj v (f x₁) ∧ G.Adj v (f x₂) ∧ G.Adj v (f x₃))
    (hdist : ∀ ⦃x y⦄, G.Adj v (f x) → G.Adj v (f y) → x ≠ y → 2 < petersenOne.edist x y) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenGraph) := by
  classical
  rcases h3 with ⟨x₁, x₂, x₃, h12, h23, h13, hv1, hv2, hv3⟩
  have hx1 := (two_lt_edist_petersenOne_subset (hdist hv1 hv2 h12)).1
  have hx2 := (two_lt_edist_petersenOne_subset (hdist hv1 hv2 h12)).2.1
  have hx3 := (two_lt_edist_petersenOne_subset (hdist hv2 hv3 h23)).2.1
  have hsub_all : ∀ x ∈ petersenOneDegTwo, x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    intro x hx; by_contra! hnot
    have h4 : ({x₁, x₂, x₃, x} : Finset _).card = 4 := by
      simp [Finset.card_insert_of_notMem, h12, h23, h13, hnot.1.symm, hnot.2.1.symm, hnot.2.2.symm]
    let S : Finset {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} :=
      {⟨(0, false), by decide⟩, ⟨(2, true), by decide⟩, ⟨(3, true), by decide⟩}
    have hle : ({x₁, x₂, x₃, x} : Finset _).card ≤ S.card := Finset.card_le_card fun z hz ↦ by
      have hz' : z ∈ petersenOneDegTwo := by
        rcases (by simpa using hz : z = x₁ ∨ z = x₂ ∨ z = x₃ ∨ z = x) with
          rfl | rfl | rfl | rfl <;> assumption
      simpa [S, mem_petersenOneDegTwo_iff, Subtype.ext_iff] using hz'
    have hS : S.card ≤ 3 := Finset.card_le_three
    omega
  have hall : ∀ x, G.Adj v (f x) ↔ x ∈ petersenOneDegTwo := fun x ↦
    ⟨fun hvx ↦ if hxx1 : x = x₁ then hxx1 ▸ hx1
      else (two_lt_edist_petersenOne_subset (hdist hvx hv1 hxx1)).1,
     fun hx ↦ by rcases hsub_all x hx with rfl | rfl | rfl <;> assumption⟩
  refine iso_extend_petersenOne_of_adj f hv (fun y hy ↦ ?_) (fun _ _ _ _ ↦ Iff.rfl)
  rw [hall ⟨y, hy⟩, mem_petersenOneDegTwo_iff]
  have hchk : ∀ a : Fin 5, ∀ b : Bool, (a, b) ≠ ((0 : Fin 5), true) →
      (((a, b) = ((0 : Fin 5), false) ∨ (a, b) = ((2 : Fin 5), true) ∨
        (a, b) = ((3 : Fin 5), true)) ↔ petersenGraph.Adj ((0 : Fin 5), true) (a, b)) := by decide
  exact hchk y.1 y.2 hy

/-- Corollary of `iso_petersenGraph_of_extend_petersenOne` producing an induced embedding
`petersenGraph ↪g G`. -/
theorem embedding_petersenGraph_of_extend_petersenOne
    {V : Type*} {G : SimpleGraph V} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    (h3 : ∃ x₁ x₂ x₃, x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃ ∧
      G.Adj v (f x₁) ∧ G.Adj v (f x₂) ∧ G.Adj v (f x₃))
    (hdist : ∀ ⦃x y⦄, G.Adj v (f x) → G.Adj v (f y) → x ≠ y → 2 < petersenOne.edist x y) :
    Nonempty (petersenGraph ↪g G) := by
  obtain ⟨e⟩ := iso_petersenGraph_of_extend_petersenOne f hv h3 hdist
  exact ⟨e.symm.toEmbedding.trans (Embedding.induce _)⟩

private lemma iso_petersenZero_of_extend_petersenOne_c23
    {V : Type*} {G : SimpleGraph V} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    (hs : G.Adj v (f ⟨((2 : Fin 5), true), by decide⟩))
    (ht : G.Adj v (f ⟨((3 : Fin 5), true), by decide⟩))
    (honly : ∀ x, G.Adj v (f x) →
      x = ⟨((2 : Fin 5), true), by decide⟩ ∨ x = ⟨((3 : Fin 5), true), by decide⟩) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenZero) := by
  refine iso_extend_petersenOne_of_adj (H := petersenZero) f hv (fun y hy ↦ ?_) (fun a b ha hb ↦ ?_)
  · have hiff : G.Adj v (f ⟨y, hy⟩) ↔ y = ((2 : Fin 5), true) ∨ y = ((3 : Fin 5), true) :=
      ⟨fun h ↦ by simpa [Subtype.ext_iff] using honly ⟨y, hy⟩ h,
       fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
    rw [hiff, petersenZero_eq_raw]
    have hchk : ∀ a : Fin 5, ∀ b : Bool, (a, b) ≠ ((0 : Fin 5), true) →
        ((a, b) = ((2 : Fin 5), true) ∨ (a, b) = ((3 : Fin 5), true) ↔
          petersenZeroRaw.Adj ((0 : Fin 5), true) (a, b)) := by decide
    exact hchk y.1 y.2 hy
  · rw [petersenZero_eq_raw]; simp only [petersenZeroRaw]
    have hab : ¬ ((a = ((0 : Fin 5), false) ∧ b = ((0 : Fin 5), true)) ∨
        (a = ((0 : Fin 5), true) ∧ b = ((0 : Fin 5), false))) := by
      rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> exact absurd rfl ‹_›
    exact (and_iff_left hab).symm

/-- Extending an induced copy of `petersenOne` in `G` by a vertex `v` having exactly two
neighbors in the copy, at distance greater than $2$ in `petersenOne`, yields an induced copy of
`petersenZero`. -/
theorem iso_petersenZero_of_extend_petersenOne
    {V : Type*} {G : SimpleGraph V} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    {s t : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}}
    (hs : G.Adj v (f s)) (ht : G.Adj v (f t))
    (honly : ∀ x, G.Adj v (f x) → x = s ∨ x = t)
    (hdist : 2 < petersenOne.edist s t) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenZero) := by
  rcases two_lt_edist_petersenOne_subset hdist with ⟨hs_m, ht_m, hst⟩
  rw [mem_petersenOneDegTwo_iff] at hs_m ht_m
  let c0 : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} := ⟨((0 : Fin 5), false), by decide⟩
  let c2 : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} := ⟨((2 : Fin 5), true), by decide⟩
  let c3 : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} := ⟨((3 : Fin 5), true), by decide⟩
  have hs' : s = c0 ∨ s = c2 ∨ s = c3 := by
    rcases hs_m with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have ht' : t = c0 ∨ t = c2 ∨ t = c3 := by
    rcases ht_m with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have from_rot : ∀ g : petersenOne ≃g petersenOne,
      ((g c2 = s ∧ g c3 = t) ∨ (g c2 = t ∧ g c3 = s)) →
      Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenZero) := by
    rintro g hst'
    let f' : petersenOne ↪g G := g.toEmbedding.trans f
    have hf'_r : Set.range f' = Set.range f := range_comp_iso g f
    have h2 : G.Adj v (f' c2) := by
      rcases hst' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp [f'] <;> rw [h1] <;> assumption
    have h3 : G.Adj v (f' c3) := by
      rcases hst' with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> dsimp [f'] <;> rw [h2'] <;> assumption
    have honly' : ∀ x, G.Adj v (f' x) → x = c2 ∨ x = c3 := fun x hx ↦ by
      rcases honly (g x) hx with h | h <;>
        rcases hst' with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
        [exact Or.inl (g.injective (h.trans h1.symm));
         exact Or.inr (g.injective (h.trans h2'.symm));
         exact Or.inr (g.injective (h.trans h2'.symm));
         exact Or.inl (g.injective (h.trans h1.symm))]
    obtain ⟨e⟩ := iso_petersenZero_of_extend_petersenOne_c23 f' (hf'_r ▸ hv) h2 h3 honly'
    rw [← hf'_r]; exact ⟨e⟩
  have h23 : petersenOneRot c2 = c3 := Subtype.ext rfl
  have h30 : petersenOneRot c3 = c0 := Subtype.ext rfl
  have h02 : petersenOneRot c0 = c2 := Subtype.ext rfl
  have h20 : (petersenOneRot.trans petersenOneRot) c2 = c0 := by dsimp; rw [h23, h30]
  have h32 : (petersenOneRot.trans petersenOneRot) c3 = c2 := by dsimp; rw [h30, h02]
  rcases hs' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl
  · exact absurd rfl hst
  · exact from_rot (petersenOneRot.trans petersenOneRot) (Or.inl ⟨h20, h32⟩)
  · exact from_rot petersenOneRot (Or.inr ⟨h23, h30⟩)
  · exact from_rot (petersenOneRot.trans petersenOneRot) (Or.inr ⟨h20, h32⟩)
  · exact absurd rfl hst
  · exact from_rot Iso.refl (Or.inl ⟨rfl, rfl⟩)
  · exact from_rot petersenOneRot (Or.inl ⟨h23, h30⟩)
  · exact from_rot Iso.refl (Or.inr ⟨rfl, rfl⟩)
  · exact absurd rfl hst

/-- Corollary of `iso_petersenZero_of_extend_petersenOne` producing an induced embedding
`petersenZero ↪g G`. -/
theorem embedding_petersenZero_of_extend_petersenOne
    {V : Type*} {G : SimpleGraph V} (f : petersenOne ↪g G) {v : V} (hv : v ∉ Set.range f)
    {s t : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)}}
    (hs : G.Adj v (f s)) (ht : G.Adj v (f t))
    (honly : ∀ x, G.Adj v (f x) → x = s ∨ x = t)
    (hdist : 2 < petersenOne.edist s t) :
    Nonempty (petersenZero ↪g G) := by
  obtain ⟨e⟩ := iso_petersenZero_of_extend_petersenOne f hv hs ht honly hdist
  exact ⟨e.symm.toEmbedding.trans (Embedding.induce _)⟩

end PetersenOneProps

/-! ### 4. Properties of `petersenTwo`, `petersenTwoModel`, and Common-Stem Five-Hole Embedding -/

section PetersenTwoProps

/-- Explicit $8$-vertex model of $\mathcal{P}^2$ on `Fin 8`, consisting of the $8$-cycle
`0-1-2-3-4-5-6-7-0` together with the chords `1-5` and `3-7` (matching vertices `1..8` of
`fig:Petersen-1` shifted by `-1`). -/
def petersenTwoModel : SimpleGraph (Fin 8) where
  Adj x y :=
    y = x + 1 ∨ x = y + 1 ∨
      (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
      (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3)
  symm.symm _ _ h := by rcases h with h | h | h | h | h | h <;> tauto
  loopless.irrefl x := by fin_cases x <;> decide

lemma petersenTwoModel_def (x y : Fin 8) :
    petersenTwoModel.Adj x y =
      (y = x + 1 ∨ x = y + 1 ∨
        (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
        (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3)) := by rfl

@[simp, grind =]
lemma petersenTwoModel_adj (x y : Fin 8) :
    petersenTwoModel.Adj x y ↔
      y = x + 1 ∨ x = y + 1 ∨
        (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
        (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3) := by rfl

/-- Decidable adjacency instance for `petersenTwoModel`. -/
instance instDecidableRelPetersenTwoModelAdj : DecidableRel petersenTwoModel.Adj :=
  fun x y ↦ decidable_of_iff
    (y = x + 1 ∨ x = y + 1 ∨ (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
      (x = 3 ∧ y = 7) ∨ (x = 7 ∧ y = 3))
    (petersenTwoModel_adj x y).symm

/-- Decidable adjacency instance for `petersenTwo`. -/
instance instDecidableRelPetersenTwoAdj : DecidableRel petersenTwo.Adj :=
  fun x y ↦ decidable_of_iff (petersenGraph.Adj x.1 y.1) (by rw [petersenTwo_def]; rfl)

private def p2ToFin8Val : Fin 5 × Bool → Fin 8
  | (1, false) => 0 | (2, false) => 1 | (2, true) => 2  | (4, true) => 3
  | (4, false) => 4 | (3, false) => 5 | (3, true) => 6  | _ => 7

private def fin8ToP2 :
    Fin 8 → {x : Fin 5 × Bool |
      x ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))}
  | 0 => ⟨(1, false), by simp⟩ | 1 => ⟨(2, false), by simp⟩
  | 2 => ⟨(2, true), by simp⟩  | 3 => ⟨(4, true), by simp⟩
  | 4 => ⟨(4, false), by simp⟩ | 5 => ⟨(3, false), by simp⟩
  | 6 => ⟨(3, true), by simp⟩  | 7 => ⟨(1, true), by simp⟩

private def p2ToFin8
    (x : {x : Fin 5 × Bool |
      x ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))}) : Fin 8 :=
  p2ToFin8Val x.1

private lemma fin8ToP2_p2ToFin8 :
    ∀ y : Fin 5 × Bool, y ≠ ((0 : Fin 5), false) → y ≠ ((0 : Fin 5), true) →
      (fin8ToP2 (p2ToFin8Val y)).1 = y := by decide

private lemma p2ToFin8_fin8ToP2 : ∀ i : Fin 8, p2ToFin8Val (fin8ToP2 i).1 = i := by decide

/-- Explicit graph isomorphism `petersenTwo ≃g petersenTwoModel`. -/
def petersenTwoEquivFin8 : petersenTwo ≃g petersenTwoModel where
  toFun := p2ToFin8
  invFun := fin8ToP2
  left_inv x :=
    Subtype.ext (fin8ToP2_p2ToFin8 x.1 (fun h ↦ x.2 (Or.inl h)) (fun h ↦ x.2 (Or.inr h)))
  right_inv i := p2ToFin8_fin8ToP2 i
  map_rel_iff' := by
    have hfin8 : ∀ i j : Fin 8,
        petersenTwoModel.Adj i j ↔ petersenGraph.Adj (fin8ToP2 i).1 (fin8ToP2 j).1 := by decide
    intro x y
    change petersenTwoModel.Adj (p2ToFin8 x) (p2ToFin8 y) ↔ petersenTwo.Adj x y
    rw [petersenTwo_def]
    have hx : (fin8ToP2 (p2ToFin8 x)).1 = x.1 :=
      fin8ToP2_p2ToFin8 x.1 (fun h ↦ x.2 (Or.inl h)) (fun h ↦ x.2 (Or.inr h))
    have hy : (fin8ToP2 (p2ToFin8 y)).1 = y.1 :=
      fin8ToP2_p2ToFin8 y.1 (fun h ↦ y.2 (Or.inl h)) (fun h ↦ y.2 (Or.inr h))
    have h := hfin8 (p2ToFin8 x) (p2ToFin8 y)
    rwa [hx, hy] at h

/-- $\mathcal{P}^2$ (`petersenTwo`) is isomorphic to `petersenTwoModel`. -/
theorem petersenTwoIsoModel : Nonempty (petersenTwo ≃g petersenTwoModel) := ⟨petersenTwoEquivFin8⟩

/-- $\mathcal{P}^2$ (`petersenTwo`) is a pentagraph. -/
theorem isPentagraph_petersenTwo : IsPentagraph petersenTwo := by
  rw [petersenTwo_def]; exact isPentagraph_petersenGraph.induce _

/-- $\mathcal{P}^2$ (`petersenTwo`) has a vertex of degree at most $2$. -/
theorem exists_degree_le_two_petersenTwo : ∃ v, petersenTwo.degree v ≤ 2 := by
  refine ⟨fin8ToP2 0, ?_⟩
  have hdeg : petersenTwo.degree (fin8ToP2 0) =
      petersenTwoModel.degree (petersenTwoEquivFin8 (fin8ToP2 0)) :=
    (petersenTwoEquivFin8.degree_eq _).symm
  rw [hdeg]; decide

/-- Exact characterization of pairs at distance greater than $2$ in `petersenTwoModel`. -/
theorem two_lt_edist_petersenTwo_iff (u v : Fin 8) :
    2 < petersenTwoModel.edist u v ↔
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) := by
  rw [two_lt_edist_iff]
  have hcn : ∀ a b : Fin 8,
      (a ≠ b ∧ ¬ petersenTwoModel.Adj a b ∧
        ∀ w : Fin 8, ¬ (petersenTwoModel.Adj a w ∧ petersenTwoModel.Adj b w)) ↔
      (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) := by decide
  rw [← hcn u v]
  simp only [commonNeighbors, Set.ext_iff, Set.mem_inter_iff, mem_neighborSet,
    Set.mem_empty_iff_false, iff_false]

private lemma length_eq_three_of_common_adj_pair {V : Type*} {G : SimpleGraph V}
    {u v m u' v' : V} (p : G.Walk u v) (hp : IsInducedPath p) (hlen : 3 ≤ p.length)
    (hum : G.Adj u m) (hvm : G.Adj v m)
    (hu_nbr : ∀ x, G.Adj u x → x = m ∨ x = u') (hv_nbr : ∀ x, G.Adj v x → x = m ∨ x = v')
    (hu'v' : G.Adj u' v') (huv' : u ≠ v') : p.length = 3 := by
  rw [isInducedPath_iff] at hp
  cases p with
  | nil => simp at hlen
  | @cons _ w₁ _ h₁ q =>
    have hw1_not_m : w₁ ≠ m := by
      intro hwm; subst w₁
      have hnd := hp.1.support_nodup
      have huv : u ≠ v := fun h ↦ by
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (h ▸ Walk.end_mem_support q)
      have hsmv : s(m, v) ∈ (Walk.cons h₁ q).edges :=
        hp.2.mem_edges (List.mem_cons_of_mem _ (Walk.start_mem_support q))
          (Walk.end_mem_support _) hvm.symm
      rw [Walk.edges_cons, List.mem_cons] at hsmv
      have hmv_q : s(m, v) ∈ q.edges := hsmv.resolve_left fun h ↦ by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact hum.ne h'.symm; exact huv h'.symm]
      have hvsnd := hp.1.of_cons.eq_snd_of_mem_edges hmv_q
      cases q with
      | nil => simp at hlen
      | @cons _ w₂ _ h₂ r =>
        cases r with
        | nil => simp at hlen
        | @cons _ w₃ _ h₃ r' =>
          have hnd2 := hp.1.of_cons.of_cons.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd2
          rcases (⟨v, Walk.end_mem_support r', by simpa using hvsnd⟩ :
              ∃ z ∈ r'.support, z = w₂) with ⟨_, hz, rfl⟩
          exact hnd2.1 hz
    have hw1 : w₁ = u' := (hu_nbr w₁ h₁).resolve_left hw1_not_m
    subst w₁
    have hnil : ¬ (Walk.cons h₁ q).Nil := fun h ↦ by cases h
    have hm_not : m ∉ (Walk.cons h₁ q).support := fun hm ↦ by
      have hsnd := hp.1.eq_snd_of_mem_edges (hp.2.mem_edges (Walk.start_mem_support _) hm hum)
      exact hw1_not_m (by simpa using hsnd.symm)
    have hpen : (Walk.cons h₁ q).penultimate = v' :=
      (hv_nbr _ (Walk.adj_penultimate hnil).symm).resolve_left fun h ↦
        hm_not (h ▸ List.dropLast_subset _ (Walk.penultimate_mem_dropLast_support hnil))
    have hv'v : G.Adj v' v := hpen ▸ Walk.adj_penultimate hnil
    have hv'_mem : v' ∈ (Walk.cons h₁ q).support :=
      hpen ▸ List.dropLast_subset _ (Walk.penultimate_mem_dropLast_support hnil)
    have hedge : s(u', v') ∈ (Walk.cons h₁ q).edges :=
      hp.2.mem_edges (List.mem_cons_of_mem _ (Walk.start_mem_support q)) hv'_mem hu'v'
    rw [Walk.edges_cons, List.mem_cons] at hedge
    have hedge_q : s(u', v') ∈ q.edges := hedge.resolve_left fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h₁.ne h'.symm; exact huv' h'.symm]
    have hqsnd := hp.1.of_cons.eq_snd_of_mem_edges hedge_q
    cases q with
    | nil => simp at hlen
    | @cons _ w₂ _ h₂ r =>
      have hw2 : w₂ = v' := by simpa using hqsnd.symm
      subst w₂
      cases r with
      | nil => exact absurd rfl hv'v.ne
      | @cons _ w₃ _ h₃ r' =>
        cases r' with
        | nil => rfl
        | @cons _ w₄ _ h₄ r'' =>
          exfalso
          have hv'v_e : s(v', v) ∈ (Walk.cons h₁ (Walk.cons h₂
              (Walk.cons h₃ (Walk.cons h₄ r'')))).edges :=
            hp.2.mem_edges hv'_mem (Walk.end_mem_support _) hv'v
          rw [Walk.edges_cons, List.mem_cons, Walk.edges_cons, List.mem_cons] at hv'v_e
          have hnd_q := hp.1.of_cons.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd_q
          have hv'v_r : s(v', v) ∈ (Walk.cons h₃ (Walk.cons h₄ r'')).edges :=
            ((hv'v_e.resolve_left fun h ↦ by
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact huv' h'.symm; exact h₂.ne h'.symm]
              ).resolve_left fun h ↦ by
              rw [Sym2.eq_iff] at h
              rcases h with ⟨h', _⟩ | ⟨_, h'⟩
              · exact h₂.ne h'.symm
              · rcases (⟨v, Walk.end_mem_support _, h'⟩ :
                    ∃ z ∈ (Walk.cons h₃ (Walk.cons h₄ r'')).support, z = u') with ⟨_, hz, rfl⟩
                exact hnd_q.1 hz)
          have hrsnd := hp.1.of_cons.of_cons.eq_snd_of_mem_edges hv'v_r
          have hnd_r := hp.1.of_cons.of_cons.of_cons.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd_r
          rcases (⟨v, Walk.end_mem_support r'', by simpa using hrsnd⟩ :
              ∃ z ∈ r''.support, z = w₃) with ⟨_, hz, rfl⟩
          exact hnd_r.1 hz

/-- Exact characterization of non-linked nonadjacent pairs in `petersenTwoModel`: precisely the
four side-corner pairs `(0, 2), (2, 4), (4, 6), (6, 0)` and their reverses. -/
theorem not_isLinked_petersenTwo_iff {u v : Fin 8} (hne : u ≠ v)
    (hnadj : ¬ petersenTwoModel.Adj u v) :
    ¬ IsLinked petersenTwoModel u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨
      (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) := by
  have hcorner : ∀ a : Fin 8, (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6) →
      ¬ IsLinked petersenTwoModel a (a + 2) := by
    intro a ha hlink
    rw [isLinked_iff] at hlink
    rcases hlink with ⟨_, _, Q₁, _, hQ₁, _, hl₁, _, hev, _⟩
    have h4 : ∀ x : Fin 8, (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6) →
        petersenTwoModel.Adj x (x + 1) ∧ petersenTwoModel.Adj (x + 2) (x + 1) ∧
        (∀ y : Fin 8, petersenTwoModel.Adj x y → y = x + 1 ∨ y = x - 1) ∧
        (∀ y : Fin 8, petersenTwoModel.Adj (x + 2) y → y = x + 1 ∨ y = x + 3) ∧
        petersenTwoModel.Adj (x - 1) (x + 3) ∧ x ≠ x + 3 := by decide
    obtain ⟨hm1, hm2, hn1, hn2, huv', hne'⟩ := h4 a ha
    rw [length_eq_three_of_common_adj_pair Q₁ hQ₁ hl₁ hm1 hm2 hn1 hn2 huv' hne'] at hev
    exact (by decide : ¬ Even (3 : ℕ)) hev
  constructor
  · intro hnlink; by_contra hnot
    have he : ∀ a b : Fin 8, a ≠ b → ¬ petersenTwoModel.Adj a b →
        ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
           (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) ∨ (a = 6 ∧ b = 0) ∨ (a = 0 ∧ b = 6)) →
        hasInducedTail petersenTwoModel (List.finRange 8) 3 false a b = true := by decide
    have ho : ∀ a b : Fin 8, a ≠ b → ¬ petersenTwoModel.Adj a b →
        ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
           (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) ∨ (a = 6 ∧ b = 0) ∨ (a = 0 ∧ b = 6)) →
        hasInducedTail petersenTwoModel (List.finRange 8) 3 true a b = true := by decide
    exact hnlink (isLinked_of_hasInducedTails petersenTwoModel (List.finRange 8) hne hnadj
      (he u v hne hnadj hnot) (ho u v hne hnadj hnot))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first
      | exact hcorner 0 (by simp) | exact fun hl ↦ hcorner 0 (by simp) hl.symm
      | exact hcorner 2 (by simp) | exact fun hl ↦ hcorner 2 (by simp) hl.symm
      | exact hcorner 4 (by simp) | exact fun hl ↦ hcorner 4 (by simp) hl.symm
      | exact hcorner 6 (by simp) | exact fun hl ↦ hcorner 6 (by simp) hl.symm

private def petersenTwoModelRot2 : petersenTwoModel ≃g petersenTwoModel where
  toFun i := i + 2
  invFun i := i - 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    have h : ∀ i j : Fin 8, petersenTwoModel.Adj (i + 2) (j + 2) ↔
        petersenTwoModel.Adj i j := by decide
    intro i j; exact h i j

private lemma iso_petersenOne_of_extend_petersenTwo_04
    {V : Type*} {G : SimpleGraph V} (f : petersenTwo ↪g G) {v : V} (hv : v ∉ Set.range f)
    (hs : G.Adj v (f (fin8ToP2 0))) (ht : G.Adj v (f (fin8ToP2 4)))
    (honly : ∀ x, G.Adj v (f x) → x = fin8ToP2 0 ∨ x = fin8ToP2 4) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenOne) := by
  let toV : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)} → ↥(Set.range f ∪ {v}) := fun y ↦
    if hy : y.1 = ((0 : Fin 5), false) then ⟨v, Or.inr rfl⟩
    else ⟨f ⟨y.1, fun h ↦ h.elim hy y.2⟩, Or.inl ⟨_, rfl⟩⟩
  have hbij : Function.Bijective toV := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · dsimp [toV] at hab
      split_ifs at hab with ha hb hb
      · exact Subtype.ext (ha.trans hb.symm)
      · exact absurd ⟨_, (Subtype.ext_iff.mp hab).symm⟩ hv
      · exact absurd ⟨_, Subtype.ext_iff.mp hab⟩ hv
      · have h := f.injective (Subtype.ext_iff.mp hab)
        rw [Subtype.ext_iff] at h
        exact Subtype.ext h
    · rcases hw with ⟨⟨x, hx⟩, rfl⟩ | rfl
      · have hx0 : x ≠ ((0 : Fin 5), false) := fun h ↦ hx (Or.inl h)
        exact ⟨⟨x, fun h ↦ hx (Or.inr h)⟩, by simp [toV, hx0]⟩
      · exact ⟨⟨((0 : Fin 5), false), by decide⟩, by simp [toV]⟩
  let eqv := Equiv.ofBijective toV hbij
  refine ⟨⟨eqv.symm, fun {w₁ w₂} ↦ ?_⟩⟩
  suffices hrel : ∀ a b : {x : Fin 5 × Bool | x ≠ ((0 : Fin 5), true)},
      (G.induce (Set.range f ∪ {v})).Adj (eqv a) (eqv b) ↔ petersenOne.Adj a b by
    simpa using (hrel (eqv.symm w₁) (eqv.symm w₂)).symm
  have hiff : ∀ {z : Fin 5 × Bool}
      {hz : z ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set _)},
      G.Adj v (f ⟨z, hz⟩) ↔ z = ((1 : Fin 5), false) ∨ z = ((4 : Fin 5), false) := fun {z hz} ↦
    ⟨fun h ↦ by simpa [Subtype.ext_iff, fin8ToP2] using honly ⟨z, hz⟩ h,
     fun h ↦ by rcases h with rfl | rfl <;> [exact hs; exact ht]⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩
  change G.Adj (toV ⟨a, ha⟩).1 (toV ⟨b, hb⟩).1 ↔ petersenOne.Adj ⟨a, ha⟩ ⟨b, hb⟩
  rw [petersenOne_def]
  change G.Adj (toV ⟨a, ha⟩).1 (toV ⟨b, hb⟩).1 ↔ petersenGraph.Adj a b
  dsimp [toV]
  split_ifs with ha0 hb0 hb0
  · subst ha0 hb0; simp
  · subst ha0; rw [hiff]
    exact (by decide : ∀ x : Fin 5, ∀ c : Bool, (x, c) ≠ ((0 : Fin 5), true) →
      (((x, c) = ((1 : Fin 5), false) ∨ (x, c) = ((4 : Fin 5), false)) ↔
        petersenGraph.Adj ((0 : Fin 5), false) (x, c))) b.1 b.2 hb
  · subst hb0; rw [adj_comm, hiff]
    exact (by decide : ∀ x : Fin 5, ∀ c : Bool, (x, c) ≠ ((0 : Fin 5), true) →
      (((x, c) = ((1 : Fin 5), false) ∨ (x, c) = ((4 : Fin 5), false)) ↔
        petersenGraph.Adj (x, c) ((0 : Fin 5), false))) a.1 a.2 ha
  · change G.Adj (f ⟨a, _⟩) (f ⟨b, _⟩) ↔ petersenGraph.Adj a b
    rw [f.map_adj_iff, petersenTwo_def]; rfl

/-- Extending an induced copy of `petersenTwo` in `G` by a vertex `v` having exactly two
neighbors in the copy, at distance greater than $2$ in `petersenTwo`, yields an induced copy of
`petersenOne`. -/
theorem iso_petersenOne_of_extend_petersenTwo
    {V : Type*} {G : SimpleGraph V} (f : petersenTwo ↪g G) {v : V} (hv : v ∉ Set.range f)
    {s t : {x : Fin 5 × Bool |
      x ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))}}
    (hs : G.Adj v (f s)) (ht : G.Adj v (f t))
    (honly : ∀ x, G.Adj v (f x) → x = s ∨ x = t)
    (hdist : 2 < petersenTwo.edist s t) :
    Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenOne) := by
  have hdist' : 2 < petersenTwoModel.edist (petersenTwoEquivFin8 s) (petersenTwoEquivFin8 t) := by
    rwa [petersenTwoEquivFin8.edist_eq]
  rw [two_lt_edist_petersenTwo_iff] at hdist'
  have heq_fin8 : ∀ {a} {i : Fin 8}, petersenTwoEquivFin8 a = i → a = fin8ToP2 i := fun h ↦
    (petersenTwoEquivFin8.symm_apply_eq.mpr h.symm).symm
  have from_04 : ∀ (f' : petersenTwo ↪g G), Set.range f' = Set.range f →
      G.Adj v (f' (fin8ToP2 0)) → G.Adj v (f' (fin8ToP2 4)) →
      (∀ x, G.Adj v (f' x) → x = fin8ToP2 0 ∨ x = fin8ToP2 4) →
      Nonempty (G.induce (Set.range f ∪ {v}) ≃g petersenOne) := by
    intro f' hr h0 h4 ho
    obtain ⟨e⟩ := iso_petersenOne_of_extend_petersenTwo_04 f' (hr ▸ hv) h0 h4 ho
    rw [← hr]; exact ⟨e⟩
  let rot2 : petersenTwo ≃g petersenTwo :=
    petersenTwoEquivFin8.trans (petersenTwoModelRot2.trans petersenTwoEquivFin8.symm)
  have hr0 : rot2 (fin8ToP2 0) = fin8ToP2 2 := Subtype.ext rfl
  have hr4 : rot2 (fin8ToP2 4) = fin8ToP2 6 := Subtype.ext rfl
  rcases hdist' with ⟨hs0, ht4⟩ | ⟨hs4, ht0⟩ | ⟨hs2, ht6⟩ | ⟨hs6, ht2⟩
  · obtain rfl := heq_fin8 hs0; obtain rfl := heq_fin8 ht4
    exact from_04 f rfl hs ht honly
  · obtain rfl := heq_fin8 hs4; obtain rfl := heq_fin8 ht0
    exact from_04 f rfl ht hs fun x hx ↦ (honly x hx).symm
  · obtain rfl := heq_fin8 hs2; obtain rfl := heq_fin8 ht6
    refine from_04 (rot2.toEmbedding.trans f) (range_comp_iso rot2 f) ?_ ?_ fun x hx ↦ ?_
    · change G.Adj v (f (rot2 (fin8ToP2 0))); rwa [hr0]
    · change G.Adj v (f (rot2 (fin8ToP2 4))); rwa [hr4]
    · rcases honly (rot2 x) hx with h | h <;>
        [exact Or.inl (rot2.injective (h.trans hr0.symm));
         exact Or.inr (rot2.injective (h.trans hr4.symm))]
  · obtain rfl := heq_fin8 hs6; obtain rfl := heq_fin8 ht2
    refine from_04 (rot2.toEmbedding.trans f) (range_comp_iso rot2 f) ?_ ?_ fun x hx ↦ ?_
    · change G.Adj v (f (rot2 (fin8ToP2 0))); rwa [hr0]
    · change G.Adj v (f (rot2 (fin8ToP2 4))); rwa [hr4]
    · rcases honly (rot2 x) hx with h | h <;>
        [exact Or.inr (rot2.injective (h.trans hr4.symm));
         exact Or.inl (rot2.injective (h.trans hr0.symm))]

/-- Corollary of `iso_petersenOne_of_extend_petersenTwo` producing an induced embedding
`petersenOne ↪g G`. -/
theorem embedding_petersenOne_of_extend_petersenTwo
    {V : Type*} {G : SimpleGraph V} (f : petersenTwo ↪g G) {v : V} (hv : v ∉ Set.range f)
    {s t : {x : Fin 5 × Bool |
      x ∉ ({((0 : Fin 5), false), ((0 : Fin 5), true)} : Set (Fin 5 × Bool))}}
    (hs : G.Adj v (f s)) (ht : G.Adj v (f t))
    (honly : ∀ x, G.Adj v (f x) → x = s ∨ x = t)
    (hdist : 2 < petersenTwo.edist s t) :
    Nonempty (petersenOne ↪g G) := by
  obtain ⟨e⟩ := iso_petersenOne_of_extend_petersenTwo f hv hs ht honly hdist
  exact ⟨e.symm.toEmbedding.trans (Embedding.induce _)⟩

/-- In a pentagraph `G`, a $5$-hole `C` (indexed via `e : cycleGraph 5 ≃g G.induce C` with
$c_1 = e(0)$, $c_2 = e(1)$, $c_4 = e(3)$) together with three external vertices
$a_1, b_1, b_2 \notin C$ forming two short jumps $c_4\text{-}a_1\text{-}b_1\text{-}c_1$ and
$c_4\text{-}a_1\text{-}b_2\text{-}c_2$ yields an induced copy of $\mathcal{P}^2$ (`petersenTwo`)
in `G`. -/
theorem petersenTwo_embedding_of_fiveHole_common_stem
    {V : Type*} {G : SimpleGraph V} (hG : IsPentagraph G)
    {C : Set V} (e : cycleGraph 5 ≃g G.induce C)
    {a₁ b₁ b₂ : V} (ha₁ : a₁ ∉ C) (hb₁ : b₁ ∉ C) (hb₂ : b₂ ∉ C)
    (hca : G.Adj (e 3).1 a₁)
    (hab₁ : G.Adj a₁ b₁) (hbc₁ : G.Adj b₁ (e 0).1)
    (hab₂ : G.Adj a₁ b₂) (hbc₂ : G.Adj b₂ (e 1).1) :
    Nonempty (petersenTwo ↪g G) := by
  have he_adj : ∀ i j : Fin 5, G.Adj (e i).1 (e j).1 ↔ (cycleGraph 5).Adj i j :=
    fun i j ↦ e.map_adj_iff
  have huniq : ∀ {x : V}, x ∉ C → ∀ {i j : Fin 5},
      G.Adj x (e i).1 → G.Adj x (e j).1 → i = j := by
    intro x hx i j hxi hxj; by_contra hij
    have hc5 : ∀ a b : Fin 5, a ≠ b → (cycleGraph 5).Adj a b ∨
        ∃ k : Fin 5, k ≠ a ∧ k ≠ b ∧ (cycleGraph 5).Adj a k ∧ (cycleGraph 5).Adj k b := by decide
    rcases hc5 i j hij with hadj | ⟨k, hki, hkj, hik, hkj'⟩
    · exact absurd ((he_adj i j).mpr hadj) (not_adj_of_common_neighbor_of_pentagraph hG hxi hxj)
    · have hc := isCycle_four hxi ((he_adj i k).mpr hik) ((he_adj k j).mpr hkj') hxj.symm
        (fun h ↦ hx (h ▸ (e k).2)) (fun h ↦ hij (e.injective (Subtype.ext h)))
      have h5 := hG.five_le_length_of_isCycle hc
      simp at h5
  have hb12 : b₁ ≠ b₂ := by
    rintro rfl; exact (by decide : (0 : Fin 5) ≠ 1) (huniq hb₁ hbc₁ hbc₂)
  have hnot_b12 : ¬ G.Adj b₁ b₂ := not_adj_of_common_neighbor_of_pentagraph hG hab₁ hab₂
  let isC : Fin 8 → Bool | 0 | 1 | 5 | 6 | 7 => true | _ => false
  let idx : Fin 8 → Fin 5 | 0 => 2 | 1 => 1 | 5 => 0 | 6 => 4 | 7 => 3 | _ => 0
  let u : Fin 8 → V
    | 0 => (e 2).1 | 1 => (e 1).1 | 2 => b₂ | 3 => a₁
    | 4 => b₁      | 5 => (e 0).1 | 6 => (e 4).1 | 7 => (e 3).1
  have hisC : ∀ a : Fin 8, isC a = true → a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
  have hnotC : ∀ a : Fin 8, isC a = false → a = 2 ∨ a = 3 ∨ a = 4 := by decide
  have huC : ∀ i : Fin 8, isC i = true → u i = (e (idx i)).1 := fun i hi ↦ by
    rcases hisC i hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hu_notC : ∀ i : Fin 8, isC i = false → u i ∉ C := fun i hi ↦ by
    rcases hnotC i hi with rfl | rfl | rfl <;> assumption
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_cases hi : isC i = true <;> by_cases hj : isC j = true
    · rw [huC i hi, huC j hj] at hij
      exact (by decide : ∀ a b : Fin 8, isC a = true → isC b = true → idx a = idx b → a = b)
        i j hi hj (e.injective (Subtype.ext hij))
    · exact absurd (hij ▸ huC i hi ▸ (e (idx i)).2) (hu_notC j (Bool.eq_false_iff.mpr hj))
    · exact absurd (hij.symm ▸ huC j hj ▸ (e (idx j)).2) (hu_notC i (Bool.eq_false_iff.mpr hi))
    · rcases hnotC i (Bool.eq_false_iff.mpr hi) with rfl | rfl | rfl <;>
      rcases hnotC j (Bool.eq_false_iff.mpr hj) with rfl | rfl | rfl <;> dsimp [u] at hij
      · rfl
      · exact absurd hij hab₂.ne.symm
      · exact absurd hij hb12.symm
      · exact absurd hij hab₂.ne
      · rfl
      · exact absurd hij hab₁.ne
      · exact absurd hij hb12
      · exact absurd hij hab₁.ne.symm
      · rfl
  have hOC : ∀ i : Fin 8, isC i = false → ∀ k : Fin 5,
      G.Adj (u i) (e k).1 ↔ (i = 2 ∧ k = 1) ∨ (i = 3 ∧ k = 3) ∨ (i = 4 ∧ k = 0) := by
    intro i hi k
    rcases hnotC i hi with rfl | rfl | rfl <;> dsimp only [u]
    · refine ⟨fun h ↦ Or.inl ⟨rfl, huniq hb₂ h hbc₂⟩, fun h ↦ ?_⟩
      rcases h with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact hbc₂ | exact absurd h' (by decide)
    · refine ⟨fun h ↦ Or.inr (Or.inl ⟨rfl, huniq ha₁ h hca.symm⟩), fun h ↦ ?_⟩
      rcases h with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ <;>
        first | exact hca.symm | exact absurd h' (by decide)
    · refine ⟨fun h ↦ Or.inr (Or.inr ⟨rfl, huniq hb₁ h hbc₁⟩), fun h ↦ ?_⟩
      rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ <;>
        first | exact hbc₁ | exact absurd h' (by decide)
  have hu_adj : ∀ i j : Fin 8, G.Adj (u i) (u j) ↔ petersenTwoModel.Adj i j := by
    intro i j
    by_cases hi : isC i = true <;> by_cases hj : isC j = true
    · rw [huC i hi, huC j hj, he_adj]
      exact (by decide : ∀ a b : Fin 8, isC a = true → isC b = true →
        ((cycleGraph 5).Adj (idx a) (idx b) ↔ petersenTwoModel.Adj a b)) i j hi hj
    · rw [adj_comm, petersenTwoModel.adj_comm, huC i hi, hOC j (Bool.eq_false_iff.mpr hj)]
      have hc1 : ∀ a b : Fin 8, isC a = true → isC b = false →
          (((b = 2 ∧ idx a = 1) ∨ (b = 3 ∧ idx a = 3) ∨ (b = 4 ∧ idx a = 0)) ↔
            petersenTwoModel.Adj b a) := by decide
      exact hc1 i j hi (Bool.eq_false_iff.mpr hj)
    · rw [huC j hj, hOC i (Bool.eq_false_iff.mpr hi)]
      have hc2 : ∀ a b : Fin 8, isC a = false → isC b = true →
          (((a = 2 ∧ idx b = 1) ∨ (a = 3 ∧ idx b = 3) ∨ (a = 4 ∧ idx b = 0)) ↔
            petersenTwoModel.Adj a b) := by decide
      exact hc2 i j (Bool.eq_false_iff.mpr hi) hj
    · rcases hnotC i (Bool.eq_false_iff.mpr hi) with rfl | rfl | rfl <;>
      rcases hnotC j (Bool.eq_false_iff.mpr hj) with rfl | rfl | rfl <;> dsimp [u]
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
      · exact iff_of_true hab₂.symm (by decide)
      · exact iff_of_false (fun h ↦ hnot_b12 h.symm) (by decide)
      · exact iff_of_true hab₂ (by decide)
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
      · exact iff_of_true hab₁ (by decide)
      · exact iff_of_false hnot_b12 (by decide)
      · exact iff_of_true hab₁.symm (by decide)
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
  exact ⟨petersenTwoEquivFin8.toEmbedding.trans ⟨⟨u, hu_inj⟩, hu_adj _ _⟩⟩

end PetersenTwoProps

end Papers.arxiv_2201_11505
