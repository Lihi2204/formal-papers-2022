module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Polynomial-Time Connected Components and Exact Fixed-Depth Elimination Forest Finder

For every fixed constant `d : ℕ`, this module provides:
1. Polynomial-time reachability (`reachableIn`) and connected component decomposition
   (`componentsOf`) on induced subgraphs `G[S]`.
2. An exact polynomial-time algorithm `findElimForest d G S` deciding `td(G[S]) ≤ d` and
   producing an explicit depth-`≤ d` elimination forest (`ValidElimTable d G S P`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Part 1: Reachability and connected components in `G[S]` -/

/-- One BFS expansion step inside the vertex subset `S` of `G`. -/
@[expose] def reachStep (G : Cslib.Complexity.Graph) (S R : List ℕ) : List ℕ :=
  S.filter fun u => R.any (· == u) || R.any fun w => isAdjB G w u

/-- The vertices of `S` reachable from `v` inside the induced subgraph `G[S]`. -/
@[expose] def reachableIn (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) : List ℕ :=
  (reachStep G S)^[S.length] (S.filter (· == v))

/-- Canonical list of connected components of `G[S]`: each component is represented once by its
first vertex in `S`. -/
@[expose] def componentsOf (G : Cslib.Complexity.Graph) (S : List ℕ) : List (List ℕ) :=
  (S.filter fun v => (reachableIn G S v).head? == some v).map (reachableIn G S)

theorem componentsOf_eq (G : Cslib.Complexity.Graph) (S : List ℕ) :
    componentsOf G S =
      ((S.filter fun v => (reachableIn G S v).head? == some v).map (reachableIn G S)) := rfl

private theorem reachStep_sublist (G : Cslib.Complexity.Graph) (S R : List ℕ) :
    List.Sublist (reachStep G S R) S :=
  List.filter_sublist

private theorem reachStep_iter_sublist (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) :
    ∀ k : ℕ, List.Sublist ((reachStep G S)^[k] (S.filter (· == v))) S
  | 0 => List.filter_sublist
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact reachStep_sublist G S _

theorem reachableIn_sublist (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) :
    List.Sublist (reachableIn G S v) S :=
  reachStep_iter_sublist G S v S.length

private theorem mem_reachStep_iter_iff (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) :
    ∀ k u, u ∈ (reachStep G S)^[k] (S.filter (· == v)) ↔
      ∃ (hv : v ∈ S) (hu : u ∈ S),
        ∃ p : (G.toSimpleGraph.induce {x | x ∈ S}).Walk ⟨v, hv⟩ ⟨u, hu⟩, p.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro u
    simp only [Function.iterate_zero_apply, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨hu, hu, SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨hv, hu, p, hp⟩
      cases p with
      | nil => exact ⟨hu, rfl⟩
      | cons _ _ => simp at hp
  | succ k ih =>
    intro u
    rw [Function.iterate_succ_apply', reachStep]
    simp only [List.mem_filter, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hu, ⟨w, hw, heq⟩ | ⟨w, hw, hadj⟩⟩
      · subst heq
        obtain ⟨hv, hu', p, hp⟩ := (ih w).1 hw
        exact ⟨hv, hu', p, Nat.le_succ_of_le hp⟩
      · obtain ⟨hv, hwS, p, hp⟩ := (ih w).1 hw
        have hadj' : (G.toSimpleGraph.induce {x | x ∈ S}).Adj ⟨w, hwS⟩ ⟨u, hu⟩ :=
          (isAdjB_eq_true_iff G w u).1 hadj
        exact ⟨hv, hu, p.append (SimpleGraph.Walk.cons hadj' .nil), by
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil]
          omega⟩
    · rintro ⟨hv, hu, p, hp⟩
      refine ⟨hu, ?_⟩
      cases hp_eq : p.length with
      | zero =>
        left
        refine ⟨u, (ih u).2 ⟨hv, hu, p, by omega⟩, rfl⟩
      | succ m =>
        cases p with
        | nil => simp at hp_eq
        | cons hadj_first q =>
          -- Take the penultimate vertex via `p.reverse`
          let hrev := (SimpleGraph.Walk.cons hadj_first q).reverse
          cases hrev_eq : hrev with
          | nil =>
            have h0 : hrev.length = 0 := by rw [hrev_eq]; rfl
            simp only [hrev, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h0
            omega
          | cons hadj_last q' =>
            right
            rename_i w_sub
            have hq_len : q'.reverse.length ≤ k := by
              have hl : hrev.length = m + 1 := by
                simp only [hrev, SimpleGraph.Walk.length_reverse]
                exact hp_eq
              rw [hrev_eq, SimpleGraph.Walk.length_cons] at hl
              rw [SimpleGraph.Walk.length_reverse]
              omega
            refine ⟨w_sub.1, (ih w_sub.1).2 ⟨hv, w_sub.2, q'.reverse, hq_len⟩, ?_⟩
            exact (isAdjB_eq_true_iff G w_sub.1 u).2 hadj_last.symm

theorem mem_reachableIn_iff (G : Cslib.Complexity.Graph) (S : List ℕ) (v u : ℕ) :
    u ∈ reachableIn G S v ↔
      ∃ (hv : v ∈ S) (hu : u ∈ S),
        (G.toSimpleGraph.induce {x | x ∈ S}).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  rw [reachableIn, mem_reachStep_iter_iff]
  constructor
  · rintro ⟨hv, hu, p, _⟩
    exact ⟨hv, hu, ⟨p⟩⟩
  · rintro ⟨hv, hu, ⟨p⟩⟩
    refine ⟨hv, hu, p.toPath.1, ?_⟩
    have hnd : (p.toPath.1.support.map Subtype.val).Nodup :=
      p.toPath.2.support_nodup.map Subtype.val_injective
    have hsub : (p.toPath.1.support.map Subtype.val).toFinset ⊆ S.toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact List.mem_toFinset.2 y.2
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map,
      SimpleGraph.Walk.length_support] at hcard
    have hle := List.toFinset_card_le S
    omega

theorem reachableIn_eq_of_mem {G : Cslib.Complexity.Graph} {S : List ℕ} {v u : ℕ}
    (hu : u ∈ reachableIn G S v) :
    reachableIn G S u = reachableIn G S v := by
  obtain ⟨hvS, huS, hvu⟩ := (mem_reachableIn_iff G S v u).1 hu
  cases hS : S with
  | nil => simp [hS] at hvS
  | cons a t =>
    have hlen : (a :: t).length = t.length + 1 := List.length_cons
    unfold reachableIn
    rw [hlen, Function.iterate_succ_apply', Function.iterate_succ_apply',
      reachStep, reachStep]
    refine List.filter_congr fun x hx => ?_
    have hl : (a :: t).filter (fun w =>
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == u))).any (· == w) ||
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == u))).any
          fun y => isAdjB G y w) = reachableIn G (a :: t) u := by
      unfold reachableIn
      rw [hlen, Function.iterate_succ_apply', reachStep]
    have hr : (a :: t).filter (fun w =>
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == v))).any (· == w) ||
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == v))).any
          fun y => isAdjB G y w) = reachableIn G (a :: t) v := by
      unfold reachableIn
      rw [hlen, Function.iterate_succ_apply', reachStep]
    have hiff : ∀ z : ℕ,
        (z ∈ reachableIn G (a :: t) u) ↔ (z ∈ reachableIn G (a :: t) v) := by
      intro z
      rw [mem_reachableIn_iff, mem_reachableIn_iff]
      have hvu' : (G.toSimpleGraph.induce {x | x ∈ a :: t}).Reachable ⟨v, hS ▸ hvS⟩ ⟨u, hS ▸ huS⟩ :=
        hS ▸ hvu
      constructor
      · rintro ⟨_, hz, huz⟩
        exact ⟨hS ▸ hvS, hz, hvu'.trans huz⟩
      · rintro ⟨_, hz, hvz⟩
        exact ⟨hS ▸ huS, hz, hvu'.symm.trans hvz⟩
    rw [Bool.eq_iff_iff]
    have h1 : (((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == u))).any (· == x) ||
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == u))).any
          fun y => isAdjB G y x) = true ↔ x ∈ reachableIn G (a :: t) u := by
      rw [← hl, List.mem_filter]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    have h2 : (((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == v))).any (· == x) ||
        ((reachStep G (a :: t))^[t.length] ((a :: t).filter (· == v))).any
          fun y => isAdjB G y x) = true ↔ x ∈ reachableIn G (a :: t) v := by
      rw [← hr, List.mem_filter]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [h1, h2, hiff x]

theorem mem_componentsOf_sublist {G : Cslib.Complexity.Graph} {S C : List ℕ}
    (hC : C ∈ componentsOf G S) : List.Sublist C S := by
  simp only [componentsOf, List.mem_map, List.mem_filter] at hC
  obtain ⟨v, _, rfl⟩ := hC
  exact reachableIn_sublist G S v

theorem mem_componentsOf_nonempty {G : Cslib.Complexity.Graph} {S C : List ℕ}
    (hC : C ∈ componentsOf G S) : C ≠ [] := by
  simp only [componentsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hC
  obtain ⟨v, ⟨_, hhead⟩, rfl⟩ := hC
  intro hnil
  rw [hnil] at hhead
  simp at hhead

theorem mem_componentsOf_connected {G : Cslib.Complexity.Graph} {S C : List ℕ}
    (hC : C ∈ componentsOf G S) {u w : ℕ} (hu : u ∈ C) (hw : w ∈ C) :
    (G.toSimpleGraph.induce {x | x ∈ C}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  simp only [componentsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hC
  obtain ⟨v, ⟨_, _⟩, rfl⟩ := hC
  obtain ⟨hvS, huS, hvu⟩ := (mem_reachableIn_iff G S v u).1 hu
  obtain ⟨_, hwS, hvw⟩ := (mem_reachableIn_iff G S v w).1 hw
  obtain ⟨p⟩ := hvu.symm.trans hvw
  have hmem : ∀ z ∈ p.support, z.1 ∈ reachableIn G S v := by
    intro z hz
    have hvz : (G.toSimpleGraph.induce {x | x ∈ S}).Reachable ⟨v, hvS⟩ z :=
      hvu.trans ⟨p.takeUntil z hz⟩
    exact (mem_reachableIn_iff G S v z.1).2 ⟨hvS, z.2, hvz⟩
  -- Transfer the walk `p` from `G[S]` into `G[reachableIn G S v]`
  have hwalk : ∀ (a b : {x // x ∈ S}) (q : (G.toSimpleGraph.induce {x | x ∈ S}).Walk a b),
      (∀ z ∈ q.support, z.1 ∈ reachableIn G S v) →
      (ha : a.1 ∈ reachableIn G S v) → (hb : b.1 ∈ reachableIn G S v) →
      (G.toSimpleGraph.induce {x | x ∈ reachableIn G S v}).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q
    induction q with
    | @nil a =>
      intro _ ha hb
      have : (⟨a.1, ha⟩ : {x // x ∈ reachableIn G S v}) = ⟨a.1, hb⟩ := rfl
      rw [this]
    | @cons a b c hadj q ih =>
      intro hq ha hc
      have hb : b.1 ∈ reachableIn G S v :=
        hq b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support q))
      have h1 : (G.toSimpleGraph.induce {x | x ∈ reachableIn G S v}).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ :=
        hadj
      exact (SimpleGraph.Adj.reachable h1).trans
        (ih (fun z hz => hq z (List.mem_cons_of_mem a hz)) hb hc)
  exact hwalk ⟨u, huS⟩ ⟨w, hwS⟩ p hmem hu hw

theorem exists_unique_mem_componentsOf {G : Cslib.Complexity.Graph} {S : List ℕ}
    {u : ℕ} (hu : u ∈ S) :
    ∃ C ∈ componentsOf G S, u ∈ C ∧ ∀ C' ∈ componentsOf G S, u ∈ C' → C' = C := by
  have hu_self : u ∈ reachableIn G S u :=
    (mem_reachableIn_iff G S u u).2 ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
  cases hhead : (reachableIn G S u).head? with
  | none =>
    rw [List.head?_eq_none_iff] at hhead
    rw [hhead] at hu_self
    simp at hu_self
  | some r =>
    have hr_mem : r ∈ reachableIn G S u := List.mem_of_head? hhead
    have hrS : r ∈ S := (reachableIn_sublist G S u).subset hr_mem
    have heq : reachableIn G S r = reachableIn G S u := reachableIn_eq_of_mem hr_mem
    refine ⟨reachableIn G S r, ?_, heq ▸ hu_self, ?_⟩
    · simp only [componentsOf, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨r, ⟨hrS, heq.symm ▸ hhead⟩, rfl⟩
    · intro C' hC' huC'
      simp only [componentsOf, List.mem_map, List.mem_filter, beq_iff_eq] at hC'
      obtain ⟨v, _, rfl⟩ := hC'
      rw [← reachableIn_eq_of_mem huC', heq]

theorem componentsOf_disjoint {G : Cslib.Complexity.Graph} {S : List ℕ} (hS : S.Nodup) :
    (componentsOf G S).Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) := by
  unfold componentsOf
  rw [List.pairwise_map]
  refine (hS.filter _).imp_of_mem fun {v₁ v₂} hv₁ hv₂ hne x hx₁ hx₂ => ?_
  simp only [List.mem_filter, beq_iff_eq] at hv₁ hv₂
  have h1 := reachableIn_eq_of_mem hx₁
  have h2 := reachableIn_eq_of_mem hx₂
  have heq : reachableIn G S v₁ = reachableIn G S v₂ := h1.symm.trans h2
  rw [heq] at hv₁
  have hsome : some v₁ = some v₂ := hv₁.2.symm.trans hv₂.2
  exact hne (Option.some.inj hsome)

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat))
      (encList encNat) := by
  unfold reachStep
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hS : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.filterWithInput hS ?_
  let enc2 := encPair encIn encNat
  have hG2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.1.1) enc2 encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hR2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
      enc2 (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hu2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.2) enc2 encNat :=
    ComputableInPolyTime.snd _ _
  have hany1 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2.any (· == q.2))
      enc2 encBool :=
    ComputableInPolyTime.anyWithInput hR2
      (poly_binary_beq (ComputableInPolyTime.snd _ _) (hu2.comp (ComputableInPolyTime.fst _ _)))
  have hany2 : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        q.1.2.any fun w => isAdjB q.1.1.1 w q.2) enc2 encBool := by
    refine ComputableInPolyTime.anyWithInput hR2 ?_
    exact computableInPolyTime_isAdjB.comp
      (((hG2.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
        (hu2.comp (ComputableInPolyTime.fst _ _)))
  exact poly_bool_or hany1 hany2

theorem computableInPolyTime_reachableIn :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => reachableIn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat)
      (encList encNat) := by
  unfold reachableIn
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hpar : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1)
      encIn (encPair encGraph (encList encNat)) := ComputableInPolyTime.fst _ _
  have hS : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := (ComputableInPolyTime.snd _ _).comp hpar
  have hcount : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
      encIn encUnary := (ComputableInPolyTime.length_list encNat).comp hS
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.filter (· == p.2))
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hS
      (poly_binary_beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  exact (ComputableInPolyTime.iterateWith_spec
    (step := fun gs R => reachStep gs.1 gs.2 R)
    hpar hcount hinit computableInPolyTime_reachStep
    (fun p _ state => List.Sublist state p.1.2)
    (fun _ => List.filter_sublist)
    (fun _ _ _ _ _ => reachStep_sublist _ _ _)
    hS.polyBounded_length
    (fun _ _ _ _ hsub => length_encList_sublist encNat hsub)).1

theorem computableInPolyTime_componentsOf :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => componentsOf p.1 p.2)
      (encPair encGraph (encList encNat))
      (encList (encList encNat)) := by
  unfold componentsOf
  let encIn := encPair encGraph (encList encNat)
  have hS : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.2)
      encIn (encList encNat) := ComputableInPolyTime.snd _ _
  have hreps : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        p.2.filter fun v => (reachableIn p.1 p.2 v).head? == some v)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hS ?_
    have hhead : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => (reachableIn q.1.1 q.1.2 q.2).head?)
        (encPair encIn encNat) (encOption encNat) :=
      (ComputableInPolyTime.head? encNat).comp computableInPolyTime_reachableIn
    have hsome : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => some q.2)
        (encPair encIn encNat) (encOption encNat) :=
      (ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.beq hhead hsome
  exact ComputableInPolyTime.mapWithInput hreps computableInPolyTime_reachableIn

/-! ### Part 2: Exact polynomial-time elimination forest finder for fixed depth `d` -/

/-- Specification of a parent-table list `P` representing a valid depth-`≤ d` elimination forest
of the induced subgraph `G[S]`. -/
@[expose] def ValidElimTable (d : ℕ) (G : Cslib.Complexity.Graph) (S : List ℕ)
    (P : List (ℕ × ℕ)) : Prop :=
  (P.map Prod.fst).Nodup ∧
  (∀ v, v ∈ P.map Prod.fst ↔ v ∈ S) ∧
  (∀ v ∈ S, (ElimForestData.mk P d).parentOf v ∈ S) ∧
  (∀ v ∈ S, ∃ m < d,
    (ElimForestData.mk P d).parentOf ((ElimForestData.mk P d).parentOf^[m] v) =
      (ElimForestData.mk P d).parentOf^[m] v) ∧
  (∀ u ∈ S, ∀ v ∈ S, G.toSimpleGraph.Adj u v →
    (ElimForestData.mk P d).IsAncestor u v ∨ (ElimForestData.mk P d).IsAncestor v u)

/-- Exact polynomial-time algorithm for fixed depth `d`: returns `some P` with
`ValidElimTable d G S P` iff `td(G[S]) ≤ d`. -/
@[expose] def findElimForest : ℕ → Cslib.Complexity.Graph → List ℕ → Option (List (ℕ × ℕ))
  | 0, _, S => if S.isEmpty then some [] else none
  | d + 1, G, S =>
    let comps := componentsOf G S
    let solved := comps.map fun C =>
      (C.find? fun r => (findElimForest d G (C.filter (· != r))).isSome).elim none fun r =>
        (findElimForest d G (C.filter (· != r))).elim none fun sub =>
          some ((r, r) :: sub.map fun p => if p.1 == p.2 then (p.1, r) else p)
    if solved.all Option.isSome then
      some (solved.flatMap fun o => o.getD [])
    else
      none

theorem computableInPolyTime_findElimForest : ∀ d : ℕ,
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => findElimForest d p.1 p.2)
      (encPair encGraph (encList encNat))
      (encOption (encList (encPair encNat encNat)))
  | 0 => by
    unfold findElimForest
    have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp
      (ComputableInPolyTime.snd encGraph (encList encNat))
    exact hemp.ite
      (ComputableInPolyTime.const (encOut := encOption (encList (encPair encNat encNat)))
        (some []))
      (ComputableInPolyTime.const (encOut := encOption (encList (encPair encNat encNat))) none)
  | d + 1 => by
    have ih := computableInPolyTime_findElimForest d
    let encIn := encPair encGraph (encList encNat)
    let encP := encList (encPair encNat encNat)
    let encOP := encOption encP
    have hcomps := computableInPolyTime_componentsOf
    have hsub : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
          findElimForest d q.1.1.1 (q.1.2.filter (· != q.2)))
        (encPair (encPair encIn (encList encNat)) encNat) encOP := by
      have hG : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.1.1)
          (encPair (encPair encIn (encList encNat)) encNat) encGraph :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hC : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2)
          (encPair (encPair encIn (encList encNat)) encNat) (encList encNat) :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hfilt : ComputableInPolyTime
          (fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => q.1.2.filter (· != q.2))
          (encPair (encPair encIn (encList encNat)) encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput hC ?_
        let encQ := encPair (encPair encIn (encList encNat)) encNat
        have hne := poly_bool_not
          (poly_binary_beq (ComputableInPolyTime.snd encQ encNat)
            ((ComputableInPolyTime.snd (encPair encIn (encList encNat)) encNat).comp
              (ComputableInPolyTime.fst encQ encNat)))
        exact hne.of_enc_eq fun _ => congrArg encBool (by simp [bne])
      exact ih.comp (hG.prod hfilt)
    have hsolved : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List ℕ =>
          (componentsOf p.1 p.2).map fun C =>
            (C.find? fun r => (findElimForest d p.1 (C.filter (· != r))).isSome).elim none fun r =>
              (findElimForest d p.1 (C.filter (· != r))).elim none fun sub =>
                some ((r, r) :: sub.map fun q => if q.1 == q.2 then (q.1, r) else q))
        encIn (encList encOP) := by
      refine ComputableInPolyTime.mapWithInput hcomps ?_
      have hfind : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
            q.2.find? fun r => (findElimForest d q.1.1 (q.2.filter (· != r))).isSome)
          (encPair encIn (encList encNat)) (encOption encNat) :=
        ComputableInPolyTime.findWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.optionIsSome hsub)
      refine hfind.optionElimWithInput (ComputableInPolyTime.const none) ?_
      refine hsub.optionElimWithInput (ComputableInPolyTime.const none) ?_
      have hr : ComputableInPolyTime
          (fun z : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × List (ℕ × ℕ) => z.1.2)
          (encPair (encPair (encPair encIn (encList encNat)) encNat) encP) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hmap : ComputableInPolyTime
          (fun z : (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × List (ℕ × ℕ) =>
            z.2.map fun q => if q.1 == q.2 then (q.1, z.1.2) else q)
          (encPair (encPair (encPair encIn (encList encNat)) encNat) encP) encP := by
        let encZ := encPair (encPair (encPair encIn (encList encNat)) encNat) encP
        refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
        have hq1 := (ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encZ (encPair encNat encNat))
        have hq2 := (ComputableInPolyTime.snd encNat encNat).comp
          (ComputableInPolyTime.snd encZ (encPair encNat encNat))
        have hr' := hr.comp (ComputableInPolyTime.fst encZ (encPair encNat encNat))
        exact (poly_binary_beq hq1 hq2).ite (hq1.prod hr')
          (ComputableInPolyTime.snd encZ (encPair encNat encNat))
      exact (ComputableInPolyTime.optionSome encP).comp
        (ComputableInPolyTime.cons' (hr.prod hr) hmap)
    have hall : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List ℕ =>
          ((componentsOf p.1 p.2).map fun C =>
            (C.find? fun r => (findElimForest d p.1 (C.filter (· != r))).isSome).elim none fun r =>
              (findElimForest d p.1 (C.filter (· != r))).elim none fun sub =>
                some ((r, r) :: sub.map fun q => if q.1 == q.2 then (q.1, r) else q)).all
            Option.isSome)
        encIn encBool :=
      computableInPolyTime_allWithInput hsolved
        (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.snd _ _))
    have hflat : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List ℕ =>
          ((componentsOf p.1 p.2).map fun C =>
            (C.find? fun r => (findElimForest d p.1 (C.filter (· != r))).isSome).elim none fun r =>
              (findElimForest d p.1 (C.filter (· != r))).elim none fun sub =>
                some ((r, r) :: sub.map fun q => if q.1 == q.2 then (q.1, r) else q)).flatMap
            fun o => o.getD [])
        encIn encP :=
      ComputableInPolyTime.flatMapWithInput hsolved
        (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const []))
    exact hall.ite ((ComputableInPolyTime.optionSome encP).comp hflat)
      (ComputableInPolyTime.const none)

private theorem parentOf_append_of_mem_left {P₁ P₂ : List (ℕ × ℕ)} {d v : ℕ}
    (hv : v ∈ P₁.map Prod.fst) :
    (ElimForestData.mk (P₁ ++ P₂) d).parentOf v = (ElimForestData.mk P₁ d).parentOf v := by
  simp only [ElimForestData.parentOf_eq, List.find?_append]
  cases hf : P₁.find? (fun p => p.1 == v) with
  | some p => simp
  | none =>
    exfalso
    rw [List.mem_map] at hv
    obtain ⟨q, hq, rfl⟩ := hv
    have hnone := List.find?_eq_none.1 hf q hq
    simp at hnone

private theorem parentOf_append_of_not_mem_left {P₁ P₂ : List (ℕ × ℕ)} {d v : ℕ}
    (hv : v ∉ P₁.map Prod.fst) :
    (ElimForestData.mk (P₁ ++ P₂) d).parentOf v = (ElimForestData.mk P₂ d).parentOf v := by
  simp only [ElimForestData.parentOf_eq, List.find?_append]
  have hf : P₁.find? (fun p => p.1 == v) = none := by
    rw [List.find?_eq_none]
    intro q hq heq
    simp only [beq_iff_eq] at heq
    exact hv (List.mem_map.2 ⟨q, hq, heq⟩)
  rw [hf, Option.none_or]

private theorem parentOf_rehang_eq {sub : List (ℕ × ℕ)} {d r v : ℕ} (hr : r ∉ sub.map Prod.fst) :
    let P := (r, r) :: sub.map fun p => if p.1 == p.2 then (p.1, r) else p
    (ElimForestData.mk P (d + 1)).parentOf v =
      if v = r then r
      else if (ElimForestData.mk sub d).parentOf v = v then
        if v ∈ sub.map Prod.fst then r else v
      else (ElimForestData.mk sub d).parentOf v := by
  intro P
  by_cases hvr : v = r
  · subst hvr
    simp [P, ElimForestData.parentOf_eq]
  · simp only [hvr, ↓reduceIte, P, ElimForestData.parentOf_eq, List.find?_cons]
    have hne : (r == v) = false := beq_false_of_ne (Ne.symm hvr)
    simp only [hne]
    have hfind : ∀ l : List (ℕ × ℕ),
        (l.map fun p => if p.1 == p.2 then (p.1, r) else p).find? (fun p => p.1 == v) =
        (l.find? (fun p => p.1 == v)).map (fun p => if p.1 == p.2 then (p.1, r) else p) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.find?_cons]
        have hf1 : (if a.1 == a.2 then (a.1, r) else a).1 = a.1 := by
          split <;> rfl
        rw [hf1]
        cases ha : (a.1 == v)
        · exact ih
        · rfl
    rw [hfind sub]
    have hsf_cases : sub.find? (fun p => p.1 == v) = none ∨
        ∃ q, sub.find? (fun p => p.1 == v) = some q := by
      cases sub.find? (fun p => p.1 == v) <;> simp
    rcases hsf_cases with hsf | ⟨q, hsf⟩
    · simp only [hsf]
      have hnot : v ∉ sub.map Prod.fst := by
        intro hv
        rw [List.mem_map] at hv
        obtain ⟨q, hq, rfl⟩ := hv
        have := List.find?_eq_none.1 hsf q hq
        simp at this
      simp [hnot]
    · simp only [hsf]
      have hqmem : q ∈ sub := List.mem_of_find?_eq_some hsf
      have hq1 : q.1 = v := beq_iff_eq.1 (List.find?_some (p := fun p : ℕ × ℕ => p.1 == v) hsf)
      have hvmem : v ∈ sub.map Prod.fst := List.mem_map.2 ⟨q, hqmem, hq1⟩
      simp only [Option.map_some, hvmem, ↓reduceIte]
      by_cases hq12 : q.1 = q.2
      · have hq2 : q.2 = v := hq12.symm.trans hq1
        simp [hq12, hq2]
      · have hq2 : q.2 ≠ v := fun h => hq12 (hq1.trans h.symm)
        have hbf : (q.1 == q.2) = false := beq_false_of_ne hq12
        simp [hbf, hq2]

theorem findElimForest_sound : ∀ d G S P, S.Nodup →
    findElimForest d G S = some P → ValidElimTable d G S P
  | 0, G, S, P, _, h => by
    simp only [findElimForest] at h
    split at h
    · rename_i hemp
      have hnil : S = [] := List.isEmpty_iff.1 hemp
      subst hnil
      injection h with hP
      subst hP
      refine ⟨List.nodup_nil, by simp, by simp, by simp, by simp⟩
    · simp at h
  | d + 1, G, S, P, hS, h => by
    simp only [findElimForest] at h
    split at h
    · rename_i hall
      injection h with hP
      subst hP
      set comps := componentsOf G S
      set solveC : List ℕ → Option (List (ℕ × ℕ)) := fun C =>
        (C.find? fun r => (findElimForest d G (C.filter (· != r))).isSome).elim none fun r =>
          (findElimForest d G (C.filter (· != r))).elim none fun sub =>
            some ((r, r) :: sub.map fun p => if p.1 == p.2 then (p.1, r) else p)
      have hall' : ∀ C ∈ comps, (solveC C).isSome = true := by
        intro C hC
        have h1 := List.all_eq_true.1 hall (solveC C) (List.mem_map.2 ⟨C, hC, rfl⟩)
        exact h1
      -- Each component's solution satisfies `ValidElimTable (d + 1) G C _`
      have hcomp_valid : ∀ C ∈ comps, ValidElimTable (d + 1) G C ((solveC C).getD []) := by
        intro C hC
        have hsome := hall' C hC
        have hCsub : List.Sublist C S := mem_componentsOf_sublist hC
        have hCnd : C.Nodup := hCsub.nodup hS
        cases hfc : C.find? (fun r => (findElimForest d G (C.filter (· != r))).isSome) with
        | none =>
          simp [solveC, hfc] at hsome
        | some r =>
          have hrC : r ∈ C := List.mem_of_find?_eq_some hfc
          have hr_some : (findElimForest d G (C.filter (· != r))).isSome = true :=
            List.find?_some (p := fun r => (findElimForest d G (C.filter (· != r))).isSome) hfc
          cases hsub : findElimForest d G (C.filter (· != r)) with
          | none => simp [hsub] at hr_some
          | some sub =>
            have hval := findElimForest_sound d G (C.filter (· != r)) sub (hCnd.filter _) hsub
            obtain ⟨hnd_sub, hkeys_sub, hcl_sub, hreach_sub, hedge_sub⟩ := hval
            have hr_notin : r ∉ sub.map Prod.fst := by
              rw [hkeys_sub, List.mem_filter]
              simp
            set Pc := (r, r) :: sub.map fun p => if p.1 == p.2 then (p.1, r) else p
            have hgetD : (solveC C).getD [] = Pc := by
              simp [solveC, hfc, hsub, Pc]
            rw [hgetD]
            have hmap_fst : Pc.map Prod.fst = r :: sub.map Prod.fst := by
              simp only [Pc, List.map_cons, List.map_map]
              congr 1
              refine List.map_congr_left fun p _ => ?_
              simp only [Function.comp_apply]
              split <;> rfl
            have hkeys : ∀ v, v ∈ Pc.map Prod.fst ↔ v ∈ C := by
              intro v
              rw [hmap_fst, List.mem_cons, hkeys_sub, List.mem_filter, bne_iff_ne]
              constructor
              · rintro (rfl | ⟨hvC, _⟩)
                · exact hrC
                · exact hvC
              · intro hvC
                by_cases hvr : v = r
                · exact Or.inl hvr
                · exact Or.inr ⟨hvC, hvr⟩
            have hnd_Pc : (Pc.map Prod.fst).Nodup := by
              rw [hmap_fst]
              exact List.nodup_cons.2 ⟨hr_notin, hnd_sub⟩
            have hpar := fun v => parentOf_rehang_eq (d := d) (v := v) hr_notin
            have hcl_Pc : ∀ v ∈ C, (ElimForestData.mk Pc (d + 1)).parentOf v ∈ C := by
              intro v hvC
              rw [hpar v]
              by_cases hvr : v = r
              · simp [hvr, hrC]
              · have hv_sub : v ∈ C.filter (· != r) := by
                  simp [hvC, hvr]
                have hv_keys : v ∈ sub.map Prod.fst := (hkeys_sub v).2 hv_sub
                simp only [hvr, ↓reduceIte, hv_keys]
                split
                · exact hrC
                · exact (List.mem_filter.1 (hcl_sub v hv_sub)).1
            have hiter_sub : ∀ (m : ℕ) (v : ℕ), v ∈ C.filter (· != r) →
                (∀ j < m, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[j] v) ≠
                    (ElimForestData.mk sub d).parentOf^[j] v) →
                (ElimForestData.mk Pc (d + 1)).parentOf^[m] v =
                  (ElimForestData.mk sub d).parentOf^[m] v := by
              intro m
              induction m with
              | zero => intro _ _ _; rfl
              | succ m ih =>
                intro v hv hneq
                have hprev := ih v hv (fun j hj => hneq j (Nat.lt_succ_of_lt hj))
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev]
                set w := (ElimForestData.mk sub d).parentOf^[m] v
                have hw_sub : w ∈ C.filter (· != r) := by
                  clear hprev hneq ih
                  induction m with
                  | zero => exact hv
                  | succ k ihk =>
                    dsimp only [w] at ihk ⊢
                    rw [Function.iterate_succ_apply']
                    exact hcl_sub _ ihk
                have hwr : w ≠ r := bne_iff_ne.1 (List.mem_filter.1 hw_sub).2
                have hw_neq : (ElimForestData.mk sub d).parentOf w ≠ w :=
                  hneq m (Nat.lt_succ_self m)
                rw [hpar w]
                simp [hwr, hw_neq]
            have hanc_r : ∀ v ∈ C, (ElimForestData.mk Pc (d + 1)).IsAncestor r v := by
              intro v hvC
              by_cases hvr : v = r
              · subst hvr; exact ⟨0, rfl⟩
              · have hv_sub : v ∈ C.filter (· != r) := by simp [hvC, hvr]
                obtain ⟨m, hm, hroot⟩ := hreach_sub v hv_sub
                -- Take minimal m₀ ≤ m reaching a root of `sub`
                have hex : ∃ k, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[k] v) =
                    (ElimForestData.mk sub d).parentOf^[k] v := ⟨m, hroot⟩
                classical
                let m₀ := Nat.find hex
                have hm₀_eq : (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[m₀] v) =
                    (ElimForestData.mk sub d).parentOf^[m₀] v := Nat.find_spec hex
                have hm₀_min : ∀ j < m₀, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[j] v) ≠
                    (ElimForestData.mk sub d).parentOf^[j] v := fun j hj => Nat.find_min hex hj
                have hit := hiter_sub m₀ v hv_sub hm₀_min
                have hcl_iter :
                    ∀ k, (ElimForestData.mk sub d).parentOf^[k] v ∈ C.filter (· != r) := by
                  intro k
                  induction k with
                  | zero => exact hv_sub
                  | succ k ihk =>
                    rw [Function.iterate_succ_apply']
                    exact hcl_sub _ ihk
                have hw_sub := hcl_iter m₀
                have hwr : (ElimForestData.mk sub d).parentOf^[m₀] v ≠ r :=
                  bne_iff_ne.1 (List.mem_filter.1 hw_sub).2
                have hw_keys : (ElimForestData.mk sub d).parentOf^[m₀] v ∈ sub.map Prod.fst :=
                  (hkeys_sub _).2 hw_sub
                refine ⟨m₀ + 1, ?_⟩
                rw [Function.iterate_succ_apply', hit, hpar _]
                simp [hwr, hm₀_eq, hw_keys]
            have hreach_Pc : ∀ v ∈ C, ∃ m < d + 1,
                (ElimForestData.mk Pc (d + 1)).parentOf
                  ((ElimForestData.mk Pc (d + 1)).parentOf^[m] v) =
                  (ElimForestData.mk Pc (d + 1)).parentOf^[m] v := by
              intro v hvC
              by_cases hvr : v = r
              · subst hvr
                refine ⟨0, Nat.zero_lt_succ d, ?_⟩
                dsimp only [Function.iterate_zero_apply]; rw [hpar v]; simp
              · have hv_sub : v ∈ C.filter (· != r) := by simp [hvC, hvr]
                obtain ⟨m, hm, hroot⟩ := hreach_sub v hv_sub
                have hex : ∃ k, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[k] v) =
                    (ElimForestData.mk sub d).parentOf^[k] v := ⟨m, hroot⟩
                classical
                let m₀ := Nat.find hex
                have hm₀_le : m₀ ≤ m := Nat.find_min' hex hroot
                have hm₀_eq : (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[m₀] v) =
                    (ElimForestData.mk sub d).parentOf^[m₀] v := Nat.find_spec hex
                have hm₀_min : ∀ j < m₀, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[j] v) ≠
                    (ElimForestData.mk sub d).parentOf^[j] v := fun j hj => Nat.find_min hex hj
                have hit := hiter_sub m₀ v hv_sub hm₀_min
                have hcl_iter :
                    ∀ k, (ElimForestData.mk sub d).parentOf^[k] v ∈ C.filter (· != r) := by
                  intro k
                  induction k with
                  | zero => exact hv_sub
                  | succ k ihk =>
                    rw [Function.iterate_succ_apply']
                    exact hcl_sub _ ihk
                have hw_sub := hcl_iter m₀
                have hwr : (ElimForestData.mk sub d).parentOf^[m₀] v ≠ r :=
                  bne_iff_ne.1 (List.mem_filter.1 hw_sub).2
                have hw_keys := (hkeys_sub _).2 hw_sub
                have hstep : (ElimForestData.mk Pc (d + 1)).parentOf^[m₀ + 1] v = r := by
                  rw [Function.iterate_succ_apply', hit, hpar _]
                  simp [hwr, hm₀_eq, hw_keys]
                refine ⟨m₀ + 1, by omega, ?_⟩
                rw [hstep, hpar r]
                simp
            have hedge_Pc : ∀ u ∈ C, ∀ v ∈ C, G.toSimpleGraph.Adj u v →
                (ElimForestData.mk Pc (d + 1)).IsAncestor u v ∨
                (ElimForestData.mk Pc (d + 1)).IsAncestor v u := by
              intro u huC v hvC huv
              by_cases hur : u = r
              · subst hur; exact Or.inl (hanc_r v hvC)
              by_cases hvr : v = r
              · subst hvr; exact Or.inr (hanc_r u huC)
              have hu_sub : u ∈ C.filter (· != r) := by simp [huC, hur]
              have hv_sub : v ∈ C.filter (· != r) := by simp [hvC, hvr]
              have hlift : ∀ x ∈ C.filter (· != r), ∀ y ∈ C.filter (· != r),
                  (ElimForestData.mk sub d).IsAncestor x y →
                  (ElimForestData.mk Pc (d + 1)).IsAncestor x y := by
                intro x hx y hy ⟨m, hm⟩
                -- Take minimal m₀ such that sub-parent^[m₀] y = x
                have hex : ∃ k, (ElimForestData.mk sub d).parentOf^[k] y = x := ⟨m, hm⟩
                classical
                let m₀ := Nat.find hex
                have hm₀_eq : (ElimForestData.mk sub d).parentOf^[m₀] y = x := Nat.find_spec hex
                have hneq : ∀ j < m₀, (ElimForestData.mk sub d).parentOf
                    ((ElimForestData.mk sub d).parentOf^[j] y) ≠
                    (ElimForestData.mk sub d).parentOf^[j] y := by
                  intro j hj heq_j
                  have hstay : ∀ t, (ElimForestData.mk sub d).parentOf^[j + t] y =
                      (ElimForestData.mk sub d).parentOf^[j] y := by
                    intro t
                    induction t with
                    | zero => simp
                    | succ t iht =>
                      rw [← Nat.add_assoc, Function.iterate_succ_apply', iht, heq_j]
                  have hj_eq : (ElimForestData.mk sub d).parentOf^[j] y = x := by
                    have h := hstay (m₀ - j)
                    rw [Nat.add_sub_cancel' hj.le, hm₀_eq] at h
                    exact h.symm
                  exact Nat.find_min hex hj hj_eq
                exact ⟨m₀, (hiter_sub m₀ y hy hneq).trans hm₀_eq⟩
              rcases hedge_sub u hu_sub v hv_sub huv with h | h
              · exact Or.inl (hlift u hu_sub v hv_sub h)
              · exact Or.inr (hlift v hv_sub u hu_sub h)
            exact ⟨hnd_Pc, hkeys, hcl_Pc, hreach_Pc, hedge_Pc⟩
      -- Now combine `hcomp_valid` across all pairwise-disjoint components in `comps`
      set Plist := (comps.map solveC).flatMap fun o => o.getD []
      have hPlist_eq : Plist = comps.flatMap fun C => (solveC C).getD [] := by
        simp [Plist, List.flatMap_map]
      have hkeys_all : ∀ v, v ∈ Plist.map Prod.fst ↔ v ∈ S := by
        intro v
        rw [hPlist_eq, List.map_flatMap, List.mem_flatMap]
        constructor
        · rintro ⟨C, hC, hv⟩
          exact (mem_componentsOf_sublist hC).subset (((hcomp_valid C hC).2.1 v).1 hv)
        · intro hvS
          obtain ⟨C, hC, hvC, _⟩ := exists_unique_mem_componentsOf (G := G) hvS
          exact ⟨C, hC, ((hcomp_valid C hC).2.1 v).2 hvC⟩
      have hnd_all : (Plist.map Prod.fst).Nodup := by
        rw [hPlist_eq, List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun C hC => (hcomp_valid C hC).1, ?_⟩
        refine (componentsOf_disjoint hS).imp_of_mem fun {C₁ C₂} hC₁ hC₂ hdisj x hx₁ hx₂ =>
          hdisj x (((hcomp_valid C₁ hC₁).2.1 x).1 hx₁) (((hcomp_valid C₂ hC₂).2.1 x).1 hx₂)
      have hpar_comp : ∀ C ∈ comps, ∀ v ∈ C,
          (ElimForestData.mk Plist (d + 1)).parentOf v =
            (ElimForestData.mk ((solveC C).getD []) (d + 1)).parentOf v := by
        intro C hC v hvC
        have hdisj := componentsOf_disjoint (G := G) hS
        rw [hPlist_eq]
        -- Decompose `comps = L₁ ++ C :: L₂`
        obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hC
        have hnd_split : (L₁ ++ C :: L₂).Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) := by
          rw [← hsplit]; exact hdisj
        have hnotL₁ : v ∉ (L₁.flatMap fun D => (solveC D).getD []).map Prod.fst := by
          rw [List.map_flatMap, List.mem_flatMap]
          rintro ⟨D, hD, hvD⟩
          have hDmem : D ∈ comps := hsplit ▸ List.mem_append_left _ hD
          have hvD' : v ∈ D := ((hcomp_valid D hDmem).2.1 v).1 hvD
          have hpair := List.pairwise_append.1 hnd_split
          exact hpair.2.2 D hD C (List.mem_cons_self) v hvD' hvC
        have hv_inC : v ∈ ((solveC C).getD []).map Prod.fst := ((hcomp_valid C hC).2.1 v).2 hvC
        rw [hsplit, List.flatMap_append, List.flatMap_cons]
        rw [parentOf_append_of_not_mem_left hnotL₁, parentOf_append_of_mem_left hv_inC]
      have hiter_comp : ∀ C ∈ comps, ∀ (m : ℕ) (v : ℕ), v ∈ C →
          (ElimForestData.mk Plist (d + 1)).parentOf^[m] v =
            (ElimForestData.mk ((solveC C).getD []) (d + 1)).parentOf^[m] v := by
        intro C hC m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro v hvC
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v hvC]
          have hm_mem : (ElimForestData.mk ((solveC C).getD []) (d + 1)).parentOf^[m] v ∈ C := by
            clear ih
            induction m with
            | zero => exact hvC
            | succ k ihk =>
              rw [Function.iterate_succ_apply']
              exact (hcomp_valid C hC).2.2.1 _ ihk
          exact hpar_comp C hC _ hm_mem
      refine ⟨hnd_all, hkeys_all, ?_, ?_, ?_⟩
      · intro v hvS
        obtain ⟨C, hC, hvC, _⟩ := exists_unique_mem_componentsOf (G := G) hvS
        rw [hpar_comp C hC v hvC]
        exact (mem_componentsOf_sublist hC).subset ((hcomp_valid C hC).2.2.1 v hvC)
      · intro v hvS
        obtain ⟨C, hC, hvC, _⟩ := exists_unique_mem_componentsOf (G := G) hvS
        obtain ⟨m, hm, hroot⟩ := (hcomp_valid C hC).2.2.2.1 v hvC
        refine ⟨m, hm, ?_⟩
        rw [hiter_comp C hC m v hvC]
        have hm_mem : (ElimForestData.mk ((solveC C).getD []) (d + 1)).parentOf^[m] v ∈ C := by
          clear hroot hm
          induction m with
          | zero => exact hvC
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            exact (hcomp_valid C hC).2.2.1 _ ihk
        rw [hpar_comp C hC _ hm_mem, hroot]
      · intro u huS v hvS huv
        obtain ⟨C, hC, huC, _⟩ := exists_unique_mem_componentsOf (G := G) huS
        have hvC : v ∈ C := by
          simp only [componentsOf, List.mem_map, List.mem_filter] at hC
          obtain ⟨r, _, rfl⟩ := hC
          obtain ⟨hrS, huS', hru⟩ := (mem_reachableIn_iff G S r u).1 huC
          have huv' : (G.toSimpleGraph.induce {x | x ∈ S}).Adj ⟨u, huS'⟩ ⟨v, hvS⟩ := huv
          exact (mem_reachableIn_iff G S r v).2 ⟨hrS, hvS, hru.trans huv'.reachable⟩
        rcases (hcomp_valid C hC).2.2.2.2 u huC v hvC huv with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact Or.inl ⟨m, (hiter_comp C hC m v hvC).trans hm⟩
        · exact Or.inr ⟨m, (hiter_comp C hC m u huC).trans hm⟩
    · simp at h

theorem ValidElimTable.hasTreedepthLe {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    {P : List (ℕ × ℕ)} (h : ValidElimTable d G S P) :
    HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ S}) d := by
  obtain ⟨_, _, hcl, hreach, hedge⟩ := h
  let V := {v : ℕ // v ∈ S}
  let pV : V → V := fun x => ⟨(ElimForestData.mk P d).parentOf x.1, hcl x.1 x.2⟩
  have hiter_val : ∀ (m : ℕ) (x : V),
      (pV^[m] x).1 = (ElimForestData.mk P d).parentOf^[m] x.1 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (ElimForestData.mk P d).parentOf (ih x)
  let RF : RootedForest V := {
    parent := pV
    depthBound := d
    reachesRoot := fun x => by
      obtain ⟨m, hm, hpm⟩ := hreach x.1 x.2
      refine ⟨m, hm, Subtype.ext ?_⟩
      change (ElimForestData.mk P d).parentOf (pV^[m] x).1 = (pV^[m] x).1
      rwa [hiter_val m x]
  }
  refine ⟨RF, le_rfl, fun {x y} hxy => ?_⟩
  rcases hedge x.1 x.2 y.1 y.2 hxy with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, Subtype.ext ((hiter_val m y).trans hm)⟩
  · exact Or.inr ⟨m, Subtype.ext ((hiter_val m x).trans hm)⟩

private theorem rootedForest_rootOf_eq_of_reachable {V : Type*} {G : SimpleGraph V}
    {F : RootedForest V} (hF : ∀ {a b : V}, G.Adj a b → F.IsAncestor a b ∨ F.IsAncestor b a)
    {u v : V} (h : G.Reachable u v) :
    F.rootOf u = F.rootOf v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have h1 : F.rootOf a = F.rootOf b := by
      rcases hF hab with h | h
      · exact h.rootOf_eq
      · exact h.rootOf_eq.symm
    exact h1.trans ih

private theorem hasTreedepthLe_delete_root_of_connected {V : Type*} {G : SimpleGraph V}
    {d : ℕ} (hG : HasTreedepthLe G (d + 1)) (hconn : ∀ u v : V, G.Reachable u v)
    (v₀ : V) :
    ∃ r : V, HasTreedepthLe (G.induce {x | x ≠ r}) d := by
  classical
  obtain ⟨F, hFd, hFelim⟩ := hG
  let r := F.rootOf v₀
  have hall_root : ∀ x : V, F.rootOf x = r := fun x =>
    rootedForest_rootOf_eq_of_reachable hFelim (hconn x v₀)
  refine ⟨r, ?_⟩
  let W := {x : V // x ≠ r}
  let pW : W → W := fun x =>
    if h : F.parent x.1 = r then x else ⟨F.parent x.1, h⟩
  have hrank_pos : ∀ x : W, 1 ≤ F.rank x.1 := by
    intro x
    by_contra h0
    have hz : F.rank x.1 = 0 := by omega
    have hself := (F.rank_eq_zero_iff x.1).1 hz
    have hxr : x.1 = r := by
      rw [← F.rootOf_eq_self hself, hall_root x.1]
    exact x.2 hxr
  have hiter_pW : ∀ (m : ℕ) (x : W), m ≤ F.rank x.1 - 1 →
      (pW^[m] x).1 = F.parent^[m] x.1 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro x hm
      have hprev := ih x (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set y := pW^[m] x
      have hy_val : y.1 = F.parent^[m] x.1 := hprev
      have hy_rank : F.rank y.1 = F.rank x.1 - m := by
        rw [hy_val, F.rank_iterate]
      have hne_r : F.parent y.1 ≠ r := by
        intro heq
        have hr0 : F.rank (F.parent y.1) = 0 := by
          rw [heq, F.rank_eq_zero_iff]; exact F.parent_rootOf v₀
        have hy_ne : F.parent y.1 ≠ y.1 := by
          intro hself
          have := (F.rank_eq_zero_iff y.1).2 hself
          omega
        have := F.rank_parent_add_one hy_ne
        omega
      change (if h : F.parent y.1 = r then y else ⟨F.parent y.1, h⟩).1 = F.parent (F.parent^[m] x.1)
      simp only [hne_r, ↓reduceDIte]
      exact congrArg F.parent hy_val
  let FW : RootedForest W := {
    parent := pW
    depthBound := d
    reachesRoot := fun x => by
      have hr_lt : F.rank x.1 < d + 1 := lt_of_lt_of_le (F.rank_lt_depthBound x.1) hFd
      have hr_pos := hrank_pos x
      refine ⟨F.rank x.1 - 1, by omega, ?_⟩
      set y := pW^[F.rank x.1 - 1] x
      have hy_val : y.1 = F.parent^[F.rank x.1 - 1] x.1 := hiter_pW _ x le_rfl
      have hy_rank : F.rank y.1 = 1 := by
        rw [hy_val, F.rank_iterate]; omega
      have hy_ne : F.parent y.1 ≠ y.1 := by
        intro hself
        have := (F.rank_eq_zero_iff y.1).2 hself
        omega
      have hp_rank : F.rank (F.parent y.1) = 0 := by
        have := F.rank_parent_add_one hy_ne; omega
      have hp_eq_r : F.parent y.1 = r := by
        have hself := (F.rank_eq_zero_iff _).1 hp_rank
        rw [← F.rootOf_eq_self hself, F.rootOf_parent, hall_root y.1]
      change (if h : F.parent y.1 = r then y else ⟨F.parent y.1, h⟩) = y
      simp only [hp_eq_r, ↓reduceDIte]
  }
  refine ⟨FW, le_rfl, fun {x y} hxy => ?_⟩
  have hanc_lift : ∀ (a b : W), F.IsAncestor a.1 b.1 → FW.IsAncestor a b := by
    intro a b ⟨m, hm⟩
    have hm_le : m ≤ F.rank b.1 - 1 := by
      have ha_pos := hrank_pos a
      have hr_a : F.rank a.1 = F.rank b.1 - m := by rw [← hm, F.rank_iterate]
      omega
    exact ⟨m, Subtype.ext ((hiter_pW m b hm_le).trans hm)⟩
  rcases hFelim hxy with h | h
  · exact Or.inl (hanc_lift x y h)
  · exact Or.inr (hanc_lift y x h)

theorem findElimForest_complete : ∀ d G S, S.Nodup →
    HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ S}) d →
    (findElimForest d G S).isSome = true
  | 0, G, S, _, h => by
    rw [hasTreedepthLe_zero_iff] at h
    have hnil : S = [] := by
      cases S with
      | nil => rfl
      | cons a t => exact (h.false ⟨a, List.mem_cons_self⟩).elim
    simp [findElimForest, hnil]
  | d + 1, G, S, hS, h => by
    simp only [findElimForest]
    suffices hall : ((componentsOf G S).map fun C =>
        (C.find? fun r => (findElimForest d G (C.filter (· != r))).isSome).elim none fun r =>
          (findElimForest d G (C.filter (· != r))).elim none fun sub =>
            some ((r, r) :: sub.map fun p => if p.1 == p.2 then (p.1, r) else p)).all
        Option.isSome = true by
      simp only [hall, ↓reduceIte, Option.isSome_some]
    rw [List.all_eq_true]
    intro o ho
    rw [List.mem_map] at ho
    obtain ⟨C, hC, rfl⟩ := ho
    have hCsub : List.Sublist C S := mem_componentsOf_sublist hC
    have hCnd : C.Nodup := hCsub.nodup hS
    have hCne : C ≠ [] := mem_componentsOf_nonempty hC
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil C hCne
    -- Restrict `h` to `G[C]`
    have htdC : HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ C}) (d + 1) := by
      obtain ⟨F, hFd, hFelim⟩ := h
      have hsub := HasTreedepthLe.induce {x : {v // v ∈ S} | x.1 ∈ C} ⟨F, hFd, hFelim⟩
      -- Transfer along equivalence `{v // v ∈ C} ≃ {x : {v // v ∈ S} // x.1 ∈ C}`
      let e : {v // v ∈ C} ≃ {x : {v // v ∈ S} // x.1 ∈ C} :=
        { toFun := fun x => ⟨⟨x.1, hCsub.subset x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      obtain ⟨F', hF'd, hF'elim⟩ := hsub
      let p' : {v // v ∈ C} → {v // v ∈ C} := fun x => e.symm (F'.parent (e x))
      have hiter_e : ∀ m x, p'^[m] x = e.symm (F'.parent^[m] (e x)) := by
        intro m
        induction m with
        | zero => intro x; simp
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [p']
      let FC : RootedForest {v // v ∈ C} := {
        parent := p'
        depthBound := F'.depthBound
        reachesRoot := fun x => by
          obtain ⟨m, hm, hpm⟩ := F'.reachesRoot (e x)
          refine ⟨m, hm, ?_⟩
          rw [hiter_e m x]
          simp [p', hpm]
      }
      refine ⟨FC, hF'd, fun {x y} hxy => ?_⟩
      rcases hF'elim (u := e x) (v := e y) hxy with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨m, (hiter_e m y).trans (by rw [hm]; simp)⟩
      · exact Or.inr ⟨m, (hiter_e m x).trans (by rw [hm]; simp)⟩
    have hconn : ∀ u w : {v // v ∈ C},
        (G.toSimpleGraph.induce {v | v ∈ C}).Reachable u w :=
      fun u w => mem_componentsOf_connected hC u.2 w.2
    obtain ⟨r_sub, hr_td⟩ := hasTreedepthLe_delete_root_of_connected htdC hconn ⟨v₀, hv₀⟩
    -- Transfer `hr_td` to `G[C.filter (· != r_sub.1)]`
    have htd_filt :
        HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ C.filter (· != r_sub.1)}) d := by
      let e : {v // v ∈ C.filter (· != r_sub.1)} ≃ {x : {v // v ∈ C} // x ≠ r_sub} :=
        { toFun := fun x => ⟨⟨x.1, (List.mem_filter.1 x.2).1⟩, fun h =>
            (bne_iff_ne.1 (List.mem_filter.1 x.2).2) (congrArg Subtype.val h)⟩
          invFun := fun y => ⟨y.1.1, List.mem_filter.2 ⟨y.1.2,
            bne_iff_ne.2 fun h => y.2 (Subtype.ext h)⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      obtain ⟨F', hF'd, hF'elim⟩ := hr_td
      let p' : {v // v ∈ C.filter (· != r_sub.1)} → {v // v ∈ C.filter (· != r_sub.1)} :=
        fun x => e.symm (F'.parent (e x))
      have hiter_e : ∀ m x, p'^[m] x = e.symm (F'.parent^[m] (e x)) := by
        intro m
        induction m with
        | zero => intro x; simp
        | succ m ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          simp [p']
      let FF : RootedForest {v // v ∈ C.filter (· != r_sub.1)} := {
        parent := p'
        depthBound := F'.depthBound
        reachesRoot := fun x => by
          obtain ⟨m, hm, hpm⟩ := F'.reachesRoot (e x)
          refine ⟨m, hm, ?_⟩
          rw [hiter_e m x]
          simp [p', hpm]
      }
      refine ⟨FF, hF'd, fun {x y} hxy => ?_⟩
      rcases hF'elim (u := e x) (v := e y) hxy with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨m, (hiter_e m y).trans (by rw [hm]; simp)⟩
      · exact Or.inr ⟨m, (hiter_e m x).trans (by rw [hm]; simp)⟩
    have hr_ok : (findElimForest d G (C.filter (· != r_sub.1))).isSome = true :=
      findElimForest_complete d G (C.filter (· != r_sub.1)) (hCnd.filter _) htd_filt
    cases hfc : C.find? (fun r => (findElimForest d G (C.filter (· != r))).isSome) with
    | none =>
      have := List.find?_eq_none.1 hfc r_sub.1 r_sub.2
      simp [hr_ok] at this
    | some r =>
      have hok : (findElimForest d G (C.filter (· != r))).isSome = true :=
        List.find?_some (p := fun r => (findElimForest d G (C.filter (· != r))).isSome) hfc
      cases hf : findElimForest d G (C.filter (· != r)) with
      | none => simp [hf] at hok
      | some sub => simp [hf]

theorem findElimForest_isSome_iff {d : ℕ} {G : Cslib.Complexity.Graph} {S : List ℕ}
    (hS : S.Nodup) :
    (findElimForest d G S).isSome = true ↔
      HasTreedepthLe (G.toSimpleGraph.induce {v | v ∈ S}) d := by
  constructor
  · intro h
    cases hf : findElimForest d G S with
    | none => simp [hf] at h
    | some P => exact (findElimForest_sound d G S P hS hf).hasTreedepthLe
  · exact findElimForest_complete d G S hS


end

end Papers.arxiv_2208_12543
