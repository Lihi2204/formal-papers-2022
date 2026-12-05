module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Maximum Minimal Feedback Vertex Set: Core Definitions

Core graph-theoretic and computational definitions for `arXiv:2208.01953`
("Maximum Minimal Feedback Vertex Set: A Parameterized Perspective").

## Main definitions

* `Papers.arxiv_2208_01953.IsMinimalFeedbackVertexSet`: inclusion-minimal feedback vertex set on a
  `SimpleGraph`.
* `Papers.arxiv_2208_01953.IsMinimalVertexCover`: inclusion-minimal vertex cover on a
  `SimpleGraph`.
* `Papers.arxiv_2208_01953.optFVS`: maximum cardinality of a minimal feedback vertex set
  ($\mathsf{opt}(G)$).
* `Papers.arxiv_2208_01953.gapGraph`, `Papers.arxiv_2208_01953.figure1Graph`: the Figure 1
  family separating $\mathsf{fvs}(G) = 1$ and $\mathsf{vc}(G) = 2$ from $\mathsf{opt}(G) = m$.
* `Papers.arxiv_2208_01953.MaxMinFVSInstance`, `Papers.arxiv_2208_01953.MaxMinFVS`:
  the decision problem **Max Min FVS** on `Cslib.Complexity.Graph`.
* `Papers.arxiv_2208_01953.MaxMinVCInstance`, `Papers.arxiv_2208_01953.MaxMinVC`:
  the decision problem **Max Min VC** on `Cslib.Complexity.Graph`.
* `Papers.arxiv_2208_01953.ExtensionMaxMinFVSInstance`,
  `Papers.arxiv_2208_01953.IsValidExtensionInstance`,
  `Papers.arxiv_2208_01953.extensionGamma`,
  `Papers.arxiv_2208_01953.ExtensionMaxMinFVS`: the problem **Extension Max Min FVS**.

## Main results

* `Papers.arxiv_2208_01953.isMinimalFeedbackVertexSet_iff_private_cycle`: private-cycle
  characterization of minimal feedback vertex sets.
* `Papers.arxiv_2208_01953.exists_minimalFVS_card_ge_iff_witness`: disjoint forest-witness
  characterization of $\mathsf{opt}(G) \ge k$.
* `Papers.arxiv_2208_01953.feedbackVertexNum_le_optFVS`: $\mathsf{fvs}(G) \le \mathsf{opt}(G)$.
* `Papers.arxiv_2208_01953.acyclic_add_vertex_iff`: adding a vertex to an induced forest creates
  a cycle iff it has two distinct neighbors in the same connected component.
* `Papers.arxiv_2208_01953.card_indep_deg_ge_two_le_acyclic`: an independent set whose vertices
  each have at least two neighbors in $C$ and induce a forest with $C$ has size at most $|C|$.
* `Papers.arxiv_2208_01953.figure1Graph_stats`: verification of Figure 1 ($\mathsf{fvs} = 1$,
  $\mathsf{vc} = 2$, $\mathsf{opt} = 4$).
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM

section SimpleGraphDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A triangle in a simple graph witnesses that the graph is not acyclic. -/
theorem not_isAcyclic_of_triangle {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w)
    (hwu : G.Adj w u) : ¬ G.IsAcyclic := by
  intro hacyc
  have hpath : (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons hwu .nil)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [hvw.ne, huv.ne.symm, hwu.ne]
  have hnotmem : s(u, v) ∉ (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons hwu .nil)).edges := by
    intro hmem
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff] at hmem
    rcases hmem with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)
    · exact huv.ne h
    · exact hwu.ne h.symm
    · exact hwu.ne h.symm
    · exact hvw.ne h
  exact hacyc _ ((SimpleGraph.Walk.cons_isCycle_iff _ huv).mpr ⟨hpath, hnotmem⟩)

/-- A set `S` is a **minimal feedback vertex set** of `G` if `S` is a feedback vertex set and no
single vertex can be removed from `S` while remaining a feedback vertex set. -/
def IsMinimalFeedbackVertexSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsFeedbackVertexSet S ∧ ∀ v ∈ S, ¬ G.IsFeedbackVertexSet (S \ {v})

theorem isMinimalFeedbackVertexSet_iff {S : Set V} :
    IsMinimalFeedbackVertexSet G S ↔
      G.IsFeedbackVertexSet S ∧ ∀ v ∈ S, ¬ G.IsFeedbackVertexSet (S \ {v}) :=
  Iff.rfl

theorem IsMinimalFeedbackVertexSet.isFeedbackVertexSet {S : Set V}
    (h : IsMinimalFeedbackVertexSet G S) : G.IsFeedbackVertexSet S :=
  h.1

/-- Private-cycle characterization (`main.tex:140-141`): `S` is a minimal feedback vertex set iff
`G - S` is acyclic and for every `v ∈ S`, `G[(V \ S) ∪ {v}]` contains a cycle. -/
theorem isMinimalFeedbackVertexSet_iff_private_cycle {S : Set V} :
    IsMinimalFeedbackVertexSet G S ↔
      (G.induce Sᶜ).IsAcyclic ∧ ∀ v ∈ S, ¬ (G.induce (Sᶜ ∪ {v})).IsAcyclic := by
  rw [isMinimalFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff]
  refine and_congr_right fun _ => forall₂_congr fun v _ => ?_
  rw [SimpleGraph.isFeedbackVertexSet_iff, Set.compl_sdiff, Set.union_comm]

/-- Adding a vertex `v ∉ B` to an induced forest `G[B]` creates a cycle if and only if `v` has two
distinct neighbors in `B` belonging to the same connected component of `G[B]`. -/
theorem acyclic_add_vertex_iff {B : Set V} {v : V} (hv : v ∉ B)
    (hB : (G.induce B).IsAcyclic) :
    ¬ (G.induce (B ∪ {v})).IsAcyclic ↔
      ∃ x, ∃ hx : x ∈ B, ∃ y, ∃ hy : y ∈ B,
        x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧
          (G.induce B).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  let inc : G.induce B →g G.induce (B ∪ {v}) := (G.induceHomOfLE Set.subset_union_left).toHom
  have hinc_inj : Function.Injective inc := (G.induceHomOfLE Set.subset_union_left).injective
  constructor
  · intro hnot
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot
    obtain ⟨u, c, hc⟩ := hnot
    have hv_mem : (⟨v, Or.inr rfl⟩ : (B ∪ {v} : Set V)) ∈ c.support := by
      by_contra hnv
      have hsub : ∀ w ∈ c.support, w.1 ∈ B := by
        intro w hw
        rcases w.2 with hwB | hwv
        · exact hwB
        · exfalso
          exact hnv (by convert hw; exact Subtype.ext hwv.symm)
      have liftWalk : ∀ {a b : (B ∪ {v} : Set V)} (p : (G.induce (B ∪ {v})).Walk a b)
          (hp : ∀ w ∈ p.support, w.1 ∈ B),
          ∃ q : (G.induce B).Walk ⟨a.1, hp a p.start_mem_support⟩
              ⟨b.1, hp b p.end_mem_support⟩,
            q.map inc = p := by
        intro a b p
        induction p with
        | nil =>
          intro _
          exact ⟨.nil, rfl⟩
        | @cons a b d hadj p ih =>
          intro hp
          obtain ⟨q, hq⟩ := ih (fun w hw => hp w (by simp [hw]))
          have hadjB : (G.induce B).Adj ⟨a.1, hp a (by simp)⟩ ⟨b.1, hp b (by simp)⟩ := hadj
          exact ⟨.cons hadjB q, by rw [SimpleGraph.Walk.map_cons, hq]; rfl⟩
      obtain ⟨q, hq⟩ := liftWalk c hsub
      have hqc : q.IsCycle := by
        rw [← hq] at hc
        exact hc.of_map
      exact hB q hqc
    let c' := c.rotate ⟨v, Or.inr rfl⟩ hv_mem
    have hc' : c'.IsCycle := hc.rotate hv_mem
    cases hce : c' with
    | nil => exact (hc'.ne_nil hce).elim
    | @cons _ x _ hvx rest =>
      rw [hce] at hc'
      have hlen : 3 ≤ (SimpleGraph.Walk.cons hvx rest).length := hc'.three_le_length
      have hx_ne_v : x ≠ ⟨v, Or.inr rfl⟩ := hvx.ne.symm
      have hxB : x.1 ∈ B := x.2.resolve_right (fun h => hx_ne_v (Subtype.ext h))
      have hrest_path : rest.IsPath := by
        have := hc'.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at this
        rw [SimpleGraph.Walk.isPath_def]
        exact this
      have hrev_path : rest.reverse.IsPath := hrest_path.reverse
      have hrev_len : 2 ≤ rest.reverse.length := by
        rw [SimpleGraph.Walk.length_reverse]
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      cases hrev : rest.reverse with
      | nil => simp [hrev] at hrev_len
      | @cons _ z _ hvz rest_rev =>
        rw [hrev] at hrev_path hrev_len
        have hz_ne_v : z ≠ ⟨v, Or.inr rfl⟩ := hvz.ne.symm
        have hzB : z.1 ∈ B := z.2.resolve_right (fun h => hz_ne_v (Subtype.ext h))
        have hv_not_rest : (⟨v, Or.inr rfl⟩ : (B ∪ {v} : Set V)) ∉ rest_rev.support := by
          have hnd := hrev_path.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hdrop : ∀ w ∈ rest_rev.support, w.1 ∈ B := by
          intro w hw
          rcases w.2 with hwB | hwv
          · exact hwB
          · have hw_eq : w = ⟨v, Or.inr rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp hwv)
            exact (hv_not_rest (hw_eq ▸ hw)).elim
        have hx_ne_z : x.1 ≠ z.1 := by
          intro hxz
          have hzx : z = x := Subtype.ext hxz.symm
          subst hzx
          cases rest_rev with
          | nil => simp at hrev_len
          | cons _ r1 =>
            have hnd := (hrev_path.of_cons).support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 r1.end_mem_support
        have liftWalkB : ∀ {a b : (B ∪ {v} : Set V)} (p : (G.induce (B ∪ {v})).Walk a b)
            (hp : ∀ w ∈ p.support, w.1 ∈ B),
            (G.induce B).Reachable ⟨a.1, hp a p.start_mem_support⟩
              ⟨b.1, hp b p.end_mem_support⟩ := by
          intro a b p
          induction p with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a b d hadj p ih =>
            intro hp
            have hstep : (G.induce B).Adj ⟨a.1, hp a (by simp)⟩ ⟨b.1, hp b (by simp)⟩ := hadj
            exact hstep.reachable.trans (ih (fun w hw => hp w (by simp [hw])))
        exact ⟨x.1, hxB, z.1, hzB, hx_ne_z, hvx, hvz,
          (liftWalkB rest_rev hdrop).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, hvx, hvy, hreach⟩
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    let p' := p.map inc
    have hp' : p'.IsPath := hp.map hinc_inj
    have hv_not_mem : (⟨v, Or.inr rfl⟩ : (B ∪ {v} : Set V)) ∉ p'.support := by
      intro hmem
      have hmem' : (⟨v, Or.inr rfl⟩ : (B ∪ {v} : Set V)) ∈ p.support.map inc := by
        simpa only [p', SimpleGraph.Walk.support_map] using hmem
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem'
      have hwv : w.1 = v := congrArg Subtype.val hw
      exact hv (hwv ▸ w.2)
    have h1 : (G.induce (B ∪ {v})).Adj ⟨v, Or.inr rfl⟩ (inc ⟨x, hx⟩) := hvx
    have h2 : (G.induce (B ∪ {v})).Adj (inc ⟨y, hy⟩) ⟨v, Or.inr rfl⟩ := hvy.symm
    have hcyc : (SimpleGraph.Walk.cons h1 (p'.concat h2)).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨SimpleGraph.Walk.IsPath.concat hp' hv_not_mem h2, ?_⟩
      intro hmem
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact hv_not_mem (p'.fst_mem_support_of_mem_edges hmem)
      · rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨hvy', _⟩ | ⟨_, hyv'⟩
        · have hvy'' : v = y := congrArg Subtype.val hvy'
          exact hv (hvy'' ▸ hy)
        · have hxy'' : x = y := congrArg Subtype.val hyv'
          exact hxy hxy''
    intro hacyc
    exact hacyc _ hcyc

/-- Every finite feedback vertex set contains an inclusion-minimal feedback vertex set. -/
theorem IsFeedbackVertexSet.exists_minimal_subset {S : Finset V}
    (hS : G.IsFeedbackVertexSet (S : Set V)) :
    ∃ T : Finset V, T ⊆ S ∧ IsMinimalFeedbackVertexSet G (T : Set V) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hmin : ∀ v ∈ S, ¬ G.IsFeedbackVertexSet ((S : Set V) \ {v})
    · exact ⟨S, Finset.Subset.refl _, hS, fun v hv => hmin v hv⟩
    · push Not at hmin
      obtain ⟨v, hv, hSv⟩ := hmin
      have hcard : (S.erase v).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv
      have hSv' : G.IsFeedbackVertexSet ((S.erase v : Finset V) : Set V) := by
        simpa [Finset.coe_erase] using hSv
      obtain ⟨T, hTS, hTmin⟩ := ih (S.erase v).card hcard hSv' rfl
      exact ⟨T, hTS.trans (Finset.erase_subset v S), hTmin⟩

/-- Every finite graph admits at least one minimal feedback vertex set. -/
theorem exists_minimalFeedbackVertexSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) := by
  have := Fintype.ofFinite V
  have huniv : G.IsFeedbackVertexSet ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ]
    exact SimpleGraph.isFeedbackVertexSet_univ
  obtain ⟨T, -, hT⟩ := IsFeedbackVertexSet.exists_minimal_subset huniv
  exact ⟨T, hT⟩

/-- Witness characterization of Max Min FVS: a finite graph `G` has a minimal feedback vertex set
of size at least `k` if and only if there exist disjoint vertex subsets `A, B` with `|A| = k`,
`G[B]` acyclic, and `G[B ∪ {v}]` cyclic for every `v ∈ A`. -/
theorem exists_minimalFVS_card_ge_iff_witness [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧ k ≤ S.card) ↔
      ∃ A B : Finset V, Disjoint A B ∧ A.card = k ∧ (G.induce (B : Set V)).IsAcyclic ∧
        ∀ v ∈ A, ¬ (G.induce ((B : Set V) ∪ {v})).IsAcyclic := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨S, hS, hk⟩
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hk
    refine ⟨A, Sᶜ, ?_, hAcard, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvA hvC
      exact (Finset.mem_compl.mp hvC) (hAS hvA)
    · rw [Finset.coe_compl]
      exact hS.1
    · intro v hvA
      rw [Finset.coe_compl]
      exact (isMinimalFeedbackVertexSet_iff_private_cycle.mp hS).2 v (hAS hvA)
  · rintro ⟨A, B, hAB, hAcard, hBacyc, hpriv⟩
    let good : Finset (Finset V) :=
      Finset.univ.filter fun X => B ⊆ X ∧ Disjoint A X ∧ (G.induce (X : Set V)).IsAcyclic
    have hBgood : B ∈ good := by
      simp [good, hAB, hBacyc]
    obtain ⟨X, hXgood, hXmax⟩ := Finset.exists_max_image good Finset.card ⟨B, hBgood⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hXgood
    obtain ⟨hBX, hAX, hXacyc⟩ := hXgood
    refine ⟨Xᶜ, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff_private_cycle]
      have hXc : ((Xᶜ : Finset V) : Set V)ᶜ = (X : Set V) := by simp
      rw [hXc]
      refine ⟨hXacyc, fun v hv => ?_⟩
      by_cases hvA : v ∈ A
      · intro hacyc
        have hsub : (B : Set V) ∪ {v} ⊆ (X : Set V) ∪ {v} :=
          Set.union_subset_union_left _ (Finset.coe_subset.mpr hBX)
        exact hpriv v hvA (hacyc.embedding (G.induceHomOfLE hsub))
      · intro hacyc
        have hvX : v ∉ X := Finset.mem_compl.mp hv
        have hXv_good : insert v X ∈ good := by
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hBX.trans (Finset.subset_insert v X), ?_, ?_⟩
          · rw [Finset.disjoint_right]
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwX
            · exact hvA
            · exact Finset.disjoint_right.mp hAX hwX
          · have hset : ((insert v X : Finset V) : Set V) = (X : Set V) ∪ {v} := by
              ext w; simp
            rwa [hset]
        have hle := hXmax (insert v X) hXv_good
        rw [Finset.card_insert_of_notMem hvX] at hle
        omega
    · have hAsub : A ⊆ Xᶜ := Finset.subset_compl_iff_disjoint_right.mpr hAX
      rw [← hAcard]
      exact Finset.card_le_card hAsub

/-- A set `C` is a **minimal vertex cover** of `G` if `C` is a vertex cover and no single vertex
can be removed while remaining a vertex cover. -/
def IsMinimalVertexCover (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsVertexCover C ∧ ∀ v ∈ C, ¬ G.IsVertexCover (C \ {v})

theorem isMinimalVertexCover_iff {C : Set V} :
    IsMinimalVertexCover G C ↔ G.IsVertexCover C ∧ ∀ v ∈ C, ¬ G.IsVertexCover (C \ {v}) :=
  Iff.rfl

/-- Private-edge characterization of minimal vertex covers: `C` is a minimal vertex cover iff it
covers every edge and every `v ∈ C` has a neighbor outside `C`. -/
theorem isMinimalVertexCover_iff_private_edge {C : Set V} :
    IsMinimalVertexCover G C ↔ G.IsVertexCover C ∧ ∀ v ∈ C, ∃ u, u ∉ C ∧ G.Adj v u := by
  rw [isMinimalVertexCover_iff]
  refine and_congr_right fun hC => forall₂_congr fun v hv => ?_
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro a b hab
    rcases hC hab with ha | hb
    · by_cases hav : a = v
      · subst hav
        by_cases hbC : b ∈ C
        · exact Or.inr ⟨hbC, hab.ne.symm⟩
        · exact (hall b hbC hab).elim
      · exact Or.inl ⟨ha, hav⟩
    · by_cases hbv : b = v
      · subst hbv
        by_cases haC : a ∈ C
        · exact Or.inl ⟨haC, hab.ne⟩
        · exact (hall a haC hab.symm).elim
      · exact Or.inr ⟨hb, hbv⟩
  · rintro ⟨u, huC, hvu⟩ hvc
    rcases hvc hvu with ⟨_, hne⟩ | ⟨huC', _⟩
    · exact hne rfl
    · exact huC huC'

/-- The maximum cardinality of a minimal feedback vertex set of a finite graph (`opt(G)` in
`main.tex:234`). -/
noncomputable def optFVS (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧ S.card = n}

theorem optFVS_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧ S.card = n} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, by rintro n ⟨S, -, rfl⟩; exact S.card_le_univ⟩

theorem card_le_optFVS [Finite V] {S : Finset V} (hS : IsMinimalFeedbackVertexSet G (S : Set V)) :
    S.card ≤ optFVS G :=
  le_csSup (optFVS_bddAbove G) ⟨S, hS, rfl⟩

theorem optFVS_exists [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧ S.card = optFVS G := by
  have hne :
      {n : ℕ | ∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧ S.card = n}.Nonempty := by
    obtain ⟨S, hS⟩ := exists_minimalFeedbackVertexSet G
    exact ⟨S.card, S, hS, rfl⟩
  exact Nat.sSup_mem hne (optFVS_bddAbove G)

/-- `fvs(G) ≤ opt(G)` (`main.tex:235`): the minimum feedback vertex set size is at most the maximum
minimal feedback vertex set size. -/
theorem feedbackVertexNum_le_optFVS [Finite V] (G : SimpleGraph V) :
    G.feedbackVertexNum ≤ (optFVS G : ℕ∞) := by
  obtain ⟨S, hS, hcard⟩ := optFVS_exists G
  have hle := hS.isFeedbackVertexSet.feedbackVertexNum_le
  rwa [Set.encard_coe_eq_coe_finsetCard, hcard] at hle

/-- Every finite acyclic graph on `n` vertices has at most `n` edges. -/
theorem acyclic_card_edgeFinset_le [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V G with
  | ind n ih =>
    by_cases hne : Nonempty V
    · obtain ⟨v, hv⟩ := hG.exists_degree_le_one
      let W := {u : V // u ≠ v}
      let H := G.induce {u : V | u ≠ v}
      have hH : H.IsAcyclic := hG.induce _
      have hWcard : Fintype.card W = n - 1 := by
        have h1 : Fintype.card W = Fintype.card V - 1 := by simp [W]
        omega
      have hn_pos : 0 < n := by rw [← hn]; exact Fintype.card_pos
      have hHle := ih (Fintype.card W) (by omega) hH rfl
      have hedge : G.edgeFinset.card ≤ H.edgeFinset.card + G.degree v := by
        let incV := G.edgeFinset.filter (fun e => v ∈ e)
        let notIncV := G.edgeFinset.filter (fun e => v ∉ e)
        have hsplit : G.edgeFinset.card = incV.card + notIncV.card := by
          rw [← Finset.card_filter_add_card_filter_not (fun e => v ∈ e)]
        have hinc : incV.card ≤ G.degree v := by
          rw [← SimpleGraph.card_incidenceFinset_eq_degree]
          refine Finset.card_le_card fun e he => ?_
          simp only [incV, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
          exact SimpleGraph.mem_incidenceFinset.mpr ⟨he.1, he.2⟩
        have hnot : notIncV.card ≤ H.edgeFinset.card := by
          let f : Sym2 W → Sym2 V := Sym2.map Subtype.val
          have hsub : notIncV ⊆ H.edgeFinset.image f := by
            intro e he
            simp only [notIncV, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b =>
              have hav : a ≠ v := fun h => he.2 (by simp [h])
              have hbv : b ≠ v := fun h => he.2 (by simp [h])
              refine Finset.mem_image.mpr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
              simpa [H, SimpleGraph.mem_edgeFinset] using he.1
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      omega
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp [Finset.eq_empty_of_isEmpty]

/-- Key forest-size inequality for vertex-cover arguments: if `C` and `Z` are disjoint, `G[C ∪ Z]`
is acyclic, and every `z ∈ Z` has at least two neighbors in `C`, then `|Z| ≤ |C|`. -/
theorem card_indep_deg_ge_two_le_acyclic [DecidableEq V] [DecidableRel G.Adj]
    {C Z : Finset V} (hdisj : Disjoint C Z)
    (hacyc : (G.induce ((C ∪ Z : Finset V) : Set V)).IsAcyclic)
    (hdeg : ∀ z ∈ Z, 2 ≤ (C.filter fun c => G.Adj z c).card) :
    Z.card ≤ C.card := by
  classical
  by_cases hZ : Z = ∅
  · simp [hZ]
  have hCZne : Nonempty {v : V // v ∈ ((C ∪ Z : Finset V) : Set V)} := by
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
    exact ⟨⟨z, Finset.mem_coe.mpr (Finset.mem_union_right C hz)⟩⟩
  have : Inhabited (Sym2 {v : V // v ∈ ((C ∪ Z : Finset V) : Set V)}) :=
    ⟨s(hCZne.some, hCZne.some)⟩
  let H := G.induce ((C ∪ Z : Finset V) : Set V)
  have hedge := acyclic_card_edgeFinset_le (G := H) hacyc
  have hcardV : Fintype.card {v : V // v ∈ ((C ∪ Z : Finset V) : Set V)} = C.card + Z.card := by
    simp [Finset.card_union_of_disjoint hdisj]
  let pairs := Z.biUnion fun z => (C.filter fun c => G.Adj z c).image fun c => (z, c)
  have hcard_pairs : 2 * Z.card ≤ pairs.card := by
    have hdisj_bi : (Z : Set V).PairwiseDisjoint fun z =>
        (C.filter fun c => G.Adj z c).image fun c => (z, c) := by
      intro z1 _ z2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter] at hp1 hp2
      obtain ⟨c1, _, rfl⟩ := hp1
      obtain ⟨c2, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).1.symm
    rw [Finset.card_biUnion hdisj_bi]
    calc 2 * Z.card = ∑ _z ∈ Z, 2 := by simp [mul_comm]
      _ ≤ ∑ z ∈ Z, ((C.filter fun c => G.Adj z c).image fun c => (z, c)).card := by
          refine Finset.sum_le_sum fun z hz => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          exact hdeg z hz
  have hmem_pairs : ∀ p, p ∈ pairs ↔ p.1 ∈ Z ∧ p.2 ∈ C ∧ G.Adj p.1 p.2 := by
    intro p
    simp only [pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, hz, c, ⟨hc, hadj⟩, hEq⟩
      cases hEq
      exact ⟨hz, hc, hadj⟩
    · rintro ⟨hz, hc, hadj⟩
      exact ⟨p.1, hz, p.2, ⟨hc, hadj⟩, rfl⟩
  have hmap : pairs.card ≤ H.edgeFinset.card := by
    let toEdge : (p : V × V) → Sym2 {v : V // v ∈ ((C ∪ Z : Finset V) : Set V)} :=
      fun p =>
        if hp : p ∈ pairs then
          have hp' := (hmem_pairs p).mp hp
          s(⟨p.1, Finset.mem_coe.mpr (Finset.mem_union_right C hp'.1)⟩,
            ⟨p.2, Finset.mem_coe.mpr (Finset.mem_union_left Z hp'.2.1)⟩)
        else default
    refine Finset.card_le_card_of_injOn toEdge ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      simp only [toEdge, hp, ↓reduceDIte, SimpleGraph.mem_edgeFinset]
      exact ((hmem_pairs p).mp hp).2.2
    · intro p1 hp1 p2 hp2 hEq
      simp only [Finset.mem_coe] at hp1 hp2
      simp only [toEdge, hp1, hp2, ↓reduceDIte, Sym2.eq_iff, Subtype.mk.injEq] at hEq
      have h1 := (hmem_pairs p1).mp hp1
      have h2 := (hmem_pairs p2).mp hp2
      rcases hEq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact Prod.ext ha hb
      · exfalso
        exact Finset.disjoint_left.mp hdisj h2.2.1 (ha ▸ h1.1)
  have hedge' : H.edgeFinset.card ≤ C.card + Z.card := hcardV ▸ hedge
  omega

end SimpleGraphDefs

section Figure1

/-- The graph family from Figure 1 (`main.tex:207-239`): two adjacent vertices `0, 1` (playing
`x, y`) completely joined to an independent set of `m` vertices `2, ..., m + 1`. -/
def gapGraph (m : ℕ) : SimpleGraph (Fin (m + 2)) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The exact 6-vertex graph of Figure 1 (`main.tex:207-230`): `K_{2,4} + xy`. -/
abbrev figure1Graph : SimpleGraph (Fin 6) := gapGraph 4

/-- `{0}` is a feedback vertex set of `gapGraph m` (deleting `0` leaves a star centered at `1`). -/
theorem gapGraph_isFeedbackVertexSet_zero (m : ℕ) :
    (gapGraph m).IsFeedbackVertexSet ({0} : Set (Fin (m + 2))) := by
  rw [SimpleGraph.isFeedbackVertexSet_iff]
  apply SimpleGraph.isAcyclic_of_forall_adj_le_eq (f := fun u => u.1.val)
  intro v u w hvu hvw hu hw
  have hv_ne0 : v.1.val ≠ 0 := fun h => v.2 (Fin.ext h)
  have hu_ne0 : u.1.val ≠ 0 := fun h => u.2 (Fin.ext h)
  have hw_ne0 : w.1.val ≠ 0 := fun h => w.2 (Fin.ext h)
  have hvu' : v.1 ≠ u.1 ∧ (v.1.val < 2 ∨ u.1.val < 2) := hvu
  have hvw' : v.1 ≠ w.1 ∧ (v.1.val < 2 ∨ w.1.val < 2) := hvw
  have hle_u : u.1.val ≤ v.1.val := hu
  have hle_w : w.1.val ≤ v.1.val := hw
  rcases hvu'.2 with hv2 | hu2
  · have : v.1.val = 1 := by omega
    have : u.1.val = 1 := by omega
    exact (hvu'.1 (Fin.ext (by omega))).elim
  · have hu1 : u.1.val = 1 := by omega
    rcases hvw'.2 with hv2 | hw2
    · have : v.1.val = 1 := by omega
      exact (hvu'.1 (Fin.ext (by omega))).elim
    · have hw1 : w.1.val = 1 := by omega
      exact Subtype.ext (Fin.ext (by omega))

/-- For `m ≥ 1`, `gapGraph m` contains a triangle `(0, 1, 2)`, so it is not acyclic. -/
theorem gapGraph_not_isAcyclic {m : ℕ} (hm : 1 ≤ m) : ¬ (gapGraph m).IsAcyclic := by
  let v0 : Fin (m + 2) := ⟨0, by omega⟩
  let v1 : Fin (m + 2) := ⟨1, by omega⟩
  let v2 : Fin (m + 2) := ⟨2, by omega⟩
  have h01 : (gapGraph m).Adj v0 v1 := ⟨by simp [v0, v1], Or.inl (by simp [v0])⟩
  have h12 : (gapGraph m).Adj v1 v2 := ⟨by simp [v1, v2], Or.inl (by simp [v1])⟩
  have h20 : (gapGraph m).Adj v2 v0 := ⟨by simp [v2, v0], Or.inr (by simp [v0])⟩
  exact not_isAcyclic_of_triangle h01 h12 h20

/-- For `m ≥ 1`, `fvs(gapGraph m) = 1`. -/
theorem gapGraph_fvs_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (gapGraph m).feedbackVertexNum = 1 := by
  refine le_antisymm ?_ ?_
  · calc (gapGraph m).feedbackVertexNum
        ≤ ({0} : Set (Fin (m + 2))).encard :=
          (gapGraph_isFeedbackVertexSet_zero m).feedbackVertexNum_le
      _ = 1 := Set.encard_singleton 0
  · by_contra hlt
    push Not at hlt
    have h0 : (gapGraph m).feedbackVertexNum = 0 := Order.lt_one_iff.mp hlt
    exact gapGraph_not_isAcyclic hm (SimpleGraph.feedbackVertexNum_eq_zero.mp h0)

/-- For `m ≥ 2`, `vc(gapGraph m) = 2`. -/
theorem gapGraph_vc_eq_two {m : ℕ} (hm : 2 ≤ m) :
    (gapGraph m).vertexCoverNum = 2 := by
  let v0 : Fin (m + 2) := ⟨0, by omega⟩
  let v1 : Fin (m + 2) := ⟨1, by omega⟩
  let v2 : Fin (m + 2) := ⟨2, by omega⟩
  let v3 : Fin (m + 2) := ⟨3, by omega⟩
  have hvc : (gapGraph m).IsVertexCover ({v0, v1} : Set (Fin (m + 2))) := by
    intro a b hab
    rcases hab.2 with ha | hb
    · left
      have : a.val = 0 ∨ a.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · right
      have : b.val = 0 ∨ b.val = 1 := by omega
      rcases this with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
  refine le_antisymm ?_ ?_
  · calc (gapGraph m).vertexCoverNum
        ≤ ({v0, v1} : Set (Fin (m + 2))).encard := hvc.vertexCoverNum_le
      _ = 2 := Set.encard_pair (by simp [v0, v1])
  · obtain ⟨S, hScard, hS⟩ := (gapGraph m).vertexCoverNum_exists
    rw [← hScard]
    by_cases h0 : v0 ∈ S
    · by_cases h1 : v1 ∈ S
      · calc (2 : ℕ∞) = ({v0, v1} : Set (Fin (m + 2))).encard :=
              (Set.encard_pair (by simp [v0, v1])).symm
          _ ≤ S.encard := Set.encard_le_encard (Set.pair_subset h0 h1)
      · have h2 : v2 ∈ S := (hS ⟨by simp [v1, v2], Or.inl (by simp [v1])⟩).resolve_left h1
        have h3 : v3 ∈ S := (hS ⟨by simp [v1, v3], Or.inl (by simp [v1])⟩).resolve_left h1
        calc (2 : ℕ∞) = ({v2, v3} : Set (Fin (m + 2))).encard :=
              (Set.encard_pair (by simp [v2, v3])).symm
          _ ≤ S.encard := Set.encard_le_encard (Set.pair_subset h2 h3)
    · have h1 : v1 ∈ S := (hS ⟨by simp [v0, v1], Or.inl (by simp [v0])⟩).resolve_left h0
      have h2 : v2 ∈ S := (hS ⟨by simp [v0, v2], Or.inl (by simp [v0])⟩).resolve_left h0
      calc (2 : ℕ∞) = ({v1, v2} : Set (Fin (m + 2))).encard :=
            (Set.encard_pair (by simp [v1, v2])).symm
        _ ≤ S.encard := Set.encard_le_encard (Set.pair_subset h1 h2)

/-- For `m ≥ 1`, `opt(gapGraph m) = m`: the independent set `{2, ..., m + 1}` is the unique
largest minimal feedback vertex set of `gapGraph m`. -/
theorem gapGraph_optFVS_eq {m : ℕ} (hm : 1 ≤ m) : optFVS (gapGraph m) = m := by
  classical
  let indSet : Finset (Fin (m + 2)) := Finset.univ.filter fun u => 2 ≤ u.val
  have hind_card : indSet.card = m := by
    have hbij : indSet = (Finset.univ : Finset (Fin m)).image (fun i => ⟨i.val + 2, by omega⟩) := by
      ext u
      simp only [indSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨⟨u.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, rfl⟩
        change 2 ≤ i.val + 2
        omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp at this; omega)), Finset.card_fin]
  have hind_min : IsMinimalFeedbackVertexSet (gapGraph m) (indSet : Set (Fin (m + 2))) := by
    rw [isMinimalFeedbackVertexSet_iff_private_cycle]
    refine ⟨?_, ?_⟩
    · apply SimpleGraph.IsAcyclic.of_card_le_two
      have hsub : (indSet : Set (Fin (m + 2)))ᶜ = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext u
        simp only [Set.mem_compl_iff, Finset.mem_coe, indSet, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
        omega
      rw [hsub, ENat.card_coe_set_eq, Set.encard_pair (by simp)]
    · intro u hu
      have hu2 : 2 ≤ u.val := (Finset.mem_filter.mp hu).2
      let v0 : {w : Fin (m + 2) // w ∈ ((indSet : Set (Fin (m + 2)))ᶜ ∪ {u})} :=
        ⟨⟨0, by omega⟩, Or.inl (by simp [indSet])⟩
      let v1 : {w : Fin (m + 2) // w ∈ ((indSet : Set (Fin (m + 2)))ᶜ ∪ {u})} :=
        ⟨⟨1, by omega⟩, Or.inl (by simp [indSet])⟩
      let vu : {w : Fin (m + 2) // w ∈ ((indSet : Set (Fin (m + 2)))ᶜ ∪ {u})} :=
        ⟨u, Or.inr rfl⟩
      have h01 : ((gapGraph m).induce _).Adj v0 v1 := ⟨by simp [v0, v1], Or.inl (by simp [v0])⟩
      have h1u : ((gapGraph m).induce _).Adj v1 vu :=
        ⟨by intro h; have := congrArg Fin.val h; change 1 = u.val at this; omega,
          Or.inl (by simp [v1])⟩
      have hu0 : ((gapGraph m).induce _).Adj vu v0 :=
        ⟨by intro h; have := congrArg Fin.val h; change u.val = 0 at this; omega,
          Or.inr (by simp [v0])⟩
      exact not_isAcyclic_of_triangle h01 h1u hu0
  refine le_antisymm ?_ (by simpa only [hind_card] using card_le_optFVS hind_min)
  obtain ⟨S, hS, hScard⟩ := optFVS_exists (gapGraph m)
  rw [← hScard]
  let v0 : Fin (m + 2) := ⟨0, by omega⟩
  let v1 : Fin (m + 2) := ⟨1, by omega⟩
  by_cases h0 : v0 ∈ S
  · by_cases h1 : v1 ∈ S
    · exfalso
      have hpriv := (isMinimalFeedbackVertexSet_iff_private_cycle.mp hS).2 v0 h0
      apply hpriv
      apply SimpleGraph.isAcyclic_of_forall_adj_le_eq (f := fun w => w.1.val)
      intro a b c hab hac hba hca
      have hnot1 : ∀ w : {x // x ∈ ((S : Set (Fin (m + 2)))ᶜ ∪ {v0})}, w.1.val ≠ 1 := by
        intro w hw
        have hw1 : w.1 = v1 := Fin.ext hw
        rcases w.2 with hwS | hw0
        · exact hwS (hw1 ▸ h1)
        · exact (by simp [v0, v1] : v0 ≠ v1) (hw0.symm.trans hw1)
      have hab' : a.1 ≠ b.1 ∧ (a.1.val < 2 ∨ b.1.val < 2) := hab
      have hac' : a.1 ≠ c.1 ∧ (a.1.val < 2 ∨ c.1.val < 2) := hac
      have ha1 := hnot1 a
      have hb1 := hnot1 b
      have hc1 := hnot1 c
      have hle_b : b.1.val ≤ a.1.val := hba
      have hle_c : c.1.val ≤ a.1.val := hca
      by_cases ha0 : a.1.val = 0
      · have hb0 : b.1.val = 0 := by omega
        exact (hab'.1 (Fin.ext (by omega))).elim
      · have hb0 : b.1.val = 0 := by rcases hab'.2 with h | h <;> omega
        have hc0 : c.1.val = 0 := by rcases hac'.2 with h | h <;> omega
        exact Subtype.ext (Fin.ext (by omega))
    · have hsub : S ⊆ {v0} := by
        intro u hu
        by_contra hu0
        have hu' : u ≠ v0 := by simpa using hu0
        have h0in : ({v0} : Set (Fin (m + 2))) ⊆ (S : Set (Fin (m + 2))) \ {u} := by
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨h0, hu'.symm⟩
        exact hS.2 u hu ((gapGraph_isFeedbackVertexSet_zero m).subset h0in)
      have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
  · by_cases h1 : v1 ∈ S
    · have h1fvs : (gapGraph m).IsFeedbackVertexSet ({v1} : Set (Fin (m + 2))) := by
        rw [SimpleGraph.isFeedbackVertexSet_iff]
        apply SimpleGraph.isAcyclic_of_forall_adj_le_eq (f := fun w => w.1.val)
        intro a b c hab hac hba hca
        have ha1 : a.1.val ≠ 1 := fun h => a.2 (Fin.ext h)
        have hb1 : b.1.val ≠ 1 := fun h => b.2 (Fin.ext h)
        have hc1 : c.1.val ≠ 1 := fun h => c.2 (Fin.ext h)
        have hab' : a.1 ≠ b.1 ∧ (a.1.val < 2 ∨ b.1.val < 2) := hab
        have hac' : a.1 ≠ c.1 ∧ (a.1.val < 2 ∨ c.1.val < 2) := hac
        have hle_b : b.1.val ≤ a.1.val := hba
        have hle_c : c.1.val ≤ a.1.val := hca
        by_cases ha0 : a.1.val = 0
        · have hb0 : b.1.val = 0 := by omega
          exact (hab'.1 (Fin.ext (by omega))).elim
        · have hb0 : b.1.val = 0 := by rcases hab'.2 with h | h <;> omega
          have hc0 : c.1.val = 0 := by rcases hac'.2 with h | h <;> omega
          exact Subtype.ext (Fin.ext (by omega))
      have hsub : S ⊆ {v1} := by
        intro u hu
        by_contra hu1
        have hu' : u ≠ v1 := by simpa using hu1
        have h1in : ({v1} : Set (Fin (m + 2))) ⊆ (S : Set (Fin (m + 2))) \ {u} := by
          intro x hx
          simp only [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨h1, hu'.symm⟩
        exact hS.2 u hu (h1fvs.subset h1in)
      have hle : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    · have hsub : S ⊆ indSet := by
        intro u hu
        simp only [indSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        push Not at hlt
        have : u = v0 ∨ u = v1 := by
          have : u.val = 0 ∨ u.val = 1 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases this with rfl | rfl <;> contradiction
      exact (Finset.card_le_card hsub).trans hind_card.le

/-- Verification of Figure 1 (`main.tex:207-239`): `fvs = 1`, `vc = 2`, `opt = 4`. -/
theorem figure1Graph_stats :
    figure1Graph.feedbackVertexNum = 1 ∧
      figure1Graph.vertexCoverNum = 2 ∧
      optFVS figure1Graph = 4 :=
  ⟨gapGraph_fvs_eq_one (by omega), gapGraph_vc_eq_two (by omega), gapGraph_optFVS_eq (by omega)⟩

end Figure1

section ComputationalProblems

/-- An instance `(graph, k)` of **Max Min FVS** (`main.tex:146-150`). -/
@[ext]
structure MaxMinFVSInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The lower bound on the minimal feedback vertex set size. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `MaxMinFVSInstance` as `(graph, k)`. -/
enc_structure encMaxMinFVS : MaxMinFVSInstance where
  graph : encGraph,
  k : encNat

/-- The decision problem **Max Min FVS** (`main.tex:146-150`): graphs `G` and `k ∈ ℕ` such that
`G.induced` admits a minimal feedback vertex set of cardinality at least `k`. -/
def MaxMinFVS : Set MaxMinFVSInstance :=
  {x | ∃ S : Finset {v // v ∈ x.graph.vertices},
    IsMinimalFeedbackVertexSet x.graph.induced (S : Set _) ∧ x.k ≤ S.card}

theorem mem_MaxMinFVS_iff {x : MaxMinFVSInstance} :
    x ∈ MaxMinFVS ↔
      ∃ S : Finset {v // v ∈ x.graph.vertices},
        IsMinimalFeedbackVertexSet x.graph.induced (S : Set _) ∧ x.k ≤ S.card :=
  Iff.rfl

/-- The optimization value `opt(G)` on an encoded graph `G`. -/
noncomputable def graphOptFVS (G : Graph) : ℕ :=
  optFVS G.induced

theorem mem_MaxMinFVS_iff_le_graphOptFVS {x : MaxMinFVSInstance} :
    x ∈ MaxMinFVS ↔ x.k ≤ graphOptFVS x.graph := by
  rw [mem_MaxMinFVS_iff, graphOptFVS]
  constructor
  · rintro ⟨S, hS, hk⟩
    exact hk.trans (card_le_optFVS hS)
  · intro hk
    obtain ⟨S, hS, hcard⟩ := optFVS_exists x.graph.induced
    exact ⟨S, hS, hcard ▸ hk⟩

/-- Predicate stating that a list `S : List ℕ` represents a minimal feedback vertex set of
`G.induced`: every element of `S` is a declared vertex of `G`, and the induced set of declared
vertices is a minimal feedback vertex set. -/
def IsMinimalFVSList (G : Graph) (S : List ℕ) : Prop :=
  (∀ v ∈ S, v ∈ G.vertices) ∧
    IsMinimalFeedbackVertexSet G.induced {v : {u // u ∈ G.vertices} | v.1 ∈ S}

theorem isMinimalFVSList_iff {G : Graph} {S : List ℕ} :
    IsMinimalFVSList G S ↔
      (∀ v ∈ S, v ∈ G.vertices) ∧
        IsMinimalFeedbackVertexSet G.induced {v : {u // u ∈ G.vertices} | v.1 ∈ S} :=
  Iff.rfl

/-- An instance `(graph, k)` of **Max Min VC** (minimal vertex cover of size at least `k`,
`main.tex:168-173, 868-870`). -/
@[ext]
structure MaxMinVCInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- The lower bound on the minimal vertex cover size. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `MaxMinVCInstance` as `(graph, k)`. -/
enc_structure encMaxMinVC : MaxMinVCInstance where
  graph : encGraph,
  k : encNat

/-- The decision problem **Max Min VC**: graphs `G` and `k ∈ ℕ` such that `G.induced` admits a
minimal vertex cover of cardinality at least `k`. -/
def MaxMinVC : Set MaxMinVCInstance :=
  {x | ∃ C : Finset {v // v ∈ x.graph.vertices},
    IsMinimalVertexCover x.graph.induced (C : Set _) ∧ x.k ≤ C.card}

theorem mem_MaxMinVC_iff {x : MaxMinVCInstance} :
    x ∈ MaxMinVC ↔
      ∃ C : Finset {v // v ∈ x.graph.vertices},
        IsMinimalVertexCover x.graph.induced (C : Set _) ∧ x.k ≤ C.card :=
  Iff.rfl

/-- An instance `(graph, w1, w2, k)` of **Extension Max Min FVS** (`main.tex:262-271`). -/
@[ext]
structure ExtensionMaxMinFVSInstance where
  /-- The input undirected graph. -/
  graph : Graph
  /-- Vertices of `W` forced into the minimal feedback vertex set. -/
  w1 : List ℕ
  /-- Vertices of `W` forced outside the minimal feedback vertex set. -/
  w2 : List ℕ
  /-- The required number of additional vertices `|S \ W₁| ≥ k`. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ExtensionMaxMinFVSInstance`. -/
enc_structure encExtensionMaxMinFVS : ExtensionMaxMinFVSInstance where
  graph : encGraph,
  w1 : (encList encNat),
  w2 : (encList encNat),
  k : encNat

/-- Standing validity conditions for an **Extension Max Min FVS** instance (`main.tex:263-265`):
`W₁` and `W₂` are disjoint subsets of declared vertices whose union `W = W₁ ∪ W₂` is a minimal
feedback vertex set of `G.induced`. -/
def IsValidExtensionInstance (I : ExtensionMaxMinFVSInstance) : Prop :=
  (∀ v ∈ I.w1, v ∈ I.graph.vertices) ∧
  (∀ v ∈ I.w2, v ∈ I.graph.vertices) ∧
  (∀ v ∈ I.w1, v ∉ I.w2) ∧
  IsMinimalFeedbackVertexSet I.graph.induced
    {v : {u // u ∈ I.graph.vertices} | v.1 ∈ I.w1 ∨ v.1 ∈ I.w2}

theorem isValidExtensionInstance_iff {I : ExtensionMaxMinFVSInstance} :
    IsValidExtensionInstance I ↔
      (∀ v ∈ I.w1, v ∈ I.graph.vertices) ∧
      (∀ v ∈ I.w2, v ∈ I.graph.vertices) ∧
      (∀ v ∈ I.w1, v ∉ I.w2) ∧
      IsMinimalFeedbackVertexSet I.graph.induced
        {v : {u // u ∈ I.graph.vertices} | v.1 ∈ I.w1 ∨ v.1 ∈ I.w2} :=
  Iff.rfl

/-- The number of connected components `γ(I)` of `G[W₂]` (`main.tex:270-271`). -/
noncomputable def extensionGamma (I : ExtensionMaxMinFVSInstance) : ℕ :=
  Nat.card
    (I.graph.induced.induce {v : {u // u ∈ I.graph.vertices} | v.1 ∈ I.w2}).ConnectedComponent

theorem extensionGamma_eq_card_connectedComponent (I : ExtensionMaxMinFVSInstance) :
    extensionGamma I =
      Nat.card (I.graph.induced.induce
        {v : {u // u ∈ I.graph.vertices} | v.1 ∈ I.w2}).ConnectedComponent := by
  rfl

/-- Triangle witness helper on an induced subgraph of `G.induced`. -/
theorem not_isAcyclic_induce_of_graph_triangle {G : Graph} {A : Set {v // v ∈ G.vertices}}
    {a b c : ℕ} (haV : a ∈ G.vertices) (hbV : b ∈ G.vertices) (hcV : c ∈ G.vertices)
    (haA : ⟨a, haV⟩ ∈ A) (hbA : ⟨b, hbV⟩ ∈ A) (hcA : ⟨c, hcV⟩ ∈ A)
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hca_ne : c ≠ a)
    (hab : (a, b) ∈ G.edges ∨ (b, a) ∈ G.edges)
    (hbc : (b, c) ∈ G.edges ∨ (c, b) ∈ G.edges)
    (hca : (c, a) ∈ G.edges ∨ (a, c) ∈ G.edges) :
    ¬ (G.induced.induce A).IsAcyclic :=
  not_isAcyclic_of_triangle (G := G.induced.induce A)
    (u := ⟨⟨a, haV⟩, haA⟩) (v := ⟨⟨b, hbV⟩, hbA⟩) (w := ⟨⟨c, hcV⟩, hcA⟩)
    ⟨hab_ne, hab⟩ ⟨hbc_ne, hbc⟩ ⟨hca_ne, hca⟩

/-- The decision problem **Extension Max Min FVS** (`main.tex:262-269`): valid instances
`(G, W₁, W₂, k)` admitting a minimal feedback vertex set `S` of `G.induced` with `W₁ ⊆ S`,
`W₂ ∩ S = ∅`, and `|S \ W₁| ≥ k`. -/
def ExtensionMaxMinFVS : Set ExtensionMaxMinFVSInstance :=
  {I | IsValidExtensionInstance I ∧
    ∃ S : Finset {v // v ∈ I.graph.vertices},
      IsMinimalFeedbackVertexSet I.graph.induced (S : Set _) ∧
      (∀ v : {u // u ∈ I.graph.vertices}, v.1 ∈ I.w1 → v ∈ S) ∧
      (∀ v : {u // u ∈ I.graph.vertices}, v.1 ∈ I.w2 → v ∉ S) ∧
      I.k ≤ (S.filter fun v => v.1 ∉ I.w1).card}

theorem mem_ExtensionMaxMinFVS_iff {I : ExtensionMaxMinFVSInstance} :
    I ∈ ExtensionMaxMinFVS ↔
      IsValidExtensionInstance I ∧
        ∃ S : Finset {v // v ∈ I.graph.vertices},
          IsMinimalFeedbackVertexSet I.graph.induced (S : Set _) ∧
          (∀ v : {u // u ∈ I.graph.vertices}, v.1 ∈ I.w1 → v ∈ S) ∧
          (∀ v : {u // u ∈ I.graph.vertices}, v.1 ∈ I.w2 → v ∉ S) ∧
          I.k ≤ (S.filter fun v => v.1 ∉ I.w1).card :=
  Iff.rfl

end ComputationalProblems

end Papers.arxiv_2208_01953
