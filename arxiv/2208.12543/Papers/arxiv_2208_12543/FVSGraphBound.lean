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
public import Papers.arxiv_2208_12543.ForestPeel
public import Papers.arxiv_2208_12543.GraphParams
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time 3-Approximation for Undirected Feedback Vertex Set

Implements and verifies an unconditional polynomial-time 3-approximation algorithm `approxFVS`
for undirected Feedback Vertex Set via integer-weight Local Ratio + reverse-delete, used in
`Lemma lem:fvsmem` / `Theorem thm:fvs` of `arXiv:2208.12543`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 3: The 3-Approximation Graph Inequality on Minimum-Degree-`≥ 2` Graphs -/

/-- Excess `|E(H)| + c(H) - |V(H)|`, equal to the cycle rank of `H`. -/
private noncomputable def cycleRank {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℕ :=
  H.edgeFinset.card + Fintype.card H.ConnectedComponent - Fintype.card V

/-- Partitioning `H.edgeFinset` by a subset `F : Finset V` gives:
`2 * |E(H)| = ∑_{v ∈ F} d(v) + ∑_{v ∉ F} d(v)` and
`∑_{v ∈ F} d(v) = e(F, Fᶜ) + 2 * |E(H[F])|`,
`|E(H)| = |E(H[F])| + e(F, Fᶜ) + |E(H[Fᶜ])|`. -/
private theorem edge_partition_identities {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (F : Finset V) :
    let eFT := (F.sum fun v => ((H.neighborFinset v).filter fun u => u ∉ F).card)
    let eFF := (H.induce {v | v ∈ F}).edgeFinset.card
    let eTT := (H.induce {v | v ∉ F}).edgeFinset.card
    (∑ v ∈ F, H.degree v = eFT + 2 * eFF) ∧
    (∑ v ∈ Fᶜ, H.degree v = eFT + 2 * eTT) ∧
    (H.edgeFinset.card = eFF + eFT + eTT) := by
  classical
  intro eFT eFF eTT
  -- Degree of `v ∈ F` splits into neighbors in `F` and neighbors outside `F`
  have hdegF : ∀ v ∈ F, H.degree v =
      ((H.neighborFinset v).filter fun u => u ∉ F).card +
      ((H.neighborFinset v).filter fun u => u ∈ F).card := by
    intro v _
    rw [SimpleGraph.degree, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdegF_in : ∑ v ∈ F, ((H.neighborFinset v).filter fun u => u ∈ F).card = 2 * eFF := by
    rw [← (H.induce {v | v ∈ F}).sum_degrees_eq_twice_card_edges]
    refine Finset.sum_bij (fun v hv => ⟨v, hv⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, x.2, Subtype.eta x _⟩) (fun v hv => ?_)
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.1 hu).2⟩)
      (fun u hu => (SimpleGraph.mem_neighborFinset (H.induce _) _ _).2
        ((SimpleGraph.mem_neighborFinset H _ _).1 (Finset.mem_filter.1 hu).1))
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.1, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset H _ _).2
        ((SimpleGraph.mem_neighborFinset (H.induce _) _ _).1 hu), u.2⟩, Subtype.eta u _⟩)
  have h1 : ∑ v ∈ F, H.degree v = eFT + 2 * eFF := by
    calc ∑ v ∈ F, H.degree v
        = ∑ v ∈ F, (((H.neighborFinset v).filter fun u => u ∉ F).card +
            ((H.neighborFinset v).filter fun u => u ∈ F).card) :=
          Finset.sum_congr rfl fun v hv => hdegF v hv
      _ = eFT + ∑ v ∈ F, ((H.neighborFinset v).filter fun u => u ∈ F).card := Finset.sum_add_distrib
      _ = eFT + 2 * eFF := by rw [hdegF_in]
  -- Symmetric identity for `Fᶜ`
  have heFT_sym : (∑ v ∈ Fᶜ, ((H.neighborFinset v).filter fun u => u ∈ F).card) = eFT := by
    -- Both count ordered pairs `(v, u) ∈ F × Fᶜ` with `H.Adj v u`
    have hL : (∑ v ∈ Fᶜ, ((H.neighborFinset v).filter fun u => u ∈ F).card) =
        ((Fᶜ ×ˢ F).filter fun p => H.Adj p.1 p.2).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
      have : ∑ u ∈ H.neighborFinset v, (if u ∈ F then 1 else 0) =
          ∑ u ∈ F, (if H.Adj v u then 1 else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
      exact this
    have hR : eFT = ((F ×ˢ Fᶜ).filter fun p => H.Adj p.1 p.2).card := by
      dsimp only [eFT]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hL, hR]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
      (fun a _ b _ h => by cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2.symm], rfl⟩)
  have hdegT_in : ∑ v ∈ Fᶜ, ((H.neighborFinset v).filter fun u => u ∉ F).card = 2 * eTT := by
    rw [← (H.induce {v | v ∉ F}).sum_degrees_eq_twice_card_edges]
    refine Finset.sum_bij (fun v hv => ⟨v, Finset.mem_compl.1 hv⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_compl.2 x.2, Subtype.eta x _⟩) (fun v hv => ?_)
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.1 hu).2⟩)
      (fun u hu => (SimpleGraph.mem_neighborFinset (H.induce _) _ _).2
        ((SimpleGraph.mem_neighborFinset H _ _).1 (Finset.mem_filter.1 hu).1))
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.1, Finset.mem_filter.2 ⟨(SimpleGraph.mem_neighborFinset H _ _).2
        ((SimpleGraph.mem_neighborFinset (H.induce _) _ _).1 hu), u.2⟩, Subtype.eta u _⟩)
  have h2 : ∑ v ∈ Fᶜ, H.degree v = eFT + 2 * eTT := by
    calc ∑ v ∈ Fᶜ, H.degree v
        = ∑ v ∈ Fᶜ, (((H.neighborFinset v).filter fun u => u ∈ F).card +
            ((H.neighborFinset v).filter fun u => u ∉ F).card) :=
          Finset.sum_congr rfl fun v _ => by
            rw [SimpleGraph.degree, ← Finset.card_union_of_disjoint
              (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
            congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      _ = (∑ v ∈ Fᶜ, ((H.neighborFinset v).filter fun u => u ∈ F).card) +
            ∑ v ∈ Fᶜ, ((H.neighborFinset v).filter fun u => u ∉ F).card := Finset.sum_add_distrib
      _ = eFT + 2 * eTT := by rw [heFT_sym, hdegT_in]
  have h3 : H.edgeFinset.card = eFF + eFT + eTT := by
    have htot := H.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : V, H.degree v = (∑ v ∈ F, H.degree v) + ∑ v ∈ Fᶜ, H.degree v := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    omega
  exact ⟨h1, h2, h3⟩

/-- If `T = H[V \ F]` is acyclic and `H[(V \ F) ∪ {v}]` has a cycle, then `v` has two distinct
neighbors `x ≠ y` in the same connected component of `T`. -/
private theorem exists_two_nbrs_same_comp_of_not_acyclic {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {F : Finset V} {v : V} (_hv : v ∈ F)
    (hTac : (H.induce {u | u ∉ F}).IsAcyclic)
    (hcyc : ¬ (H.induce {u | u ∉ F.erase v}).IsAcyclic) :
    ∃ (x y : {u // u ∉ F}), x ≠ y ∧ H.Adj v x.1 ∧ H.Adj v y.1 ∧
      (H.induce {u | u ∉ F}).Reachable x y := by
  classical
  unfold SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨u₀, w, hw⟩ := hcyc
  -- The cycle `w` must visit `v` (otherwise it stays inside `H[V \ F]`, contradicting `hTac`)
  have hv_mem : (⟨v, by simp⟩ : {u // u ∉ F.erase v}) ∈ w.support := by
    by_contra hnot
    have hsub : ∀ z ∈ w.support, z.1 ∉ F := by
      intro z hz hzF
      have hne : z.1 ≠ v := fun h => by
        have hzv : z = (⟨v, by simp⟩ : {u // u ∉ F.erase v}) := Subtype.ext h
        exact hnot (hzv ▸ hz)
      exact z.2 (Finset.mem_erase.2 ⟨hne, hzF⟩)
    let φ : ((H.induce {u | u ∉ F.erase v}).induce {z | z.1 ∉ F}) →g (H.induce {u | u ∉ F}) :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        map_rel' := fun h => h }
    let wT : (H.induce {u | u ∉ F}).Walk ⟨u₀.1, hsub u₀ w.start_mem_support⟩
        ⟨u₀.1, hsub u₀ w.start_mem_support⟩ :=
      (w.induce {z | z.1 ∉ F} hsub).map φ
    have hwT_cyc : wT.IsCycle := by
      have hinj : Function.Injective φ := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun q : {u // u ∉ F} => q.1) h))
      have hind_cyc : (w.induce {z | z.1 ∉ F} hsub).IsCycle := by
        let f := (SimpleGraph.Embedding.induce (G := H.induce {u | u ∉ F.erase v})
          {z : {u // u ∉ F.erase v} | z.1 ∉ F}).toHom
        have hm := w.map_induce (s := {z | z.1 ∉ F}) hsub
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · have he : (w.induce _ hsub).edges.map (Sym2.map f) = w.edges := by
            rw [← SimpleGraph.Walk.edges_map]; exact congrArg SimpleGraph.Walk.edges hm
          exact List.Nodup.of_map _ (he ▸ hw.edges_nodup)
        · intro hnil; have : w = .nil := by rw [← hm, hnil]; rfl
          exact hw.ne_nil this
        · have hs : (w.induce _ hsub).support.tail.map f = w.support.tail := by
            rw [List.map_tail, ← SimpleGraph.Walk.support_map]
            exact congrArg (fun p => p.support.tail) hm
          exact List.Nodup.of_map _ (hs ▸ hw.support_nodup)
      exact hind_cyc.map hinj
    exact hTac wT hwT_cyc
  -- Rotate `w` to start at `v`
  let v' : {u // u ∉ F.erase v} := ⟨v, by simp⟩
  let wr := w.rotate v' hv_mem
  have hwr_cyc : wr.IsCycle := hw.rotate hv_mem
  cases h : wr with
  | nil => exact (hwr_cyc.ne_nil h).elim
  | @cons _ x _ hvx w1 =>
    -- `w1` is a path from `x` to `v'` of length ≥ 2 whose internal vertices avoid `v'`
    have hlen3 : 3 ≤ wr.length := hwr_cyc.three_le_length
    rw [h] at hlen3
    cases hrev : w1.reverse with
    | nil =>
      have : w1 = .nil := by simpa using congrArg SimpleGraph.Walk.reverse hrev
      rw [this] at hlen3; simp at hlen3
    | @cons _ y _ hvy w2 =>
      -- `w2.reverse` is a walk from `x` to `y` whose support is inside `w1.support.dropLast`,
      -- avoiding `v'`!
      have hsupp_nd : wr.support.tail.Nodup := hwr_cyc.support_nodup
      rw [h] at hsupp_nd
      -- Note `wr.support = v' :: w1.support` so `wr.support.tail = w1.support`
      change w1.support.Nodup at hsupp_nd
      have hx_ne_v : x ≠ v' := hvx.ne.symm
      have hy_ne_v : y ≠ v' := hvy.ne.symm
      have hx_notF : x.1 ∉ F := fun hF =>
        x.2 (Finset.mem_erase.2 ⟨fun h => hx_ne_v (Subtype.ext h), hF⟩)
      have hy_notF : y.1 ∉ F := fun hF =>
        y.2 (Finset.mem_erase.2 ⟨fun h => hy_ne_v (Subtype.ext h), hF⟩)
      -- `x ≠ y` because `w1.support.Nodup` and `w1.reverse = cons hvy w2` with `w2.length ≥ 1`
      have hw2_pos : 1 ≤ w2.length := by
        have hlen1 : w1.length = w1.reverse.length := (SimpleGraph.Walk.length_reverse w1).symm
        rw [hrev] at hlen1
        simp only [SimpleGraph.Walk.length_cons] at hlen3 hlen1
        omega
      have hxy : x ≠ y := by
        intro heq
        subst heq
        have hw1_rev_supp : w1.reverse.support = v' :: w2.support := by rw [hrev]; rfl
        have h1 : w1.support.reverse = v' :: w2.support := by
          rw [← SimpleGraph.Walk.support_reverse, hw1_rev_supp]
        have hnd_rev : (v' :: w2.support).Nodup := by
          rw [← h1]; exact List.nodup_reverse.2 hsupp_nd
        have hw2_nd : w2.support.Nodup := (List.nodup_cons.1 hnd_rev).2
        -- `w2` is a walk from `x` to `x` of length ≥ 1, so `x` appears at both ends of `w2.support`
        cases w2 with
        | nil => simp at hw2_pos
        | cons hadj w3 =>
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw2_nd
          exact hw2_nd.1 (SimpleGraph.Walk.end_mem_support w3)
      -- Every vertex in `w2.support` is `≠ v'`, hence `∉ F`
      have hw2_avoid : ∀ z ∈ w2.support, z.1 ∉ F := by
        intro z hz hzF
        have hne : z ≠ v' := by
          intro heq
          subst heq
          have h1 : w1.support.reverse = v' :: w2.support := by
            rw [← SimpleGraph.Walk.support_reverse, hrev]; rfl
          have hnd_rev : (v' :: w2.support).Nodup := by
            rw [← h1]; exact List.nodup_reverse.2 hsupp_nd
          exact (List.nodup_cons.1 hnd_rev).1 hz
        exact z.2 (Finset.mem_erase.2 ⟨fun h => hne (Subtype.ext h), hzF⟩)
      let φ₂ : ((H.induce {u | u ∉ F.erase v}).induce {z | z.1 ∉ F}) →g (H.induce {u | u ∉ F}) :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          map_rel' := fun h => h }
      let p : (H.induce {u | u ∉ F}).Walk ⟨y.1, hy_notF⟩ ⟨x.1, hx_notF⟩ :=
        (w2.induce {z | z.1 ∉ F} hw2_avoid).map φ₂
      exact ⟨⟨x.1, hx_notF⟩, ⟨y.1, hy_notF⟩,
        fun h => hxy (Subtype.ext (congrArg (fun q : {u // u ∉ F} => q.1) h)),
        hvx, hvy, ⟨p.reverse⟩⟩

/-- Key 3-approximation graph inequality: for any finite simple graph `H` with minimum degree
`≥ 2`, any minimal feedback vertex set `F` of `H`, and any feedback vertex set `F*` of `H`,
`∑_{v ∈ F} (d_H(v) - 1) ≤ 3 * ∑_{v ∈ F*} (d_H(v) - 1)`. -/
theorem sum_deg_sub_one_le_three_mul_opt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmin_deg : ∀ v : V, 2 ≤ H.degree v)
    (F Fstar : Finset V)
    (hF_fvs : (H.induce {v | v ∉ F}).IsAcyclic)
    (hF_min : ∀ v ∈ F, ¬ (H.induce {u | u ∉ F.erase v}).IsAcyclic)
    (hFstar_fvs : (H.induce {v | v ∉ Fstar}).IsAcyclic) :
    ∑ v ∈ F, (H.degree v - 1) ≤ 3 * ∑ v ∈ Fstar, (H.degree v - 1) := by
  classical
  -- Step 1: Lower bound `cycleRank H ≤ ∑_{v ∈ Fstar} (H.degree v - 1)`
  have hlower : cycleRank H ≤ ∑ v ∈ Fstar, (H.degree v - 1) := by
    -- Sum over connected components of `H`
    have hcomp_lb : ∀ c : H.ConnectedComponent,
        let Kc : Finset V := Finset.univ.filter fun v => H.connectedComponentMk v = c
        let Hc := H.induce {v | v ∈ Kc}
        Hc.edgeFinset.card + 1 - Kc.card ≤ ∑ v ∈ Fstar.filter (· ∈ Kc), (H.degree v - 1) := by
      intro c Kc Hc
      let Fc : Finset {v // v ∈ Kc} := Finset.univ.filter fun x => x.1 ∈ Fstar
      have hdeg_eq : ∀ x : {v // v ∈ Kc}, Hc.degree x = H.degree x.1 := by
        intro x
        rw [SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_bij (fun u _ => u.1)
          (fun u hu => (SimpleGraph.mem_neighborFinset H _ _).2
            ((SimpleGraph.mem_neighborFinset Hc _ _).1 hu))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ?_)
        have hadj : H.Adj x.1 u := (SimpleGraph.mem_neighborFinset H _ _).1 hu
        have hu_mem : u ∈ Kc := by
          simp only [Kc, Finset.mem_filter, Finset.mem_univ, true_and]
          have hx_mem : H.connectedComponentMk x.1 = c := (Finset.mem_filter.1 x.2).2
          rw [← hx_mem]
          exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
        exact ⟨⟨u, hu_mem⟩, (SimpleGraph.mem_neighborFinset Hc _ _).2 hadj, rfl⟩
      have hsum_Fc : ∑ x ∈ Fc, (Hc.degree x - 1) =
          ∑ v ∈ Fstar.filter (· ∈ Kc), (H.degree v - 1) := by
        refine Finset.sum_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).2, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, (Finset.mem_filter.1 hv).2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).1⟩, rfl⟩)
          (fun x _ => by rw [hdeg_eq x])
      rw [← hsum_Fc]
      have hcard_Kc : Fintype.card {v // v ∈ Kc} = Kc.card := Fintype.card_coe Kc
      by_cases hall : Fc = Finset.univ
      · -- Entire component `Kc` is contained in `Fstar`
        rw [hall]
        have hge2 : ∀ x : {v // v ∈ Kc}, 2 ≤ Hc.degree x := fun x => by
          rw [hdeg_eq x]; exact hmin_deg x.1
        have hsum_deg : ∑ x : {v // v ∈ Kc}, Hc.degree x = 2 * Hc.edgeFinset.card :=
          Hc.sum_degrees_eq_twice_card_edges
        have hsum_sub : ∑ x : {v // v ∈ Kc}, (Hc.degree x - 1) + Fintype.card {v // v ∈ Kc} =
            ∑ x : {v // v ∈ Kc}, Hc.degree x := by
          have : ∑ x : {v // v ∈ Kc}, ((Hc.degree x - 1) + 1) =
              ∑ x : {v // v ∈ Kc}, Hc.degree x :=
            Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (by have := hge2 x; omega)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one] at this
          exact this
        have hne_Kc : 1 ≤ Kc.card := by
          obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
          have : v₀ ∈ Kc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv₀⟩
          exact Finset.card_pos.2 ⟨v₀, this⟩
        have h2E : 2 * Kc.card ≤ 2 * Hc.edgeFinset.card := by
          calc 2 * Kc.card = ∑ _x : {v // v ∈ Kc}, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ x : {v // v ∈ Kc}, Hc.degree x := Finset.sum_le_sum fun x _ => hge2 x
            _ = 2 * Hc.edgeFinset.card := hsum_deg
        omega
      · -- Some vertex of `Kc` lies outside `Fstar`, so `T*c := Hc[Fcᶜ]` is nonempty & acyclic
        have hne_T : (Fcᶜ : Finset {v // v ∈ Kc}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          apply hall
          ext x
          simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact Finset.notMem_empty x (h ▸ Finset.mem_compl.2 hx)
        obtain ⟨x₀, hx₀⟩ := hne_T
        let Tc := Hc.induce {x | x ∉ Fc}
        have hTc_ac : Tc.IsAcyclic := by
          let f : Tc ↪g H.induce {v | v ∉ Fstar} :=
            { toFun := fun z => ⟨z.1.1, fun hF =>
                z.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)⟩
              inj' := fun _ _ h =>
                Subtype.ext (Subtype.ext (congrArg (fun a : {v // v ∉ Fstar} => a.1) h))
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hFstar_fvs (w.map f.toHom) (hw.map f.injective)
        have hTc_comp : 1 ≤ Fintype.card Tc.ConnectedComponent := by
          have : Nonempty Tc.ConnectedComponent :=
            ⟨Tc.connectedComponentMk ⟨x₀, Finset.mem_compl.1 hx₀⟩⟩
          exact Fintype.card_pos
        have hTc_eq := isAcyclic_card_edgeFinset_add_card_comp Tc hTc_ac
        have hFc_le_Kc : Fc.card ≤ Kc.card := by
          rw [← hcard_Kc]; exact Finset.card_le_univ Fc
        have hTc_card : Fintype.card {x : {v // v ∈ Kc} // x ∉ Fc} = Kc.card - Fc.card := by
          have h1 := Fintype.card_subtype_compl (fun x : {v // v ∈ Kc} => x ∈ Fc)
          have h2 : Fintype.card {x : {v // v ∈ Kc} // x ∈ Fc} = Fc.card := Fintype.card_coe Fc
          omega
        obtain ⟨hpart1, _, hpart3⟩ := edge_partition_identities Hc Fc
        have hpart1' : ∑ x ∈ Fc, Hc.degree x =
            (∑ x ∈ Fc, ((Hc.neighborFinset x).filter fun u => u ∉ Fc).card) +
            2 * (Hc.induce {v | v ∈ Fc}).edgeFinset.card := by convert hpart1
        have hpart3' : Hc.edgeFinset.card =
            (Hc.induce {v | v ∈ Fc}).edgeFinset.card +
            (∑ x ∈ Fc, ((Hc.neighborFinset x).filter fun u => u ∉ Fc).card) +
            Tc.edgeFinset.card := by convert hpart3
        have hsum_sub : ∑ x ∈ Fc, (Hc.degree x - 1) + Fc.card = ∑ x ∈ Fc, Hc.degree x := by
          have : ∑ x ∈ Fc, ((Hc.degree x - 1) + 1) = ∑ x ∈ Fc, Hc.degree x :=
            Finset.sum_congr rfl fun x _ =>
              Nat.sub_add_cancel (by have := hmin_deg x.1; rw [← hdeg_eq x] at this; omega)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at this
          exact this
        have hTc_card_eq : Fintype.card {x : {v // v ∈ Kc} | x ∉ Fc} = Kc.card - Fc.card :=
          hTc_card
        omega
    -- Sum `hcomp_lb` over all `c : H.ConnectedComponent`
    have hV_sum : ∑ c : H.ConnectedComponent,
        (Finset.univ.filter fun v : V => H.connectedComponentMk v = c).card = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ
        ext v; simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hva hvb
        exact hab ((Finset.mem_filter.1 hva).2.symm.trans (Finset.mem_filter.1 hvb).2)
    have hE_sum : ∑ c : H.ConnectedComponent,
        (H.induce {v | v ∈ Finset.univ.filter fun u =>
          H.connectedComponentMk u = c}).edgeFinset.card =
        H.edgeFinset.card := by
      -- Every edge of `H` lies inside a unique connected component
      have hbi : (Finset.univ.biUnion fun c : H.ConnectedComponent =>
          (H.induce {v | v ∈ Finset.univ.filter fun u =>
            H.connectedComponentMk u = c}).edgeFinset.image (Sym2.map Subtype.val)) =
          H.edgeFinset := by
        ext e
        refine Sym2.inductionOn e (fun u v => ?_)
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
          SimpleGraph.mem_edgeFinset, true_and]
        constructor
        · rintro ⟨c, e', he', heq⟩
          refine Sym2.inductionOn e' (fun a b hab heq' => ?_) he' heq
          have : s(a.1, b.1) = s(u, v) := heq'
          rw [Sym2.eq_iff] at this
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        · intro huv
          have hcu : H.connectedComponentMk u = H.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.sound huv.reachable
          refine ⟨H.connectedComponentMk u,
            s(⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩,
              ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcu.symm⟩⟩),
            huv, rfl⟩
      rw [← hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => (Finset.card_image_of_injective _
          (Sym2.map.injective Subtype.val_injective)).symm
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e hea heb
        rw [Finset.mem_image] at hea heb
        obtain ⟨e1, _, rfl⟩ := hea
        obtain ⟨e2, _, heq⟩ := heb
        refine Sym2.inductionOn e1 (fun x1 y1 heq1 => ?_) heq
        refine Sym2.inductionOn e2 (fun x2 y2 heq2 => ?_) heq1
        have : s(x2.1, y2.1) = s(x1.1, y1.1) := heq2
        rw [Sym2.eq_iff] at this
        have hx1 := (Finset.mem_filter.1 x1.2).2
        have hx2 := (Finset.mem_filter.1 x2.2).2
        have hy2 := (Finset.mem_filter.1 y2.2).2
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab (hx1.symm.trans (h1 ▸ hx2))
        · exact hab (hx1.symm.trans (h2 ▸ hy2))
    have hFstar_sum : ∑ c : H.ConnectedComponent,
        ∑ v ∈ Fstar.filter (· ∈ Finset.univ.filter fun u => H.connectedComponentMk u = c),
          (H.degree v - 1) = ∑ v ∈ Fstar, (H.degree v - 1) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hva hvb
        exact hab ((Finset.mem_filter.1 (Finset.mem_filter.1 hva).2).2.symm.trans
          (Finset.mem_filter.1 (Finset.mem_filter.1 hvb).2).2)
    have hsum_comp_ge : ∀ c : H.ConnectedComponent,
        (Finset.univ.filter fun u : V => H.connectedComponentMk u = c).card ≤
          (H.induce {v | v ∈ Finset.univ.filter fun u =>
            H.connectedComponentMk u = c}).edgeFinset.card + 1 := by
      intro c
      let Kc := Finset.univ.filter fun u : V => H.connectedComponentMk u = c
      let Hc := H.induce {v | v ∈ Kc}
      have hconn : Fintype.card Hc.ConnectedComponent ≤ 1 := by
        refine Fintype.card_le_one_iff.2 fun a b => ?_
        induction a using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          induction b using SimpleGraph.ConnectedComponent.ind with
          | _ y =>
            have hxy : H.Reachable x.1 y.1 :=
              SimpleGraph.ConnectedComponent.exact
                ((Finset.mem_filter.1 x.2).2.trans (Finset.mem_filter.1 y.2).2.symm)
            obtain ⟨w⟩ := hxy
            have hw_in : ∀ z ∈ w.support, z ∈ Kc := by
              intro z hz
              have hxz : H.Reachable x.1 z := ⟨w.takeUntil z hz⟩
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (SimpleGraph.ConnectedComponent.sound hxz.symm).trans (Finset.mem_filter.1 x.2).2⟩
            exact SimpleGraph.ConnectedComponent.sound ⟨w.induce {v | v ∈ Kc} hw_in⟩
      have hcard_le := card_le_card_edgeFinset_add_card_comp Hc
      have hcard_Kc : Fintype.card {v | v ∈ Kc} = Kc.card := Fintype.card_coe Kc
      have hgoal : Kc.card ≤ Hc.edgeFinset.card + 1 := by omega
      convert hgoal
    have hsum_cr : ∑ c : H.ConnectedComponent,
        ((H.induce {v | v ∈ Finset.univ.filter fun u =>
          H.connectedComponentMk u = c}).edgeFinset.card + 1 -
          (Finset.univ.filter fun u => H.connectedComponentMk u = c).card) = cycleRank H := by
      have h1 : (∑ c : H.ConnectedComponent,
          ((H.induce {v | v ∈ Finset.univ.filter fun u =>
            H.connectedComponentMk u = c}).edgeFinset.card + 1 -
            (Finset.univ.filter fun u => H.connectedComponentMk u = c).card)) +
          (∑ c : H.ConnectedComponent,
            (Finset.univ.filter fun u => H.connectedComponentMk u = c).card) =
          ∑ c : H.ConnectedComponent,
            ((H.induce {v | v ∈ Finset.univ.filter fun u =>
              H.connectedComponentMk u = c}).edgeFinset.card + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hsum_comp_ge c)
      rw [hV_sum, Finset.sum_add_distrib, hE_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one] at h1
      have hge := card_le_card_edgeFinset_add_card_comp H
      unfold cycleRank
      omega
    calc cycleRank H
        = ∑ c : H.ConnectedComponent,
            ((H.induce {v | v ∈ Finset.univ.filter fun u =>
              H.connectedComponentMk u = c}).edgeFinset.card + 1 -
              (Finset.univ.filter fun u => H.connectedComponentMk u = c).card) := hsum_cr.symm
      _ ≤ ∑ c : H.ConnectedComponent,
            ∑ v ∈ Fstar.filter (· ∈ Finset.univ.filter fun u =>
              H.connectedComponentMk u = c), (H.degree v - 1) :=
          Finset.sum_le_sum fun c _ => by convert hcomp_lb c
      _ = ∑ v ∈ Fstar, (H.degree v - 1) := hFstar_sum
  -- Step 2: `F.card ≤ cycleRank H` by deleting one redundant edge per `v ∈ F`
  have hF_le_cr : F.card ≤ cycleRank H := by
    have hchoose : ∀ v ∈ F, ∃ (x y : {u // u ∉ F}), x ≠ y ∧ H.Adj v x.1 ∧ H.Adj v y.1 ∧
        (H.induce {u | u ∉ F}).Reachable x y := fun v hv =>
      exists_two_nbrs_same_comp_of_not_acyclic hv hF_fvs (hF_min v hv)
    choose xOf yOf hxy_ne hx_adj hy_adj hxy_reach using hchoose
    let delEdges : Finset (Sym2 V) := F.attach.image fun v => s(v.1, (xOf v.1 v.2).1)
    let H' := H.deleteEdges (delEdges : Set (Sym2 V))
    -- All `F.card` deleted edges are distinct and lie in `H.edgeFinset`
    have hdel_card : delEdges.card = F.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exact ((xOf b.1 b.2).2 (h1 ▸ a.2)).elim
    have hdel_sub : delEdges ⊆ H.edgeFinset := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨v, _, rfl⟩ := he
      exact SimpleGraph.mem_edgeFinset.2 (hx_adj v.1 v.2)
    have hE' : H'.edgeFinset.card + F.card = H.edgeFinset.card := by
      have hset : H'.edgeFinset = H.edgeFinset \ delEdges := by
        ext e
        simp only [H', SimpleGraph.mem_edgeFinset, Finset.mem_sdiff,
          SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
      rw [hset, ← hdel_card]
      exact Finset.card_sdiff_add_card_eq_card hdel_sub
    -- Deleting `delEdges` preserves reachability (every deleted edge `s(v, x_v)` is bypassed via
    -- `v - y_v ~_T x_v`, which avoids `delEdges`!)
    have hT_stay : ∀ a b : {u // u ∉ F}, (H.induce {u | u ∉ F}).Adj a b → H'.Adj a.1 b.1 := by
      intro a b hab
      refine SimpleGraph.deleteEdges_adj.2 ⟨hab, fun hmem => ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨v, _, heq⟩ := hmem
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact a.2 (h1 ▸ v.2)
      · exact b.2 (h1 ▸ v.2)
    have hy_stay : ∀ (v : V) (hv : v ∈ F), H'.Adj v (yOf v hv).1 := by
      intro v hv
      refine SimpleGraph.deleteEdges_adj.2 ⟨hy_adj v hv, fun hmem => ?_⟩
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨w, _, heq⟩ := hmem
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · subst h1
        exact hxy_ne w.1 w.2 (Subtype.ext h2)
      · exact (yOf v hv).2 (h1.symm ▸ w.2)
    have hreach_iff : ∀ u w : V, H'.Reachable u w ↔ H.Reachable u w := fun u w => by
      constructor
      · exact fun h => h.mono (SimpleGraph.deleteEdges_le _)
      · intro ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          by_cases hdel : s(a, b) ∈ (delEdges : Set (Sym2 V))
          · rw [Finset.mem_coe, Finset.mem_image] at hdel
            obtain ⟨v, _, heq⟩ := hdel
            have hT_path : H'.Reachable (yOf v.1 v.2).1 (xOf v.1 v.2).1 :=
              (hxy_reach v.1 v.2).symm.map
                { toFun := Subtype.val
                  map_rel' := fun h => hT_stay _ _ h }
            have hvx' : H'.Reachable v.1 (xOf v.1 v.2).1 :=
              (hy_stay v.1 v.2).reachable.trans hT_path
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1 ▸ h2 ▸ hvx'
            · exact h1 ▸ h2 ▸ hvx'.symm
          · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hab, hdel⟩)
    have hc' : Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent := by
      refine Fintype.card_congr
        { toFun := SimpleGraph.ConnectedComponent.map
            (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
          invFun := SimpleGraph.ConnectedComponent.lift
            (fun x => H'.connectedComponentMk x) fun a b w _ =>
              SimpleGraph.ConnectedComponent.sound ((hreach_iff a b).2 ⟨w⟩)
          left_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
          right_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c }
    have hbound := card_le_card_edgeFinset_add_card_comp H'
    unfold cycleRank
    omega
  -- Step 3: Combine `edge_partition_identities` + `hF_le_cr` to get `LHS ≤ 3 * cycleRank H`
  obtain ⟨hpart1, hpart2, hpart3⟩ := edge_partition_identities H F
  let T := H.induce {v | v ∉ F}
  have hT_eq := isAcyclic_card_edgeFinset_add_card_comp T hF_fvs
  have hT_card : Fintype.card {v // v ∉ F} = Fintype.card V - F.card := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ F)
    have h2 : Fintype.card {v // v ∈ F} = F.card := Fintype.card_coe F
    omega
  -- `2 * |T| ≤ ∑_{v ∈ Fᶜ} d_H(v) = e(F, T) + 2 * |E(T)|`, hence `2 * c(T) ≤ e(F, T)`
  have hT_deg_ge : 2 * (Fintype.card V - F.card) ≤ ∑ v ∈ Fᶜ, H.degree v := by
    calc 2 * (Fintype.card V - F.card)
        = 2 * Fᶜ.card := by rw [Finset.card_compl]
      _ = ∑ _v ∈ Fᶜ, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ Fᶜ, H.degree v := Finset.sum_le_sum fun v _ => hmin_deg v
  have hsum_F_sub : ∑ v ∈ F, (H.degree v - 1) + F.card = ∑ v ∈ F, H.degree v := by
    have : ∑ v ∈ F, ((H.degree v - 1) + 1) = ∑ v ∈ F, H.degree v :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (by have := hmin_deg v; omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at this
    exact this
  have hV_le := card_le_card_edgeFinset_add_card_comp H
  have hF_le_V : F.card ≤ Fintype.card V := Finset.card_le_univ F
  unfold cycleRank at hlower hF_le_cr
  omega


end

end Papers.arxiv_2208_12543
