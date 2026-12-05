module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01119.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Directed Graph Reduction Rules (Section 3.1)

This module formalizes the DFVS graph kernelization rules of Section 3.1 (`main.tex:93-109`) of
Alex Meiburg, *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set*
(`arXiv:2208.01119`).

## Main results

### Used Graph Rules (`main.tex:95-100`)
* `exists_scc_of_isDirCycle`, `isDFVS_iff_forall_scc`, `dfvsNum_eq_sum_scc`: **Rule 3.1.1** —
  SCC decomposition of directed cycles, DFVS membership, and `dfvsNum`.
* `dfvsNum_bypass_of_inDeg_le_one`, `dfvsNum_bypass_of_outDeg_le_one`: **Rule 3.1.2** —
  contracting (bypassing) a loopless vertex of in-degree ≤ 1 or out-degree ≤ 1 preserves
  `dfvsNum`.
* `isDFVS_deleteVerts_of_inDeg_zero_or_outDeg_zero`,
  `dfvsNum_deleteVerts_of_inDeg_zero_or_outDeg_zero`: **Rule 3.1.3** — removing vertices of
  in-degree 0 or out-degree 0 preserves DFVS and `dfvsNum`.
* `isDFVS_iff_of_selfLoop`, `dfvsNum_of_selfLoop`: **Rule 3.1.4** — self-loop vertices must be
  included in every DFVS and shift `dfvsNum` by `1`.

### Considered Rules (`main.tex:103-108`)
* `twins_mem_iff_of_minimal_dfvs`: **Twins** — twin vertices are either both included or both
  excluded in every inclusion-minimal DFVS.
* `vertexDomination_cycle_passes_through`, `vertexDomination_dfvsNum_bypass`: **Vertex Domination**
  — if `u ≠ v` and all descendants of `u` in `G \ {v}` form an acyclic graph, every cycle through
  `u` visits `v`, so bypassing `u` preserves `dfvsNum`; plus
  `vertexDomination_literal_delete_counterexample` showing literal deletion of `u` (without
  bypassing) fails on the 2-cycle.
* `pairwiseExclusion_dfvsNum`: **Pairwise Exclusion** — adjacent twins allow fixing `u` into an
  optimal DFVS.
-/

public section

namespace Papers.arxiv_2208_01119

variable {V : Type*}

/-! ### Helper lemmas for finite disjoint unions and SCCs -/

private theorem encard_biUnion_finset {ι : Type*} (s : Finset ι)
    (f : ι → Set V) (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    (⋃ i ∈ s, f i).encard = ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      refine hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Set.encard_union_eq hdisj_at, ih]
    exact hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))

private theorem transGen_of_map {r s : V → V → Prop} (f : V → V)
    (hmap : ∀ x y, r x y → Relation.TransGen s (f x) (f y)) {a b : V}
    (hab : Relation.TransGen r a b) : Relation.TransGen s (f a) (f b) := by
  induction hab with
  | single h => exact hmap _ _ h
  | tail _ h ih => exact ih.trans (hmap _ _ h)

private theorem transGen_reverse {r : V → V → Prop} {a b : V}
    (h : Relation.TransGen r a b) : Relation.TransGen (fun x y ↦ r y x) b a := by
  induction h with
  | single hxy => exact Relation.TransGen.single hxy
  | tail _ hbc ih => exact Relation.TransGen.head hbc ih

/-- Two vertices `u` and `v` are mutually reachable in `G` (same strongly connected component). -/
def MutuallyReachable (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u

/-- The equivalence relation partitioning `V` into strongly connected components of `G`. -/
def sccSetoid (G : Digraph V) : Setoid V where
  r := MutuallyReachable G
  iseqv :=
    { refl := fun _ ↦ ⟨.refl, .refl⟩
      symm := fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨h1.trans h3, h4.trans h2⟩ }

/-- Strongly connected components of a directed graph `G`. -/
abbrev SCC (G : Digraph V) : Type _ := Quotient (sccSetoid G)

/-- Vertex set of a strongly connected component `q : SCC G`. -/
def sccClass (G : Digraph V) (q : SCC G) : Set V :=
  {v : V | Quotient.mk (sccSetoid G) v = q}

/-- Any two vertices in a directed cycle `c` are mutually reachable in `G`. -/
theorem mutuallyReachable_of_mem_dirCycle {G : Digraph V} {c : List V} (hc : IsDirCycle G c)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) : MutuallyReachable G u v := by
  have hpair :=
    Cycle.chain_iff_pairwise.mp (hc.chain.imp fun _ _ h ↦ Relation.ReflTransGen.single h)
  exact ⟨hpair u hu v hv, hpair v hv u hu⟩

/-- **Rule 3.1.1 / Rule 3.2.2 (`main.tex:96, 115`)**: every simple directed cycle lies entirely
within a single strongly connected component of `G`. -/
theorem exists_scc_of_isDirCycle {G : Digraph V} {c : List V} (hc : IsDirCycle G c) :
    ∃ q : SCC G, ∀ v ∈ c, v ∈ sccClass G q := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil c hc.ne_nil
  refine ⟨Quotient.mk (sccSetoid G) u, fun v hv ↦ ?_⟩
  exact Quotient.sound (mutuallyReachable_of_mem_dirCycle hc hv hu)

/-- **Rule 3.1.1 (SCC splitting for DFVS, `main.tex:96`)**: `S` is a DFVS of `G` if and only if
`S` is a DFVS of the induced subdigraph on every strongly connected component of `G`. -/
theorem isDFVS_iff_forall_scc {G : Digraph V} {S : Set V} :
    IsDFVS G S ↔ ∀ q : SCC G, IsDFVS (induceDigraph G (sccClass G q)) S := by
  simp only [isDFVS_iff_hits_cycles, isDirCycle_induceDigraph_iff]
  constructor
  · intro h q c ⟨hc, _⟩
    exact h c hc
  · intro h c hc
    obtain ⟨q, hq⟩ := exists_scc_of_isDirCycle hc
    exact h q c ⟨hc, hq⟩

/-- **Rule 3.1.1 (SCC additivity of `dfvsNum`, `main.tex:96`)**: when `G` has finitely many
strongly connected components, `dfvsNum G` equals the sum of `dfvsNum` over all SCCs. -/
theorem dfvsNum_eq_sum_scc (G : Digraph V) [Fintype (SCC G)] :
    dfvsNum G = ∑ q : SCC G, dfvsNum (induceDigraph G (sccClass G q)) := by
  classical
  have hchoice : ∀ q : SCC G, ∃ Sq : Set V,
      Sq ⊆ sccClass G q ∧ Sq.encard = dfvsNum (induceDigraph G (sccClass G q)) ∧
      IsDFVS (induceDigraph G (sccClass G q)) Sq := by
    intro q
    obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists (induceDigraph G (sccClass G q))
    have hT'dfvs : IsDFVS (induceDigraph G (sccClass G q)) (T ∩ sccClass G q) := by
      rw [isDFVS_iff_hits_cycles] at hTdfvs ⊢
      intro c hc
      obtain ⟨v, hvc, hvT⟩ := hTdfvs c hc
      exact ⟨v, hvc, hvT, (isDirCycle_induceDigraph_iff.mp hc).2 v hvc⟩
    have hT'card : (T ∩ sccClass G q).encard = dfvsNum (induceDigraph G (sccClass G q)) :=
      le_antisymm ((Set.encard_le_encard Set.inter_subset_left).trans_eq hTcard) hT'dfvs.dfvsNum_le
    exact ⟨T ∩ sccClass G q, Set.inter_subset_right, hT'card, hT'dfvs⟩
  choose Sq hSq_sub hSq_card hSq_dfvs using hchoice
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (SCC G)) : Set (SCC G)) Sq := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have h1 : Quotient.mk (sccSetoid G) x = q₁ := hSq_sub q₁ hx1
    have h2 : Quotient.mk (sccSetoid G) x = q₂ := hSq_sub q₂ hx2
    exact hne (h1.symm.trans h2)
  apply le_antisymm
  · let S : Set V := ⋃ q ∈ (Finset.univ : Finset (SCC G)), Sq q
    have hSdfvs : IsDFVS G S := by
      rw [isDFVS_iff_forall_scc]
      intro q
      exact (hSq_dfvs q).mono_set (Set.subset_biUnion_of_mem (Finset.mem_univ q))
    have hScard : S.encard = ∑ q : SCC G, (Sq q).encard :=
      encard_biUnion_finset Finset.univ Sq hdisj
    calc
      dfvsNum G ≤ S.encard := hSdfvs.dfvsNum_le
      _ = ∑ q : SCC G, (Sq q).encard := hScard
      _ = ∑ q : SCC G, dfvsNum (induceDigraph G (sccClass G q)) := by
        refine Finset.sum_congr rfl fun q _ ↦ hSq_card q
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    have hSpart : S = ⋃ q ∈ (Finset.univ : Finset (SCC G)), (S ∩ sccClass G q) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, exists_prop, true_and]
      exact ⟨fun hx ↦ ⟨Quotient.mk (sccSetoid G) x, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hdisjS : Set.PairwiseDisjoint ((Finset.univ : Finset (SCC G)) : Set (SCC G))
        (fun q ↦ S ∩ sccClass G q) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x ⟨_, hx1⟩ ⟨_, hx2⟩
      exact hne (hx1.symm.trans hx2)
    have hsumS : S.encard = ∑ q : SCC G, (S ∩ sccClass G q).encard := by
      conv_lhs => rw [hSpart]
      exact encard_biUnion_finset Finset.univ (fun q ↦ S ∩ sccClass G q) hdisjS
    rw [← hScard, hsumS]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hq : IsDFVS (induceDigraph G (sccClass G q)) (S ∩ sccClass G q) := by
      rw [isDFVS_iff_hits_cycles]
      intro c hc
      obtain ⟨hcG, hcq⟩ := isDirCycle_induceDigraph_iff.mp hc
      obtain ⟨v, hvc, hvS⟩ := isDFVS_iff_hits_cycles.mp hSdfvs c hcG
      exact ⟨v, hvc, hvS, hcq v hvc⟩
    exact hq.dfvsNum_le

/-! ### Section 3.1 — Rules 2, 3, 4 (Degree-0, Self-Loop, Degree-1 Bypass) -/

/-- **Rule 3.1.3 (`main.tex:98`)**: a vertex of in-degree `0` or out-degree `0` lies on no directed
cycle, so deleting it preserves DFVS membership. -/
theorem isDFVS_deleteVerts_of_inDeg_zero_or_outDeg_zero {G : Digraph V} {v : V}
    (hdeg : (∀ x, ¬ G.Adj x v) ∨ (∀ y, ¬ G.Adj v y)) (S : Set V) :
    IsDFVS G S ↔ IsDFVS (deleteVerts G {v}) S := by
  simp only [isDFVS_iff_hits_cycles, isDirCycle_deleteVerts_iff]
  constructor
  · intro h c ⟨hc, _⟩
    exact h c hc
  · intro h c hc
    refine h c ⟨hc, fun u huc huv ↦ ?_⟩
    subst huv
    have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem huc
    rcases hdeg with hin | hout
    · have hpos : 0 < c.length := List.length_pos_iff.mpr hc.ne_nil
      let p := (i + c.length - 1) % c.length
      have hp : p < c.length := Nat.mod_lt _ hpos
      have hadj := hch ⟨p, hp⟩
      have hsucc : (p + 1) % c.length = i := by
        change ((i + c.length - 1) % c.length + 1) % c.length = i
        rw [Nat.mod_add_mod]
        have h1 : i + c.length - 1 + 1 = i + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have htarget : c[(⟨(p + 1) % c.length, Nat.mod_lt _ hpos⟩ : Fin c.length)] = u := by
        rw [Fin.getElem_fin]
        simpa [hsucc] using heq
      rw [htarget] at hadj
      exact hin _ hadj
    · have hadj := hch ⟨i, hi⟩
      rw [Fin.getElem_fin, heq] at hadj
      exact hout _ hadj

/-- **Rule 3.1.3 (`main.tex:98`)**: removing a vertex of in-degree `0` or out-degree `0` preserves
`dfvsNum`. -/
theorem dfvsNum_deleteVerts_of_inDeg_zero_or_outDeg_zero {G : Digraph V} {v : V}
    (hdeg : (∀ x, ¬ G.Adj x v) ∨ (∀ y, ¬ G.Adj v y)) :
    dfvsNum G = dfvsNum (deleteVerts G {v}) :=
  dfvsNum_congr (isDFVS_deleteVerts_of_inDeg_zero_or_outDeg_zero hdeg)

/-- **Rule 3.1.4 (`main.tex:99`)**: a vertex `v` with a self-loop must belong to every DFVS of
`G`. -/
theorem isDFVS_iff_of_selfLoop {G : Digraph V} {v : V} (hloop : G.Adj v v) {S : Set V} :
    IsDFVS G S ↔ v ∈ S ∧ IsDFVS (deleteVerts G {v}) (S \ {v}) := by
  have h1 : IsDirCycle G [v] := by
    refine IsDirCycle.mk (List.cons_ne_nil _ _) (List.nodup_singleton _) ?_
    rw [Cycle.chain_coe_cons]
    simpa using hloop
  constructor
  · intro hS
    have hvS : v ∈ S := by
      obtain ⟨u, hu, huS⟩ := isDFVS_iff_hits_cycles.mp hS [v] h1
      exact List.mem_singleton.mp hu ▸ huS
    refine ⟨hvS, ?_⟩
    rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvS)]
    exact isDFVS_iff_acyclic.mp hS
  · rintro ⟨hvS, hS'⟩
    rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvS)] at hS'
    exact isDFVS_iff_acyclic.mpr hS'

/-- **Rule 3.1.4 (`main.tex:99`)**: removing a self-loop vertex reduces `dfvsNum` by `1`. -/
theorem dfvsNum_of_selfLoop {G : Digraph V} {v : V} (hloop : G.Adj v v) :
    dfvsNum G = dfvsNum (deleteVerts G {v}) + 1 := by
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists (deleteVerts G {v})
    have hTv : IsDFVS G ((T \ {v}) ∪ {v}) := by
      rw [isDFVS_iff_acyclic] at hTdfvs ⊢
      have heq : deleteVerts G ((T \ {v}) ∪ {v}) = deleteVerts (deleteVerts G {v}) T := by
        rw [deleteVerts_union, Set.union_comm]
        ext x y; simp only [deleteVerts_adj, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hTdfvs
    calc
      dfvsNum G ≤ ((T \ {v}) ∪ {v}).encard := hTv.dfvsNum_le
      _ ≤ (T \ {v}).encard + ({v} : Set V).encard := Set.encard_union_le _ _
      _ ≤ T.encard + 1 := by
        simpa using add_le_add_left (Set.encard_le_encard Set.sdiff_subset) (1 : ℕ∞)
      _ = dfvsNum (deleteVerts G {v}) + 1 := by rw [hTcard]
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    obtain ⟨hvS, hS'⟩ := (isDFVS_iff_of_selfLoop hloop).mp hSdfvs
    have hsplit : (S \ {v}).encard + 1 = S.encard := by
      rw [← Set.encard_singleton v, ← Set.encard_union_eq disjoint_sdiff_self_left,
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvS)]
    calc
      dfvsNum (deleteVerts G {v}) + 1 ≤ (S \ {v}).encard + 1 := add_le_add_left hS'.dfvsNum_le 1
      _ = S.encard := hsplit
      _ = dfvsNum G := hScard

/-- **Bypass / contraction of a vertex `v`** (Section 3.1 Rule 2, `main.tex:97`): delete `v` and
add arcs `(x, y)` for every in-neighbor `x` and out-neighbor `y` of `v`. -/
def bypassVertex (G : Digraph V) (v : V) : Digraph V where
  Adj x y := x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (G.Adj x v ∧ G.Adj v y))

@[simp]
theorem bypassVertex_adj {G : Digraph V} {v x y : V} :
    (bypassVertex G v).Adj x y ↔ x ≠ v ∧ y ≠ v ∧ (G.Adj x y ∨ (G.Adj x v ∧ G.Adj v y)) :=
  Iff.rfl

/-- For any loopless vertex `v` and any vertex set `S` not containing `v`, `S` is a DFVS of `G`
if and only if `S` is a DFVS of `bypassVertex G v`. -/
theorem isDFVS_bypassVertex_iff_of_not_mem {G : Digraph V} {v : V} (hnoloop : ¬ G.Adj v v)
    {S : Set V} (hvS : v ∉ S) :
    IsDFVS (bypassVertex G v) S ↔ IsDFVS G S := by
  constructor
  · intro hS
    rw [isDFVS_iff_acyclic] at hS ⊢
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨l, hal, hch⟩ := Relation.exists_cycle_chain_of_transGen ha
    obtain ⟨c, hcne, hcnd, _, hcch⟩ :=
      Relation.exists_nodup_of_cycle_chain (List.ne_nil_of_mem hal) hch
    by_cases hvc : v ∈ c
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hvc
      have hrot : ((l₁ ++ v :: l₂ : List V) : Cycle V) =
          ((v :: (l₂ ++ l₁) : List V) : Cycle V) := by
        rw [Cycle.coe_eq_coe]
        simpa using List.isRotated_append (l := l₁) (l' := v :: l₂)
      rw [hrot] at hcch
      have hv_not_t : v ∉ l₂ ++ l₁ := by
        have hperm : (l₁ ++ v :: l₂).Perm (v :: (l₂ ++ l₁)) :=
          List.perm_middle.trans (List.Perm.cons v List.perm_append_comm)
        exact (List.nodup_cons.mp (hperm.nodup_iff.mp hcnd)).1
      cases ht : l₂ ++ l₁ with
      | nil =>
        rw [ht, Cycle.chain_coe_cons] at hcch
        simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
          and_true] at hcch
        exact hnoloop (deleteVerts_adj.mp hcch).1
      | cons b rest =>
        have hcch' : (v :: (b :: rest ++ [v])).IsChain (deleteVerts G S).Adj := by
          rw [ht, Cycle.chain_coe_cons] at hcch
          exact hcch
        have hvb : (deleteVerts G S).Adj v b := by
          simp only [List.cons_append, List.isChain_cons_cons] at hcch'
          exact hcch'.1
        have hrest_chain : (b :: rest ++ [v]).IsChain (deleteVerts G S).Adj := by
          simp only [List.cons_append, List.isChain_cons_cons] at hcch'
          exact hcch'.2
        have hb_ne : b ≠ v := fun heq ↦ hv_not_t (ht ▸ heq ▸ List.mem_cons_self)
        have hmem_t_ne_v : ∀ x ∈ b :: rest, x ≠ v := fun x hx heq ↦
          hv_not_t (ht ▸ heq ▸ hx)
        have hcyc_t : ((b :: rest : List V) : Cycle V).Chain
            (deleteVerts (bypassVertex G v) S).Adj := by
          rw [Cycle.chain_coe_cons, ← List.cons_append]
          rw [List.isChain_append] at hrest_chain ⊢
          refine ⟨?_, List.isChain_singleton _, ?_⟩
          · rw [List.isChain_iff_getElem] at hrest_chain ⊢
            intro k hk
            obtain ⟨hadj, h1S, h2S⟩ := deleteVerts_adj.mp (hrest_chain.1 k hk)
            exact deleteVerts_adj.mpr ⟨⟨hmem_t_ne_v _ (List.getElem_mem _),
              hmem_t_ne_v _ (List.getElem_mem _), Or.inl hadj⟩, h1S, h2S⟩
          · intro z hz y hy
            have hyb : b = y := by simpa using hy
            cases hyb
            obtain ⟨hzv, hzS, _⟩ := deleteVerts_adj.mp (hrest_chain.2.2 z hz v (by simp))
            obtain ⟨hvb', _, hbS⟩ := deleteVerts_adj.mp hvb
            have hz_mem : z ∈ b :: rest := List.mem_of_getLast? hz
            exact deleteVerts_adj.mpr
              ⟨⟨hmem_t_ne_v z hz_mem, hb_ne, Or.inr ⟨hzv, hvb'⟩⟩, hzS, hbS⟩
        exact hS.irrefl b (Relation.transGen_of_cycle_chain hcyc_t List.mem_cons_self)
    · have hcyc' : (c : Cycle V).Chain (deleteVerts (bypassVertex G v) S).Adj := by
        rw [cycle_chain_iff_forall_idx hcne] at hcch ⊢
        intro i
        obtain ⟨hadj, h1S, h2S⟩ := deleteVerts_adj.mp (hcch i)
        have h1 : c[i] ≠ v := fun h ↦ hvc (h ▸ List.getElem_mem _)
        have h2 : c[(⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
            Fin c.length)] ≠ v := fun h ↦ hvc (h ▸ List.getElem_mem _)
        exact deleteVerts_adj.mpr ⟨⟨h1, h2, Or.inl hadj⟩, h1S, h2S⟩
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil c hcne
      exact hS.irrefl b (Relation.transGen_of_cycle_chain hcyc' hb)
  · intro hS
    rw [isDFVS_iff_acyclic] at hS ⊢
    refine ⟨fun a ha ↦ ?_⟩
    have hmap : ∀ x y, (deleteVerts (bypassVertex G v) S).Adj x y →
        Relation.TransGen (deleteVerts G S).Adj x y := by
      intro x y hxy
      obtain ⟨⟨_, _, hdir | ⟨hxv, hvy⟩⟩, hxS, hyS⟩ := deleteVerts_adj.mp hxy
      · exact Relation.TransGen.single (deleteVerts_adj.mpr ⟨hdir, hxS, hyS⟩)
      · exact (Relation.TransGen.single (deleteVerts_adj.mpr ⟨hxv, hxS, hvS⟩)).tail
          (deleteVerts_adj.mpr ⟨hvy, hvS, hyS⟩)
    exact hS.irrefl a (transGen_of_map id hmap ha)

/-- **Rule 3.1.2 (in-degree 1, `main.tex:97`)**: if a loopless vertex `v` has at most one
in-neighbor `u`, then bypassing `v` preserves `dfvsNum`. -/
theorem dfvsNum_bypass_of_inDeg_le_one {G : Digraph V} {v u : V} (hnoloop : ¬ G.Adj v v)
    (hin : ∀ x : V, G.Adj x v → x = u) :
    dfvsNum G = dfvsNum (bypassVertex G v) := by
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists (bypassVertex G v)
    have hT' : IsDFVS (bypassVertex G v) (T \ {v}) := by
      rw [isDFVS_iff_hits_cycles] at hTdfvs ⊢
      intro c hc
      obtain ⟨w, hwc, hwT⟩ := hTdfvs c hc
      refine ⟨w, hwc, hwT, ?_⟩
      rintro rfl
      have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwc
      have hadj := hch ⟨i, hi⟩
      rw [Fin.getElem_fin, heq] at hadj
      exact hadj.1 rfl
    have hGdfvs : IsDFVS G (T \ {v}) :=
      (isDFVS_bypassVertex_iff_of_not_mem hnoloop (by simp)).mp hT'
    exact hGdfvs.dfvsNum_le.trans ((Set.encard_le_encard Set.sdiff_subset).trans_eq hTcard)
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    by_cases hvS : v ∈ S
    · let S' : Set V := (S \ {v}) ∪ {u}
      have hS'dfvs : IsDFVS (bypassVertex G v) S' := by
        rw [isDFVS_iff_hits_cycles]
        intro c hc
        by_cases huC : u ∈ c
        · exact ⟨u, huC, Or.inr rfl⟩
        · have hcG : IsDirCycle G c := by
            refine IsDirCycle.mk hc.ne_nil hc.nodup ?_
            rw [cycle_chain_iff_forall_idx hc.ne_nil]
            have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
            intro i
            have hstep := hch i
            rcases hstep.2.2 with hadj | ⟨hxv, _⟩
            · exact hadj
            · exact (huC ((hin _ hxv) ▸ List.getElem_mem _)).elim
          obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp hSdfvs c hcG
          have hw_ne_v : w ≠ v := by
            rintro rfl
            have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
            obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwc
            have hadj := hch ⟨i, hi⟩
            rw [Fin.getElem_fin, heq] at hadj
            exact hadj.1 rfl
          exact ⟨w, hwc, Or.inl ⟨hwS, hw_ne_v⟩⟩
      have hcard_le : S'.encard ≤ S.encard := by
        have hsplit : (S \ {v}).encard + 1 = S.encard := by
          rw [← Set.encard_singleton v, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvS)]
        calc
          S'.encard ≤ (S \ {v}).encard + ({u} : Set V).encard := Set.encard_union_le _ _
          _ = (S \ {v}).encard + 1 := by simp
          _ = S.encard := hsplit
      exact hS'dfvs.dfvsNum_le.trans (hcard_le.trans_eq hScard)
    · have hBdfvs : IsDFVS (bypassVertex G v) S :=
        (isDFVS_bypassVertex_iff_of_not_mem hnoloop hvS).mpr hSdfvs
      exact hBdfvs.dfvsNum_le.trans_eq hScard

/-- Reversing all arcs preserves `IsDFVS` and `dfvsNum`. -/
theorem isDFVS_reverseDigraph_iff (G : Digraph V) (S : Set V) :
    IsDFVS (reverseDigraph G) S ↔ IsDFVS G S := by
  have hrev : deleteVerts (reverseDigraph G) S = reverseDigraph (deleteVerts G S) := by
    ext u v
    simp only [deleteVerts_adj, reverseDigraph_adj]
    tauto
  rw [isDFVS_iff_acyclic, isDFVS_iff_acyclic, hrev]
  constructor
  · intro h
    refine ⟨fun a ha ↦ h.irrefl a ?_⟩
    exact transGen_of_map id (fun _ _ hxy ↦ Relation.TransGen.single (reverseDigraph_adj.mpr hxy))
      (transGen_reverse ha)
  · intro h
    refine ⟨fun a ha ↦ h.irrefl a ?_⟩
    exact transGen_of_map id (fun _ _ hxy ↦ Relation.TransGen.single (reverseDigraph_adj.mp hxy))
      (transGen_reverse ha)

theorem dfvsNum_reverseDigraph (G : Digraph V) :
    dfvsNum (reverseDigraph G) = dfvsNum G :=
  dfvsNum_congr (isDFVS_reverseDigraph_iff G)

/-- **Rule 3.1.2 (out-degree 1, `main.tex:97`)**: if a loopless vertex `v` has at most one
out-neighbor `w`, then bypassing `v` preserves `dfvsNum`. -/
theorem dfvsNum_bypass_of_outDeg_le_one {G : Digraph V} {v w : V} (hnoloop : ¬ G.Adj v v)
    (hout : ∀ y : V, G.Adj v y → y = w) :
    dfvsNum G = dfvsNum (bypassVertex G v) := by
  have hrev_bypass : bypassVertex (reverseDigraph G) v = reverseDigraph (bypassVertex G v) := by
    ext x y
    simp only [bypassVertex_adj, reverseDigraph_adj]
    tauto
  rw [← dfvsNum_reverseDigraph G, ← dfvsNum_reverseDigraph (bypassVertex G v), ← hrev_bypass]
  exact dfvsNum_bypass_of_inDeg_le_one (by simpa [reverseDigraph_adj] using hnoloop)
    (fun x hx ↦ hout x (reverseDigraph_adj.mp hx))

/-! ### Section 3.1 — Considered Rules (Twins, Vertex Domination, Pairwise Exclusion) -/

/-- Two vertices `u` and `v` are *twins* in `G` if they have identical in-neighbors and identical
out-neighbors (`main.tex:105`). -/
def IsDigraphTwins (G : Digraph V) (u v : V) : Prop :=
  (∀ x : V, G.Adj x u ↔ G.Adj x v) ∧ (∀ y : V, G.Adj u y ↔ G.Adj v y)

private theorem reflTransGen_of_isChain {r : V → V → Prop} {y : V} :
    ∀ {rest : List V}, (y :: rest).IsChain r →
      Relation.ReflTransGen r y ((y :: rest).getLast (List.cons_ne_nil _ _))
  | [], _ => .refl
  | y' :: rest', hc => by
    simp only [List.isChain_cons_cons] at hc
    exact Relation.ReflTransGen.head hc.1 (reflTransGen_of_isChain hc.2)

/-- **Considered Rule 1 — Twins (`main.tex:105`)**: in any inclusion-minimal DFVS `S` of `G`,
twin vertices `u` and `v` satisfy `u ∈ S ↔ v ∈ S`. -/
theorem twins_mem_iff_of_minimal_dfvs {G : Digraph V} {u v : V} (htw : IsDigraphTwins G u v)
    {S : Set V} (hS : IsDFVS G S) (hmin : ∀ T : Set V, IsDFVS G T → T ⊆ S → T = S) :
    u ∈ S ↔ v ∈ S := by
  have himp : ∀ a b : V, IsDigraphTwins G a b → a ∈ S → b ∈ S := by
    intro a b hab haS
    by_contra hbS
    have hSa : IsDFVS G (S \ {a}) := by
      rw [isDFVS_iff_acyclic]
      refine ⟨fun x hx ↦ ?_⟩
      obtain ⟨l, hxl, hch⟩ := Relation.exists_cycle_chain_of_transGen hx
      obtain ⟨c, hcne, hcnd, _, hcch⟩ :=
        Relation.exists_nodup_of_cycle_chain (List.ne_nil_of_mem hxl) hch
      have hdel : IsDirCycle (deleteVerts G (S \ {a})) c := IsDirCycle.mk hcne hcnd hcch
      by_cases hac : a ∈ c
      · by_cases hloop : G.Adj a a
        · have hba_edge : G.Adj b a := (hab.2 a).mp hloop
          have hbloop : G.Adj b b := (hab.1 b).mp hba_edge
          exact (isDFVS_iff_acyclic.mp hS).irrefl b
            (Relation.TransGen.single (deleteVerts_adj.mpr ⟨hbloop, hbS, hbS⟩))
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hac
          have hrot : ((l₁ ++ a :: l₂ : List V) : Cycle V) =
              ((a :: (l₂ ++ l₁) : List V) : Cycle V) := by
            rw [Cycle.coe_eq_coe]
            simpa using List.isRotated_append (l := l₁) (l' := a :: l₂)
          rw [hrot] at hcch
          have ha_not_t : a ∉ l₂ ++ l₁ := by
            have hperm : (l₁ ++ a :: l₂).Perm (a :: (l₂ ++ l₁)) :=
              List.perm_middle.trans (List.Perm.cons a List.perm_append_comm)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mp hcnd)).1
          cases ht : l₂ ++ l₁ with
          | nil =>
            rw [ht, Cycle.chain_coe_cons] at hcch
            simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
              and_true] at hcch
            exact hloop (deleteVerts_adj.mp hcch).1
          | cons y rest =>
            rw [ht, Cycle.chain_coe_cons] at hcch
            have hay : (deleteVerts G (S \ {a})).Adj a y := by
              simp only [List.cons_append, List.isChain_cons_cons] at hcch
              exact hcch.1
            have hrest : (y :: rest ++ [a]).IsChain (deleteVerts G (S \ {a})).Adj := by
              simp only [List.cons_append, List.isChain_cons_cons] at hcch
              exact hcch.2
            obtain ⟨hayG, _, hySa⟩ := deleteVerts_adj.mp hay
            have hy_ne_a : y ≠ a := fun h ↦ ha_not_t (ht ▸ h ▸ List.mem_cons_self)
            have hyS : y ∉ S := fun hyS ↦ hySa ⟨hyS, hy_ne_a⟩
            have hby : (deleteVerts G S).Adj b y :=
              deleteVerts_adj.mpr ⟨(hab.2 y).mp hayG, hbS, hyS⟩
            rw [List.isChain_append] at hrest
            let z := (y :: rest).getLast (List.cons_ne_nil _ _)
            have hz : z ∈ (y :: rest).getLast? :=
              List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
            obtain ⟨hzaG, hzSa, _⟩ := deleteVerts_adj.mp (hrest.2.2 z hz a (by simp))
            have hz_mem : z ∈ y :: rest := List.getLast_mem (List.cons_ne_nil _ _)
            have hz_ne_a : z ≠ a := fun h ↦ ha_not_t (ht ▸ h ▸ hz_mem)
            have hzS : z ∉ S := fun hzS ↦ hzSa ⟨hzS, hz_ne_a⟩
            have hzb : (deleteVerts G S).Adj z b :=
              deleteVerts_adj.mpr ⟨(hab.1 z).mp hzaG, hzS, hbS⟩
            have hchainS : (y :: rest).IsChain (deleteVerts G S).Adj := by
              rw [List.isChain_iff_getElem] at hrest ⊢
              intro k hk
              obtain ⟨hstepG, h1Sa, h2Sa⟩ := deleteVerts_adj.mp (hrest.1 k hk)
              have h1 : (y :: rest)[k] ≠ a := fun h ↦ ha_not_t (ht ▸ h ▸ List.getElem_mem _)
              have h2 : (y :: rest)[k + 1] ≠ a := fun h ↦ ha_not_t (ht ▸ h ▸ List.getElem_mem _)
              exact deleteVerts_adj.mpr ⟨hstepG, fun hs ↦ h1Sa ⟨hs, h1⟩, fun hs ↦ h2Sa ⟨hs, h2⟩⟩
            have hyz : Relation.ReflTransGen (deleteVerts G S).Adj y z :=
              reflTransGen_of_isChain hchainS
            exact (isDFVS_iff_acyclic.mp hS).irrefl b ((Relation.TransGen.head' hby hyz).tail hzb)
      · have hcG : IsDirCycle G c := (isDirCycle_deleteVerts_iff.mp hdel).1
        obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp hS c hcG
        have hw_ne_a : w ≠ a := fun h ↦ hac (h ▸ hwc)
        exact (isDirCycle_deleteVerts_iff.mp hdel).2 w hwc ⟨hwS, hw_ne_a⟩
    have heq : S \ {a} = S := hmin (S \ {a}) hSa Set.sdiff_subset
    have ha_mem : a ∈ S \ {a} := by rwa [heq]
    exact ha_mem.2 rfl
  exact ⟨himp u v htw, himp v u ⟨fun x ↦ (htw.1 x).symm, fun y ↦ (htw.2 y).symm⟩⟩

/-- Set of vertices reachable from `u` in `G` (descendants of `u`). -/
def descendants (G : Digraph V) (u : V) : Set V :=
  {x : V | Relation.ReflTransGen G.Adj u x}

/-- **Considered Rule 2 — Vertex Domination (`main.tex:106`, cycle property)**: if the subgraph
induced by all descendants of `u` in `G \ {v}` is acyclic, then every directed cycle passing
through `u` also passes through `v`. -/
theorem vertexDomination_cycle_passes_through {G : Digraph V} {u v : V}
    (hacyc : Relation.Acyclic
      (induceDigraph (deleteVerts G {v}) (descendants (deleteVerts G {v}) u)).Adj)
    {c : List V} (hc : IsDirCycle G c) (hu : u ∈ c) :
    v ∈ c := by
  by_contra hv
  have hdel : IsDirCycle (deleteVerts G {v}) c :=
    isDirCycle_deleteVerts_iff.mpr ⟨hc, fun x hx hxv ↦ hv (hxv ▸ hx)⟩
  have hdesc : ∀ x ∈ c, x ∈ descendants (deleteVerts G {v}) u := by
    intro x hx
    exact (mutuallyReachable_of_mem_dirCycle hdel hu hx).1
  have hind : IsDirCycle
      (induceDigraph (deleteVerts G {v}) (descendants (deleteVerts G {v}) u)) c :=
    isDirCycle_induceDigraph_iff.mpr ⟨hdel, hdesc⟩
  exact hacyc.irrefl u (Relation.transGen_of_cycle_chain hind.chain hu)

/-- **Considered Rule 2 — Vertex Domination (`main.tex:106`, sharp bypass theorem)**: if `u ≠ v`,
the descendants of `u` in `G \ {v}` form an acyclic graph, and `u` has no self-loop, then there is
a minimum DFVS excluding `u`, and bypassing `u` preserves `dfvsNum`. -/
theorem vertexDomination_dfvsNum_bypass {G : Digraph V} {u v : V} (huv : u ≠ v)
    (hnoloop : ¬ G.Adj u u)
    (hacyc : Relation.Acyclic
      (induceDigraph (deleteVerts G {v}) (descendants (deleteVerts G {v}) u)).Adj) :
    dfvsNum G = dfvsNum (bypassVertex G u) := by
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists (bypassVertex G u)
    have hT' : IsDFVS (bypassVertex G u) (T \ {u}) := by
      rw [isDFVS_iff_hits_cycles] at hTdfvs ⊢
      intro c hc
      obtain ⟨w, hwc, hwT⟩ := hTdfvs c hc
      refine ⟨w, hwc, hwT, ?_⟩
      rintro rfl
      have hch := (cycle_chain_iff_forall_idx hc.ne_nil).mp hc.chain
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwc
      have hadj := hch ⟨i, hi⟩
      rw [Fin.getElem_fin, heq] at hadj
      exact hadj.1 rfl
    exact ((isDFVS_bypassVertex_iff_of_not_mem hnoloop (by simp)).mp hT').dfvsNum_le.trans
      ((Set.encard_le_encard Set.sdiff_subset).trans_eq hTcard)
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    by_cases huS : u ∈ S
    · let S' : Set V := (S \ {u}) ∪ {v}
      have huS' : u ∉ S' := by simp [S', huv]
      have hS'dfvs : IsDFVS G S' := by
        rw [isDFVS_iff_hits_cycles]
        intro c hc
        obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp hSdfvs c hc
        by_cases hwu : w = u
        · subst hwu
          exact ⟨v, vertexDomination_cycle_passes_through hacyc hc hwc, Or.inr rfl⟩
        · exact ⟨w, hwc, Or.inl ⟨hwS, hwu⟩⟩
      have hcard_le : S'.encard ≤ S.encard := by
        have hsplit : (S \ {u}).encard + 1 = S.encard := by
          rw [← Set.encard_singleton u, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr huS)]
        calc
          S'.encard ≤ (S \ {u}).encard + ({v} : Set V).encard := Set.encard_union_le _ _
          _ = (S \ {u}).encard + 1 := by simp
          _ = S.encard := hsplit
      have hB := (isDFVS_bypassVertex_iff_of_not_mem hnoloop huS').mpr hS'dfvs
      exact hB.dfvsNum_le.trans (hcard_le.trans_eq hScard)
    · exact ((isDFVS_bypassVertex_iff_of_not_mem hnoloop huS).mpr hSdfvs).dfvsNum_le.trans_eq hScard

/-- **Counterexample to literal vertex deletion in Section 3.1 Considered Rule 2 (`main.tex:106`)**:
on the 2-cycle `0 ↔ 1`, `0 ≠ 1` and all descendants of `0` in `G \ {1}` form an acyclic graph,
yet simply deleting `0` (instead of bypassing `0`) gives `dfvsNum (deleteVerts G {0}) = 0 ≠ 1 =
dfvsNum G`. -/
theorem vertexDomination_literal_delete_counterexample :
    ∃ (G : Digraph (Fin 2)) (u v : Fin 2),
      u ≠ v ∧
      ¬ G.Adj u u ∧
      Relation.Acyclic
        (induceDigraph (deleteVerts G {v}) (descendants (deleteVerts G {v}) u)).Adj ∧
      dfvsNum G = 1 ∧
      dfvsNum (deleteVerts G {u}) = 0 ∧
      dfvsNum G ≠ dfvsNum (deleteVerts G {u}) := by
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x ≠ y⟩
  have hacyc : Relation.Acyclic
      (induceDigraph (deleteVerts G {1}) (descendants (deleteVerts G {1}) 0)).Adj := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨b, hab, _⟩ := Relation.TransGen.head'_iff.mp ha
    obtain ⟨hdel, _, _⟩ := induceDigraph_adj.mp hab
    obtain ⟨h1, h2, h3⟩ := deleteVerts_adj.mp hdel
    have h2' : a ≠ 1 := h2
    have h3' : b ≠ 1 := h3
    fin_cases a <;> fin_cases b <;> contradiction
  have hG1 : dfvsNum G = 1 := by
    apply le_antisymm
    · have hcov : IsDFVS G ({1} : Set (Fin 2)) := by
        rw [isDFVS_iff_acyclic]
        refine ⟨fun a ha ↦ ?_⟩
        obtain ⟨b, hab, _⟩ := Relation.TransGen.head'_iff.mp ha
        obtain ⟨h1, h2, h3⟩ := deleteVerts_adj.mp hab
        have h2' : a ≠ 1 := h2
        have h3' : b ≠ 1 := h3
        fin_cases a <;> fin_cases b <;> contradiction
      simpa using hcov.dfvsNum_le
    · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
      rw [← hScard]
      have hc : IsDirCycle G [0, 1] := by
        refine IsDirCycle.mk (by decide) (by decide) ?_
        rw [Cycle.chain_coe_cons]
        simp [G]
      obtain ⟨w, _, hwS⟩ := isDFVS_iff_hits_cycles.mp hSdfvs [0, 1] hc
      exact (Set.encard_singleton w).symm.le.trans
        (Set.encard_le_encard (Set.singleton_subset_iff.mpr hwS))
  have hdel0 : dfvsNum (deleteVerts G {0}) = 0 := by
    have hbot : deleteVerts G {0} = ⊥ := by
      ext x y
      simp only [deleteVerts_adj, Set.mem_singleton_iff, Digraph.bot_adj, iff_false]
      rintro ⟨hne, hx, hy⟩
      fin_cases x <;> fin_cases y <;> contradiction
    rw [hbot, dfvsNum_bot]
  exact ⟨G, 0, 1, by decide, by simp [G], hacyc, hG1, hdel0, by rw [hG1, hdel0]; decide⟩

/-- Two vertices `u` and `v` are *adjacent twins* (pairwise exclusion, `main.tex:107`): they
form a 2-cycle and share identical external in-neighbors and external out-neighbors. -/
def IsAdjacentTwins (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.Adj u v ∧ G.Adj v u ∧ ¬ G.Adj u u ∧ ¬ G.Adj v v ∧
    (∀ x : V, x ≠ u → x ≠ v → (G.Adj x u ↔ G.Adj x v)) ∧
    (∀ y : V, y ≠ u → y ≠ v → (G.Adj u y ↔ G.Adj v y))

/-- **Considered Rule 3 — Pairwise Exclusion (`main.tex:107`)**: if `u` and `v` are adjacent twins,
then `u` can be included in an optimal DFVS, shifting `dfvsNum` by `1`. -/
theorem pairwiseExclusion_dfvsNum {G : Digraph V} {u v : V} (htw : IsAdjacentTwins G u v) :
    dfvsNum G = dfvsNum (deleteVerts G {u}) + 1 := by
  classical
  obtain ⟨hne, huv, hvu, hnuu, hnvv, hin, hout⟩ := htw
  let σ : Equiv.Perm V := Equiv.swap u v
  have hσ_adj : ∀ x y : V, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
    intro x y
    by_cases hxu : x = u
    · subst hxu
      by_cases hyu : y = x
      · subst hyu
        simp only [σ, Equiv.swap_apply_left]
        exact ⟨fun h ↦ (hnvv h).elim, fun h ↦ (hnuu h).elim⟩
      · by_cases hyv : y = v
        · subst hyv; simp [σ, huv, hvu]
        · simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv]
          exact (hout y hyu hyv).symm
    · by_cases hxv : x = v
      · subst hxv
        by_cases hyu : y = u
        · subst hyu; simp [σ, huv, hvu]
        · by_cases hyv : y = x
          · subst hyv
            simp only [σ, Equiv.swap_apply_right]
            exact ⟨fun h ↦ (hnuu h).elim, fun h ↦ (hnvv h).elim⟩
          · simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv]
            exact hout y hyu hyv
      · by_cases hyu : y = u
        · subst hyu
          simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxu hxv]
          exact (hin x hxu hxv).symm
        · by_cases hyv : y = v
          · subst hyv
            simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxu hxv]
            exact hin x hxu hxv
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]
  have hσ_dfvs : ∀ S : Set V, IsDFVS G S → IsDFVS G (σ '' S) := by
    intro S hS
    rw [isDFVS_iff_acyclic] at hS ⊢
    refine ⟨fun a ha ↦ hS.irrefl (σ a) ?_⟩
    have hstep : ∀ x y, (deleteVerts G (σ '' S)).Adj x y →
        Relation.TransGen (deleteVerts G S).Adj (σ x) (σ y) := by
      intro x y hxy
      obtain ⟨hadj, hx, hy⟩ := deleteVerts_adj.mp hxy
      exact Relation.TransGen.single (deleteVerts_adj.mpr
        ⟨(hσ_adj x y).mpr hadj, fun hxS ↦ hx ⟨σ x, hxS, by simp [σ]⟩,
          fun hyS ↦ hy ⟨σ y, hyS, by simp [σ]⟩⟩)
    exact transGen_of_map σ hstep ha
  apply le_antisymm
  · obtain ⟨T, hTcard, hTdfvs⟩ := dfvsNum_exists (deleteVerts G {u})
    have hT' : IsDFVS G ((T \ {u}) ∪ {u}) := by
      rw [isDFVS_iff_acyclic] at hTdfvs ⊢
      have heq : deleteVerts G ((T \ {u}) ∪ {u}) = deleteVerts (deleteVerts G {u}) T := by
        rw [deleteVerts_union, Set.union_comm]
        ext x y; simp only [deleteVerts_adj, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hTdfvs
    calc
      dfvsNum G ≤ ((T \ {u}) ∪ {u}).encard := hT'.dfvsNum_le
      _ ≤ (T \ {u}).encard + ({u} : Set V).encard := Set.encard_union_le _ _
      _ ≤ T.encard + 1 := by
        simpa using add_le_add_left (Set.encard_le_encard Set.sdiff_subset) (1 : ℕ∞)
      _ = dfvsNum (deleteVerts G {u}) + 1 := by rw [hTcard]
  · obtain ⟨S, hScard, hSdfvs⟩ := dfvsNum_exists G
    have hc2 : IsDirCycle G [u, v] := by
      refine IsDirCycle.mk (List.cons_ne_nil _ _) (by simp [hne]) ?_
      rw [Cycle.chain_coe_cons]
      simp [huv, hvu]
    obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp hSdfvs [u, v] hc2
    have hex : ∃ S₁ : Set V, IsDFVS G S₁ ∧ S₁.encard = dfvsNum G ∧ u ∈ S₁ := by
      rcases List.mem_cons.mp hwc with rfl | hw'
      · exact ⟨S, hSdfvs, hScard, hwS⟩
      · have hwv : w = v := by simpa using hw'
        subst hwv
        refine ⟨σ '' S, hσ_dfvs S hSdfvs, ?_, ⟨w, hwS, by simp [σ]⟩⟩
        rw [σ.injective.encard_image, hScard]
    obtain ⟨S₁, hS₁dfvs, hS₁card, huS₁⟩ := hex
    have hS₁' : IsDFVS (deleteVerts G {u}) (S₁ \ {u}) := by
      rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm,
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr huS₁)]
      exact isDFVS_iff_acyclic.mp hS₁dfvs
    have hsplit : (S₁ \ {u}).encard + 1 = S₁.encard := by
      rw [← Set.encard_singleton u, ← Set.encard_union_eq disjoint_sdiff_self_left,
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr huS₁)]
    calc
      dfvsNum (deleteVerts G {u}) + 1 ≤ (S₁ \ {u}).encard + 1 := add_le_add_left hS₁'.dfvsNum_le 1
      _ = S₁.encard := hsplit
      _ = dfvsNum G := hS₁card

end Papers.arxiv_2208_01119
