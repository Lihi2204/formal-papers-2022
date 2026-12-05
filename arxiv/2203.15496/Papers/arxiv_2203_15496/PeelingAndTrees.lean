module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15496.Concentration
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peeling Process, Tree Concentration, and Descendant Hypergraphs (`arXiv:2203.15496`)

This module formalizes Sections 4.1 and 4.3 (excluding the random-hypergraph asymptotics) of
`arXiv:2203.15496` unconditionally under standard Lean axioms:

- **Marked hypergraph peeling**: `markedPeelStep`, `markedPeelIter`, `hasPeelLevel`,
  `IsMarkedPeelable`, agreeing with `PaperLib`'s `MultiHypergraph.stripStep 2` and `kCore 2`
  when `marked = ∅`, plus peelability of every finite tree (`isMarkedPeelable_of_isTree`).
- **Lemma 3**: deterministic deviation propagation for vertices in graphs
  (`dv_event_implies_graph`) and marked hypergraphs (`dv_event_implies_marked`).
- **Lemma 5**: sub-Gaussian maximal counter concentration on peelable
  connected marked hypergraphs (`marked_peelable_concentration`) and `c_v^{(N)} / N = 1 + o(1)`
  w.h.p. in both the `N`-uniform and `N`-balanced models.
- **Lemma 2 & Lemma 4**: sub-Gaussian
  counter concentration on fixed trees and vanishing relative error `R_e^{(N)} = o(1)` w.h.p.
  in the `N`-balanced and `N`-uniform models.
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Marked hypergraph peeling and peeling levels -/

section MarkedPeeling

variable {V E : Type*}

/-- One step of the marked peeling process on `(H, marked)`: retain all marked vertices and all
vertices of degree at least `2`, inducing the subhypergraph on the retained vertices. -/
noncomputable def markedPeelStep (H : MultiHypergraph V E) (marked : Finset V) :
    MultiHypergraph V E :=
  H.induce (@Finset.filter V (fun v ↦ v ∈ marked ∨ 2 ≤ H.degree v) (Classical.decPred _) H.verts)

/-- The `i`-th iterate `H_i` of the marked peeling process starting from `H_0 = H`. -/
noncomputable def markedPeelIter (H : MultiHypergraph V E) (marked : Finset V) (i : ℕ) :
    MultiHypergraph V E :=
  (fun G ↦ markedPeelStep G marked)^[i] H

/-- Vertex `v` has peeling level `i` in `(H, marked)` if `v ∈ V(H_i)` and `v ∉ V(H_{i+1})`. -/
def hasPeelLevel (H : MultiHypergraph V E) (marked : Finset V) (v : V) (i : ℕ) : Prop :=
  v ∈ (markedPeelIter H marked i).verts ∧ v ∉ (markedPeelIter H marked (i + 1)).verts

/-- A marked hypergraph `(H, marked)` is **peelable** if every unmarked vertex of `H` has some
finite peeling level. -/
def IsMarkedPeelable (H : MultiHypergraph V E) (marked : Finset V) : Prop :=
  ∀ v ∈ H.verts, v ∉ marked → ∃ i : ℕ, hasPeelLevel H marked v i

theorem hasPeelLevel_iff {H : MultiHypergraph V E} {marked : Finset V} {v : V} {i : ℕ} :
    hasPeelLevel H marked v i ↔
      v ∈ (markedPeelIter H marked i).verts ∧ v ∉ (markedPeelIter H marked (i + 1)).verts := by
  rfl

theorem isMarkedPeelable_iff {H : MultiHypergraph V E} {marked : Finset V} :
    IsMarkedPeelable H marked ↔
      ∀ v ∈ H.verts, v ∉ marked → ∃ i : ℕ, hasPeelLevel H marked v i := by
  rfl

@[simp]
theorem markedPeelIter_zero (H : MultiHypergraph V E) (marked : Finset V) :
    markedPeelIter H marked 0 = H := by
  rfl

theorem markedPeelIter_succ (H : MultiHypergraph V E) (marked : Finset V) (i : ℕ) :
    markedPeelIter H marked (i + 1) = markedPeelStep (markedPeelIter H marked i) marked :=
  Function.iterate_succ_apply' _ i H

theorem mem_markedPeelStep_verts_iff {H : MultiHypergraph V E} {marked : Finset V} {v : V} :
    v ∈ (markedPeelStep H marked).verts ↔ v ∈ H.verts ∧ (v ∈ marked ∨ 2 ≤ H.degree v) := by
  dsimp only [markedPeelStep]
  rw [MultiHypergraph.mem_induce_verts_iff, @Finset.mem_filter _ _ (Classical.decPred _)]
  tauto

theorem mem_markedPeelStep_edges_iff {H : MultiHypergraph V E} {marked : Finset V} {e : E} :
    e ∈ (markedPeelStep H marked).edges ↔
      e ∈ H.edges ∧ ∀ u ∈ H.inc e, u ∈ (markedPeelStep H marked).verts := by
  dsimp only [markedPeelStep]
  rw [MultiHypergraph.mem_induce_edges_iff]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨he, fun u hu ↦ MultiHypergraph.mem_induce_verts_iff.mpr
      ⟨H.inc_subset_verts he hu, hsub hu⟩⟩
  · rintro ⟨he, hsub⟩
    exact ⟨he, fun u hu ↦ (MultiHypergraph.mem_induce_verts_iff.mp (hsub u hu)).2⟩

theorem isSubhypergraph_markedPeelStep (H : MultiHypergraph V E) (marked : Finset V) :
    (markedPeelStep H marked).IsSubhypergraph H :=
  H.isSubhypergraph_induce _

theorem isSubhypergraph_markedPeelIter (H : MultiHypergraph V E) (marked : Finset V) :
    ∀ i : ℕ, (markedPeelIter H marked i).IsSubhypergraph H
  | 0 => MultiHypergraph.IsSubhypergraph.refl H
  | i + 1 => by
    rw [markedPeelIter_succ]
    exact (isSubhypergraph_markedPeelStep _ marked).trans
      (isSubhypergraph_markedPeelIter H marked i)

theorem isSubhypergraph_markedPeelIter_of_le (H : MultiHypergraph V E) (marked : Finset V)
    {i j : ℕ} (hij : i ≤ j) :
    (markedPeelIter H marked j).IsSubhypergraph (markedPeelIter H marked i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact MultiHypergraph.IsSubhypergraph.refl _
  | succ d ih =>
    rw [← Nat.add_assoc, markedPeelIter_succ]
    exact (isSubhypergraph_markedPeelStep _ marked).trans ih

/-- When `marked = ∅`, `markedPeelStep` coincides with `MultiHypergraph.stripStep 2`. -/
theorem markedPeelStep_empty_eq_stripStep (H : MultiHypergraph V E) :
    markedPeelStep H ∅ = MultiHypergraph.stripStep 2 H := by
  dsimp only [markedPeelStep]
  rw [MultiHypergraph.stripStep_def]
  congr 1
  ext v
  simp

/-- When `marked = ∅`, `markedPeelIter H ∅ i` equals `(MultiHypergraph.stripStep 2)^[i] H`. -/
theorem markedPeelIter_empty_eq_stripStep (H : MultiHypergraph V E) (i : ℕ) :
    markedPeelIter H ∅ i = (MultiHypergraph.stripStep 2)^[i] H := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [markedPeelIter_succ, Function.iterate_succ_apply', ih, markedPeelStep_empty_eq_stripStep]

/-- Marked vertices never leave `markedPeelIter`. -/
theorem mem_markedPeelIter_verts_of_mem_marked {H : MultiHypergraph V E} {marked : Finset V}
    {v : V} (hvV : v ∈ H.verts) (hvm : v ∈ marked) :
    ∀ i : ℕ, v ∈ (markedPeelIter H marked i).verts
  | 0 => hvV
  | i + 1 => by
    rw [markedPeelIter_succ, mem_markedPeelStep_verts_iff]
    exact ⟨mem_markedPeelIter_verts_of_mem_marked hvV hvm i, Or.inl hvm⟩

/-- Every vertex with a peeling level belongs to `H.verts`, is unmarked, and has degree `≤ 1`
in `H_i`. -/
theorem hasPeelLevel_props {H : MultiHypergraph V E} {marked : Finset V} {v : V} {i : ℕ}
    (h : hasPeelLevel H marked v i) :
    v ∈ H.verts ∧ v ∉ marked ∧ (markedPeelIter H marked i).degree v ≤ 1 := by
  have hvV : v ∈ H.verts := (isSubhypergraph_markedPeelIter H marked i).1 h.1
  have hnot := h.2
  rw [markedPeelIter_succ, mem_markedPeelStep_verts_iff] at hnot
  have h1 : ¬ (v ∈ marked ∨ 2 ≤ (markedPeelIter H marked i).degree v) := fun h' ↦ hnot ⟨h.1, h'⟩
  push Not at h1
  exact ⟨hvV, h1.1, by omega⟩

/-- Peeling level is unique when it exists. -/
theorem hasPeelLevel_unique {H : MultiHypergraph V E} {marked : Finset V} {v : V} {i j : ℕ}
    (hi : hasPeelLevel H marked v i) (hj : hasPeelLevel H marked v j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hi.2 ((isSubhypergraph_markedPeelIter_of_le H marked hlt).1 hj.1)
  · exact hj.2 ((isSubhypergraph_markedPeelIter_of_le H marked hgt).1 hi.1)

/-- If `v ∈ H.verts` is not in `(markedPeelIter H marked k).verts`, then `v` has some peeling
level `i < k`. -/
theorem exists_hasPeelLevel_lt_of_notMem {H : MultiHypergraph V E} {marked : Finset V} {v : V}
    (hvV : v ∈ H.verts) {k : ℕ} (hnot : v ∉ (markedPeelIter H marked k).verts) :
    ∃ i < k, hasPeelLevel H marked v i := by
  induction k with
  | zero => exact absurd hvV hnot
  | succ k ih =>
    by_cases hk : v ∈ (markedPeelIter H marked k).verts
    · exact ⟨k, Nat.lt_succ_self k, hk, hnot⟩
    · obtain ⟨i, hi, hlev⟩ := ih hk
      exact ⟨i, Nat.lt_succ_of_lt hi, hlev⟩

/-- Every edge `e ∈ H.edges \ (markedPeelIter H marked i).edges` contains at least one unmarked
vertex of peeling level `< i`. -/
theorem exists_vertex_level_lt_of_notMem_edges {H : MultiHypergraph V E} {marked : Finset V}
    {i : ℕ} {e : E} (heH : e ∈ H.edges) (henot : e ∉ (markedPeelIter H marked i).edges) :
    ∃ u ∈ H.inc e, ∃ j < i, hasPeelLevel H marked u j := by
  induction i with
  | zero => exact absurd heH henot
  | succ i ih =>
    by_cases hei : e ∈ (markedPeelIter H marked i).edges
    · rw [markedPeelIter_succ, mem_markedPeelStep_edges_iff] at henot
      have hinc : (markedPeelIter H marked i).inc e = H.inc e :=
        (isSubhypergraph_markedPeelIter H marked i).2.2 hei
      rw [hinc] at henot
      have hnot_all : ¬ ∀ u ∈ H.inc e, u ∈ (markedPeelIter H marked (i + 1)).verts := by
        intro hall
        apply henot
        refine ⟨hei, fun u hu ↦ ?_⟩
        rw [← markedPeelIter_succ]
        exact hall u hu
      push Not at hnot_all
      obtain ⟨u, hu_inc, hu_not⟩ := hnot_all
      have huV : u ∈ H.verts := H.inc_subset_verts heH hu_inc
      obtain ⟨j, hj, hlev⟩ := exists_hasPeelLevel_lt_of_notMem huV hu_not
      exact ⟨u, hu_inc, j, hj, hlev⟩
    · obtain ⟨u, hu_inc, j, hj, hlev⟩ := ih hei
      exact ⟨u, hu_inc, j, Nat.lt_succ_of_lt hj, hlev⟩

/-- An unmarked hypergraph is peelable iff its 2-core is empty. -/
theorem isMarkedPeelable_empty_iff_kCore_empty (H : MultiHypergraph V E) :
    IsMarkedPeelable H ∅ ↔ (H.kCore 2).verts = ∅ := by
  constructor
  · intro hpeel
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvV : v ∈ H.verts := (H.isSubhypergraph_kCore 2).1 hv
    obtain ⟨i, hlev⟩ := hpeel v hvV (Finset.notMem_empty v)
    -- `H.kCore 2` is a fixed point of `stripStep 2`, so `v ∈ ((stripStep 2)^[j] H).verts` for `j`.
    have hfix : ∀ d : ℕ, (MultiHypergraph.stripStep 2)^[H.verts.card + d] H = H.kCore 2 := by
      intro d
      induction d with
      | zero => rw [add_zero, MultiHypergraph.kCore_def]
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, MultiHypergraph.stripStep_kCore]
    have hv_in : v ∈ (markedPeelIter H ∅ (H.verts.card + (i + 1))).verts := by
      rw [markedPeelIter_empty_eq_stripStep, hfix (i + 1)]
      exact hv
    exact hlev.2 ((isSubhypergraph_markedPeelIter_of_le H ∅ (Nat.le_add_left (i + 1) _)).1 hv_in)
  · intro hempty v hvV _
    have hnot : v ∉ (markedPeelIter H ∅ H.verts.card).verts := by
      rw [markedPeelIter_empty_eq_stripStep, ← MultiHypergraph.kCore_def, hempty]
      exact Finset.notMem_empty v
    obtain ⟨i, _, hlev⟩ := exists_hasPeelLevel_lt_of_notMem hvV hnot
    exact ⟨i, hlev⟩

/-- Every finite tree is peelable (`IsMarkedPeelable T.toMultiHypergraph ∅`). -/
theorem isMarkedPeelable_of_isTree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) :
    IsMarkedPeelable T.toMultiHypergraph ∅ := by
  classical
  rw [isMarkedPeelable_empty_iff_kCore_empty]
  by_contra hne_eq
  have hne : (T.toMultiHypergraph.kCore 2).verts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_eq
  set K := T.toMultiHypergraph.kCore 2
  have hmin : K.HasMinDegree 2 := T.toMultiHypergraph.hasMinDegree_kCore 2
  have hsub : K.IsSubhypergraph T.toMultiHypergraph := T.toMultiHypergraph.isSubhypergraph_kCore 2
  have hunif : K.IsUniform 2 := fun e he ↦ by
    rw [hsub.2.2 he]
    exact SimpleGraph.isUniform_toMultiHypergraph T e (hsub.2.1 he)
  let S := (K.verts : Set V)
  let G := T.induce S
  have hacyc : G.IsAcyclic := fun v p hp ↦
    hT.isAcyclic (p.map (SimpleGraph.Embedding.induce (G := T) S).toHom)
      (hp.map (SimpleGraph.Embedding.induce (G := T) S).injective)
  have hG_deg : ∃ v : S, G.degree v ≤ 1 := by
      -- A longest path `p` in the finite acyclic graph `G` has an endpoint with degree `≤ 1`.
      let paths : Finset ℕ := (Finset.range (Fintype.card S + 1)).filter fun n ↦
        ∃ (u v : S) (p : G.Walk u v), p.IsPath ∧ p.length = n
      have h0_mem : 0 ∈ paths := by
        simp only [paths, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.zero_lt_succ _, ⟨hne.choose, hne.choose_spec⟩, ⟨hne.choose, hne.choose_spec⟩,
          SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
      let L := paths.max' ⟨0, h0_mem⟩
      have hL_mem : L ∈ paths := Finset.max'_mem paths ⟨0, h0_mem⟩
      have hL_max : ∀ n, (∃ (u v : S) (p : G.Walk u v), p.IsPath ∧ p.length = n) → n ≤ L := by
        rintro n ⟨u, v, p, hp, rfl⟩
        have hlen := hp.length_lt
        exact Finset.le_max' paths p.length
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), u, v, p, hp, rfl⟩)
      obtain ⟨u, v, p, hp, hpL⟩ := (Finset.mem_filter.mp hL_mem).2
      refine ⟨u, ?_⟩
      cases p with
      | nil =>
        simp only [SimpleGraph.Walk.length_nil] at hpL
        have hdeg0 : G.degree u = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
          have hle := hL_max 1 ⟨u, w, SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil,
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huw.ne]), rfl⟩
          omega
        omega
      | @cons _ w₀ _ hadj q =>
        have hsub_nb : G.neighborFinset u ⊆ {w₀} := by
          intro w hw
          rw [Finset.mem_singleton]
          by_contra hne_w
          have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
          have hw_not_mem : w ∉ (SimpleGraph.Walk.cons hadj q).support := by
            intro hw_mem
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw_mem
            rcases hw_mem with rfl | hw_q
            · exact huw.ne rfl
            · let r := q.takeUntil w hw_q
              have hr_path : r.IsPath := hp.of_cons.takeUntil hw_q
              have hu_not_r : u ∉ r.support := fun hu_r ↦ by
                have hu_q : u ∈ q.support :=
                  SimpleGraph.Walk.support_takeUntil_subset_support q hw_q hu_r
                exact ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2 hu_q
              have hcyc : (SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hadj r)).IsCycle :=
                by
                  have hpath_ur : (SimpleGraph.Walk.cons hadj r).IsPath :=
                    SimpleGraph.Walk.IsPath.cons hr_path hu_not_r
                  refine (SimpleGraph.Walk.cons_isCycle_iff
                    (SimpleGraph.Walk.cons hadj r) huw.symm).mpr ⟨hpath_ur, ?_⟩
                  intro he_mem
                  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he_mem
                  rcases he_mem with heq_edge | he_r
                  · have : w = w₀ := by
                      have h1 : (s(w, u) : Sym2 S) = s(u, w₀) := heq_edge
                      rw [Sym2.eq_iff] at h1
                      rcases h1 with ⟨hwu, _⟩ | ⟨hww, _⟩
                      · exact absurd hwu.symm huw.ne
                      · exact hww
                    exact hne_w this
                  · have hmem_sup : ∀ {a b : S} (p' : G.Walk a b),
                        s(w, u) ∈ p'.edges → u ∈ p'.support := by
                      intro a b p'
                      induction p' with
                      | nil => intro h; simp at h
                      | @cons a c b hac p'' ihp =>
                        intro h
                        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
                        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                        rcases h with heq | htail
                        · rw [Sym2.eq_iff] at heq
                          rcases heq with ⟨_, huc⟩ | ⟨_, hua⟩
                          · exact Or.inr (huc ▸ SimpleGraph.Walk.start_mem_support p'')
                          · exact Or.inl hua
                        · exact Or.inr (ihp htail)
                    exact hu_not_r (hmem_sup r he_r)
              exact hacyc _ hcyc
          have hpath_ext : (SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hadj q)).IsPath :=
            SimpleGraph.Walk.IsPath.cons hp hw_not_mem
          have hle := hL_max (L + 1)
            ⟨w, _, SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hadj q), hpath_ext,
              by simp [hpL]⟩
          omega
        exact (Finset.card_le_card hsub_nb).trans (by simp)
  -- Contradict `∀ v ∈ K.verts, 2 ≤ K.degree v` directly!
  obtain ⟨⟨v, hv⟩, hdeg_le⟩ := hG_deg
  have hKdeg_le : K.degree v ≤ G.degree ⟨v, hv⟩ := by
    rw [MultiHypergraph.degree_def, SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn
      (fun e ↦
        if he : e ∈ K.incEdges v then
          have hcard2 : (K.inc e).card = 2 := hunif e (MultiHypergraph.mem_incEdges_iff.mp he).1
          have hv_inc : v ∈ K.inc e := (MultiHypergraph.mem_incEdges_iff.mp he).2
          have hne_er : ((K.inc e).erase v).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hv_inc, hcard2]; norm_num
          ⟨hne_er.choose, K.inc_subset_verts (MultiHypergraph.mem_incEdges_iff.mp he).1
            (Finset.mem_of_mem_erase hne_er.choose_spec)⟩
        else ⟨v, hv⟩)
      (fun e he ↦ ?_) (fun e₁ h1 e₂ h2 heq ↦ ?_)
    · rw [Finset.mem_coe] at he ⊢
      simp only [he, ↓reduceDIte, SimpleGraph.mem_neighborFinset]
      have heK : e ∈ K.edges := (MultiHypergraph.mem_incEdges_iff.mp he).1
      have hv_inc : v ∈ K.inc e := (MultiHypergraph.mem_incEdges_iff.mp he).2
      have hcard2 : (K.inc e).card = 2 := hunif e heK
      have hne_er : ((K.inc e).erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv_inc, hcard2]; norm_num
      set w := hne_er.choose
      have hw_er : w ∈ (K.inc e).erase v := hne_er.choose_spec
      have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw_er
      have hw_inc : w ∈ K.inc e := Finset.mem_of_mem_erase hw_er
      have heT : e ∈ T.edgeFinset := by
        have := hsub.2.1 heK; rwa [SimpleGraph.toMultiHypergraph_edges] at this
      have hinc_eq : K.inc e = e.toFinset := by
        rw [hsub.2.2 heK, SimpleGraph.toMultiHypergraph_inc_of_mem T heT]
      rw [hinc_eq, Sym2.mem_toFinset] at hv_inc hw_inc
      rcases e with ⟨a, b⟩
      have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp heT
      simp only [Sym2.mem_iff] at hv_inc hw_inc
      change T.Adj v w
      rcases hv_inc with rfl | rfl <;> rcases hw_inc with h | h
      · exact absurd h hw_ne
      · exact h ▸ hab
      · exact h ▸ hab.symm
      · exact absurd h hw_ne
    · rw [Finset.mem_coe] at h1 h2
      simp only [h1, h2, ↓reduceDIte] at heq
      have he1 : e₁ ∈ K.edges := (MultiHypergraph.mem_incEdges_iff.mp h1).1
      have he2 : e₂ ∈ K.edges := (MultiHypergraph.mem_incEdges_iff.mp h2).1
      have hv1 : v ∈ K.inc e₁ := (MultiHypergraph.mem_incEdges_iff.mp h1).2
      have hv2 : v ∈ K.inc e₂ := (MultiHypergraph.mem_incEdges_iff.mp h2).2
      have hc1 : (K.inc e₁).card = 2 := hunif e₁ he1
      have hc2 : (K.inc e₂).card = 2 := hunif e₂ he2
      have hne1 : ((K.inc e₁).erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv1, hc1]; norm_num
      have hne2 : ((K.inc e₂).erase v).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv2, hc2]; norm_num
      set w₁ := hne1.choose
      have hw_eq : w₁ = hne2.choose := congrArg Subtype.val heq
      have hw1_ne : w₁ ≠ v := Finset.ne_of_mem_erase hne1.choose_spec
      have hw1_in : w₁ ∈ K.inc e₁ := Finset.mem_of_mem_erase hne1.choose_spec
      have hw2_in : w₁ ∈ K.inc e₂ := hw_eq ▸ Finset.mem_of_mem_erase hne2.choose_spec
      have he1T : e₁ ∈ T.edgeFinset := by
        have := hsub.2.1 he1; rwa [SimpleGraph.toMultiHypergraph_edges] at this
      have he2T : e₂ ∈ T.edgeFinset := by
        have := hsub.2.1 he2; rwa [SimpleGraph.toMultiHypergraph_edges] at this
      have hinc1 : K.inc e₁ = e₁.toFinset := by
        rw [hsub.2.2 he1, SimpleGraph.toMultiHypergraph_inc_of_mem T he1T]
      have hinc2 : K.inc e₂ = e₂.toFinset := by
        rw [hsub.2.2 he2, SimpleGraph.toMultiHypergraph_inc_of_mem T he2T]
      rw [hinc1, Sym2.mem_toFinset] at hv1 hw1_in
      rw [hinc2, Sym2.mem_toFinset] at hv2 hw2_in
      have he1_eq : e₁ = s(v, w₁) := by
        rcases e₁ with ⟨a, b⟩
        simp only [Sym2.mem_iff] at hv1 hw1_in
        rcases hv1 with rfl | rfl <;> rcases hw1_in with h | h
        · exact absurd h hw1_ne
        · rw [h]
        · rw [h, Sym2.eq_swap]
        · exact absurd h hw1_ne
      have he2_eq : e₂ = s(v, w₁) := by
        rcases e₂ with ⟨a, b⟩
        simp only [Sym2.mem_iff] at hv2 hw2_in
        rcases hv2 with rfl | rfl <;> rcases hw2_in with h | h
        · exact absurd h hw1_ne
        · rw [h]
        · rw [h, Sym2.eq_swap]
        · exact absurd h hw1_ne
      exact he1_eq.trans he2_eq.symm
  have h2le : 2 ≤ K.degree v := hmin v hv
  omega

end MarkedPeeling

/-! ### Lemma 3, Lemma 5, Lemma 2 & Lemma 4 -/

section TreeAndHypergraphConcentration

variable {V E : Type*}

/-- **Hypergraph version of Lemma 3**:
suppose `v ∉ marked`, `S` is a nonempty finset of unmarked vertices, and every edge `e ∈ H.edges`
incident to `v` either equals `e_opt` (when `e_opt = some e*`) or contains some `u ∈ S`.
Let `d_v(t) = max_{u ∈ S} c_u(t)`.
- If `e_opt = none`, then `c_v(t) ≤ d_v(t)` for all `t`.
- If `e_opt = some e*` and `c_v(t₀) ≥ d_v(t₀) + M` (`M > 0`), then for some `t ≤ t₀`,
  `|o_{e*}(t) - t/m| ≥ M / 4` or `|d_v(t) - t/m| ≥ M / 4`. -/
theorem dv_event_implies_marked (H : MultiHypergraph V E) (marked : Finset V) (seq : List E)
    (hseq : ∀ e ∈ seq, e ∈ H.edges)
    {v : V} (hv_unm : v ∉ marked)
    {S : Finset V} (hS : S.Nonempty) (hS_unm : ∀ u ∈ S, u ∉ marked)
    (e_opt : Option E)
    (hcov : ∀ e ∈ H.edges, v ∈ H.inc e → (e_opt = some e) ∨ ∃ u ∈ S, u ∈ H.inc e)
    (m : ℝ) :
    let d_v : ℕ → ℕ := fun t ↦ S.sup' hS (cuMarkedCounter H marked seq t)
    (e_opt = none → ∀ t, cuMarkedCounter H marked seq t v ≤ d_v t) ∧
    (∀ e_star, e_opt = some e_star → ∀ (L : ℕ) {M : ℝ}, 0 < M →
      (∃ t ≤ L, (d_v t : ℝ) + M ≤ (cuMarkedCounter H marked seq t v : ℝ)) →
      ∃ t ≤ L, M / 4 ≤ |(occCount seq t e_star : ℝ) - (t : ℝ) / m| ∨
        M / 4 ≤ |(d_v t : ℝ) - (t : ℝ) / m|) := by
  intro d_v
  have hd_mono : ∀ t₁ t₂, t₁ ≤ t₂ → d_v t₁ ≤ d_v t₂ := fun t₁ t₂ ht ↦
    Finset.sup'_le hS _ fun u hu ↦
      (cuMarkedCounter_mono H marked seq ht (hS_unm u hu)).trans (Finset.le_sup' _ hu)
  -- Key single-step property: if `c_v(t) < c_v(t + 1)` and `d_v(t + 1) < c_v(t + 1)`, then
  -- `t < seq.length` and `e_opt = some seq[t]`.
  have hstep_must_be_eopt : ∀ t,
      cuMarkedCounter H marked seq t v < cuMarkedCounter H marked seq (t + 1) v →
      d_v (t + 1) < cuMarkedCounter H marked seq (t + 1) v →
      ∃ ht : t < seq.length, e_opt = some seq[t] := by
    intro t hinc hlt
    have hsucc_eq : cuMarkedCounter H marked seq (t + 1) v =
        cuMarkedCounter H marked seq t v + 1 := by
      have hle := cuMarkedCounter_succ_le H marked seq t hv_unm
      omega
    obtain ⟨ht, hv_inc, hmin_v⟩ := cuMarkedCounter_lt_succ_imp H marked seq hv_unm hinc
    refine ⟨ht, ?_⟩
    have hmem : seq[t] ∈ H.edges := hseq _ (List.getElem_mem ht)
    rcases hcov seq[t] hmem hv_inc with hopt | ⟨u, huS, hu_inc⟩
    · exact hopt
    · exfalso
      have hu_unm : u ∉ marked := hS_unm u huS
      have hvu : cuMarkedCounter H marked seq t v ≤ cuMarkedCounter H marked seq t u :=
        hmin_v u hu_inc hu_unm
      have hud : cuMarkedCounter H marked seq t u ≤ d_v t := Finset.le_sup' _ huS
      have hd_step : d_v t ≤ d_v (t + 1) := hd_mono t (t + 1) (Nat.le_succ t)
      have heq_uv : cuMarkedCounter H marked seq t u = cuMarkedCounter H marked seq t v := by omega
      -- Since `v` achieved the minimum over `H.inc seq[t]`, so does `u`, hence `c_u` increments!
      have hv_is_min : cuMarkedState H marked seq t v =
          edgeMinMarked H (cuMarkedState H marked seq t) seq[t] := by
        apply le_antisymm
        · rw [le_edgeMinMarked_iff]
          intro w hw
          by_cases hwm : w ∈ marked
          · rw [cuMarkedState_eq_top H marked seq t hwm]; exact le_top
          · rw [← coe_cuMarkedCounter H marked seq t hv_unm,
              ← coe_cuMarkedCounter H marked seq t hwm, Nat.cast_le]
            exact hmin_v w hw hwm
        · exact edgeMinMarked_le hv_inc
      have hu_is_min : cuMarkedState H marked seq t u =
          edgeMinMarked H (cuMarkedState H marked seq t) seq[t] := by
        rw [← hv_is_min, ← coe_cuMarkedCounter H marked seq t hu_unm,
          ← coe_cuMarkedCounter H marked seq t hv_unm, heq_uv]
      have hu_succ : cuMarkedCounter H marked seq (t + 1) u =
          cuMarkedCounter H marked seq t u + 1 := by
        rw [← Nat.cast_inj (R := ℕ∞), coe_cuMarkedCounter H marked seq (t + 1) hu_unm,
          cuMarkedState_succ H marked seq ht, cuStepMarked_of_min H _ hu_inc hu_is_min,
          ← coe_cuMarkedCounter H marked seq t hu_unm, Nat.cast_add, Nat.cast_one]
      have hu_le_d : cuMarkedCounter H marked seq (t + 1) u ≤ d_v (t + 1) :=
        Finset.le_sup' _ huS
      omega
  refine ⟨?_, ?_⟩
  · intro hnone t
    induction t with
    | zero =>
      rw [cuMarkedCounter_zero H marked seq hv_unm]
      exact Nat.zero_le _
    | succ t ih =>
      by_contra hgt
      push Not at hgt
      have hinc : cuMarkedCounter H marked seq t v < cuMarkedCounter H marked seq (t + 1) v := by
        have := hd_mono t (t + 1) (Nat.le_succ t)
        omega
      obtain ⟨_, hsome⟩ := hstep_must_be_eopt t hinc hgt
      rw [hnone] at hsome
      simp at hsome
  · intro e_star hsome L M hM ⟨t₀, ht₀L, hgap⟩
    classical
    have hlt_t₀ : d_v t₀ < cuMarkedCounter H marked seq t₀ v := by
      by_contra hle
      push Not at hle
      have hreal : (cuMarkedCounter H marked seq t₀ v : ℝ) ≤ (d_v t₀ : ℝ) := by exact_mod_cast hle
      linarith
    let T_le : Finset ℕ := (Finset.range (t₀ + 1)).filter fun t ↦
      cuMarkedCounter H marked seq t v ≤ d_v t
    have h0_mem : 0 ∈ T_le := by
      simp only [T_le, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.zero_lt_succ t₀, ?_⟩
      rw [cuMarkedCounter_zero H marked seq hv_unm]
      exact Nat.zero_le _
    let t' := T_le.max' ⟨0, h0_mem⟩
    have ht'_mem : t' ∈ T_le := Finset.max'_mem T_le ⟨0, h0_mem⟩
    have ht'_le_t₀ : t' ≤ t₀ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht'_mem).1)
    have ht'_cv_le : cuMarkedCounter H marked seq t' v ≤ d_v t' := (Finset.mem_filter.mp ht'_mem).2
    have hgt_after : ∀ r, t' < r → r ≤ t₀ → d_v r < cuMarkedCounter H marked seq r v := by
      intro r hr1 hr2
      by_contra hle
      push Not at hle
      have hmem : r ∈ T_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr2), hle⟩
      have hrmax : r ≤ t' := Finset.le_max' T_le r hmem
      omega
    -- On `[t', t₀]`, every increment of `c_v` is an occurrence of `e_star`.
    have hinc_bound : ∀ k, t' + k ≤ t₀ →
        cuMarkedCounter H marked seq (t' + k) v + occCount seq t' e_star ≤
          cuMarkedCounter H marked seq t' v + occCount seq (t' + k) e_star := by
      intro k
      induction k with
      | zero => intro _; rw [add_zero]
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        set r := t' + k
        have hr_gt : d_v (r + 1) < cuMarkedCounter H marked seq (r + 1) v :=
          hgt_after (r + 1) (by omega) (by omega)
        have hmono_v : cuMarkedCounter H marked seq r v ≤ cuMarkedCounter H marked seq (r + 1) v :=
          cuMarkedCounter_mono H marked seq (Nat.le_succ r) hv_unm
        have hstep_v : cuMarkedCounter H marked seq (r + 1) v ≤
            cuMarkedCounter H marked seq r v + 1 := cuMarkedCounter_succ_le H marked seq r hv_unm
        by_cases hlt : cuMarkedCounter H marked seq r v < cuMarkedCounter H marked seq (r + 1) v
        · obtain ⟨hr_len, hopt⟩ := hstep_must_be_eopt r hlt hr_gt
          have heq_e : seq[r] = e_star := by
            rw [hsome] at hopt
            exact (Option.some.inj hopt).symm
          have hocc : occCount seq (r + 1) e_star = occCount seq r e_star + 1 :=
            occCount_succ_of_eq seq hr_len heq_e
          change cuMarkedCounter H marked seq (r + 1) v + occCount seq t' e_star ≤
            cuMarkedCounter H marked seq t' v + occCount seq (r + 1) e_star
          omega
        · have heq_v : cuMarkedCounter H marked seq (r + 1) v =
              cuMarkedCounter H marked seq r v := by omega
          have hocc_mono : occCount seq r e_star ≤ occCount seq (r + 1) e_star := by
            by_cases hr_len : r < seq.length
            · by_cases heq_e : seq[r] = e_star
              · rw [occCount_succ_of_eq seq hr_len heq_e]; omega
              · rw [occCount_succ_of_ne seq hr_len heq_e]
            · rw [occCount_succ_of_le seq (Nat.le_of_not_lt hr_len)]
          change cuMarkedCounter H marked seq (r + 1) v + occCount seq t' e_star ≤
            cuMarkedCounter H marked seq t' v + occCount seq (r + 1) e_star
          omega
    have hfinal_nat := hinc_bound (t₀ - t') (by omega)
    rw [Nat.add_sub_of_le ht'_le_t₀] at hfinal_nat
    have hfinal : (cuMarkedCounter H marked seq t₀ v : ℝ) + (occCount seq t' e_star : ℝ) ≤
        (d_v t' : ℝ) + (occCount seq t₀ e_star : ℝ) := by
      have h1 : (cuMarkedCounter H marked seq t₀ v : ℝ) + (occCount seq t' e_star : ℝ) ≤
          (cuMarkedCounter H marked seq t' v : ℝ) + (occCount seq t₀ e_star : ℝ) := by
        exact_mod_cast hfinal_nat
      have h2 : (cuMarkedCounter H marked seq t' v : ℝ) ≤ (d_v t' : ℝ) := by
        exact_mod_cast ht'_cv_le
      linarith
    have hsum4 : M ≤
        |(occCount seq t₀ e_star : ℝ) - (t₀ : ℝ) / m| +
        |(occCount seq t' e_star : ℝ) - (t' : ℝ) / m| +
        |(d_v t' : ℝ) - (t' : ℝ) / m| +
        |(d_v t₀ : ℝ) - (t₀ : ℝ) / m| := by
      have ha := le_abs_self ((occCount seq t₀ e_star : ℝ) - (t₀ : ℝ) / m)
      have hb := neg_le_abs ((occCount seq t' e_star : ℝ) - (t' : ℝ) / m)
      have hc := le_abs_self ((d_v t' : ℝ) - (t' : ℝ) / m)
      have hd := neg_le_abs ((d_v t₀ : ℝ) - (t₀ : ℝ) / m)
      linarith
    by_contra hnot
    push Not at hnot
    have h0 := hnot t₀ ht₀L
    have h' := hnot t' (ht'_le_t₀.trans ht₀L)
    linarith

/-- **Lemma 3 (`\label{lem:dv}`, `main.tex:541–545`)** for simple graphs:
if `v` has neighbor set `N(v) ⊆ {w} ∪ S` with `S` nonempty and `G.Adj v w`, and
`d_v(t) = max_{u ∈ S} c_u(t)`, then the event `∃ t ≤ L, c_v(t) ≥ d_v(t) + M` implies
`∃ t ≤ L, |o_{vw}(t) - t/m| ≥ M/4 ∨ |d_v(t) - t/m| ≥ M/4`. -/
theorem dv_event_implies_graph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (seq : List (Sym2 V))
    (hseq : ∀ e ∈ seq, e ∈ G.toMultiHypergraph.edges)
    {v w : V} (hvw : G.Adj v w) {S : Finset V} (hS : S.Nonempty)
    (hnb : G.neighborFinset v ⊆ insert w S) (m : ℝ) (L : ℕ) {M : ℝ} (hM : 0 < M)
    (hevt : ∃ t ≤ L,
      ((S.sup' hS (cuCounter G.toMultiHypergraph seq t) : ℕ) : ℝ) + M ≤
        (cuCounter G.toMultiHypergraph seq t v : ℝ)) :
    ∃ t ≤ L,
      M / 4 ≤ |(occCount seq t s(v, w) : ℝ) - (t : ℝ) / m| ∨
      M / 4 ≤ |((S.sup' hS (cuCounter G.toMultiHypergraph seq t) : ℕ) : ℝ) - (t : ℝ) / m| := by
  have hcov : ∀ e ∈ G.toMultiHypergraph.edges, v ∈ G.toMultiHypergraph.inc e →
      some s(v, w) = some e ∨ ∃ u ∈ S, u ∈ G.toMultiHypergraph.inc e := by
    intro e he hv_inc
    have heG : e ∈ G.edgeFinset := by rwa [SimpleGraph.toMultiHypergraph_edges] at he
    have hinc_eq : G.toMultiHypergraph.inc e = e.toFinset :=
      SimpleGraph.toMultiHypergraph_inc_of_mem G heG
    rw [hinc_eq, Sym2.mem_toFinset] at hv_inc
    rcases e with ⟨a, b⟩
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
    rw [Sym2.mem_iff] at hv_inc
    have hother : ∃ u, G.Adj v u ∧ s(a, b) = s(v, u) := by
      rcases hv_inc with rfl | rfl
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    obtain ⟨u, hvu, heq⟩ := hother
    have hu_in : u ∈ insert w S := hnb (SimpleGraph.mem_neighborFinset G v u |>.mpr hvu)
    rw [Finset.mem_insert] at hu_in
    rcases hu_in with rfl | huS
    · exact Or.inl (congrArg some heq.symm)
    · refine Or.inr ⟨u, huS, ?_⟩
      rw [hinc_eq]
      change u ∈ s(a, b).toFinset
      rw [heq, Sym2.mem_toFinset]
      exact Sym2.mem_mk_right v u
  simp_rw [cuCounter_eq_cuMarkedCounter_empty] at hevt ⊢
  exact (dv_event_implies_marked G.toMultiHypergraph ∅ seq hseq (Finset.notMem_empty v)
    hS (fun _ _ ↦ Finset.notMem_empty _) (some s(v, w)) hcov m).2 s(v, w) rfl L hM hevt

/-- Helper: maximal sub-Gaussian concentration for any peelable marked hypergraph whose unmarked
vertices are all non-isolated. -/
theorem marked_peelable_concentration_aux (H : MultiHypergraph V E) (marked : Finset V)
    (hpeel : IsMarkedPeelable H marked)
    (hni : ∀ v ∈ H.verts, v ∉ marked → ∃ e ∈ H.edges, v ∈ H.inc e)
    {v : V} (hvV : v ∈ H.verts) (hv_unm : v ∉ marked) :
    ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
        uniformModelProb H N (fun seq ↦
          ∃ t ≤ N * H.edges.card,
            x * Real.sqrt N ≤
              |(cuMarkedCounter H marked seq t v : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) ≤
          a * Real.exp (-b * x ^ 2) := by
  classical
  obtain ⟨e₀, he₀, _⟩ := hni v hvV hv_unm
  have hm_pos : 0 < H.edges.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  set m := H.edges.card
  -- Strong induction on the peeling level `i` of `v`.
  have hInd : ∀ i : ℕ, ∀ w ∈ H.verts, w ∉ marked → hasPeelLevel H marked w i →
      ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
          uniformModelProb H N (fun seq ↦
            ∃ t ≤ N * m,
              x * Real.sqrt N ≤
                |(cuMarkedCounter H marked seq t w : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
            a * Real.exp (-b * x ^ 2) := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro w hwV hw_unm hlev
      obtain ⟨ew, hew_mem, hwin_ew⟩ := hni w hwV hw_unm
      -- Lower tail: `t/m - c_w(t) ≤ |o_{ew}(t) - t/m|` since `o_{ew}(t) ≤ c_w(t)`.
      have hlow_bound : ∀ (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx : 0 < x),
          uniformModelProb H N (fun seq ↦
            ∃ t ≤ N * m, x * Real.sqrt N ≤ (t : ℝ) / (m : ℝ) -
              (cuMarkedCounter H marked seq t w : ℝ)) ≤
            2 * Real.exp (-(2 / (m : ℝ)) * x ^ 2) := by
        intro N hN x hx
        rw [uniformModelProb_eq_finsetProb]
        have hmono : finsetProb (Finset.univ : Finset (UniformSeq H.edges N))
            (fun s ↦ ∃ t ≤ N * m, x * Real.sqrt N ≤ (t : ℝ) / (m : ℝ) -
              (cuMarkedCounter H marked (seqToList s) t w : ℝ)) ≤
            uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m,
              x * Real.sqrt N ≤ |(occCount seq t ew : ℝ) - (t : ℝ) / (m : ℝ)|) := by
          rw [uniformModelProb_eq_finsetProb]
          refine finsetProb_mono _ fun s _ ⟨t, ht, hle⟩ ↦ ⟨t, ht, ?_⟩
          have hoc : (occCount (seqToList s) t ew : ℝ) ≤
              (cuMarkedCounter H marked (seqToList s) t w : ℝ) := by
            exact_mod_cast occCount_le_cuMarkedCounter H marked (seqToList s) t hwin_ew hw_unm
          have habs : (t : ℝ) / (m : ℝ) - (occCount (seqToList s) t ew : ℝ) ≤
              |(occCount (seqToList s) t ew : ℝ) - (t : ℝ) / (m : ℝ)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hdh := doob_hoeffding_uniformModel H hm_pos hN hew_mem hx
        have hexp_eq : -(2 * x ^ 2 / (m : ℝ)) = -(2 / (m : ℝ)) * x ^ 2 := by ring
        rw [hexp_eq] at hdh
        exact hmono.trans hdh
      -- Now handle the upper tail using the peeling level `i` of `w`.
      set Hi := markedPeelIter H marked i
      have hdeg_le : Hi.degree w ≤ 1 := (hasPeelLevel_props hlev).2.2
      -- Define `S`: unmarked vertices of level `< i` sharing an `H`-edge with `w`.
      let S : Finset V := H.verts.filter fun u ↦
        (∃ j < i, hasPeelLevel H marked u j) ∧ ∃ e ∈ H.edges, w ∈ H.inc e ∧ u ∈ H.inc e
      have hS_unm : ∀ u ∈ S, u ∉ marked := fun u hu ↦ by
        obtain ⟨j, _, hlu⟩ := (Finset.mem_filter.mp hu).2.1
        exact (hasPeelLevel_props hlu).2.1
      have hS_ih : ∀ u ∈ S, ∃ (au bu : ℝ), 0 < au ∧ 0 < bu ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
            uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m,
                x * Real.sqrt N ≤
                  |(cuMarkedCounter H marked seq t u : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
              au * Real.exp (-bu * x ^ 2) := fun u hu ↦ by
        have huV : u ∈ H.verts := (Finset.mem_filter.mp hu).1
        obtain ⟨j, hj, hlu⟩ := (Finset.mem_filter.mp hu).2.1
        exact ih j hj u huV (hasPeelLevel_props hlu).2.1 hlu
      -- Helper to combine finitely many sub-Gaussian bounds over `S` into a single `(A_S, B_S)`.
      have hS_comb : ∃ (A_S B_S : ℝ), 0 < A_S ∧ 0 < B_S ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
            uniformModelProb H N (fun seq ↦
              ∃ u ∈ S, ∃ t ≤ N * m,
                x * Real.sqrt N ≤
                  |(cuMarkedCounter H marked seq t u : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
              A_S * Real.exp (-B_S * x ^ 2) := by
        choose a_fn b_fn ha_fn hb_fn hbd_fn using fun u (hu : u ∈ S) ↦ hS_ih u hu
        let A_S : ℝ := 1 + ∑ u ∈ S.attach, a_fn u.1 u.2
        let B_S : ℝ := S.attach.fold min 1 (fun u ↦ b_fn u.1 u.2)
        have hA_pos : 0 < A_S := by
          have hsum_nn : 0 ≤ ∑ u ∈ S.attach, a_fn u.1 u.2 :=
            Finset.sum_nonneg fun u _ ↦ (ha_fn u.1 u.2).le
          linarith
        have hB_pos : 0 < B_S := by
          have hgen : ∀ (F : Finset {u // u ∈ S}), 0 < F.fold min 1 (fun u ↦ b_fn u.1 u.2) := by
            intro F
            induction F using Finset.induction with
            | empty => simp
            | insert x F hx ihF =>
              rw [Finset.fold_insert hx]
              exact lt_min (hb_fn x.1 x.2) ihF
          exact hgen S.attach
        have hB_le : ∀ u : {u // u ∈ S}, B_S ≤ b_fn u.1 u.2 := by
          intro u
          have hgen : ∀ (F : Finset {u // u ∈ S}), u ∈ F →
              F.fold min 1 (fun x ↦ b_fn x.1 x.2) ≤ b_fn u.1 u.2 := by
            intro F huF
            induction F using Finset.induction with
            | empty => exact absurd huF (Finset.notMem_empty _)
            | insert x F hx ihF =>
              rw [Finset.fold_insert hx]
              rw [Finset.mem_insert] at huF
              rcases huF with rfl | hu'
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (ihF hu')
          exact hgen S.attach (Finset.mem_attach S u)
        refine ⟨A_S, B_S, hA_pos, hB_pos, fun N hN x hx ↦ ?_⟩
        rw [uniformModelProb_eq_finsetProb]
        have h1 := finsetProb_exists_le (Finset.univ : Finset (UniformSeq H.edges N)) S
          (fun u s ↦ ∃ t ≤ N * m, x * Real.sqrt N ≤
            |(cuMarkedCounter H marked (seqToList s) t u : ℝ) - (t : ℝ) / (m : ℝ)|)
        refine h1.trans ?_
        rw [← Finset.sum_attach S]
        calc ∑ u ∈ S.attach,
              finsetProb (Finset.univ : Finset (UniformSeq H.edges N))
                (fun s ↦ ∃ t ≤ N * m, x * Real.sqrt N ≤
                  |(cuMarkedCounter H marked (seqToList s) t u.1 : ℝ) - (t : ℝ) / (m : ℝ)|)
            ≤ ∑ u ∈ S.attach, a_fn u.1 u.2 * Real.exp (-b_fn u.1 u.2 * x ^ 2) :=
              Finset.sum_le_sum fun u _ ↦ by
                have h := hbd_fn u.1 u.2 N hN x hx
                rwa [uniformModelProb_eq_finsetProb] at h
          _ ≤ ∑ u ∈ S.attach, a_fn u.1 u.2 * Real.exp (-B_S * x ^ 2) := by
              refine Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (ha_fn u.1 u.2).le
              have := hB_le u
              nlinarith [sq_nonneg x]
          _ = (∑ u ∈ S.attach, a_fn u.1 u.2) * Real.exp (-B_S * x ^ 2) := by rw [← Finset.sum_mul]
          _ ≤ A_S * Real.exp (-B_S * x ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              dsimp only [A_S]
              linarith
      obtain ⟨A_S, B_S, hA_S, hB_S, hS_bound⟩ := hS_comb
      -- Split on whether `S` is empty or nonempty.
      by_cases hS_ne : S.Nonempty
      · -- Case `S.Nonempty`: split on `Hi.degree w = 0` vs `Hi.degree w = 1`.
        by_cases hdeg0 : Hi.degree w = 0
        · -- Every `H`-edge incident to `w` is not in `Hi.edges`, so `e_opt = none`!
          have hcov : ∀ e ∈ H.edges, w ∈ H.inc e →
              (none : Option E) = some e ∨ ∃ u ∈ S, u ∈ H.inc e := by
            intro e heH hwin
            right
            have he_not : e ∉ Hi.edges := by
              intro heHi
              have hwHi : w ∈ Hi.inc e := by
                rwa [(isSubhypergraph_markedPeelIter H marked i).2.2 heHi]
              have hmem_inc : e ∈ Hi.incEdges w :=
                MultiHypergraph.mem_incEdges_iff.mpr ⟨heHi, hwHi⟩
              have hpos : 0 < Hi.degree w := by
                rw [MultiHypergraph.degree_def]; exact Finset.card_pos.mpr ⟨e, hmem_inc⟩
              omega
            obtain ⟨u, hu_inc, j, hj, hlu⟩ := exists_vertex_level_lt_of_notMem_edges heH he_not
            refine ⟨u, ?_, hu_inc⟩
            exact Finset.mem_filter.mpr
              ⟨H.inc_subset_verts heH hu_inc, ⟨j, hj, hlu⟩, ⟨e, heH, hwin, hu_inc⟩⟩
          -- For every `s`, `c_w(t) ≤ max_{u ∈ S} c_u(t)`, so upper tail ≤ `S`-union bound!
          let a := 2 + A_S
          let b := min (2 / (m : ℝ)) B_S
          have ha : 0 < a := by positivity
          have hb : 0 < b := lt_min (div_pos (by norm_num) (by exact_mod_cast hm_pos)) hB_S
          refine ⟨a, b, ha, hb, fun N hN x hx ↦ ?_⟩
          have hsplit : uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m, x * Real.sqrt N ≤
                |(cuMarkedCounter H marked seq t w : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
            uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m, x * Real.sqrt N ≤
                (t : ℝ) / (m : ℝ) - (cuMarkedCounter H marked seq t w : ℝ)) +
            uniformModelProb H N (fun seq ↦
              ∃ u ∈ S, ∃ t ≤ N * m, x * Real.sqrt N ≤
                |(cuMarkedCounter H marked seq t u : ℝ) - (t : ℝ) / (m : ℝ)|) := by
            rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb,
              uniformModelProb_eq_finsetProb]
            refine (finsetProb_mono _ fun s _ ⟨t, ht, habs⟩ ↦ ?_).trans (finsetProb_or_le _ _ _)
            rw [le_abs] at habs
            rcases habs with hup | hlo
            · right
              have hle_dv := (dv_event_implies_marked H marked (seqToList s)
                (fun _ he ↦ mem_of_mem_seqToList s he) hw_unm hS_ne hS_unm
                none hcov (m : ℝ)).1 rfl t
              obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup' hS_ne
                (cuMarkedCounter H marked (seqToList s) t)
              have hle_u : (cuMarkedCounter H marked (seqToList s) t w : ℝ) ≤
                  (cuMarkedCounter H marked (seqToList s) t u : ℝ) := by
                exact_mod_cast hle_dv.trans hu_eq.le
              have habs_u := le_abs_self
                ((cuMarkedCounter H marked (seqToList s) t u : ℝ) - (t : ℝ) / (m : ℝ))
              exact ⟨u, huS, t, ht, by linarith⟩
            · left
              exact ⟨t, ht, by linarith⟩
          calc _ ≤ 2 * Real.exp (-(2 / (m : ℝ)) * x ^ 2) + A_S * Real.exp (-B_S * x ^ 2) :=
                hsplit.trans (add_le_add (hlow_bound N hN x hx) (hS_bound N hN x hx))
            _ ≤ 2 * Real.exp (-b * x ^ 2) + A_S * Real.exp (-b * x ^ 2) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                    have := min_le_left (2 / (m : ℝ)) B_S; nlinarith [sq_nonneg x])) (by norm_num))
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                    have := min_le_right (2 / (m : ℝ)) B_S; nlinarith [sq_nonneg x])) hA_S.le)
            _ = a * Real.exp (-b * x ^ 2) := by dsimp only [a]; ring
        · -- `Hi.degree w = 1`: unique edge `e_star ∈ Hi.incEdges w`.
          have hdeg1 : Hi.degree w = 1 := by omega
          rw [MultiHypergraph.degree_def, Finset.card_eq_one] at hdeg1
          obtain ⟨e_star, he_star_eq⟩ := hdeg1
          have he_star_in : e_star ∈ Hi.incEdges w := he_star_eq ▸ Finset.mem_singleton_self e_star
          have he_star_Hi : e_star ∈ Hi.edges := (MultiHypergraph.mem_incEdges_iff.mp he_star_in).1
          have he_star_H : e_star ∈ H.edges :=
            (isSubhypergraph_markedPeelIter H marked i).2.1 he_star_Hi
          have hcov : ∀ e ∈ H.edges, w ∈ H.inc e →
              some e_star = some e ∨ ∃ u ∈ S, u ∈ H.inc e := by
            intro e heH hwin
            by_cases heHi : e ∈ Hi.edges
            · left
              have hwHi : w ∈ Hi.inc e := by
                rwa [(isSubhypergraph_markedPeelIter H marked i).2.2 heHi]
              have hmem : e ∈ Hi.incEdges w := MultiHypergraph.mem_incEdges_iff.mpr ⟨heHi, hwHi⟩
              rw [he_star_eq, Finset.mem_singleton] at hmem
              exact congrArg some hmem.symm
            · right
              obtain ⟨u, hu_inc, j, hj, hlu⟩ := exists_vertex_level_lt_of_notMem_edges heH heHi
              exact ⟨u, Finset.mem_filter.mpr
                ⟨H.inc_subset_verts heH hu_inc, ⟨j, hj, hlu⟩, ⟨e, heH, hwin, hu_inc⟩⟩, hu_inc⟩
          let a := 4 + A_S
          let b := min (2 / (64 * (m : ℝ))) (B_S / 64)
          have ha : 0 < a := by positivity
          have hb : 0 < b :=
            lt_min (div_pos (by norm_num) (by positivity)) (div_pos hB_S (by norm_num))
          refine ⟨a, b, ha, hb, fun N hN x hx ↦ ?_⟩
          have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
          have hMpos : 0 < (x / 2) * Real.sqrt N := by positivity
          have hsplit : uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m, x * Real.sqrt N ≤
                |(cuMarkedCounter H marked seq t w : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
            uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m, x * Real.sqrt N ≤
                (t : ℝ) / (m : ℝ) - (cuMarkedCounter H marked seq t w : ℝ)) +
            (uniformModelProb H N (fun seq ↦
              ∃ t ≤ N * m, (x / 8) * Real.sqrt N ≤
                |(occCount seq t e_star : ℝ) - (t : ℝ) / (m : ℝ)|) +
            uniformModelProb H N (fun seq ↦
              ∃ u ∈ S, ∃ t ≤ N * m, (x / 8) * Real.sqrt N ≤
                |(cuMarkedCounter H marked seq t u : ℝ) - (t : ℝ) / (m : ℝ)|)) := by
            rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb,
              uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
            refine (finsetProb_mono _ fun s _ ⟨t, ht, habs⟩ ↦ ?_).trans
              ((finsetProb_or_le _ _ _).trans (add_le_add le_rfl (finsetProb_or_le _ _ _)))
            rw [le_abs] at habs
            rcases habs with hup | hlo
            · right
              let d_v : ℕ → ℕ := fun r ↦ S.sup' hS_ne (cuMarkedCounter H marked (seqToList s) r)
              by_cases hdv : (x / 2) * Real.sqrt N ≤ (d_v t : ℝ) - (t : ℝ) / (m : ℝ)
              · right
                obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup' hS_ne
                  (cuMarkedCounter H marked (seqToList s) t)
                refine ⟨u, huS, t, ht, ?_⟩
                have hdv_eq : (d_v t : ℝ) = (cuMarkedCounter H marked (seqToList s) t u : ℝ) := by
                  exact_mod_cast hu_eq
                have habs_u := le_abs_self
                  ((cuMarkedCounter H marked (seqToList s) t u : ℝ) - (t : ℝ) / (m : ℝ))
                nlinarith [Real.sqrt_nonneg N]
              · have hgap : (d_v t : ℝ) + (x / 2) * Real.sqrt N ≤
                    (cuMarkedCounter H marked (seqToList s) t w : ℝ) := by linarith
                have hdv_imp := (dv_event_implies_marked H marked (seqToList s)
                  (fun _ he ↦ mem_of_mem_seqToList s he) hw_unm hS_ne hS_unm
                  (some e_star) hcov (m : ℝ)).2 e_star rfl (N * m) hMpos ⟨t, ht, hgap⟩
                obtain ⟨r, hr, hor⟩ := hdv_imp
                rcases hor with ho | hd
                · left
                  refine ⟨r, hr, ?_⟩
                  linarith
                · right
                  -- `|d_v r - r/m| ≥ M/4` implies `∃ u ∈ S, |c_u(r) - r/m| ≥ M/4`!
                  rw [le_abs] at hd
                  rcases hd with hdup | hdlo
                  · obtain ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_sup' hS_ne
                      (cuMarkedCounter H marked (seqToList s) r)
                    refine ⟨u, huS, r, hr, ?_⟩
                    have : (d_v r : ℝ) = (cuMarkedCounter H marked (seqToList s) r u : ℝ) := by
                      exact_mod_cast hu_eq
                    have := le_abs_self
                      ((cuMarkedCounter H marked (seqToList s) r u : ℝ) - (r : ℝ) / (m : ℝ))
                    linarith
                  · obtain ⟨u, huS⟩ := hS_ne
                    refine ⟨u, huS, r, hr, ?_⟩
                    have hle_d : (cuMarkedCounter H marked (seqToList s) r u : ℝ) ≤
                        (d_v r : ℝ) := by
                      exact_mod_cast Finset.le_sup' (cuMarkedCounter H marked (seqToList s) r) huS
                    have := neg_le_abs
                      ((cuMarkedCounter H marked (seqToList s) r u : ℝ) - (r : ℝ) / (m : ℝ))
                    linarith
            · left
              exact ⟨t, ht, by linarith⟩
          have h1 := hlow_bound N hN x hx
          have h2 : uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m, (x / 8) * Real.sqrt N ≤
                |(occCount seq t e_star : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
              2 * Real.exp (-(2 / (m : ℝ)) * (x / 8) ^ 2) := by
            have hdh := doob_hoeffding_uniformModel H hm_pos hN he_star_H
              (div_pos hx (by norm_num : (0 : ℝ) < 8))
            have hexp_eq : -(2 * (x / 8) ^ 2 / (m : ℝ)) = -(2 / (m : ℝ)) * (x / 8) ^ 2 := by ring
            rwa [hexp_eq] at hdh
          have h3 := hS_bound N hN (x / 8) (div_pos hx (by norm_num : (0 : ℝ) < 8))
          have hexp1 : Real.exp (-(2 / (m : ℝ)) * x ^ 2) ≤ Real.exp (-b * x ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hb1 : b ≤ 2 / (64 * (m : ℝ)) := min_le_left _ _
            have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
            have h64 : 2 / (64 * (m : ℝ)) ≤ 2 / (m : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hm_r]; nlinarith
            nlinarith [sq_nonneg x]
          have hexp2 : Real.exp (-(2 / (m : ℝ)) * (x / 8) ^ 2) ≤ Real.exp (-b * x ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hb1 : b ≤ 2 / (64 * (m : ℝ)) := min_le_left _ _
            have hsq : -(2 / (m : ℝ)) * (x / 8) ^ 2 = -(2 / (64 * (m : ℝ))) * x ^ 2 := by ring
            rw [hsq]
            nlinarith [sq_nonneg x]
          have hexp3 : Real.exp (-B_S * (x / 8) ^ 2) ≤ Real.exp (-b * x ^ 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hb2 : b ≤ B_S / 64 := min_le_right _ _
            have hsq : -B_S * (x / 8) ^ 2 = -(B_S / 64) * x ^ 2 := by ring
            rw [hsq]
            nlinarith [sq_nonneg x]
          calc _ ≤ 2 * Real.exp (-(2 / (m : ℝ)) * x ^ 2) +
                (2 * Real.exp (-(2 / (m : ℝ)) * (x / 8) ^ 2) +
                  A_S * Real.exp (-B_S * (x / 8) ^ 2)) :=
                hsplit.trans (add_le_add h1 (add_le_add h2 h3))
            _ ≤ 2 * Real.exp (-b * x ^ 2) +
                (2 * Real.exp (-b * x ^ 2) + A_S * Real.exp (-b * x ^ 2)) :=
                add_le_add (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
                  (add_le_add (mul_le_mul_of_nonneg_left hexp2 (by norm_num))
                    (mul_le_mul_of_nonneg_left hexp3 hA_S.le))
            _ = a * Real.exp (-b * x ^ 2) := by dsimp only [a]; ring
      · -- Case `S = ∅`: every `H`-edge incident to `w` lies in `Hi.edges`, so `w` is a leaf of `H`!
        have hS_emp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS_ne
        have hall_Hi : ∀ e ∈ H.edges, w ∈ H.inc e → e ∈ Hi.edges := by
          intro e heH hwin
          by_contra he_not
          obtain ⟨u, hu_inc, j, hj, hlu⟩ := exists_vertex_level_lt_of_notMem_edges heH he_not
          have huS : u ∈ S := Finset.mem_filter.mpr
            ⟨H.inc_subset_verts heH hu_inc, ⟨j, hj, hlu⟩, ⟨e, heH, hwin, hu_inc⟩⟩
          rw [hS_emp] at huS
          exact Finset.notMem_empty u huS
        have hew_Hi : ew ∈ Hi.edges := hall_Hi ew hew_mem hwin_ew
        have huniq : ∀ e' ∈ H.edges, w ∈ H.inc e' → e' = ew := by
          intro e' he' hwin'
          have he'_Hi : e' ∈ Hi.edges := hall_Hi e' he' hwin'
          have h1 : e' ∈ Hi.incEdges w := MultiHypergraph.mem_incEdges_iff.mpr
            ⟨he'_Hi, by rwa [(isSubhypergraph_markedPeelIter H marked i).2.2 he'_Hi]⟩
          have h2 : ew ∈ Hi.incEdges w := MultiHypergraph.mem_incEdges_iff.mpr
            ⟨hew_Hi, by rwa [(isSubhypergraph_markedPeelIter H marked i).2.2 hew_Hi]⟩
          have hcard : (Hi.incEdges w).card ≤ 1 := by rwa [← MultiHypergraph.degree_def]
          exact Finset.card_le_one.mp hcard e' h1 ew h2
        refine ⟨2, 2 / (m : ℝ), by norm_num, div_pos (by norm_num) (by exact_mod_cast hm_pos),
          fun N hN x hx ↦ ?_⟩
        have hcongr : uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m, x * Real.sqrt N ≤
              |(cuMarkedCounter H marked seq t w : ℝ) - (t : ℝ) / (m : ℝ)|) =
            uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m, x * Real.sqrt N ≤
              |(occCount seq t ew : ℝ) - (t : ℝ) / (m : ℝ)|) := by
          rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
          refine finsetProb_congr _ fun s _ ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
          rw [cuMarkedCounter_eq_occCount_of_unique_edge H marked (seqToList s) t
            (fun _ he ↦ mem_of_mem_seqToList s he) hw_unm hwin_ew huniq]
        rw [hcongr]
        have hdh := doob_hoeffding_uniformModel H hm_pos hN hew_mem hx
        have hexp_eq : -(2 * x ^ 2 / (m : ℝ)) = -(2 / (m : ℝ)) * x ^ 2 := by ring
        rwa [hexp_eq] at hdh
  obtain ⟨i, hlev⟩ := hpeel v hvV hv_unm
  exact hInd i v hvV hv_unm hlev

/-- In a connected hypergraph with at least one nonempty edge, every vertex is incident to some
edge. -/
theorem exists_inc_edge_of_isConnected {H : MultiHypergraph V E} (hconn : H.IsConnected)
    (hne : H.edges.Nonempty) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {v : V} (hv : v ∈ H.verts) : ∃ e ∈ H.edges, v ∈ H.inc e := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u₀, hu₀⟩ := hinc e₀ he₀
  by_cases hvu : v = u₀
  · exact ⟨e₀, he₀, hvu ▸ hu₀⟩
  · have hreach := hconn.2 hv (H.inc_subset_verts he₀ hu₀)
    have hrt : Relation.ReflTransGen H.Adj v u₀ :=
      ((MultiHypergraph.vertReachable_def H v u₀).mp hreach).2.2
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hvu
    | head hadj _ _ =>
      obtain ⟨e, he, hv_e, _⟩ := (MultiHypergraph.adj_def H _ _).mp hadj
      exact ⟨e, he, hv_e⟩

/-- **Lemma 5 (`\label{prop:cvH}`, `main.tex:639–648`) — maximal concentration part**:
on any peelable connected marked hypergraph `H` (with nonempty edge set and nonempty edge
incidences), for every unmarked vertex `v ∈ H.verts`, there exist constants `a_v, b_v > 0` such
that for all `N ≥ 1` and `x > 0`,
`P_unif(max_{t ≤ Nm} |c_v(t) - t/m| ≥ x √N) ≤ a_v exp(-b_v x²)`. -/
theorem marked_peelable_concentration (H : MultiHypergraph V E) (marked : Finset V)
    (hpeel : IsMarkedPeelable H marked) (hconn : H.IsConnected)
    (hne : H.edges.Nonempty) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {v : V} (hvV : v ∈ H.verts) (hv_unm : v ∉ marked) :
    ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
        uniformModelProb H N (fun seq ↦
          ∃ t ≤ N * H.edges.card,
            x * Real.sqrt N ≤
              |(cuMarkedCounter H marked seq t v : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) ≤
          a * Real.exp (-b * x ^ 2) :=
  marked_peelable_concentration_aux H marked hpeel
    (fun _ hu _ ↦ exists_inc_edge_of_isConnected hconn hne hinc hu) hvV hv_unm

/-- **Lemma 5 (`\label{prop:cvH}`, `main.tex:647`) — `N`-uniform convergence**:
in the `N`-uniform model on a peelable marked hypergraph with non-isolated unmarked vertices,
`c_v^{(N)} / N → 1` in probability as `N → ∞`. -/
theorem marked_peelable_counter_tendsto_uniform (H : MultiHypergraph V E) (marked : Finset V)
    (hpeel : IsMarkedPeelable H marked)
    (hni : ∀ v ∈ H.verts, v ∉ marked → ∃ e ∈ H.edges, v ∈ H.inc e)
    {v : V} (hvV : v ∈ H.verts) (hv_unm : v ∉ marked) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ uniformModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|))
      atTop (𝓝 0) := by
  obtain ⟨e₀, he₀, _⟩ := hni v hvV hv_unm
  have hm_pos : 0 < H.edges.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  have hm_r : (0 : ℝ) < H.edges.card := by exact_mod_cast hm_pos
  obtain ⟨a, b, ha, hb, hbd⟩ := marked_peelable_concentration_aux H marked hpeel hni hvV hv_unm
  have hle : ∀ᶠ N in atTop,
      uniformModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) ≤
      a * Real.exp (-(b * ε ^ 2) * (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hx : 0 < ε * Real.sqrt N := mul_pos hε (Real.sqrt_pos.mpr hNpos)
    have hmono : uniformModelProb H N (fun seq ↦
          ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) ≤
        uniformModelProb H N (fun seq ↦ ∃ t ≤ N * H.edges.card,
          (ε * Real.sqrt N) * Real.sqrt N ≤
            |(cuMarkedCounter H marked seq t v : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) := by
      rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
      refine finsetProb_mono _ fun s _ h ↦ ⟨N * H.edges.card, le_rfl, ?_⟩
      have hsq : (ε * Real.sqrt N) * Real.sqrt N = ε * (N : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hNpos.le]
      have hdiv : ((N * H.edges.card : ℕ) : ℝ) / (H.edges.card : ℝ) = (N : ℝ) := by
        rw [Nat.cast_mul, mul_div_cancel_right₀ _ hm_r.ne']
      rw [hsq, hdiv]
      have hmul : ε * (N : ℝ) ≤
          |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
            (N : ℝ) := mul_le_mul_of_nonneg_right h hNpos.le
      have habs_eq :
          |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
            (N : ℝ) =
          |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) - (N : ℝ)| := by
        calc |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
              (N : ℝ)
            = |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
                |(N : ℝ)| := by rw [abs_of_pos hNpos]
          _ = |((cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1) *
                (N : ℝ)| := (abs_mul _ _).symm
          _ = |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) - (N : ℝ)| := by
              rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', one_mul]
      linarith
    have hpow : -b * (ε * Real.sqrt N) ^ 2 = -(b * ε ^ 2) * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
    exact hmono.trans (by simpa only [hpow] using hbd N hN (ε * Real.sqrt N) hx)
  have htend : Tendsto (fun N : ℕ ↦ a * Real.exp (-(b * ε ^ 2) * (N : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.exp (-(b * ε ^ 2) * (N : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hε] : -(b * ε ^ 2) < 0)
          tendsto_natCast_atTop_atTop))
    simpa only [mul_zero] using h0.const_mul a
  exact squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) hle htend

/-- **Lemma 5 (`\label{prop:cvH}`, `main.tex:647`) — `N`-balanced convergence**:
in the `N`-balanced model on a peelable marked hypergraph with non-isolated unmarked vertices,
`c_v^{(N)} / N → 1` in probability as `N → ∞`. -/
theorem marked_peelable_counter_tendsto_balanced (H : MultiHypergraph V E) (marked : Finset V)
    (hpeel : IsMarkedPeelable H marked)
    (hni : ∀ v ∈ H.verts, v ∉ marked → ∃ e ∈ H.edges, v ∈ H.inc e)
    {v : V} (hvV : v ∈ H.verts) (hv_unm : v ∉ marked) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ balancedModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|))
      atTop (𝓝 0) := by
  obtain ⟨e₀, he₀, _⟩ := hni v hvV hv_unm
  have hm_pos : 0 < H.edges.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  have hm_r : (0 : ℝ) < H.edges.card := by exact_mod_cast hm_pos
  obtain ⟨a, b, ha, hb, hbd⟩ := marked_peelable_concentration_aux H marked hpeel hni hvV hv_unm
  refine tendsto_balanced_of_exp_decay_uniform H hm_pos
    (fun N seq ↦ ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|)
    (a := a) (b := b * ε ^ 2) (by positivity) fun N hN ↦ ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hx : 0 < ε * Real.sqrt N := mul_pos hε (Real.sqrt_pos.mpr hNpos)
  have hmono : uniformModelProb H N (fun seq ↦
        ε ≤ |(cuMarkedCounter H marked seq (N * H.edges.card) v : ℝ) / (N : ℝ) - 1|) ≤
      uniformModelProb H N (fun seq ↦ ∃ t ≤ N * H.edges.card,
        (ε * Real.sqrt N) * Real.sqrt N ≤
          |(cuMarkedCounter H marked seq t v : ℝ) - (t : ℝ) / (H.edges.card : ℝ)|) := by
    rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
    refine finsetProb_mono _ fun s _ h ↦ ⟨N * H.edges.card, le_rfl, ?_⟩
    have hsq : (ε * Real.sqrt N) * Real.sqrt N = ε * (N : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hNpos.le]
    have hdiv : ((N * H.edges.card : ℕ) : ℝ) / (H.edges.card : ℝ) = (N : ℝ) := by
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ hm_r.ne']
    rw [hsq, hdiv]
    have hmul : ε * (N : ℝ) ≤
        |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
          (N : ℝ) := mul_le_mul_of_nonneg_right h hNpos.le
    have habs_eq :
        |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
          (N : ℝ) =
        |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) - (N : ℝ)| := by
      calc |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
            (N : ℝ)
          = |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1| *
              |(N : ℝ)| := by rw [abs_of_pos hNpos]
        _ = |((cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) / (N : ℝ) - 1) *
              (N : ℝ)| := (abs_mul _ _).symm
        _ = |(cuMarkedCounter H marked (seqToList s) (N * H.edges.card) v : ℝ) - (N : ℝ)| := by
            rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', one_mul]
    linarith
  have hpow : -b * (ε * Real.sqrt N) ^ 2 = -(b * ε ^ 2) * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
  exact hmono.trans (by simpa only [hpow] using hbd N hN (ε * Real.sqrt N) hx)

/-- Helper: every vertex of a finite tree with at least one edge is incident to an edge. -/
private lemma exists_inc_edge_of_isTree [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hne : T.edgeFinset.Nonempty) (v : V) :
    ∃ e ∈ T.toMultiHypergraph.edges, v ∈ T.toMultiHypergraph.inc e := by
  obtain ⟨e₀, he₀⟩ := hne
  rcases e₀ with ⟨a, b⟩
  have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he₀
  by_cases hva : v = a
  · refine ⟨s(a, b), by rwa [SimpleGraph.toMultiHypergraph_edges], ?_⟩
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem T he₀, Sym2.mem_toFinset, hva]
    exact Sym2.mem_mk_left a b
  · obtain ⟨p⟩ := hT.1 v a
    cases p with
    | nil => exact absurd rfl hva
    | @cons _ w _ hvw _ =>
      have he : s(v, w) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
      refine ⟨s(v, w), by rwa [SimpleGraph.toMultiHypergraph_edges], ?_⟩
      rw [SimpleGraph.toMultiHypergraph_inc_of_mem T he, Sym2.mem_toFinset]
      exact Sym2.mem_mk_left v w

/-- **Lemma 2 (`\label{prop:cv}`, `main.tex:494–500`)**:
on any finite tree `T` with `m = |E(T)| ≥ 1`, for every vertex `v`, there exist constants
`a_v, b_v > 0` such that for all `N ≥ 1` and `x > 0`,
`P_unif(max_{t ≤ Nm} |c_v(t) - t/m| ≥ x √N) ≤ a_v exp(-b_v x²)`. -/
theorem tree_counter_concentration [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hne : T.edgeFinset.Nonempty) (v : V) :
    ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x →
        uniformModelProb T.toMultiHypergraph N (fun seq ↦
          ∃ t ≤ N * T.toMultiHypergraph.edges.card,
            x * Real.sqrt N ≤
              |(cuCounter T.toMultiHypergraph seq t v : ℝ) -
                (t : ℝ) / (T.toMultiHypergraph.edges.card : ℝ)|) ≤
          a * Real.exp (-b * x ^ 2) := by
  simp_rw [cuCounter_eq_cuMarkedCounter_empty]
  exact marked_peelable_concentration_aux T.toMultiHypergraph ∅ (isMarkedPeelable_of_isTree T hT)
    (fun u _ _ ↦ exists_inc_edge_of_isTree T hT hne u)
    (by rw [SimpleGraph.toMultiHypergraph_verts]; exact Finset.mem_univ v)
    (Finset.notMem_empty v)

/-- **Lemma 4 (`\label{prop:tree_N_uniform}`, `main.tex:588–607`)**:
for any finite tree `T` and any edge `e ∈ T.edgeFinset`, in the `N`-balanced model the relative
error satisfies `R_e^{(N)} = o(1)` w.h.p. as `N → ∞`. -/
theorem tree_balanced_relError_tendsto [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeFinset)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ balancedModelProb T.toMultiHypergraph N (fun seq ↦
        ε ≤ relError T.toMultiHypergraph seq (N * T.toMultiHypergraph.edges.card) e))
      atTop (𝓝 0) := by
  have heH : e ∈ T.toMultiHypergraph.edges := by rwa [SimpleGraph.toMultiHypergraph_edges]
  rcases e with ⟨a, b⟩
  have ha_inc : a ∈ T.toMultiHypergraph.inc s(a, b) := by
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem T he, Sym2.mem_toFinset]
    exact Sym2.mem_mk_left a b
  have htend := marked_peelable_counter_tendsto_balanced T.toMultiHypergraph ∅
    (isMarkedPeelable_of_isTree T hT)
    (fun u _ _ ↦ exists_inc_edge_of_isTree T hT ⟨s(a, b), he⟩ u)
    (by rw [SimpleGraph.toMultiHypergraph_verts]; exact Finset.mem_univ a)
    (Finset.notMem_empty a) hε
  refine squeeze_zero' (Eventually.of_forall fun N ↦ balancedModelProb_nonneg _ N _) ?_ htend
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [balancedModelProb_eq_finsetProb, balancedModelProb_eq_finsetProb]
  refine finsetProb_mono _ fun s hs hrel ↦ ?_
  have hocc : occCount (seqToList s) (N * T.toMultiHypergraph.edges.card) s(a, b) = N :=
    occCount_of_mem_balancedSeqs hs heH
  have hce_le : (cuEdgeCounter T.toMultiHypergraph (seqToList s)
      (N * T.toMultiHypergraph.edges.card) s(a, b) : ℝ) ≤
      (cuCounter T.toMultiHypergraph (seqToList s) (N * T.toMultiHypergraph.edges.card) a : ℝ) := by
    exact_mod_cast cuEdgeCounter_le_cuCounter T.toMultiHypergraph (seqToList s) _ ha_inc
  rw [relError_eq_div, hocc] at hrel
  have h1 : ε ≤ (cuCounter T.toMultiHypergraph (seqToList s)
      (N * T.toMultiHypergraph.edges.card) a : ℝ) / (N : ℝ) - 1 := by
    have hdiv : ((cuCounter T.toMultiHypergraph (seqToList s)
        (N * T.toMultiHypergraph.edges.card) a : ℝ) - (N : ℝ)) / (N : ℝ) =
        (cuCounter T.toMultiHypergraph (seqToList s)
          (N * T.toMultiHypergraph.edges.card) a : ℝ) / (N : ℝ) - 1 := by
      field_simp [hNpos.ne']
    rw [← hdiv]
    exact hrel.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  rw [← cuCounter_eq_cuMarkedCounter_empty]
  exact h1.trans (le_abs_self _)

/-- `N`-uniform counterpart of Lemma 4 (also guarding `0 < o_e^{(N)}`):
on any finite tree `T` and edge `e ∈ T.edgeFinset`, in the `N`-uniform model we have both
`0 < occCount` and `relError < ε` w.h.p. as `N → ∞`. -/
theorem tree_uniform_relError_tendsto [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeFinset)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ uniformModelProb T.toMultiHypergraph N (fun seq ↦
        occCount seq (N * T.toMultiHypergraph.edges.card) e = 0 ∨
        ε ≤ relError T.toMultiHypergraph seq (N * T.toMultiHypergraph.edges.card) e))
      atTop (𝓝 0) := by
  have heH : e ∈ T.toMultiHypergraph.edges := by rwa [SimpleGraph.toMultiHypergraph_edges]
  set H := T.toMultiHypergraph
  set m := H.edges.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨e, heH⟩
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  rcases e with ⟨a, b⟩
  have ha_inc : a ∈ H.inc s(a, b) := by
    rw [SimpleGraph.toMultiHypergraph_inc_of_mem T he, Sym2.mem_toFinset]
    exact Sym2.mem_mk_left a b
  set δ : ℝ := ε / (2 + ε)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδ_lt : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by linarith)]
    linarith
  have htend_u : Tendsto (fun N ↦ uniformModelProb H N (fun seq ↦
      δ ≤ |(cuCounter H seq (N * m) a : ℝ) / (N : ℝ) - 1|)) atTop (𝓝 0) := by
    simp_rw [cuCounter_eq_cuMarkedCounter_empty]
    exact marked_peelable_counter_tendsto_uniform H ∅ (isMarkedPeelable_of_isTree T hT)
      (fun u _ _ ↦ exists_inc_edge_of_isTree T hT ⟨s(a, b), he⟩ u)
      (by rw [SimpleGraph.toMultiHypergraph_verts]; exact Finset.mem_univ a)
      (Finset.notMem_empty a) hδ_pos
  have htend_o : Tendsto (fun N ↦ uniformModelProb H N (fun seq ↦
      δ ≤ |(occCount seq (N * m) s(a, b) : ℝ) / (N : ℝ) - 1|)) atTop (𝓝 0) := by
    have hle : ∀ᶠ N in atTop,
        uniformModelProb H N (fun seq ↦
          δ ≤ |(occCount seq (N * m) s(a, b) : ℝ) / (N : ℝ) - 1|) ≤
        2 * Real.exp (-(2 / (m : ℝ) * δ ^ 2) * (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hx : 0 < δ * Real.sqrt N := mul_pos hδ_pos (Real.sqrt_pos.mpr hNpos)
      have hmono : uniformModelProb H N (fun seq ↦
            δ ≤ |(occCount seq (N * m) s(a, b) : ℝ) / (N : ℝ) - 1|) ≤
          uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m,
            (δ * Real.sqrt N) * Real.sqrt N ≤
              |(occCount seq t s(a, b) : ℝ) - (t : ℝ) / (m : ℝ)|) := by
        rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb]
        refine finsetProb_mono _ fun s _ h ↦ ⟨N * m, le_rfl, ?_⟩
        have hsq : (δ * Real.sqrt N) * Real.sqrt N = δ * (N : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hNpos.le]
        have hdiv : ((N * m : ℕ) : ℝ) / (m : ℝ) = (N : ℝ) := by
          rw [Nat.cast_mul, mul_div_cancel_right₀ _ hm_r.ne']
        rw [hsq, hdiv]
        have hmul : δ * (N : ℝ) ≤
            |(occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) - 1| * (N : ℝ) :=
          mul_le_mul_of_nonneg_right h hNpos.le
        have habs_eq :
            |(occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) - 1| * (N : ℝ) =
            |(occCount (seqToList s) (N * m) s(a, b) : ℝ) - (N : ℝ)| := by
          calc |(occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) - 1| * (N : ℝ)
              = |(occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) - 1| * |(N : ℝ)| := by
                  rw [abs_of_pos hNpos]
            _ = |((occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) - 1) * (N : ℝ)| :=
                  (abs_mul _ _).symm
            _ = |(occCount (seqToList s) (N * m) s(a, b) : ℝ) - (N : ℝ)| := by
                  rw [sub_mul, div_mul_cancel₀ _ hNpos.ne', one_mul]
        linarith
      have hpow : -(2 * (δ * Real.sqrt N) ^ 2 / (m : ℝ)) =
          -(2 / (m : ℝ) * δ ^ 2) * (N : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
      have hdh : uniformModelProb H N (fun seq ↦ ∃ t ≤ N * m,
            (δ * Real.sqrt N) * Real.sqrt N ≤
              |(occCount seq t s(a, b) : ℝ) - (t : ℝ) / (m : ℝ)|) ≤
          2 * Real.exp (-(2 * (δ * Real.sqrt N) ^ 2 / (m : ℝ))) :=
        doob_hoeffding_uniformModel H hm_pos hN heH hx
      rw [hpow] at hdh
      exact hmono.trans hdh
    have h0 : Tendsto (fun N : ℕ ↦ 2 * Real.exp (-(2 / (m : ℝ) * δ ^ 2) * (N : ℝ)))
        atTop (𝓝 0) := by
      have hc : -(2 / (m : ℝ) * δ ^ 2) < 0 := neg_neg_of_pos (by positivity)
      have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(2 / (m : ℝ) * δ ^ 2) * (N : ℝ)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg hc tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using hexp.const_mul 2
    exact squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) hle h0
  have hsum_tend : Tendsto (fun N ↦
      uniformModelProb H N (fun seq ↦
        δ ≤ |(cuCounter H seq (N * m) a : ℝ) / (N : ℝ) - 1|) +
      uniformModelProb H N (fun seq ↦
        δ ≤ |(occCount seq (N * m) s(a, b) : ℝ) / (N : ℝ) - 1|)) atTop (𝓝 0) := by
    simpa only [add_zero] using htend_u.add htend_o
  refine squeeze_zero' (Eventually.of_forall fun N ↦ uniformModelProb_nonneg H N _) ?_ hsum_tend
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [uniformModelProb_eq_finsetProb, uniformModelProb_eq_finsetProb,
    uniformModelProb_eq_finsetProb]
  refine (finsetProb_mono _ fun s _ hbad ↦ ?_).trans (finsetProb_or_le _ _ _)
  by_contra hgood
  push Not at hgood
  rcases hgood with ⟨hca, hoe⟩
  have hca_up : (cuCounter H (seqToList s) (N * m) a : ℝ) / (N : ℝ) < 1 + δ := by
    have := (abs_lt.mp hca).2; linarith
  have hoe_lo : 1 - δ < (occCount (seqToList s) (N * m) s(a, b) : ℝ) / (N : ℝ) := by
    have := (abs_lt.mp hoe).1; linarith
  have hoe_pos : (0 : ℝ) < (occCount (seqToList s) (N * m) s(a, b) : ℝ) := by
    have h1 : (1 - δ) * (N : ℝ) < (occCount (seqToList s) (N * m) s(a, b) : ℝ) := by
      rwa [lt_div_iff₀ hNpos] at hoe_lo
    nlinarith
  rcases hbad with hzero | hrel
  · rw [hzero, Nat.cast_zero] at hoe_pos
    exact lt_irrefl 0 hoe_pos
  · have hce_le : (cuEdgeCounter H (seqToList s) (N * m) s(a, b) : ℝ) ≤
        (cuCounter H (seqToList s) (N * m) a : ℝ) := by
      exact_mod_cast cuEdgeCounter_le_cuCounter H (seqToList s) _ ha_inc
    have hca_num : (cuCounter H (seqToList s) (N * m) a : ℝ) < (1 + δ) * (N : ℝ) := by
      rwa [div_lt_iff₀ hNpos] at hca_up
    have hoe_num : (1 - δ) * (N : ℝ) < (occCount (seqToList s) (N * m) s(a, b) : ℝ) := by
      rwa [lt_div_iff₀ hNpos] at hoe_lo
    rw [relError_eq_div, le_div_iff₀ hoe_pos] at hrel
    have hδ_id : 2 * δ = ε * (1 - δ) := by
      dsimp only [δ]; field_simp [show (2 : ℝ) + ε ≠ 0 by linarith]; ring
    nlinarith

end TreeAndHypergraphConcentration

end Papers.arxiv_2203_15496
