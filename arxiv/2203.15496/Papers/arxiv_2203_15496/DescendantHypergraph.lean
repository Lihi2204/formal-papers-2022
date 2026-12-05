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

public import Papers.arxiv_2203_15496.PeelingAndTrees

import Mathlib.Data.Finset.Card

/-!
# Descendant Marked Hypergraphs and Graph-Distance Balls (`arXiv:2203.15496`)

This module formalizes Lemma 6 and Remark 1 from
Section 4.3 of `arXiv:2203.15496` unconditionally under standard Lean axioms:

- `hgDistLe`: graph-distance balls `B_H(v, r)` in a hypergraph `H`.
- `IsDescendantStep`, `IsDescendant`, `descendantSet` (`D_v`), `descendantEdges` (`E_v`),
  `descendantHypergraph` (`H_v`), and `descendantMarked` (`V(H_v) \ D_v`).
- `mem_markedPeelIter_descendantHypergraph_iff`: exact peeling-round synchronization between `H_v`
  and `H`.
- **Lemma 6**: `descendantHypergraph_peelable` and
  `descendantHypergraph_connected`.
- **Remark 1**: `descendantSet_subset_ball` (`D_v ⊆ B_H(v, i)`) and
  `descendantHypergraph_verts_subset_ball` (`V(H_v) ⊆ B_H(v, i + 1)`).
-/

public section

namespace Papers.arxiv_2203_15496

open Finset

section DescendantHypergraph

variable {V E : Type*}

/-- Graph-distance ball `B_H(v, r)` in a hypergraph `H`: all vertices reachable from `v` by
traversing at most `r` hyperedges (`main.tex:664–666`). -/
noncomputable def hgDistLe (H : MultiHypergraph V E) (v : V) : ℕ → Finset V
  | 0 => @ite (Finset V) (v ∈ H.verts) (Classical.dec _) {v} ∅
  | r + 1 =>
    let _ := Classical.decEq V
    hgDistLe H v r ∪
      @Finset.filter V (fun w ↦ ∃ u ∈ hgDistLe H v r, H.Adj u w) (Classical.decPred _) H.verts

theorem hgDistLe_subset_verts (H : MultiHypergraph V E) (v : V) :
    ∀ r, hgDistLe H v r ⊆ H.verts
  | 0 => by
    dsimp only [hgDistLe]
    by_cases hv : v ∈ H.verts
    · rw [(@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (h hv)]
      exact Finset.singleton_subset_iff.mpr hv
    · rw [(@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (hv h)]
      exact Finset.empty_subset _
  | r + 1 => by
    classical
    dsimp only [hgDistLe]
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hgDistLe_subset_verts H v r hx
    · exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1

theorem mem_hgDistLe_zero_self {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    v ∈ hgDistLe H v 0 := by
  dsimp only [hgDistLe]
  rw [(@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (h hv)]
  exact Finset.mem_singleton_self v

theorem hgDistLe_mono_step (H : MultiHypergraph V E) (v : V) (r : ℕ) :
    hgDistLe H v r ⊆ hgDistLe H v (r + 1) := by
  intro x hx
  dsimp only [hgDistLe]
  exact @Finset.mem_union_left V (Classical.decEq V) _ _ _ hx

theorem hgDistLe_mono (H : MultiHypergraph V E) (v : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    hgDistLe H v r₁ ⊆ hgDistLe H v r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact ih.trans (hgDistLe_mono_step H v _)

theorem mem_hgDistLe_succ_of_adj {H : MultiHypergraph V E} {v u w : V} {r : ℕ}
    (hu : u ∈ hgDistLe H v r) (hadj : H.Adj u w) : w ∈ hgDistLe H v (r + 1) := by
  dsimp only [hgDistLe]
  refine @Finset.mem_union_right V (Classical.decEq V) _ _ _ ?_
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨hadj.mem_verts_right, u, hu, hadj⟩

theorem mem_hgDistLe_zero_iff {H : MultiHypergraph V E} {v w : V} :
    w ∈ hgDistLe H v 0 ↔ v ∈ H.verts ∧ w = v := by
  dsimp only [hgDistLe]
  by_cases hv : v ∈ H.verts
  · rw [(@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (h hv)]
    simp [hv]
  · rw [(@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (hv h)]
    simp [hv]

theorem mem_hgDistLe_succ_iff {H : MultiHypergraph V E} {v w : V} {r : ℕ} :
    w ∈ hgDistLe H v (r + 1) ↔
      w ∈ hgDistLe H v r ∨ (w ∈ H.verts ∧ ∃ u ∈ hgDistLe H v r, H.Adj u w) := by
  classical
  dsimp only [hgDistLe]
  rw [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- One step in a descendant chain (`main.tex:650`): `u` and `w` share an edge of `H`, and the
peeling level of `u` is strictly smaller than the peeling level of `w`. -/
def IsDescendantStep (H : MultiHypergraph V E) (u w : V) : Prop :=
  H.Adj u w ∧ ∃ i j : ℕ, hasPeelLevel H ∅ u i ∧ hasPeelLevel H ∅ w j ∧ i < j

/-- `u` is a descendant of `v` (including `v` itself): there is a strictly level-increasing
edge-adjacency chain from `u` to `v` (`main.tex:650`). -/
def IsDescendant (H : MultiHypergraph V E) (v u : V) : Prop :=
  Relation.ReflTransGen (IsDescendantStep H) u v

/-- The descendant vertex set `D_v` of `v` (`main.tex:653`). -/
noncomputable def descendantSet (H : MultiHypergraph V E) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ IsDescendant H v u) (Classical.decPred _) H.verts

/-- The descendant edge set `E_v`: edges of `H` incident to at least one vertex in `D_v`
(`main.tex:653–654`). -/
noncomputable def descendantEdges (H : MultiHypergraph V E) (v : V) : Finset E :=
  @Finset.filter E (fun e ↦ ∃ u ∈ descendantSet H v, u ∈ H.inc e) (Classical.decPred _) H.edges

/-- The descendant hypergraph `H_v` formed by `E_v` and all vertices incident to edges in `E_v`
(`main.tex:654–655`). -/
noncomputable def descendantHypergraph (H : MultiHypergraph V E) (v : V) : MultiHypergraph V E where
  verts := @Finset.filter V (fun w ↦ ∃ e ∈ descendantEdges H v, w ∈ H.inc e)
    (Classical.decPred _) H.verts
  edges := descendantEdges H v
  inc := fun e ↦ @ite _ (e ∈ descendantEdges H v) (Classical.dec _) (H.inc e) ∅
  inc_subset_verts := by
    intro e he w hw
    have he' : e ∈ descendantEdges H v := he
    have hw' : w ∈ H.inc e := by
      simpa only [@ite_eq_left_iff _ _ (Classical.dec _) _ _ |>.mpr (fun h ↦ False.elim (h he'))]
        using hw
    have heH : e ∈ H.edges := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he').1
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨H.inc_subset_verts heH hw', e, he', hw'⟩
  inc_eq_empty_of_notMem := fun e he ↦
    (@ite_eq_right_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (he h)

/-- The marked vertex set of `H_v`: vertices of `H_v` outside `D_v` (`main.tex:655`). -/
noncomputable def descendantMarked (H : MultiHypergraph V E) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ w ∉ descendantSet H v) (Classical.decPred _)
    (descendantHypergraph H v).verts

theorem mem_descendantSet_iff {H : MultiHypergraph V E} {v u : V} :
    u ∈ descendantSet H v ↔ u ∈ H.verts ∧ IsDescendant H v u := by
  dsimp only [descendantSet]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

theorem self_mem_descendantSet {H : MultiHypergraph V E} {v : V} (hv : v ∈ H.verts) :
    v ∈ descendantSet H v :=
  mem_descendantSet_iff.mpr ⟨hv, Relation.ReflTransGen.refl⟩

theorem mem_descendantEdges_iff {H : MultiHypergraph V E} {v : V} {e : E} :
    e ∈ descendantEdges H v ↔ e ∈ H.edges ∧ ∃ u ∈ descendantSet H v, u ∈ H.inc e := by
  dsimp only [descendantEdges]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

theorem mem_descendantHypergraph_verts_iff {H : MultiHypergraph V E} {v w : V} :
    w ∈ (descendantHypergraph H v).verts ↔
      w ∈ H.verts ∧ ∃ e ∈ descendantEdges H v, w ∈ H.inc e := by
  dsimp only [descendantHypergraph]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

theorem descendantHypergraph_edges (H : MultiHypergraph V E) (v : V) :
    (descendantHypergraph H v).edges = descendantEdges H v := by
  rfl

theorem descendantHypergraph_inc_of_mem {H : MultiHypergraph V E} {v : V} {e : E}
    (he : e ∈ descendantEdges H v) :
    (descendantHypergraph H v).inc e = H.inc e := by
  dsimp only [descendantHypergraph]
  exact (@ite_eq_left_iff _ _ (Classical.dec _) _ _).mpr fun h ↦ False.elim (h he)

theorem mem_descendantMarked_iff {H : MultiHypergraph V E} {v w : V} :
    w ∈ descendantMarked H v ↔ w ∈ (descendantHypergraph H v).verts ∧ w ∉ descendantSet H v := by
  dsimp only [descendantMarked]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]

theorem isSubhypergraph_descendantHypergraph (H : MultiHypergraph V E) (v : V) :
    (descendantHypergraph H v).IsSubhypergraph H := by
  refine ⟨fun w hw ↦ (mem_descendantHypergraph_verts_iff.mp hw).1,
    fun e he ↦ (mem_descendantEdges_iff.mp he).1,
    fun e he ↦ descendantHypergraph_inc_of_mem he⟩

/-- Every vertex in `D_v` has a finite peeling level `≤ level(v)` whenever `v` has a finite
peeling level. -/
theorem exists_peelLevel_le_of_isDescendant {H : MultiHypergraph V E} {v : V} {iv : ℕ}
    (hv : hasPeelLevel H ∅ v iv) {u : V} (hu : IsDescendant H v u) :
    ∃ iu ≤ iv, hasPeelLevel H ∅ u iu := by
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨iv, le_rfl, hv⟩
  | @head a b hstep _ ih =>
    obtain ⟨ib, hib_le, hlb⟩ := ih
    rcases hstep with ⟨_, ia, ib', hla, hlb', hlt⟩
    have heq : ib' = ib := hasPeelLevel_unique hlb' hlb
    exact ⟨ia, by omega, hla⟩

/-- **Exact peeling synchronization between `H_v` and `H`** (proof of Lemma 6, `main.tex:658–660`):
at every peeling round `k`, a vertex `w ∈ V(H_v)` survives in `(H_v)_k` if and only if either
`w` is marked or `w` survives in `H_k`. -/
theorem mem_markedPeelIter_descendantHypergraph_iff {H : MultiHypergraph V E} {v : V} {iv : ℕ}
    (hv : hasPeelLevel H ∅ v iv) :
    ∀ k : ℕ, ∀ w ∈ (descendantHypergraph H v).verts,
      w ∈ (markedPeelIter (descendantHypergraph H v) (descendantMarked H v) k).verts ↔
        w ∈ descendantMarked H v ∨ w ∈ (markedPeelIter H ∅ k).verts := by
  set Hv := descendantHypergraph H v
  set Mv := descendantMarked H v
  intro k
  induction k with
  | zero =>
    intro w hw
    have hwH : w ∈ H.verts := (isSubhypergraph_descendantHypergraph H v).1 hw
    simp [hw, hwH]
  | succ k ih =>
    have hedges : ∀ e ∈ Hv.edges,
        e ∈ (markedPeelIter Hv Mv k).edges ↔ e ∈ (markedPeelIter H ∅ k).edges := by
      intro e heHv
      have heH : e ∈ H.edges := (isSubhypergraph_descendantHypergraph H v).2.1 heHv
      have hinc_eq : Hv.inc e = H.inc e := descendantHypergraph_inc_of_mem heHv
      have hsurv : ∀ (G : MultiHypergraph V E) (M : Finset V) (r : ℕ),
          ∀ e' ∈ G.edges,
            e' ∈ (markedPeelIter G M r).edges ↔
              ∀ x ∈ G.inc e', x ∈ (markedPeelIter G M r).verts := by
        intro G M r
        induction r with
        | zero =>
          intro e' he'
          rw [markedPeelIter_zero]
          exact ⟨fun _ x hx ↦ G.inc_subset_verts he' hx, fun _ ↦ he'⟩
        | succ r ihr =>
          intro e' he'
          rw [markedPeelIter_succ, mem_markedPeelStep_edges_iff]
          constructor
          · rintro ⟨her, hall⟩ x hx
            exact hall x (by rwa [(isSubhypergraph_markedPeelIter G M r).2.2 her])
          · intro hall
            have her : e' ∈ (markedPeelIter G M r).edges :=
              (ihr e' he').mpr fun x hx ↦
                (isSubhypergraph_markedPeelStep _ M).1 (hall x hx)
            refine ⟨her, fun x hx ↦ ?_⟩
            exact hall x (by rwa [(isSubhypergraph_markedPeelIter G M r).2.2 her] at hx)
      rw [hsurv Hv Mv k e heHv, hsurv H ∅ k e heH, hinc_eq]
      constructor
      · intro hall x hx
        by_contra hx_not
        have hxH : x ∈ H.verts := H.inc_subset_verts heH hx
        obtain ⟨jx, hjx, hlx⟩ := exists_hasPeelLevel_lt_of_notMem hxH hx_not
        obtain ⟨u, huD, hu_inc⟩ := (mem_descendantEdges_iff.mp heHv).2
        obtain ⟨ju, _, hlu⟩ :=
          exists_peelLevel_le_of_isDescendant hv (mem_descendantSet_iff.mp huD).2
        have huHv : u ∈ Hv.verts := Hv.inc_subset_verts heHv (by rwa [hinc_eq])
        have hxHv : x ∈ Hv.verts := Hv.inc_subset_verts heHv (by rwa [hinc_eq])
        have hu_unm : u ∉ Mv := fun h ↦ (mem_descendantMarked_iff.mp h).2 huD
        by_cases hju : ju < k
        · have hu_not : u ∉ (markedPeelIter H ∅ k).verts :=
            fun h ↦ (hasPeelLevel_iff.mp hlu).2 ((isSubhypergraph_markedPeelIter_of_le H ∅ hju).1 h)
          have hu_surv : u ∈ (markedPeelIter Hv Mv k).verts := hall u hu_inc
          rcases (ih u huHv).mp hu_surv with hm | hk
          · exact hu_unm hm
          · exact hu_not hk
        · have hstep : IsDescendantStep H x u :=
            ⟨(MultiHypergraph.adj_def H x u).mpr ⟨e, heH, hx, hu_inc⟩, jx, ju, hlx, hlu, by omega⟩
          have hxD : x ∈ descendantSet H v := mem_descendantSet_iff.mpr
            ⟨hxH, Relation.ReflTransGen.head hstep (mem_descendantSet_iff.mp huD).2⟩
          have hx_unm : x ∉ Mv := fun h ↦ (mem_descendantMarked_iff.mp h).2 hxD
          rcases (ih x hxHv).mp (hall x hx) with hm | hk
          · exact hx_unm hm
          · exact hx_not hk
      · intro hall x hx
        have hxHv : x ∈ Hv.verts := Hv.inc_subset_verts heHv (by rwa [hinc_eq])
        exact (ih x hxHv).mpr (Or.inr (hall x hx))
    intro w hwHv
    rw [markedPeelIter_succ, mem_markedPeelStep_verts_iff, markedPeelIter_succ,
      mem_markedPeelStep_verts_iff]
    by_cases hwm : w ∈ Mv
    · simp only [hwm, true_or, and_true, iff_true]
      exact mem_markedPeelIter_verts_of_mem_marked hwHv hwm k
    · have hwD : w ∈ descendantSet H v := by
        by_contra hnot
        exact hwm (mem_descendantMarked_iff.mpr ⟨hwHv, hnot⟩)
      have hdeg_eq : (markedPeelIter Hv Mv k).degree w = (markedPeelIter H ∅ k).degree w := by
        rw [MultiHypergraph.degree_def, MultiHypergraph.degree_def]
        congr 1
        ext e
        rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff]
        constructor
        · rintro ⟨he_k, hw_inc⟩
          have heHv : e ∈ Hv.edges := (isSubhypergraph_markedPeelIter Hv Mv k).2.1 he_k
          have he_Hk : e ∈ (markedPeelIter H ∅ k).edges := (hedges e heHv).mp he_k
          refine ⟨he_Hk, ?_⟩
          rw [(isSubhypergraph_markedPeelIter H ∅ k).2.2 he_Hk,
            ← descendantHypergraph_inc_of_mem heHv,
            ← (isSubhypergraph_markedPeelIter Hv Mv k).2.2 he_k]
          exact hw_inc
        · rintro ⟨he_Hk, hw_inc⟩
          have heH : e ∈ H.edges := (isSubhypergraph_markedPeelIter H ∅ k).2.1 he_Hk
          have hw_H : w ∈ H.inc e := by
            rwa [(isSubhypergraph_markedPeelIter H ∅ k).2.2 he_Hk] at hw_inc
          have heHv : e ∈ Hv.edges := mem_descendantEdges_iff.mpr ⟨heH, w, hwD, hw_H⟩
          have he_k : e ∈ (markedPeelIter Hv Mv k).edges := (hedges e heHv).mpr he_Hk
          refine ⟨he_k, ?_⟩
          rw [(isSubhypergraph_markedPeelIter Hv Mv k).2.2 he_k,
            descendantHypergraph_inc_of_mem heHv]
          exact hw_H
      simp only [hwm, false_or, Finset.notMem_empty]
      rw [ih w hwHv, hdeg_eq]
      simp [hwm]

/-- **Lemma 6 (`\label{lem:Hv}`, `main.tex:652–661`)**:
for any hypergraph `H` and any vertex `v` of finite peeling level in `H`, the descendant marked
hypergraph `(H_v, V(H_v) \ D_v)` is peelable (and preserves the exact peeling level of every
unmarked vertex). -/
theorem descendantHypergraph_peelable {H : MultiHypergraph V E} {v : V} {iv : ℕ}
    (hv : hasPeelLevel H ∅ v iv) :
    IsMarkedPeelable (descendantHypergraph H v) (descendantMarked H v) := by
  rw [isMarkedPeelable_iff]
  intro u huHv hu_unm
  have huD : u ∈ descendantSet H v := by
    by_contra hnot
    exact hu_unm (mem_descendantMarked_iff.mpr ⟨huHv, hnot⟩)
  obtain ⟨iu, _, hlu⟩ := exists_peelLevel_le_of_isDescendant hv (mem_descendantSet_iff.mp huD).2
  refine ⟨iu, hasPeelLevel_iff.mpr ⟨?_, ?_⟩⟩
  · exact (mem_markedPeelIter_descendantHypergraph_iff hv iu u huHv).mpr
      (Or.inr (hasPeelLevel_iff.mp hlu).1)
  · intro hmem
    rcases (mem_markedPeelIter_descendantHypergraph_iff hv (iu + 1) u huHv).mp hmem with hm | hk
    · exact hu_unm hm
    · exact (hasPeelLevel_iff.mp hlu).2 hk

/-- Every vertex in `H_v` is reachable from `v` in `H_v`, so `H_v` is connected whenever `v` is
incident to at least one edge of `H`. -/
theorem descendantHypergraph_connected {H : MultiHypergraph V E} {v : V}
    (hv_V : v ∈ H.verts) (hni : ∃ e ∈ H.edges, v ∈ H.inc e) :
    (descendantHypergraph H v).IsConnected := by
  set Hv := descendantHypergraph H v
  have hvD : v ∈ descendantSet H v := mem_descendantSet_iff.mpr ⟨hv_V, Relation.ReflTransGen.refl⟩
  obtain ⟨e₀, he₀H, hv_e₀⟩ := hni
  have hvHv : v ∈ Hv.verts :=
    mem_descendantHypergraph_verts_iff.mpr
      ⟨hv_V, e₀, mem_descendantEdges_iff.mpr ⟨he₀H, v, hvD, hv_e₀⟩, hv_e₀⟩
  have hreach_v : ∀ u ∈ Hv.verts, Hv.VertReachable u v := by
    intro u huHv
    obtain ⟨_, e, heE, hu_e⟩ := mem_descendantHypergraph_verts_iff.mp huHv
    obtain ⟨heH, x, hxD, hx_e⟩ := mem_descendantEdges_iff.mp heE
    have hux : Hv.VertReachable u x :=
      MultiHypergraph.VertReachable.of_mem_inc heE
        (by rw [descendantHypergraph_inc_of_mem heE]; exact hu_e)
        (by rw [descendantHypergraph_inc_of_mem heE]; exact hx_e)
    have hxv : Hv.VertReachable x v := by
      have hrt : Relation.ReflTransGen (IsDescendantStep H) x v := (mem_descendantSet_iff.mp hxD).2
      have hgen : ∀ a, Relation.ReflTransGen (IsDescendantStep H) a v →
          a ∈ descendantSet H v → a ∈ Hv.verts → Hv.VertReachable a v := by
        intro a hrt'
        induction hrt' using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ haHv; exact MultiHypergraph.VertReachable.refl haHv
        | @head a b hstep hrest ih =>
          intro haD _
          obtain ⟨e', he'H, ha_e', hb_e'⟩ := (MultiHypergraph.adj_def H a b).mp hstep.1
          have he'E : e' ∈ descendantEdges H v :=
            mem_descendantEdges_iff.mpr ⟨he'H, a, haD, ha_e'⟩
          have hbH : b ∈ H.verts := H.inc_subset_verts he'H hb_e'
          have hbD : b ∈ descendantSet H v := mem_descendantSet_iff.mpr ⟨hbH, hrest⟩
          have hbHv : b ∈ Hv.verts :=
            mem_descendantHypergraph_verts_iff.mpr ⟨hbH, e', he'E, hb_e'⟩
          have hab : Hv.VertReachable a b :=
            MultiHypergraph.VertReachable.of_mem_inc he'E
              (by rw [descendantHypergraph_inc_of_mem he'E]; exact ha_e')
              (by rw [descendantHypergraph_inc_of_mem he'E]; exact hb_e')
          exact hab.trans (ih hbD hbHv)
      have hxHv : x ∈ Hv.verts := Hv.inc_subset_verts heE
        (by rw [descendantHypergraph_inc_of_mem heE]; exact hx_e)
      exact hgen x hrt hxD hxHv
    exact hux.trans hxv
  exact ⟨⟨v, hvHv⟩, fun u hu w hw ↦ (hreach_v u hu).trans (hreach_v w hw).symm⟩

/-- **Remark 1 (`\label{rk:shell_ball}`, `main.tex:663–667`), part 1**:
if `v` has peeling level `i`, then `D_v ⊆ B_H(v, i)`. -/
theorem descendantSet_subset_ball {H : MultiHypergraph V E} {v : V} {i : ℕ}
    (hv : hasPeelLevel H ∅ v i) :
    descendantSet H v ⊆ hgDistLe H v i := by
  have hvV : v ∈ H.verts := (hasPeelLevel_props hv).1
  have hgen : ∀ u, IsDescendant H v u →
      ∀ iu, hasPeelLevel H ∅ u iu → u ∈ hgDistLe H v (i - iu) := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro iu hlu
      have : iu = i := hasPeelLevel_unique hlu hv
      subst this
      rw [Nat.sub_self]
      exact mem_hgDistLe_zero_self hvV
    | @head a b hstep hrest ih =>
      intro ia hla
      rcases hstep with ⟨hadj, ia', ib, hla', hlb, hlt⟩
      have heq : ia' = ia := hasPeelLevel_unique hla' hla
      have hb_in : b ∈ hgDistLe H v (i - ib) := ih ib hlb
      have hib_le : ib ≤ i := by
        obtain ⟨ib', hib', hlb'⟩ := exists_peelLevel_le_of_isDescendant hv hrest
        have := hasPeelLevel_unique hlb hlb'
        omega
      have hsucc_le : i - ib + 1 ≤ i - ia := by omega
      exact hgDistLe_mono H v hsucc_le (mem_hgDistLe_succ_of_adj hb_in hadj.symm)
  intro u huD
  obtain ⟨iu, _, hlu⟩ := exists_peelLevel_le_of_isDescendant hv (mem_descendantSet_iff.mp huD).2
  exact hgDistLe_mono H v (Nat.sub_le i iu) (hgen u (mem_descendantSet_iff.mp huD).2 iu hlu)

/-- **Remark 1 (`\label{rk:shell_ball}`, `main.tex:663–667`), part 2**:
if `v` has peeling level `i`, then `V(H_v) ⊆ B_H(v, i + 1)`. -/
theorem descendantHypergraph_verts_subset_ball {H : MultiHypergraph V E} {v : V} {i : ℕ}
    (hv : hasPeelLevel H ∅ v i) :
    (descendantHypergraph H v).verts ⊆ hgDistLe H v (i + 1) := by
  intro w hw
  obtain ⟨_, e, heE, hw_e⟩ := mem_descendantHypergraph_verts_iff.mp hw
  obtain ⟨heH, u, huD, hu_e⟩ := mem_descendantEdges_iff.mp heE
  have hu_ball : u ∈ hgDistLe H v i := descendantSet_subset_ball hv huD
  have hadj : H.Adj u w := (MultiHypergraph.adj_def H u w).mpr ⟨e, heH, hu_e, hw_e⟩
  exact mem_hgDistLe_succ_of_adj hu_ball hadj

end DescendantHypergraph

end Papers.arxiv_2203_15496
