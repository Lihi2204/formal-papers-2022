module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Lewandowski, Joanna Polcyn,
   Christian Reiher, "Two disjoint cycles in digraphs", arXiv:2205.10826,
   https://arxiv.org/abs/2205.10826, DOI: https://doi.org/10.1002/jgt.22972. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10826.ArcContraction

import Papers.arxiv_2205_10826.ExtremalConstructions

/-!
# Claims 3.7–3.9, Theorem 1.4, and Bermond–Thomassen at `k = 2`

This module completes the minimal-counterexample proof of Mikołaj Lewandowski, Joanna Polcyn, and
Christian Reiher, *Two disjoint cycles in digraphs* (`arXiv:2205.10826`), under standard Lean
axioms on canonical `Digraph` carriers:

1. **Claim 3.7 (Figures 3.4 & 3.5) and induced-cycle observation**:
   `exists_cycle_and_vertex_isTwoCycle`, `IsInducedCycle`, and
   `isInducedCycle_of_isMinimalCounterexample`.
2. **Claim 3.8 (Figure 3.6)**: `one_lt_s_of_isMinimalCounterexample` (`1 < s`).
3. **Claim 3.9**: `s_add_two_le_outDegreeSeqFin_two_mul` and
   `card_outDegree_eq_s_add_one_le`.
4. **Final contradiction and Theorem 1.4**:
   `not_exists_isMinimalCounterexample`, `forcesDisjointCycles_two_of_isLarge`,
   `forcesDisjointCycles_two_iff_isLarge`, and `forcesDisjointCycles_two_iff_isLarge_fintype`.
5. **Bermond–Thomassen `k = 2` corollaries and introductory boundary**:
   `forcesDisjointCycles_two_of_three_le`, `hasCyclePacking_two_of_three_le_minOutDegree`,
   `bermondThomassenConjectureAt_two`, `cyclePackingThreshold_two`, and the concrete counterexample
   witness `forcesDisjointCycles_two_introThreeThrees` for the motivating remark in Section 1.

## Main declarations

- `Papers.arxiv_2205_10826.exists_cycle_and_vertex_isTwoCycle`,
  `Papers.arxiv_2205_10826.IsInducedCycle`,
  `Papers.arxiv_2205_10826.isInducedCycle_of_isMinimalCounterexample`
- `Papers.arxiv_2205_10826.one_lt_s_of_isMinimalCounterexample`,
  `Papers.arxiv_2205_10826.s_add_two_le_outDegreeSeqFin_two_mul`,
  `Papers.arxiv_2205_10826.card_outDegree_eq_s_add_one_le`
- `Papers.arxiv_2205_10826.not_exists_isMinimalCounterexample`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_of_isLarge`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_iff_isLarge`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_iff_isLarge_fintype`
- `Papers.arxiv_2205_10826.forcesDisjointCycles_two_of_three_le`,
  `Papers.arxiv_2205_10826.hasCyclePacking_two_of_three_le_minOutDegree`,
  `Papers.arxiv_2205_10826.bermondThomassenConjectureAt_two`,
  `Papers.arxiv_2205_10826.cyclePackingThreshold_two`
- `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introThreeThrees`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introFive`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introFourThreesSix`,
  `Papers.arxiv_2205_10826.forcesDisjointCycles_two_introThreeThrees_witness`,
  `Papers.arxiv_2205_10826.not_forcesDisjointCycles_two_introFourThrees_witness`

## Source correspondence

- `main.tex` (`arXiv:2205.10826`):
  - Claim 3.7 & Figures 3.4–3.5 (`\label{fig:axb}`, lines 586–677):
    `exists_cycle_and_vertex_isTwoCycle`.
  - Induced-cycle observation (lines 679–680): `IsInducedCycle`,
    `isInducedCycle_of_isMinimalCounterexample`.
  - Claim 3.8 & Figure 3.6 (`\label{fig:Cx}`, lines 682–734):
    `one_lt_s_of_isMinimalCounterexample`.
  - Claim 3.9 (`\label{clm:final}`, lines 736–749):
    `s_add_two_le_outDegreeSeqFin_two_mul`, `card_outDegree_eq_s_add_one_le`.
  - Final contradiction (lines 751–764): `not_exists_isMinimalCounterexample`,
    `forcesDisjointCycles_two_of_isLarge`.
  - Theorem 1.4 (`\label{thm:main}`, lines 287–296): `forcesDisjointCycles_two_iff_isLarge`,
    `forcesDisjointCycles_two_iff_isLarge_fintype`.
  - Corollaries (lines 231, 298–300): `forcesDisjointCycles_two_of_three_le`,
    `hasCyclePacking_two_of_three_le_minOutDegree`, `bermondThomassenConjectureAt_two`,
    `cyclePackingThreshold_two`.
  - Introductory motivating example (lines 242–244):
    `forcesDisjointCycles_two_introThreeThrees`, `forcesDisjointCycles_two_introFive`,
    `forcesDisjointCycles_two_introFourThreesSix`,
    `forcesDisjointCycles_two_introThreeThrees_witness`,
    `not_forcesDisjointCycles_two_introFourThrees_witness`.

## Formalization Notes

See `README.md#formalization-notes` for the Section 1 motivating-example discrepancy at lines
242–244 (`forcesDisjointCycles_two_introThreeThrees` and
`forcesDisjointCycles_two_introThreeThrees_witness`).
-/

public section

open Finset Function

namespace Papers.arxiv_2205_10826

/-! ### Section 1: Claim 3.7 (Figures 3.4 & 3.5) and Induced-Cycle Observation -/

section Claim37

private lemma two_cycles_intersect_of_not_packing {V : Type*} {D : Digraph V}
    (hnot : ¬ D.HasCyclePacking 2) {a b c d : V}
    (hab : IsTwoCycle D a b) (hcd : IsTwoCycle D c d) :
    ¬ Disjoint ({a, b} : Set V) {c, d} := by
  intro hdisj
  have hdisj' : Disjoint hab.toCycle.verts hcd.toCycle.verts := by
    rw [hab.verts_toCycle, hcd.verts_toCycle]; exact hdisj
  exact hnot (hasCyclePacking_two_of_disjoint hdisj')

private lemma triangle_case_contradiction {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) {x y z : Fin n}
    (hxy_ne : x ≠ y) (hxz_ne : x ≠ z) (hyz_ne : y ≠ z)
    (hxy : IsTwoCycle D x y) (hyz : IsTwoCycle D y z) (hxz : IsTwoCycle D x z)
    (hy_deg : D.outDegree y ≠ s + 1) : False := by
  obtain ⟨a, ha_not, ha_deg, ha_dom⟩ := exists_dominatesSet_of_isTwoCycle hmin hxz
  have hay : a ≠ y := fun hEq ↦ hy_deg (hEq ▸ ha_deg)
  have hax : a ≠ x := fun hEq ↦ ha_not (by simp [hEq])
  have haz : a ≠ z := fun hEq ↦ ha_not (by simp [hEq])
  obtain ⟨c_in⟩ := exists_cycle_induce_inNeighborSet hmin a
  let c : D.Cycle := c_in.mapSubtypeVal
  have hndisj : ¬ Disjoint c.verts hxz.toCycle.verts := fun hdisj ↦
    hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj)
  obtain ⟨w, hwc, hwxz⟩ := Set.not_disjoint_iff.mp hndisj
  have hw_in : D.Adj w a := c_in.verts_mapSubtypeVal_subset hwc
  rw [hxz.verts_toCycle] at hwxz
  rcases hwxz with rfl | rfl
  · have hax_cyc : IsTwoCycle D a w :=
      isTwoCycle_iff.mpr ⟨hax, (dominatesSet_pair_iff.mp ha_dom).1, hw_in⟩
    have hdisj : Disjoint ({a, w} : Set (Fin n)) {y, z} := by
      simp [Set.disjoint_left, hay, haz, hxy_ne, hxz_ne]
    exact two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking hax_cyc hyz hdisj
  · have haz_cyc : IsTwoCycle D a w :=
      isTwoCycle_iff.mpr ⟨haz, (dominatesSet_pair_iff.mp ha_dom).2, hw_in⟩
    have hdisj : Disjoint ({a, w} : Set (Fin n)) {x, y} := by
      simp [Set.disjoint_left, hax, hay, hxz_ne.symm, hyz_ne.symm]
    exact two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking haz_cyc hxy hdisj

/-- **Claim 3.7**: Every minimal counterexample `D` contains a directed cycle `C` all of whose
vertices have outdegree `s + 1` and a vertex `x ∉ C.verts` forming a directed 2-cycle with every
vertex of `C`. -/
theorem exists_cycle_and_vertex_isTwoCycle {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) :
    ∃ (C : D.Cycle) (x : Fin n), x ∉ C.verts ∧
      (∀ v ∈ C.verts, D.outDegree v = s + 1) ∧
      (∀ v ∈ C.verts, IsTwoCycle D x v) := by
  classical
  by_cases hstar : ∃ x : Fin n, ∀ u v : Fin n, IsTwoCycle D u v → u = x ∨ v = x
  · obtain ⟨x, hx⟩ := hstar
    let A : Set (Fin n) := {z : Fin n | z ≠ x ∧ IsTwoCycle D x z}
    let B : Set (Fin n) := {z : Fin n | z ∈ A ∧ D.outDegree z = s + 1}
    have hAne : A.Nonempty := by
      obtain ⟨u, v, huv⟩ := exists_isTwoCycle_of_isMinimalCounterexample hmin
      rcases hx u v huv with rfl | rfl
      · exact ⟨v, huv.ne.symm, huv⟩
      · exact ⟨u, huv.ne, huv.symm⟩
    have hstep : ∀ a ∈ A, ∃ b ∈ B, D.Adj b a := by
      intro a ha
      have hax_cyc : IsTwoCycle D a x := ha.2.symm
      obtain ⟨b, hb_not, hb_deg, hb_dom⟩ := exists_dominatesSet_of_isTwoCycle hmin hax_cyc
      have hba : D.Adj b a := (dominatesSet_pair_iff.mp hb_dom).1
      have hbx : D.Adj b x := (dominatesSet_pair_iff.mp hb_dom).2
      have hbx_ne : b ≠ x := fun hEq ↦ hb_not (by simp [hEq])
      have hba_ne : b ≠ a := fun hEq ↦ hb_not (by simp [hEq])
      obtain ⟨c_in⟩ := exists_cycle_induce_inNeighborSet hmin b
      let c : D.Cycle := c_in.mapSubtypeVal
      have hndisj : ¬ Disjoint c.verts hax_cyc.toCycle.verts := fun hdisj ↦
        hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj)
      obtain ⟨w, hwc, hwax⟩ := Set.not_disjoint_iff.mp hndisj
      have hw_in : D.Adj w b := c_in.verts_mapSubtypeVal_subset hwc
      rw [hax_cyc.verts_toCycle] at hwax
      rcases hwax with rfl | rfl
      · have hab_cyc : IsTwoCycle D w b := isTwoCycle_iff.mpr ⟨hba_ne.symm, hw_in, hba⟩
        rcases hx w b hab_cyc with hEq | hEq
        · exact (ha.1 hEq).elim
        · exact (hbx_ne hEq).elim
      · have hxb_cyc : IsTwoCycle D w b := isTwoCycle_iff.mpr ⟨hbx_ne.symm, hw_in, hbx⟩
        exact ⟨b, ⟨⟨hbx_ne, hxb_cyc⟩, hb_deg⟩, hba⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨b₀, hb₀, _⟩ := hstep a₀ ha₀
    have : Nonempty B := ⟨⟨b₀, hb₀⟩⟩
    have hB_in : ∀ u : B, 0 < (D.induce B).inDegree u := fun u ↦ by
      obtain ⟨b, hbB, hbu⟩ := hstep u.1 u.2.1
      exact Digraph.inDegree_pos_iff.mpr ⟨⟨b, hbB⟩, Digraph.induce_adj.mpr hbu⟩
    obtain ⟨c'⟩ := Digraph.exists_cycle_of_forall_inDegree_pos hB_in
    let C : D.Cycle := c'.mapSubtypeVal
    refine ⟨C, x, ?_, ?_, ?_⟩
    · intro hxC
      have hxB : x ∈ B := c'.verts_mapSubtypeVal_subset hxC
      exact hxB.1.1 rfl
    · intro v hvC
      exact (c'.verts_mapSubtypeVal_subset hvC).2
    · intro v hvC
      exact (c'.verts_mapSubtypeVal_subset hvC).1.2
  · push Not at hstar
    obtain ⟨x, y, hxy⟩ := exists_isTwoCycle_of_isMinimalCounterexample hmin
    obtain ⟨u₁, v₁, hu₁v₁, hu₁x, hv₁x⟩ := hstar x
    have hnd1 := two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking hxy hu₁v₁
    obtain ⟨w₁, hw₁xy, hw₁uv⟩ := Set.not_disjoint_iff.mp hnd1
    have hw₁y : w₁ = y := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁xy hw₁uv
      rcases hw₁xy with rfl | rfl
      · rcases hw₁uv with rfl | rfl <;> [exact (hu₁x rfl).elim; exact (hv₁x rfl).elim]
      · rfl
    have hy_mem : y ∈ ({u₁, v₁} : Set (Fin n)) := hw₁y ▸ hw₁uv
    have hyz_ex : ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ IsTwoCycle D y z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
      rcases hy_mem with rfl | rfl
      · exact ⟨v₁, hv₁x, hu₁v₁.ne.symm, hu₁v₁⟩
      · exact ⟨u₁, hu₁x, hu₁v₁.ne, hu₁v₁.symm⟩
    obtain ⟨z, hzx, hzy, hyz⟩ := hyz_ex
    obtain ⟨u₂, v₂, hu₂v₂, hu₂y, hv₂y⟩ := hstar y
    have hnd2 := two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking hxy hu₂v₂
    have hnd3 := two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking hyz hu₂v₂
    obtain ⟨w₂, hw₂xy, hw₂uv⟩ := Set.not_disjoint_iff.mp hnd2
    obtain ⟨w₃, hw₃yz, hw₃uv⟩ := Set.not_disjoint_iff.mp hnd3
    have hw₂x : w₂ = x := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₂xy hw₂uv
      rcases hw₂xy with rfl | rfl
      · rfl
      · rcases hw₂uv with rfl | rfl <;> [exact (hu₂y rfl).elim; exact (hv₂y rfl).elim]
    have hw₃z : w₃ = z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₃yz hw₃uv
      rcases hw₃yz with rfl | rfl
      · rcases hw₃uv with rfl | rfl <;> [exact (hu₂y rfl).elim; exact (hv₂y rfl).elim]
      · rfl
    have hx_mem : x ∈ ({u₂, v₂} : Set (Fin n)) := hw₂x ▸ hw₂uv
    have hz_mem : z ∈ ({u₂, v₂} : Set (Fin n)) := hw₃z ▸ hw₃uv
    have hxz : IsTwoCycle D x z := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hz_mem
      rcases hx_mem with h2 | h2 <;> rcases hz_mem with h3 | h3
      · exact (hzx (h3.trans h2.symm)).elim
      · exact h2 ▸ h3 ▸ hu₂v₂
      · exact h2 ▸ h3 ▸ hu₂v₂.symm
      · exact (hzx (h3.trans h2.symm)).elim
    by_cases hdeg : D.outDegree y = s + 1 ∧ D.outDegree z = s + 1
    · refine ⟨hyz.toCycle, x, ?_, ?_, ?_⟩
      · rw [hyz.verts_toCycle]; simp [hxy.ne, hzx.symm]
      · intro v hv; rw [hyz.verts_toCycle] at hv
        rcases hv with rfl | rfl <;> [exact hdeg.1; exact hdeg.2]
      · intro v hv; rw [hyz.verts_toCycle] at hv
        rcases hv with rfl | rfl <;> [exact hxy; exact hxz]
    · exfalso
      rw [not_and_or] at hdeg
      rcases hdeg with hy_ne | hz_ne
      · exact triangle_case_contradiction hmin hxy.ne hzx.symm hzy.symm hxy hyz hxz hy_ne
      · exact triangle_case_contradiction hmin hzx.symm hxy.ne hzy hxz hyz.symm hxy hz_ne

/-- A directed cycle `C` in `D` is induced (chordless) if every vertex of `C` has a unique
outneighbour inside `C.verts`. -/
def IsInducedCycle {V : Type*} (D : Digraph V) (C : D.Cycle) : Prop :=
  ∀ u ∈ C.verts, ∃! w : V, w ∈ C.verts ∧ D.Adj u w

lemma isInducedCycle_def {V : Type*} (D : Digraph V) (C : D.Cycle) :
    IsInducedCycle D C = ∀ u ∈ C.verts, ∃! w : V, w ∈ C.verts ∧ D.Adj u w := by rfl

/-- Characterization of `IsInducedCycle`. -/
@[simp, grind =] theorem isInducedCycle_iff {V : Type*} {D : Digraph V} {C : D.Cycle} :
    IsInducedCycle D C ↔ ∀ u ∈ C.verts, ∃! w : V, w ∈ C.verts ∧ D.Adj u w := by rfl

/-- In an induced cycle `C`, every vertex of `C` has outdegree `1` in `D.induce C.verts`. -/
theorem IsInducedCycle.outDegree_induce_eq_one {V : Type*} {D : Digraph V}
    {C : D.Cycle} (hC : IsInducedCycle D C) [Fintype C.verts] (u : C.verts) :
    (D.induce C.verts).outDegree u = 1 := by
  obtain ⟨w, ⟨hwC, huw⟩, huniq⟩ := hC u.1 u.2
  have hset : (D.induce C.verts).outNeighborSet u = {⟨w, hwC⟩} := by
    ext v
    simp only [Digraph.mem_outNeighborSet_iff, Digraph.induce_adj, Set.mem_singleton_iff]
    exact ⟨fun huv ↦ Subtype.ext (huniq v.1 ⟨v.2, huv⟩), fun hEq ↦ hEq ▸ huw⟩
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

/-- **Induced-cycle observation**: in a minimal counterexample `D`, if a vertex `x ∉ C.verts`
forms a 2-cycle with every vertex of `C`, then `C` must be an induced cycle. -/
theorem isInducedCycle_of_isMinimalCounterexample {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) {C : D.Cycle} {x : Fin n}
    (hx : x ∉ C.verts) (htwo : ∀ v ∈ C.verts, IsTwoCycle D x v) :
    IsInducedCycle D C := by
  have hloop := isLoopless_of_isMinimalCounterexample hmin
  intro u hu
  obtain ⟨L, hL, rfl⟩ := C.exists_rep
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp ((Digraph.Cycle.mem_verts_mk _ hL u).mp hu)
  have hrot : (a ++ u :: b).rotate a.length = u :: (b ++ a) := by
    rw [List.rotate_append_length_eq, List.cons_append]
  have hL' : D.IsDirectedCycle (u :: (b ++ a)) := hrot ▸ hL.rotate a.length
  have hlen : 2 ≤ (u :: (b ++ a)).length := hL'.two_le_length_of_isLoopless hloop
  cases hba : b ++ a with
  | nil => simp [hba] at hlen
  | cons v tl =>
    have hL'' : D.IsDirectedCycle (u :: v :: tl) := hba ▸ hL'
    have hC_eq : Digraph.Cycle.mk (a ++ u :: b) hL = Digraph.Cycle.mk (u :: v :: tl) hL'' :=
      Digraph.Cycle.mk_eq_mk_iff.mpr ⟨a.length, by rw [hrot, hba]⟩
    have hvC : v ∈ (Digraph.Cycle.mk (u :: v :: tl) hL'').verts := by
      rw [Digraph.Cycle.mem_verts_mk]; simp
    have huv : D.Adj u v := (List.isChain_cons_cons.mp hL''.isChain).1
    refine ⟨v, ⟨hC_eq ▸ hvC, huv⟩, fun w ⟨hwC, huw⟩ ↦ ?_⟩
    rw [hC_eq, Digraph.Cycle.mem_verts_mk] at hwC
    by_cases hwv : w = v
    · exact hwv
    · exfalso
      have hwu : w ≠ u := (hloop.ne_of_adj huw).symm
      have hw_tl : w ∈ tl := by
        rcases List.mem_cons.mp hwC with h | h
        · exact (hwu h).elim
        · rcases List.mem_cons.mp h with h' | h'
          · exact (hwv h').elim
          · exact h'
      obtain ⟨p₁, p₂, htl⟩ := List.mem_iff_append.mp hw_tl
      have hL3 : D.IsDirectedCycle (u :: v :: (p₁ ++ w :: p₂)) := htl ▸ hL''
      have hnd_tail : (p₁ ++ w :: p₂).Nodup := hL3.nodup.of_cons.of_cons
      have hnd_M : (u :: w :: p₂).Nodup := by
        refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, (List.nodup_append.mp hnd_tail).2.1⟩
        exact (List.nodup_cons.mp hL3.nodup).1 (by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact (hwu rfl).elim
          · simp [List.mem_append, hmem'])
      have hch_tail : (p₁ ++ w :: p₂).IsChain D.Adj := hL3.isChain.tail.tail
      have hch_M : (u :: w :: p₂).IsChain D.Adj := by
        refine List.isChain_cons_cons.mpr ⟨huw, ?_⟩
        rw [List.isChain_append] at hch_tail
        exact hch_tail.2.1
      have hclose_M : D.Adj ((u :: w :: p₂).getLast (List.cons_ne_nil _ _))
          ((u :: w :: p₂).head (List.cons_ne_nil _ _)) := by
        have hgl1 : (u :: w :: p₂).getLast (List.cons_ne_nil _ _) =
            (w :: p₂).getLast (List.cons_ne_nil _ _) :=
          List.getLast_cons (List.cons_ne_nil _ _)
        have hgl2 : (u :: v :: (p₁ ++ w :: p₂)).getLast hL3.ne_nil =
            (w :: p₂).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_cons (List.cons_ne_nil _ _),
            List.getLast_cons (by simp),
            List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        have hclose3 := hL3.adj_getLast_head
        rw [List.head_cons] at hclose3 ⊢
        rw [hgl1, ← hgl2]
        exact hclose3
      let c' : D.Cycle := Digraph.Cycle.mk (u :: w :: p₂)
        (Digraph.isDirectedCycle_iff.mpr ⟨List.cons_ne_nil _ _, hnd_M, hch_M, hclose_M⟩)
      have hv_not_c' : v ∉ c'.verts := by
        dsimp only [c']
        rw [Digraph.Cycle.mem_verts_mk]
        intro hv_mem
        have hv_ne_u : v ≠ u := (hloop.ne_of_adj huv).symm
        rcases List.mem_cons.mp hv_mem with rfl | hv_mem'
        · exact hv_ne_u rfl
        · exact (List.nodup_cons.mp hL3.nodup.of_cons).1 (by simp [List.mem_append, hv_mem'])
      have hc'_sub : c'.verts ⊆ (Digraph.Cycle.mk (a ++ u :: b) hL).verts := by
        intro z hz
        dsimp only [c'] at hz
        rw [hC_eq, Digraph.Cycle.mem_verts_mk]
        rw [Digraph.Cycle.mem_verts_mk] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (htl ▸ List.mem_append_right p₁ hz'))
      have hv_orig : v ∈ (Digraph.Cycle.mk (a ++ u :: b) hL).verts := hC_eq ▸ hvC
      have hdisj : Disjoint c'.verts (htwo v hv_orig).toCycle.verts := by
        rw [(htwo v hv_orig).verts_toCycle, Set.disjoint_right]
        intro z hz
        rcases hz with rfl | rfl
        · exact fun hx' ↦ hx (hc'_sub hx')
        · exact hv_not_c'
      exact hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj)

end Claim37

/-! ### Section 2: Claim 3.8 (Figure 3.6, `1 < s`) -/

section Claim38

/-- **Claim 3.8**: Every minimal counterexample `(n, r, s, D)` satisfies `1 < s`. -/
theorem one_lt_s_of_isMinimalCounterexample {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) : 1 < s := by
  classical
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 ≤ s := hmin.isRSLarge.r_le_s.trans' (by omega)
  by_contra hs_le
  have hs_eq : s = 1 := by omega
  obtain ⟨C, x, hxC, hC_deg, hC_two⟩ := exists_cycle_and_vertex_isTwoCycle hmin
  by_cases hcover : ∀ y : Fin n, y = x ∨ y ∈ C.verts
  · have hloop := isLoopless_of_isMinimalCounterexample hmin
    have hx_adj : ∀ v : Fin n, D.Adj x v ↔ v ∈ C.verts := fun v ↦
      ⟨fun hxv ↦ (hcover v).resolve_left fun hEq ↦ hloop x (hEq ▸ hxv),
        fun hv ↦ (hC_two v hv).adj_left⟩
    have hx_deg : D.outDegree x = C.finset.card := by
      have hset : D.outNeighborSet x = (C.finset : Set (Fin n)) := by
        ext v; rw [Digraph.mem_outNeighborSet_iff, hx_adj v, Digraph.Cycle.coe_finset]
      rw [Digraph.outDegree_def, hset, Set.ncard_coe_finset]
    have hcard_eq : C.finset.card + 1 = n := by
      have huniv : insert x C.finset = Finset.univ := by
        ext v; simp only [Finset.mem_insert, Finset.mem_univ, iff_true,
          Digraph.Cycle.mem_finset_iff]
        exact hcover v
      have hcard_univ : (insert x C.finset).card = (Finset.univ : Finset (Fin n)).card :=
        congrArg Finset.card huniv
      rw [Finset.card_insert_of_notMem (by simpa [Digraph.Cycle.mem_finset_iff] using hxC),
        Finset.card_fin] at hcard_univ
      omega
    have hn3 : 3 ≤ n := by
      have hC2 := C.two_le_length_of_isLoopless hloop
      rw [← C.card_finset_eq_length] at hC2; omega
    have hlow2 : #{v : Fin n | D.outDegree v < 2} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; simp only [not_lt]
      rcases hcover v with rfl | hv
      · omega
      · have := hC_deg v hv; omega
    have hlow3_sub : n - 1 ≤ #{v : Fin n | D.outDegree v < 3} := by
      have hsub : C.finset ⊆ Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < 3) := by
        intro v hv
        rw [Digraph.Cycle.mem_finset_iff] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
        have := hC_deg v hv; omega
      have hle := Finset.card_le_card hsub
      omega
    have hlow3 : 3 ≤ #{v : Fin n | D.outDegree v < 3} := by
      by_cases hn3_eq : n = 3
      · have hall : Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < 3) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rcases hcover v with rfl | hv
          · omega
          · have := hC_deg v hv; omega
        rw [hall, Finset.card_fin]; omega
      · omega
    have hd2_ge : 2 ≤ outDegreeSeqFin D ⟨2, by omega⟩ := by
      rw [le_outDegreeSeqFin_iff, hlow2]; omega
    have hd2_lt : outDegreeSeqFin D ⟨2, by omega⟩ < 3 := by
      rw [outDegreeSeqFin_lt_iff]; dsimp only; omega
    have hd2_eq : outDegreeSeqFin D ⟨2 * s, by omega⟩ = s + 1 := by
      have hidx : (⟨2 * s, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by ext; simp [hs_eq]
      rw [hidx, hs_eq]; omega
    obtain ⟨j, hj, hjlo, hjd⟩ :=
      exists_ge_of_outDegreeSeqFin_two_mul_eq hmin (by omega) hd2_eq
    by_cases hjn : j = n
    · have hlt := outDegreeSeqFin_lt_n_of_isMinimalCounterexample hmin ⟨n - 1, by omega⟩
      have hidx : (⟨j - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx] at hjd; omega
    · have hlt3 : outDegreeSeqFin D ⟨j - 1, by omega⟩ < 3 := by
        rw [outDegreeSeqFin_lt_iff]; dsimp only; omega
      omega
  · push Not at hcover
    obtain ⟨y, hyx, hyC⟩ := hcover
    obtain ⟨c_in⟩ := exists_cycle_induce_inNeighborSet hmin y
    let c_y : D.Cycle := c_in.mapSubtypeVal
    have hndisj : ¬ Disjoint c_y.verts C.verts := fun hdisj ↦
      hmin.not_hasCyclePacking (hasCyclePacking_two_of_disjoint hdisj)
    obtain ⟨z, hzy, hzC⟩ := Set.not_disjoint_iff.mp hndisj
    have hzy_adj : D.Adj z y := c_in.verts_mapSubtypeVal_subset hzy
    have hzx_adj : D.Adj z x := (hC_two z hzC).adj_right
    obtain ⟨w, hwC, hzw_adj⟩ := C.exists_adj_of_mem_verts z hzC
    have hne_xy : x ≠ y := hyx.symm
    have hne_xw : x ≠ w := fun hEq ↦ hxC (hEq ▸ hwC)
    have hne_yw : y ≠ w := fun hEq ↦ hyC (hEq ▸ hwC)
    have hsub : ({x, y, w} : Finset (Fin n)) ⊆ (D.outNeighborSet z).toFinset := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Set.mem_toFinset, Digraph.mem_outNeighborSet_iff]
      rcases hu with rfl | rfl | rfl <;> assumption
    have hcard : ({x, y, w} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xw]),
        Finset.card_pair hne_yw]
    have hdeg3 : 3 ≤ D.outDegree z := by
      rw [Digraph.outDegree_def, Set.ncard_eq_toFinset_card']
      exact hcard ▸ Finset.card_le_card hsub
    have hz_deg := hC_deg z hzC
    omega

end Claim38

/-! ### Section 3: Claim 3.9 -/

section Claim39

/-- **Claim 3.9 (first part)**: in a minimal counterexample, if `2 * s + 1 ≤ n`, then
`s + 2 ≤ outDegreeSeqFin D ⟨2 * s, _⟩`. -/
theorem s_add_two_le_outDegreeSeqFin_two_mul {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) (hlen : 2 * s + 1 ≤ n) :
    s + 2 ≤ outDegreeSeqFin D ⟨2 * s, by omega⟩ := by
  have hr := r_eq_one_of_isMinimalCounterexample hmin
  have hs1 : 1 < s := one_lt_s_of_isMinimalCounterexample hmin
  have hsn : s + 2 ≤ n := s_add_two_le_n hmin
  by_contra hlt
  have hge : s + 1 ≤ outDegreeSeqFin D ⟨2 * s, by omega⟩ :=
    (s_add_one_le_outDegreeSeqFin hmin).trans
      (monotone_outDegreeSeqFin D (by simp [Fin.le_iff_val_le_val]; omega))
  have heq : outDegreeSeqFin D ⟨2 * s, by omega⟩ = s + 1 := by omega
  obtain ⟨j, hj, hjlo, hjd⟩ := exists_ge_of_outDegreeSeqFin_two_mul_eq hmin hlen heq
  obtain ⟨σ, hσ⟩ := (outDegreeSeqFin_eq_iff_exists_perm (monotone_outDegreeSeqFin D)).mp rfl
  obtain ⟨D', hnot', harc', hdeg'⟩ :=
    induce_tail_counterexample hmin.not_hasCyclePacking (k := s - 1) (by omega) σ hσ
  have hlarge' : IsRSLarge (outDegreeSeqFin D') 1 1 := by
    rw [isRSLarge_one_iff]
    have h0' : 2 ≤ outDegreeSeqFin D' ⟨0, by omega⟩ := by
      have h0 := hdeg' ⟨0, by omega⟩
      have hds := s_add_one_le_outDegreeSeqFin hmin
      have hidx : (⟨0 + (s - 1), by omega⟩ : Fin n) = ⟨s - 1, by omega⟩ := by ext; dsimp; omega
      rw [hidx] at h0; omega
    refine ⟨le_rfl, by omega, by omega, by omega, fun hlen' heq' ↦ ?_⟩
    have hj' := hdeg' ⟨j - s, by omega⟩
    have hidx : (⟨j - s + (s - 1), by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ := by ext; dsimp; omega
    rw [hidx] at hj'
    refine ⟨j - (s - 1), by omega, by omega, ?_⟩
    have hidx2 : (⟨j - (s - 1) - 1, by omega⟩ : Fin (n - (s - 1))) = ⟨j - s, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx2]; omega
  have hmin_le := hmin.minimality (isCounterexample_iff.mpr ⟨hlarge', hnot'⟩)
  omega

/-- **Claim 3.9 (second part)**: a minimal counterexample `D` has at most `s + 1` vertices of
outdegree `s + 1`. -/
theorem card_outDegree_eq_s_add_one_le {n r s : ℕ} {D : Digraph (Fin n)}
    (hmin : IsMinimalCounterexample n r s D) :
    #{v : Fin n | D.outDegree v = s + 1} ≤ s + 1 := by
  classical
  have hs1 : 1 < s := one_lt_s_of_isMinimalCounterexample hmin
  have hlow := card_outDegree_lt_s_add_one hmin
  by_cases hlen : 2 * s + 1 ≤ n
  · have hs2 : s + 2 ≤ outDegreeSeqFin D ⟨2 * s, by omega⟩ :=
      s_add_two_le_outDegreeSeqFin_two_mul hmin hlen
    have hlt2 : #{v : Fin n | D.outDegree v < s + 2} ≤ 2 * s :=
      le_outDegreeSeqFin_iff.mp hs2
    have hsub : Finset.univ.filter (fun v : Fin n ↦ D.outDegree v = s + 1) ⊆
        Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < s + 2) \
          Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < s + 1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsub2 : Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < s + 1) ⊆
        Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < s + 2) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub2, hlow] at hcard
    omega
  · have hsub : Finset.univ.filter (fun v : Fin n ↦ D.outDegree v = s + 1) ⊆
        (Finset.univ : Finset (Fin n)) \
          Finset.univ.filter (fun v : Fin n ↦ D.outDegree v < s + 1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
      Fintype.card_fin, hlow] at hcard
    omega

end Claim39

/-! ### Section 4: Final Contradiction and Theorem 1.4 -/

section MainTheorem

/-- **Final contradiction**: no minimal counterexample `(n, r, s, D)` exists. -/
theorem not_exists_isMinimalCounterexample :
    ¬ ∃ (n r s : ℕ) (D : Digraph (Fin n)), IsMinimalCounterexample n r s D := by
  classical
  rintro ⟨n, r, s, D, hmin⟩
  have hs1 : 1 < s := one_lt_s_of_isMinimalCounterexample hmin
  have hloop := isLoopless_of_isMinimalCounterexample hmin
  obtain ⟨C, x, hxC, hC_deg, hC_two⟩ := exists_cycle_and_vertex_isTwoCycle hmin
  let S : Set (Fin n) := C.vertsᶜ
  have hSne : Nonempty S := ⟨⟨x, hxC⟩⟩
  have hno_cyc : ¬ Nonempty (D.induce S).Cycle := fun ⟨c'⟩ ↦
    hmin.not_hasCyclePacking (hasCyclePacking_two_of_cycle_and_compl C c')
  have hsink : ∃ z : S, (D.induce S).outDegree z = 0 := by
    by_contra hpos
    push Not at hpos
    have hpos' : ∀ z : S, 0 < (D.induce S).outDegree z := fun z ↦ Nat.pos_of_ne_zero (hpos z)
    exact hno_cyc (Digraph.exists_cycle_of_forall_outDegree_pos_fintype hpos')
  obtain ⟨z', hz'_deg⟩ := hsink
  let z : Fin n := z'.1
  have hzC : z ∉ C.verts := z'.2
  have hz_sub : D.outNeighborSet z ⊆ C.verts := fun w hw ↦ by
    by_contra hwC
    have hadj : (D.induce S).Adj z' ⟨w, hwC⟩ := Digraph.induce_adj.mpr hw
    have hpos : 0 < (D.induce S).outDegree z' := Digraph.outDegree_pos_iff.mpr ⟨⟨w, hwC⟩, hadj⟩
    omega
  have hC_card_eq_s1 : #{v : Fin n | D.outDegree v = s + 1} ≤ s + 1 :=
    card_outDegree_eq_s_add_one_le hmin
  rcases outDegree_eq_one_or_s_add_one_le hmin z with hz1 | hzs1
  · have hC2 : 2 ≤ C.length := C.two_le_length_of_isLoopless hloop
    have hzx : z ≠ x := by
      intro hEq
      have hsubx : (C.finset : Set (Fin n)) ⊆ D.outNeighborSet x := fun v hv ↦ by
        rw [Digraph.Cycle.coe_finset] at hv
        exact (hC_two v hv).adj_left
      have hle : C.finset.card ≤ D.outDegree x := by
        rw [Digraph.outDegree_def, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsubx (Set.toFinite _)
      rw [C.card_finset_eq_length, ← hEq] at hle
      omega
    obtain ⟨a, hza⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < D.outDegree z)
    have haC : a ∈ C.verts := hz_sub hza
    have haz_not : ¬ D.Adj a z := by
      intro haz
      have hdiff : ∃ b ∈ C.verts, b ≠ a := by
        by_contra hno
        push Not at hno
        have hsub : C.finset ⊆ {a} := fun b hb ↦
          Finset.mem_singleton.mpr (hno b (Digraph.Cycle.mem_finset_iff.mp hb))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton, C.card_finset_eq_length] at hle
        omega
      obtain ⟨b, hbC, hba⟩ := hdiff
      have hza_cyc : IsTwoCycle D z a :=
        isTwoCycle_iff.mpr ⟨fun hEq ↦ hzC (hEq ▸ haC), hza, haz⟩
      have hxb_cyc : IsTwoCycle D x b := hC_two b hbC
      have hzb : z ≠ b := fun hEq ↦ hzC (hEq ▸ hbC)
      have hax : a ≠ x := fun hEq ↦ hxC (hEq ▸ haC)
      have hdisj : Disjoint ({z, a} : Set (Fin n)) {x, b} := by
        simp [Set.disjoint_left, hzx, hzb, hax, hba.symm]
      exact two_cycles_intersect_of_not_packing hmin.not_hasCyclePacking hza_cyc hxb_cyc hdisj
    obtain ⟨_, hW⟩ := card_dominatesSet_of_outDegree_eq_one hmin hza haz_not hz1
    let W : Set (Fin n) := {w : Fin n | w ≠ a ∧ D.outDegree w = s + 1 ∧ DominatesSet D w {z, a}}
    change s + 1 ≤ W.ncard at hW
    have hdisjW : Disjoint W {a} := Set.disjoint_singleton_right.mpr fun haW ↦ haW.1 rfl
    have hsubW : W ∪ {a} ⊆ ({v : Fin n | D.outDegree v = s + 1} : Set (Fin n)) := fun w hw ↦ by
      rcases hw with hwW | hwa
      · exact hwW.2.1
      · rw [Set.mem_singleton_iff.mp hwa]; exact hC_deg a haC
    have hncard_union : (W ∪ {a}).ncard = W.ncard + 1 := by
      rw [Set.ncard_union_eq hdisjW (Set.toFinite W) (Set.toFinite {a}), Set.ncard_singleton]
    have hle_fin : (W ∪ {a}).ncard ≤ #{v : Fin n | D.outDegree v = s + 1} := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun w hw ↦ ?_) (Set.toFinite _)
      simpa using hsubW hw
    omega
  · have hz_le_C : D.outDegree z ≤ C.length := by
      rw [Digraph.outDegree_def, ← C.ncard_verts_eq_length]
      exact Set.ncard_le_ncard hz_sub (Set.toFinite _)
    have hC_sub : C.finset ⊆ Finset.univ.filter (fun v : Fin n ↦ D.outDegree v = s + 1) := by
      intro v hv
      rw [Digraph.Cycle.mem_finset_iff] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hC_deg v hv⟩
    by_cases hz_eq : D.outDegree z = s + 1
    · have hz_not_mem : z ∉ C.finset := by simpa [Digraph.Cycle.mem_finset_iff] using hzC
      have hsub_ins : insert z C.finset ⊆
          Finset.univ.filter (fun v : Fin n ↦ D.outDegree v = s + 1) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvC
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_eq⟩
        · exact hC_sub hvC
      have hcard := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hz_not_mem, C.card_finset_eq_length] at hcard
      omega
    · have hcard := Finset.card_le_card hC_sub
      rw [C.card_finset_eq_length] at hcard
      omega

/-- **Theorem 1.4 (sufficiency direction)**: every `(r, s)`-large (in particular, large)
outdegree sequence `d : Fin n → ℕ` forces two vertex-disjoint directed cycles
(`ForcesDisjointCycles d 2`). -/
theorem forcesDisjointCycles_two_of_isLarge {n : ℕ} {d : Fin n → ℕ} (hlarge : IsLarge d) :
    ForcesDisjointCycles d 2 := by
  rw [forcesDisjointCycles_iff]
  intro D hseq
  by_contra hnot
  obtain ⟨r, s, hrs⟩ := isLarge_iff.mp hlarge
  exact not_exists_isMinimalCounterexample
    (exists_isMinimalCounterexample ⟨n, r, s, D, isCounterexample_iff.mpr ⟨hseq.symm ▸ hrs, hnot⟩⟩)

/-- **Theorem 1.4**: a nonempty nondecreasing sequence `d : Fin n → ℕ` forces
two vertex-disjoint directed cycles if and only if `d` is large. -/
theorem forcesDisjointCycles_two_iff_isLarge {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Monotone d) : ForcesDisjointCycles d 2 ↔ IsLarge d :=
  ⟨isLarge_of_forcesDisjointCycles_two hn hd, forcesDisjointCycles_two_of_isLarge⟩

/-- Finite-vertex-type (`Type u`) version of Theorem 1.4: for a nonempty nondecreasing sequence
`d : Fin n → ℕ`, every digraph `D : Digraph V` (`[Fintype V]`, `Fintype.card V = n`) with sorted
outdegree sequence `d` contains two vertex-disjoint directed cycles if and only if `d` is large. -/
theorem forcesDisjointCycles_two_iff_isLarge_fintype.{u} {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Monotone d) :
    (∀ {V : Type u} [Fintype V] (hV : Fintype.card V = n) (D : Digraph V),
      (fun i : Fin n ↦ D.sortedOutDegreeSeq (i.cast hV.symm)) = d → D.HasCyclePacking 2) ↔
      IsLarge d :=
  (forcesDisjointCycles_iff_fintype.{u} (d := d) (k := 2)).symm.trans
    (forcesDisjointCycles_two_iff_isLarge hn hd)

end MainTheorem

/-! ### Section 5: Bermond–Thomassen at `k = 2` and Section 1 Introductory Boundary -/

section Corollaries

/-- Every nonempty nondecreasing outdegree sequence `d : Fin n → ℕ` with `d₁ ≥ 3` forces two
vertex-disjoint directed cycles (`ForcesDisjointCycles d 2`). -/
theorem forcesDisjointCycles_two_of_three_le {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : Monotone d) (hd0 : 3 ≤ d ⟨0, hn⟩) : ForcesDisjointCycles d 2 :=
  forcesDisjointCycles_two_of_isLarge
    (isLarge_iff.mpr ⟨1, 1, isRSLarge_one_one_of_three_le hn hd hd0⟩)

/-- **Thomassen (1983) via Theorem 1.4**: every finite digraph `D : Digraph V` (permitting
self-loops) with minimum outdegree at least `3` contains two vertex-disjoint directed cycles. -/
theorem hasCyclePacking_two_of_three_le_minOutDegree {V : Type*} [Fintype V] (D : Digraph V)
    (hdeg : 3 ≤ D.minOutDegree) : D.HasCyclePacking 2 := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr hemp, Nat.sInf_empty] at hdeg
    omega
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Digraph (Fin (Fintype.card V)) := D.mapEquiv e
  let φ : D.Iso E := D.isoMapEquiv e
  have h0E : E.minOutDegree = E.sortedOutDegreeSeq ⟨0, by rw [Fintype.card_fin]; exact hn⟩ :=
    E.sortedOutDegreeSeq_zero_eq_minOutDegree.symm
  have hseq0 : 3 ≤ outDegreeSeqFin E ⟨0, hn⟩ := by
    rw [outDegreeSeqFin_apply]
    have hcast : (⟨0, hn⟩ : Fin (Fintype.card V)).cast (Fintype.card_fin _).symm =
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := rfl
    rw [hcast, ← h0E, φ.minOutDegree_eq]
    exact hdeg
  exact φ.hasCyclePacking_iff.mpr
    (forcesDisjointCycles_iff.mp
      (forcesDisjointCycles_two_of_three_le hn (monotone_outDegreeSeqFin E) hseq0) E rfl)

/-- **Bermond–Thomassen Conjecture at `k = 2`**: every finite loopless digraph with minimum
outdegree at least `3` contains two vertex-disjoint directed cycles. -/
theorem bermondThomassenConjectureAt_two.{u} : Digraph.BermondThomassenConjectureAt.{u} 2 := by
  rw [Digraph.bermondThomassenConjectureAt_iff_fin.{u}]
  intro n D _ hdeg
  exact hasCyclePacking_two_of_three_le_minOutDegree D hdeg

/-- Exact cycle-packing outdegree threshold at `k = 2`: `Digraph.cyclePackingThreshold 2 = 3`. -/
theorem cyclePackingThreshold_two : Digraph.cyclePackingThreshold 2 = 3 :=
  Digraph.bermondThomassenConjectureAt_iff_cyclePackingThreshold_eq.{0}.mp
    bermondThomassenConjectureAt_two.{0}

/-- Every sequence `d : Fin n → ℕ` (`n ≥ 5`) with `d₁ = 1`, `d₂ = 3`, and `d₅ ≥ 4` (in
particular, any nondecreasing sequence `(1, 3, 3, 3, 4, 4, …)`) forces two vertex-disjoint
directed cycles, witnessing the discrepancy in the informal motivating sentence at lines 242–244
of `main.tex`. -/
theorem forcesDisjointCycles_two_introThreeThrees {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd4 : 4 ≤ d ⟨4, by omega⟩) : ForcesDisjointCycles d 2 :=
  forcesDisjointCycles_two_of_isLarge
    (isLarge_iff.mpr ⟨1, 2, isRSLarge_introThreeThrees hn hd0 hd1 hd4⟩)

/-- Every sequence `d : Fin n → ℕ` (`n ≥ 5`) with `d₁ = 1`, `d₂ = 3`, and `d₅ ≥ 5` forces two
vertex-disjoint directed cycles. -/
theorem forcesDisjointCycles_two_introFive {n : ℕ} (hn : 5 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd4 : 5 ≤ d ⟨4, by omega⟩) : ForcesDisjointCycles d 2 :=
  forcesDisjointCycles_two_of_isLarge
    (isLarge_iff.mpr ⟨1, 2, isRSLarge_introFive hn hd0 hd1 hd4⟩)

/-- Every sequence `d : Fin n → ℕ` (`n ≥ 6`) with `d₁ = 1`, `d₂ = 3`, and `d₆ ≥ 6` forces two
vertex-disjoint directed cycles. -/
theorem forcesDisjointCycles_two_introFourThreesSix {n : ℕ} (hn : 6 ≤ n) {d : Fin n → ℕ}
    (hd0 : d ⟨0, by omega⟩ = 1) (hd1 : d ⟨1, by omega⟩ = 3)
    (hd5 : 6 ≤ d ⟨5, by omega⟩) : ForcesDisjointCycles d 2 :=
  forcesDisjointCycles_two_of_isLarge
    (isLarge_iff.mpr ⟨1, 2, isRSLarge_introFourThreesSix hn hd0 hd1 hd5⟩)

/-- Concrete non-vacuous counterexample witness to the motivating claim in Section 1 (`main.tex`
lines 242–244): the nondecreasing length-6 sequence `(1, 3, 3, 3, 4, 4)` forces two
vertex-disjoint directed cycles. -/
theorem forcesDisjointCycles_two_introThreeThrees_witness :
    let d : Fin 6 → ℕ := ![1, 3, 3, 3, 4, 4]
    Monotone d ∧ ForcesDisjointCycles d 2 := by
  intro d
  refine ⟨?_, forcesDisjointCycles_two_introThreeThrees (n := 6) (by omega) rfl rfl (by decide)⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [d]

/-- Concrete non-vacuous witness for the repaired boundary family (`main.tex` lines 242–244 and
Figure 3.2): the nondecreasing length-6 sequence `(1, 3, 3, 3, 3, 4)` does not force two
vertex-disjoint directed cycles. -/
theorem not_forcesDisjointCycles_two_introFourThrees_witness :
    let d : Fin 6 → ℕ := ![1, 3, 3, 3, 3, 4]
    Monotone d ∧ ¬ ForcesDisjointCycles d 2 := by
  intro d
  have hmono : Monotone d := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [d]
  refine ⟨hmono, not_forcesDisjointCycles_two_introFourThrees (n := 6) (by omega) hmono
    rfl rfl rfl rfl rfl fun j hj ↦ ?_⟩
  fin_cases j <;> simp_all [d]

end Corollaries

end Papers.arxiv_2205_10826
