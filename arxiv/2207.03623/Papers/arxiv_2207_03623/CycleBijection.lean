module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Euler dynamic H-trails in edge-colored graphs", arXiv:2207.03623,
   https://arxiv.org/abs/2207.03623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03623.AlternatingCycle

/-!
# Trail--Cycle Bijection and Disjoint Perfect Matchings

This module formalizes (under standard Lean axioms) the inverse construction from alternating
cycles in `L₂^H(G)` to closed dynamic `H`-trails in `G`, the cyclic and undirected bijection
theorems, and the disjoint perfect matching characterization of closed dynamic `H`-trail
partitions:

1. **Alternating cycle to closed dynamic `H`-trail (`cycleToDartSeq`, `cycleToTrail`)**:
   extracting valid cyclic dart sequences from alternating cycles in `L₂^H(G)` and characterizing
   Hamiltonian cycles via Euler dynamic `H`-trails (`cycleToTrail_isEuler_iff`).
2. **Bijection theorem (`closedDynamicHTrailEquivAlternatingCycle`,
   `alternatingCycleSubgraphEquiv`)**: round-trip identities up to cyclic rotation and equivalence
   between closed dynamic `H`-trails modulo rotation/reversal and alternating cycle subgraphs.
3. **Perfect matching characterization (`partition_of_perfectMatching_disjoint`,
   `perfectMatching_of_partition`, `exists_perfectMatching_disjoint_jointMatching_iff`)**:
   perfect matchings of `L₂^H(G) \ M_J` correspond to partitions of `E(G)` into closed dynamic
   `H`-trails.

## Source correspondence

Source: `main.tex` (`arXiv:2207.03623v1`), Section 3:
, , and .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03623

open Graph Set
open scoped Graph

variable {α β γ δ : Type*}

/-! ### From Alternating Cycles to Closed Dynamic `H`-Trails -/

section CycleToTrail

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Extract raw darts `(uᵢ.fst, wᵢ.fst, uᵢ.edge)` from even steps `2 * i` of `C`. -/
def cycleDartsOfMJ {v : L2Vert G} (C : (L2H G H c).Walk v v) : List (α × α × β) :=
  (List.range (C.length / 2)).map fun i ↦
    ((C.getVert (2 * i)).fst, (C.getVert (2 * i + 1)).fst, (C.getVert (2 * i)).edge)

@[simp] private theorem cycleDartsOfMJ_length {v : L2Vert G} (C : (L2H G H c).Walk v v) :
    (cycleDartsOfMJ C).length = C.length / 2 := by simp [cycleDartsOfMJ]

private theorem cycleDartsOfMJ_getElem {v : L2Vert G} (C : (L2H G H c).Walk v v) {i : ℕ}
    (hi : i < C.length / 2) : (cycleDartsOfMJ C)[i]'(by simp [hi]) =
      ((C.getVert (2 * i)).fst, (C.getVert (2 * i + 1)).fst, (C.getVert (2 * i)).edge) := by
  simp [cycleDartsOfMJ]

private theorem cycleDartsOfMJ_edge_eq_next {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) {i : ℕ} (hi : i < C.length / 2) :
    (C.getVert (2 * i)).edge = (C.getVert (2 * i + 1)).edge ∧
      G.IsLink (C.getVert (2 * i)).edge (C.getVert (2 * i)).fst (C.getVert (2 * i + 1)).fst := by
  obtain ⟨q, hq⟩ := hC.even_length; have h2i : 2 * i < C.length := by omega
  have hmem : C.edges[2 * i]'(by simpa using h2i) ∈ (jointMatching G H c).edgeSet :=
    (hC.startsWithMJ_iff_even_mem.mp h0 (2 * i) h2i).mp ⟨i, by omega⟩
  rw [C.getElem_edges (by simpa using h2i), jointMatching_mem_edgeSet_iff] at hmem
  exact ⟨hmem.2, (hmem.2 ▸ (C.getVert (2 * i + 1)).inc).eq_of_isLink_of_ne_left
    (C.getVert (2 * i)).inc.isLink_other hmem.1.symm ▸ (C.getVert (2 * i)).inc.isLink_other⟩

private theorem cycleDartsOfMJ_nodup {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) :
    ((cycleDartsOfMJ C).map (·.2.2)).Nodup := by
  rw [List.nodup_iff_injective_getElem]; intro a b hab
  have ha : a.1 < C.length / 2 := by simpa [cycleDartsOfMJ_length] using a.2
  have hb : b.1 < C.length / 2 := by simpa [cycleDartsOfMJ_length] using b.2
  obtain ⟨q, _⟩ := hC.even_length
  have h2a : 2 * a.1 ≤ C.length - 1 := by omega
  have h2b : 2 * b.1 ≤ C.length - 1 := by omega
  have h2b1 : 2 * b.1 + 1 ≤ C.length - 1 := by omega
  have hed : (C.getVert (2 * a.1)).edge = (C.getVert (2 * b.1)).edge := by
    simpa [cycleDartsOfMJ, List.getElem_map, ha, hb] using hab
  obtain ⟨heb_eq, hlink_b⟩ := cycleDartsOfMJ_edge_eq_next C hC h0 hb
  rcases (C.getVert (2 * a.1)).inc.eq_or_eq_of_isLink (hed ▸ hlink_b) with hfst | hsnd
  · have := hC.isCycle.getVert_injOn' h2a h2b (L2Vert.ext hfst hed); exact Fin.ext (by omega)
  · have := hC.isCycle.getVert_injOn' h2a h2b1 (L2Vert.ext hsnd (hed.trans heb_eq)); omega

private theorem cycleDartsOfMJ_step {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) {i : ℕ}
    (hi : i < C.length / 2) :
    DynamicStep G H c ((cycleDartsOfMJ C)[i]'(by simp [hi]))
      ((cycleDartsOfMJ C)[(i + 1) % (C.length / 2)]'(by
        simp [Nat.mod_lt _ (Nat.zero_lt_of_lt hi)])) := by
  have hj : (i + 1) % (C.length / 2) < C.length / 2 := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  rw [cycleDartsOfMJ_getElem C hi, cycleDartsOfMJ_getElem C hj]
  obtain ⟨q, hq⟩ := hC.even_length; have h2i1 : 2 * i + 1 < C.length := by omega
  have hvert : C.getVert (2 * i + 1 + 1) = C.getVert (2 * ((i + 1) % (C.length / 2))) := by
    by_cases hlt : i + 1 < C.length / 2
    · rw [Nat.mod_eq_of_lt hlt, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    · rw [show i + 1 = C.length / 2 by omega, Nat.mod_self, Nat.mul_zero,
        show 2 * i + 1 + 1 = C.length by omega, C.getVert_length, C.getVert_zero]
  have hadj := hvert ▸ C.adj_getVert_succ h2i1
  obtain ⟨hi_edge, hi_link⟩ := cycleDartsOfMJ_edge_eq_next C hC h0 hi
  obtain ⟨_, hj_link⟩ := cycleDartsOfMJ_edge_eq_next C hC h0 hj
  rw [l2H_adj] at hadj
  rcases hadj with ⟨hfst, _, hH⟩ | ⟨hfst, ⟨x, y, hxy1, hxy2⟩⟩
  · exact Or.inr ⟨hfst, fun _ _ ↦ by simpa [hi_edge] using hH⟩
  · rcases hi_link.eq_and_eq_or_eq_and_eq (hi_edge ▸ hxy1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxy2.eq_and_eq_or_eq_and_eq hj_link with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨h1, h2⟩, (hfst h2).elim, (hfst h1).elim, Or.inl ⟨h2, h1⟩]

/-- Validity of `cycleDartsOfMJ C` as a cyclic dart sequence when `C` starts in `M_J`. -/
theorem cycleDartsOfMJ_valid {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) :
    IsValidDartCycle G H c (cycleDartsOfMJ C) := by
  have h4 := hC.four_le_length
  refine ⟨by simp; omega, cycleDartsOfMJ_nodup C hC h0, fun d hd ↦ ?_, ?_, fun _ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd; rw [cycleDartsOfMJ_length] at hi
    rw [cycleDartsOfMJ_getElem C hi]; exact (cycleDartsOfMJ_edge_eq_next C hC h0 hi).2
  · rw [List.isChain_iff_getElem]; intro i hi; rw [cycleDartsOfMJ_length] at hi
    simpa [Nat.mod_eq_of_lt (by omega : i + 1 < C.length / 2)] using
      cycleDartsOfMJ_step C hC h0 (i := i) (by omega)
  · have hpos : 0 < C.length / 2 := by omega
    have hstep := cycleDartsOfMJ_step C hC h0 (i := C.length / 2 - 1) (Nat.sub_lt hpos zero_lt_one)
    have h1 : (cycleDartsOfMJ C).getLast (by simp; omega) =
        (cycleDartsOfMJ C)[C.length / 2 - 1]'(by simp; omega) := by simp [List.getLast_eq_getElem]
    have h2 : (cycleDartsOfMJ C).head (by simp; omega) =
        (cycleDartsOfMJ C)[(C.length / 2 - 1 + 1) % (C.length / 2)]'(by
          simp [Nat.mod_lt _ hpos]) := by
      simp [List.head_eq_getElem_zero, Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [h1, h2]; exact hstep

/-- Cyclic dart sequence in `G` from an alternating cycle in `L₂^H(G)` starting in `M_J`. -/
def cycleToDartSeqOfStartsWithMJ {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) : DynamicDartSeq G H c :=
  ⟨cycleDartsOfMJ C, cycleDartsOfMJ_valid C hC h0⟩

/-- Exact dart list of `cycleToDartSeqOfStartsWithMJ`. -/
@[simp] theorem cycleToDartSeqOfStartsWithMJ_darts {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) :
    (cycleToDartSeqOfStartsWithMJ C hC h0).darts = cycleDartsOfMJ C := rfl

/-- Cyclic dart sequence in `G` from any alternating cycle in `L₂^H(G)`. -/
noncomputable def cycleToDartSeq {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) : DynamicDartSeq G H c :=
  @dite _ (StartsWithMJ G H c C) (Classical.propDecidable _)
    (fun h0 ↦ cycleToDartSeqOfStartsWithMJ C hC h0)
    (fun h0 ↦ cycleToDartSeqOfStartsWithMJ
      (@SimpleGraph.Walk.rotate _ _ _ (Classical.decEq _) C C.snd (C.getVert_mem_support 1))
      ((@isAlternatingCycle_rotate _ _ _ _ G H c (Classical.decEq _) _ _ C
        (C.getVert_mem_support 1)).mpr hC)
      (@IsAlternatingCycle.startsWithMJ_rotate_snd _ _ _ _ G H c (Classical.decEq _) _ C hC h0))

/-- Unfolding of `cycleToDartSeq` when `C` starts with an edge in `jointMatching G H c`. -/
theorem cycleToDartSeq_of_startsWithMJ {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) :
    cycleToDartSeq C hC = cycleToDartSeqOfStartsWithMJ C hC h0 := by
  dsimp only [cycleToDartSeq]; split_ifs; rfl

/-- Unfolding of `cycleToDartSeq` when `C` does not start with an edge in `jointMatching G H c`. -/
theorem cycleToDartSeq_of_not_startsWithMJ [DecidableEq (L2Vert G)] {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) (h0 : ¬ StartsWithMJ G H c C) :
    cycleToDartSeq C hC = cycleToDartSeqOfStartsWithMJ
      (C.rotate C.snd (C.getVert_mem_support 1))
      ((isAlternatingCycle_rotate C (C.getVert_mem_support 1)).mpr hC)
      (hC.startsWithMJ_rotate_snd h0) := by
  dsimp only [cycleToDartSeq]; split_ifs; congr 1; exact walk_rotate_decEq_irrel _ _ _ _

/-- `cycleToDartSeq` is invariant under `Walk.copy`. -/
@[simp] theorem cycleToDartSeq_copy {v v' : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (hv : v = v') :
    cycleToDartSeq (C.copy hv hv) ((isAlternatingCycle_copy C hv).mpr hC) =
      cycleToDartSeq C hC := by subst hv; rfl

/-- Closed dynamic `H`-trail in `G` associated with an alternating cycle in `L₂^H(G)`. -/
noncomputable def cycleToTrail {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) : DynamicHWalk G H c := ofDartSeq (cycleToDartSeq C hC)

/-- `cycleToTrail C hC` is a dynamic `H`-trail. -/
theorem cycleToTrail_isTrail {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) : (cycleToTrail C hC).IsTrail := ofDartSeq_isTrail _

/-- `cycleToTrail C hC` is closed. -/
theorem cycleToTrail_isClosed {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) : (cycleToTrail C hC).IsClosed := ofDartSeq_isClosed _

/-- Darts of `cycleToTrail C hC` coincide with `(cycleToDartSeq C hC).darts`. -/
@[simp] theorem cycleToTrail_darts {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) :
    (cycleToTrail C hC).darts = (cycleToDartSeq C hC).darts := ofDartSeq_darts _

/-- Edges of `cycleToTrail C hC` coincide with `(cycleToDartSeq C hC).edges`. -/
@[simp] theorem cycleToTrail_edges {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) :
    (cycleToTrail C hC).edges = (cycleToDartSeq C hC).edges := ofDartSeq_edges _

private theorem mem_cycleToDartSeqOfStartsWithMJ_edges_iff {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C)
    (e : β) : e ∈ (cycleToDartSeqOfStartsWithMJ C hC h0).edges ↔ ∃ u ∈ C.support, u.edge = e := by
  rw [DynamicDartSeq.edges_def, cycleToDartSeqOfStartsWithMJ_darts, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [cycleDartsOfMJ_length] at hi; rw [cycleDartsOfMJ_getElem C hi]
    exact ⟨C.getVert (2 * i), C.getVert_mem_support _, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
    have h4 := hC.four_le_length; obtain ⟨q, hq⟩ := hC.even_length
    have hk' : ∃ k' < C.length, C.getVert k' = u := by
      rcases eq_or_lt_of_le hkl with rfl | hlt
      exacts [⟨0, by omega, C.getVert_zero.trans (C.getVert_length.symm.trans hk)⟩, ⟨k, hlt, hk⟩]
    obtain ⟨k', hk', rfl⟩ := hk'
    rcases Nat.even_or_odd' k' with ⟨i, rfl | rfl⟩
    · have hi : i < C.length / 2 := by omega
      exact ⟨(cycleDartsOfMJ C)[i]'(by simp [hi]), List.getElem_mem _,
        by rw [cycleDartsOfMJ_getElem C hi]⟩
    · have hi : i < C.length / 2 := by omega
      exact ⟨(cycleDartsOfMJ C)[i]'(by simp [hi]), List.getElem_mem _,
        by rw [cycleDartsOfMJ_getElem C hi]; exact (cycleDartsOfMJ_edge_eq_next C hC h0 hi).1⟩

/-- `e ∈ (cycleToTrail C hC).edges ↔ ∃ u ∈ C.support, u.edge = e`. -/
theorem mem_cycleToTrail_edges_iff {v : L2Vert G} (C : (L2H G H c).Walk v v)
    (hC : IsAlternatingCycle G H c C) (e : β) :
    e ∈ (cycleToTrail C hC).edges ↔ ∃ u ∈ C.support, u.edge = e := by
  classical
  rw [cycleToTrail_edges]; by_cases h0 : StartsWithMJ G H c C
  · rw [cycleToDartSeq_of_startsWithMJ C hC h0]
    exact mem_cycleToDartSeqOfStartsWithMJ_edges_iff C hC h0 e
  · rw [cycleToDartSeq_of_not_startsWithMJ C hC h0, mem_cycleToDartSeqOfStartsWithMJ_edges_iff]
    simp_rw [SimpleGraph.Walk.mem_support_rotate_iff]

/-- If `e ∈ (cycleToTrail C hC).edges`, then both endpoint copies of `e` lie in `C.support`. -/
theorem mem_support_of_edge_mem_cycleToTrail {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) {e : β}
    (he : e ∈ (cycleToTrail C hC).edges) (u : L2Vert G) (hu : u.edge = e) : u ∈ C.support := by
  classical
  rw [cycleToTrail_edges] at he
  suffices aux : ∀ {w : L2Vert G} (C' : (L2H G H c).Walk w w)
      (hC' : IsAlternatingCycle G H c C') (_ : StartsWithMJ G H c C'),
      e ∈ (cycleToDartSeqOfStartsWithMJ C' hC' ‹_›).edges → u ∈ C'.support by
    by_cases h0 : StartsWithMJ G H c C
    · rw [cycleToDartSeq_of_startsWithMJ C hC h0] at he; exact aux C hC h0 he
    · rw [cycleToDartSeq_of_not_startsWithMJ C hC h0] at he
      exact (SimpleGraph.Walk.mem_support_rotate_iff C C.snd (C.getVert_mem_support 1)).mp
        (aux _ ((isAlternatingCycle_rotate C (C.getVert_mem_support 1)).mpr hC)
          (hC.startsWithMJ_rotate_snd h0) he)
  intro w C' hC' h0' he'
  rw [DynamicDartSeq.edges_def, cycleToDartSeqOfStartsWithMJ_darts, List.mem_map] at he'
  obtain ⟨d, hd, hde⟩ := he'; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [cycleDartsOfMJ_length] at hi; rw [cycleDartsOfMJ_getElem C' hi] at hde
  obtain ⟨hedge, hlink⟩ := cycleDartsOfMJ_edge_eq_next C' hC' h0' hi
  have hed : u.edge = (C'.getVert (2 * i)).edge := hu.trans hde.symm
  rcases u.inc.eq_or_eq_of_isLink (hed ▸ hlink) with hfst | hsnd
  · rw [L2Vert.ext hfst hed]; exact C'.getVert_mem_support (2 * i)
  · rw [L2Vert.ext hsnd (hed.trans hedge)]; exact C'.getVert_mem_support (2 * i + 1)

/-- `C` is a Hamiltonian cycle iff `cycleToTrail C hC` is Euler. -/
theorem cycleToTrail_isEuler_iff [DecidableEq (L2Vert G)] {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) :
    C.IsHamiltonianCycle ↔ (cycleToTrail C hC).IsEuler := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support,
    DynamicHWalk.isEuler_def]
  refine ⟨fun hH ↦ ⟨cycleToTrail_isTrail C hC, fun e he ↦ ?_⟩, fun hE ↦ ⟨hC.isCycle, fun u ↦
      mem_support_of_edge_mem_cycleToTrail C hC (hE.2 u.edge u.edge_mem) u rfl⟩⟩
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact (mem_cycleToTrail_edges_iff C hC e).mpr ⟨⟨x, e, hxy.inc_left⟩, hH.2 _, rfl⟩

end CycleToTrail

/-! ### Round-Trips, Bijection Theorem, and Undirected Subgraph Corollary -/

section BijectionTheorem

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Round-trip `dartSeqToCycle` then `cycleToDartSeq` is the identity. -/
@[simp] theorem cycleToDartSeq_dartSeqToCycle [G.Loopless] (D : DynamicDartSeq G H c) :
    cycleToDartSeq (dartSeqToCycle D) (dartSeqToCycle_isAlternatingCycle D) = D := by
  ext1; rw [cycleToDartSeq_of_startsWithMJ _ _ (dartSeqToCycle_startsWithMJ D),
    cycleToDartSeqOfStartsWithMJ_darts]
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [cycleDartsOfMJ_length, dartSeqToCycle_length] at hi1; have hi : i < D.darts.length := by omega
  rw [cycleDartsOfMJ_getElem _ (by simpa [dartSeqToCycle_length] using hi),
    dartSeqToCycle_getVert_even D hi, dartSeqToCycle_getVert_odd D hi]

/-- Round-trip `trailToCycle` then `cycleToDartSeq` recovers `toDartSeq W htr hcl`. -/
@[simp] theorem cycleToDartSeq_trailToCycle [G.Loopless] (W : DynamicHWalk G H c)
    (htr : W.IsTrail) (hcl : W.IsClosed) :
    cycleToDartSeq (trailToCycle W htr hcl) (trailToCycle_isAlternatingCycle W htr hcl) =
      toDartSeq W htr hcl := by
  have aux : ∀ (A : (L2H G H c).Walk W.headL2Vert W.headL2Vert) (hA : IsAlternatingCycle G H c A),
      A = (dartSeqToCycle (toDartSeq W htr hcl)).copy
        (dartSeqHeadVert_toDartSeq W htr hcl) (dartSeqHeadVert_toDartSeq W htr hcl) →
      cycleToDartSeq A hA = toDartSeq W htr hcl := by
    rintro _ hA rfl; rw [cycleToDartSeq_copy]; exact cycleToDartSeq_dartSeqToCycle _
  exact aux _ _ (trailToCycle_eq_copy W htr hcl)

/-- Round-trip `trailToCycle` then `cycleToTrail` is the identity. -/
@[simp] theorem cycleToTrail_trailToCycle [G.Loopless] (W : DynamicHWalk G H c) (htr : W.IsTrail)
    (hcl : W.IsClosed) :
    cycleToTrail (trailToCycle W htr hcl) (trailToCycle_isAlternatingCycle W htr hcl) = W := by
  rw [cycleToTrail, cycleToDartSeq_trailToCycle, ofDartSeq_toDartSeq]

private theorem dartSeqToCycle_cycleToDartSeqOfStartsWithMJ [G.Loopless] {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) (h0 : StartsWithMJ G H c C) :
    ∃ hv : dartSeqHeadVert (cycleToDartSeqOfStartsWithMJ C hC h0) = v,
      (dartSeqToCycle (cycleToDartSeqOfStartsWithMJ C hC h0)).copy hv hv = C := by
  have h4 := hC.four_le_length
  have hv : dartSeqHeadVert (cycleToDartSeqOfStartsWithMJ C hC h0) = v := by
    apply L2Vert.ext <;> simp [dartSeqHeadVert_def, List.head_eq_getElem_zero,
      cycleDartsOfMJ_getElem C (by omega : 0 < C.length / 2)]
  refine ⟨hv, ?_⟩; obtain ⟨q, hq⟩ := hC.even_length
  have hlen : (dartSeqToCycle (cycleToDartSeqOfStartsWithMJ C hC h0)).length = C.length := by
    simp only [dartSeqToCycle_length, cycleToDartSeqOfStartsWithMJ_darts,
      cycleDartsOfMJ_length]; omega
  refine SimpleGraph.Walk.ext_getVert_le_length
      ((SimpleGraph.Walk.length_copy _ hv hv).trans hlen) fun k hk ↦ ?_
  rw [SimpleGraph.Walk.length_copy, hlen] at hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [SimpleGraph.Walk.getVert_copy]
    exact (congrArg (dartSeqToCycle (cycleToDartSeqOfStartsWithMJ C hC h0)).getVert
      hlen.symm).trans ((dartSeqToCycle _).getVert_length.trans (hv.trans C.getVert_length.symm))
  · rw [SimpleGraph.Walk.getVert_copy]; rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have hi : i < (cycleToDartSeqOfStartsWithMJ C hC h0).darts.length := by
        simp [cycleToDartSeqOfStartsWithMJ_darts]; omega
      rw [dartSeqToCycle_getVert_even _ hi]; simp [cycleDartsOfMJ_getElem C (by simpa using hi)]
    · have hi : i < (cycleToDartSeqOfStartsWithMJ C hC h0).darts.length := by
        simp [cycleToDartSeqOfStartsWithMJ_darts]; omega
      rw [dartSeqToCycle_getVert_odd _ hi]
      simp only [cycleToDartSeqOfStartsWithMJ_darts, cycleDartsOfMJ_getElem C (by simpa using hi)]
      exact L2Vert.ext rfl (cycleDartsOfMJ_edge_eq_next C hC h0 (by simpa using hi)).1

/-- Round-trip `cycleToDartSeq` then `dartSeqToCycle` yields a cyclic rotation of `C.darts`. -/
theorem dartSeqToCycle_cycleToDartSeq_isRotated [G.Loopless] {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) :
    (dartSeqToCycle (cycleToDartSeq C hC)).darts.IsRotated C.darts := by
  classical
  by_cases h0 : StartsWithMJ G H c C
  · rw [cycleToDartSeq_of_startsWithMJ C hC h0]
    obtain ⟨hv, heq⟩ := dartSeqToCycle_cycleToDartSeqOfStartsWithMJ C hC h0
    rw [(SimpleGraph.Walk.darts_copy _ hv hv).symm.trans (congrArg SimpleGraph.Walk.darts heq)]
  · rw [cycleToDartSeq_of_not_startsWithMJ C hC h0]
    obtain ⟨hv, heq⟩ := dartSeqToCycle_cycleToDartSeqOfStartsWithMJ
      (C.rotate C.snd (C.getVert_mem_support 1))
      ((isAlternatingCycle_rotate C (C.getVert_mem_support 1)).mpr hC)
      (hC.startsWithMJ_rotate_snd h0)
    rw [(SimpleGraph.Walk.darts_copy _ hv hv).symm.trans (congrArg SimpleGraph.Walk.darts heq)]
    exact C.rotate_darts C.snd (C.getVert_mem_support 1)

/-- `dartSeqToCycle` preserves cyclic rotation of dart lists. -/
theorem dartSeqToCycle_isRotated [G.Loopless] {D₁ D₂ : DynamicDartSeq G H c}
    (hrot : D₁.darts.IsRotated D₂.darts) :
    (dartSeqToCycle D₁).darts.IsRotated (dartSeqToCycle D₂).darts := by
  obtain ⟨n, hn⟩ := hrot
  have hrot_sup : (dartSeqToCycle D₂).support.dropLast =
      ((dartSeqToCycle D₁).support.dropLast).rotate (2 * n) := by
    rw [dartSeqToCycle_support, List.dropLast_concat, dartSeqToCycle_support, List.dropLast_concat]
    rw [← dartsToVerts_rotate D₁.darts D₁.valid.2.2.1 n fun d hd ↦ D₂.valid.2.2.1 d (hn ▸ hd)]
    simp_rw [hn]
  have hmap : (dartSeqToCycle D₂).darts.map SimpleGraph.Dart.toProd =
      ((dartSeqToCycle D₁).darts.rotate (2 * n)).map SimpleGraph.Dart.toProd := by
    rw [walk_map_dart_toProd_eq_zip_dropLast, hrot_sup, List.map_rotate,
      walk_map_dart_toProd_eq_zip_dropLast]
    change List.zipWith Prod.mk ((dartSeqToCycle D₁).support.dropLast.rotate (2 * n))
        (((dartSeqToCycle D₁).support.dropLast.rotate (2 * n)).rotate 1) =
      (List.zipWith Prod.mk (dartSeqToCycle D₁).support.dropLast
        ((dartSeqToCycle D₁).support.dropLast.rotate 1)).rotate (2 * n)
    rw [List.rotate_rotate, Nat.add_comm (2 * n) 1, ← List.rotate_rotate,
      ← List.zipWith_rotate_distrib Prod.mk _ _ (2 * n) (by simp)]
  exact ⟨2 * n, (List.map_injective_iff.mpr SimpleGraph.Dart.toProd_injective hmap).symm⟩

private theorem cycleToDartSeqOfStartsWithMJ_isRotated {v₁ v₂ : L2Vert G}
    {C₁ : (L2H G H c).Walk v₁ v₁} {C₂ : (L2H G H c).Walk v₂ v₂}
    (h₁ : IsAlternatingCycle G H c C₁) (h₂ : IsAlternatingCycle G H c C₂)
    (h0₁ : StartsWithMJ G H c C₁) (h0₂ : StartsWithMJ G H c C₂)
    (hrot : C₁.darts.IsRotated C₂.darts) : (cycleToDartSeqOfStartsWithMJ C₁ h₁ h0₁).darts.IsRotated
      (cycleToDartSeqOfStartsWithMJ C₂ h₂ h0₂).darts := by
  obtain ⟨n, hn⟩ := hrot
  have hpos : 0 < C₁.length := lt_of_lt_of_le (by omega) h₁.isCycle.three_le_length
  let k := n % C₁.length; have hk : k < C₁.length := Nat.mod_lt n hpos
  have hmod : C₁.darts.rotate k = C₂.darts := by
    simpa [k, SimpleGraph.Walk.length_darts] using (List.rotate_mod C₁.darts n).trans hn
  have hlen_eq : C₁.length = C₂.length := by simpa using congrArg List.length hmod
  have hed0 : C₂.edges[0]'(by simp [← hlen_eq, hpos]) = C₁.edges[k]'(by simpa using hk) := by
    have he : C₁.edges.rotate k = C₂.edges := by
      simp only [SimpleGraph.Walk.edges_eq_map_darts, ← hmod, List.map_rotate]
    have hg : (C₁.edges.rotate k)[0]'(by rw [he]; simp [← hlen_eq, hpos]) =
        C₂.edges[0]'(by simp [← hlen_eq, hpos]) := by simp_rw [he]
    rw [List.getElem_rotate] at hg
    simpa [SimpleGraph.Walk.length_edges, Nat.mod_eq_of_lt hk] using hg.symm
  have hk_even : Even k := (h₁.startsWithMJ_iff_even_mem.mp h0₁ k hk).mpr
    (hed0 ▸ (h₂.startsWithMJ_iff_even_mem.mp h0₂ 0 (by omega)).mp Even.zero)
  let m := k / 2; have hm_eq : 2 * m = k := by obtain ⟨t, _⟩ := hk_even; omega
  obtain ⟨q, _⟩ := h₁.even_length; have hq' : C₁.length = 2 * q := by omega
  have hdiv2 : C₁.length / 2 = q := by omega
  refine ⟨m, List.ext_getElem (by simp [cycleToDartSeqOfStartsWithMJ_darts, hlen_eq])
    fun i hi1 hi2 ↦ ?_⟩
  rw [List.getElem_rotate]
  simp only [cycleToDartSeqOfStartsWithMJ_darts, cycleDartsOfMJ_length] at hi1 hi2 ⊢
  have hi_mod : (i + m) % (C₁.length / 2) < C₁.length / 2 := Nat.mod_lt _ (by omega)
  rw [cycleDartsOfMJ_getElem C₂ hi2, cycleDartsOfMJ_getElem C₁ hi_mod]
  have hget_vert : ∀ j (hj : j < C₂.length), C₂.getVert j = C₁.getVert ((j + k) % C₁.length) :=
    fun j hj ↦ by
      have h1 := congrArg (fun d : (L2H G H c).Dart ↦ d.fst)
        (SimpleGraph.Walk.darts_getElem_eq_getVert (p := C₂) j (by simpa using hj))
      have h2 := congrArg (fun d : (L2H G H c).Dart ↦ d.fst)
        (SimpleGraph.Walk.darts_getElem_eq_getVert (p := C₁)
          ((j + k) % C₁.length) (by simpa using Nat.mod_lt (j + k) hpos))
      have hg : (C₁.darts.rotate k)[j]'(by rw [hmod]; simpa using hj) =
          C₂.darts[j]'(by simpa using hj) := by simp_rw [hmod]
      rw [List.getElem_rotate] at hg; simp only [SimpleGraph.Walk.length_darts] at hg
      exact h1.symm.trans
        ((congrArg (fun d : (L2H G H c).Dart ↦ d.fst) hg).symm.trans h2)
  have h_even : (2 * i + k) % C₁.length = 2 * ((i + m) % (C₁.length / 2)) := by
    rw [hdiv2]; conv_lhs => rw [hq', ← hm_eq, ← Nat.mul_add]; rw [Nat.mul_mod_mul_left]
  have h_odd : (2 * i + 1 + k) % C₁.length = 2 * ((i + m) % (C₁.length / 2)) + 1 := by
    rw [Nat.add_right_comm (2 * i) 1 k, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C₁.length),
      h_even, Nat.mod_eq_of_lt (by omega : 2 * ((i + m) % (C₁.length / 2)) + 1 < C₁.length)]
  have hv1 := hget_vert (2 * i) (by omega); have hv2 := hget_vert (2 * i + 1) (by omega)
  rw [h_even] at hv1; rw [h_odd] at hv2; simp [hv1, hv2]

/-- `cycleToDartSeq` preserves cyclic rotation of dart lists. -/
theorem cycleToDartSeq_isRotated {v₁ v₂ : L2Vert G}
    {C₁ : (L2H G H c).Walk v₁ v₁} {C₂ : (L2H G H c).Walk v₂ v₂}
    (h₁ : IsAlternatingCycle G H c C₁) (h₂ : IsAlternatingCycle G H c C₂)
    (hrot : C₁.darts.IsRotated C₂.darts) :
    (cycleToDartSeq C₁ h₁).darts.IsRotated (cycleToDartSeq C₂ h₂).darts := by
  classical
  by_cases h0₁ : StartsWithMJ G H c C₁ <;> by_cases h0₂ : StartsWithMJ G H c C₂
  · rw [cycleToDartSeq_of_startsWithMJ C₁ h₁ h0₁, cycleToDartSeq_of_startsWithMJ C₂ h₂ h0₂]
    exact cycleToDartSeqOfStartsWithMJ_isRotated h₁ h₂ h0₁ h0₂ hrot
  · rw [cycleToDartSeq_of_startsWithMJ C₁ h₁ h0₁, cycleToDartSeq_of_not_startsWithMJ C₂ h₂ h0₂]
    exact cycleToDartSeqOfStartsWithMJ_isRotated h₁ _ h0₁ _
      (hrot.trans (C₂.rotate_darts C₂.snd (C₂.getVert_mem_support 1)).symm)
  · rw [cycleToDartSeq_of_not_startsWithMJ C₁ h₁ h0₁, cycleToDartSeq_of_startsWithMJ C₂ h₂ h0₂]
    exact cycleToDartSeqOfStartsWithMJ_isRotated _ h₂ _ h0₂
      ((C₁.rotate_darts C₁.snd (C₁.getVert_mem_support 1)).trans hrot)
  · rw [cycleToDartSeq_of_not_startsWithMJ C₁ h₁ h0₁,
      cycleToDartSeq_of_not_startsWithMJ C₂ h₂ h0₂]
    exact cycleToDartSeqOfStartsWithMJ_isRotated _ _ _ _
      (((C₁.rotate_darts C₁.snd (C₁.getVert_mem_support 1)).trans hrot).trans
        (C₂.rotate_darts C₂.snd (C₂.getVert_mem_support 1)).symm)

/-- Tagged alternating cycle in `L₂^H(G)` with its base vertex. -/
abbrev AlternatingCycleObj (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Type _ :=
  (v : L2Vert G) × { C : (L2H G H c).Walk v v // IsAlternatingCycle G H c C }

/-- Cyclic rotation equivalence relation on tagged alternating cycles in `L₂^H(G)`. -/
noncomputable def alternatingCycleSetoid (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Setoid (AlternatingCycleObj G H c) where
  r p₁ p₂ := ∃ hv : p₂.1 ∈ p₁.2.1.support,
    @SimpleGraph.Walk.rotate (L2Vert G) (L2H G H c) p₁.1 (Classical.decEq _)
      p₁.2.1 p₂.1 hv = p₂.2.1
  iseqv := by
    have hiff : ∀ p₁ p₂ : AlternatingCycleObj G H c,
        (∃ hv : p₂.1 ∈ p₁.2.1.support,
          @SimpleGraph.Walk.rotate (L2Vert G) (L2H G H c) p₁.1 (Classical.decEq _)
            p₁.2.1 p₂.1 hv = p₂.2.1) ↔ p₁.2.1.darts.IsRotated p₂.2.1.darts := fun p₁ p₂ ↦
      @isCycle_exists_rotate_iff_darts_isRotated (L2Vert G) (L2H G H c) (Classical.decEq _)
        p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2.isCycle p₂.2.2.isCycle
    exact ⟨fun p ↦ (hiff p p).mpr (.refl _), fun h ↦ (hiff _ _).mpr ((hiff _ _).mp h).symm,
      fun h₁ h₂ ↦ (hiff _ _).mpr (((hiff _ _).mp h₁).trans ((hiff _ _).mp h₂))⟩

/-- Characterization of `alternatingCycleSetoid` in terms of `Walk.rotate`. -/
theorem alternatingCycleSetoid_r_iff [inst : DecidableEq (L2Vert G)]
    (p₁ p₂ : AlternatingCycleObj G H c) :
    (alternatingCycleSetoid G H c).r p₁ p₂ ↔
      ∃ hv : p₂.1 ∈ p₁.2.1.support, p₁.2.1.rotate p₂.1 hv = p₂.2.1 := by
  refine exists_congr fun hv ↦ ?_; rw [walk_rotate_decEq_irrel (Classical.decEq _) inst]

/-- Characterization of `alternatingCycleSetoid` in terms of cyclic rotation of dart lists. -/
theorem alternatingCycleSetoid_r_iff_isRotated (p₁ p₂ : AlternatingCycleObj G H c) :
    (alternatingCycleSetoid G H c).r p₁ p₂ ↔ p₁.2.1.darts.IsRotated p₂.2.1.darts := by
  classical
  rw [alternatingCycleSetoid_r_iff]
  exact isCycle_exists_rotate_iff_darts_isRotated p₁.2.2.isCycle p₂.2.2.isCycle

/-- Alternating cycles in `L₂^H(G)` modulo cyclic rotation. -/
abbrev AlternatingCycleClass (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Type _ :=
  Quotient (alternatingCycleSetoid G H c)

/-- Bijection between cyclic dart sequences and alternating cycles modulo cyclic rotation. -/
noncomputable def dartCycleEquivAlternatingCycle [G.Loopless] :
    DynamicDartCycleClass G H c ≃ AlternatingCycleClass G H c where
  toFun := Quotient.map
    (fun D ↦ ⟨dartSeqHeadVert D, ⟨dartSeqToCycle D, dartSeqToCycle_isAlternatingCycle D⟩⟩)
    fun _ _ h ↦ (alternatingCycleSetoid_r_iff_isRotated _ _).mpr (dartSeqToCycle_isRotated h)
  invFun := Quotient.map
    (fun p ↦ cycleToDartSeq p.2.1 p.2.2)
    fun _ _ h ↦ cycleToDartSeq_isRotated _ _ ((alternatingCycleSetoid_r_iff_isRotated _ _).mp h)
  left_inv q := Quotient.inductionOn q fun D ↦ Quotient.sound (by
    change (dynamicDartCycleSetoid G H c).r _ _; dsimp only
    rw [dynamicDartCycleSetoid_r, cycleToDartSeq_dartSeqToCycle])
  right_inv q := Quotient.inductionOn q fun p ↦ Quotient.sound (by
    change (alternatingCycleSetoid G H c).r _ _; dsimp only
    rw [alternatingCycleSetoid_r_iff_isRotated]
    exact dartSeqToCycle_cycleToDartSeq_isRotated p.2.1 p.2.2)

/-- Bijection between closed dynamic `H`-trails and alternating cycles modulo cyclic rotation. -/
noncomputable def closedDynamicHTrailEquivAlternatingCycle [G.Loopless] :
    ClosedDynamicHTrailClass G H c ≃ AlternatingCycleClass G H c :=
  (closedDynamicHTrailClassEquivDartCycle G H c).trans dartCycleEquivAlternatingCycle

/-- Action of `closedDynamicHTrailEquivAlternatingCycle` on quotient representatives. -/
@[simp] theorem closedDynamicHTrailEquivAlternatingCycle_mk [G.Loopless]
    (W : { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed }) :
    closedDynamicHTrailEquivAlternatingCycle ⟦W⟧ =
      ⟦⟨W.1.headL2Vert, ⟨trailToCycle W.1 W.2.1 W.2.2,
        trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2⟩⟩⟧ := by
  simp only [closedDynamicHTrailEquivAlternatingCycle, Equiv.trans_apply,
    closedDynamicHTrailClassEquivDartCycle_mk, dartCycleEquivAlternatingCycle]
  apply Quotient.sound; change (alternatingCycleSetoid G H c).r _ _
  rw [alternatingCycleSetoid_r_iff_isRotated, trailToCycle_darts]

/-- Action of `closedDynamicHTrailEquivAlternatingCycle.symm` on quotient representatives. -/
@[simp] theorem closedDynamicHTrailEquivAlternatingCycle_symm_mk [G.Loopless]
    (p : AlternatingCycleObj G H c) :
    closedDynamicHTrailEquivAlternatingCycle.symm ⟦p⟧ =
      ⟦⟨cycleToTrail p.2.1 p.2.2,
        cycleToTrail_isTrail p.2.1 p.2.2, cycleToTrail_isClosed p.2.1 p.2.2⟩⟧ := by
  rw [closedDynamicHTrailEquivAlternatingCycle, Equiv.symm_trans_apply]
  change (closedDynamicHTrailClassEquivDartCycle G H c).symm ⟦cycleToDartSeq p.2.1 p.2.2⟧ = _
  rw [closedDynamicHTrailClassEquivDartCycle_symm_mk]; rfl

private def revDartsList (l : List (α × α × β)) : List (α × α × β) :=
  (l.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse

/-- Equivalence relation on closed dynamic `H`-trails modulo cyclic rotation and reversal. -/
def closedDynamicHTrailUndirSetoid (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Setoid { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed } where
  r W₁ W₂ := W₁.1.darts.IsRotated W₂.1.darts ∨ W₁.1.darts.IsRotated W₂.1.reverse.darts
  iseqv := by
    have hrev : ∀ W : DynamicHWalk G H c, W.reverse.darts = revDartsList W.darts :=
      DynamicHWalk.darts_reverse
    have step : ∀ a b : List (α × α × β), (revDartsList a).IsRotated b →
        a.IsRotated (revDartsList b) := fun a b h ↦ by
      simpa [revDartsList, List.map_reverse, List.map_map, Function.comp_def] using
        (h.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse
    refine ⟨fun _ ↦ Or.inl (.refl _), fun {W₁ W₂} h ↦ h.elim (Or.inl ∘ List.IsRotated.symm)
      fun h ↦ by rw [hrev] at h ⊢; exact Or.inr (step W₂.1.darts W₁.1.darts h.symm), ?_⟩
    rintro W₁ W₂ W₃ (h12 | h12) (h23 | h23)
    exacts [Or.inl (h12.trans h23), Or.inr (h12.trans h23),
      by rw [hrev] at h12 ⊢; exact Or.inr (h12.trans (h23.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse),
      by rw [hrev] at h12 h23; exact Or.inl (h12.trans (by
        simpa [revDartsList, List.map_reverse, List.map_map, Function.comp_def] using
          (h23.map fun d ↦ (d.2.1, d.1, d.2.2)).reverse))]

/-- Closed dynamic `H`-trails modulo cyclic rotation and reversal. -/
abbrev ClosedDynamicHTrailUndirClass (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) :
    Type _ := Quotient (closedDynamicHTrailUndirSetoid G H c)

/-- Alternating cycle subgraphs of `L₂^H(G)`. -/
abbrev AlternatingCycleSubgraph (G : Graph α β) (H : Graph γ δ) (c : E(G) → V(H)) : Type _ :=
  { S : (L2H G H c).Subgraph //
    ∃ (v : L2Vert G) (C : (L2H G H c).Walk v v), IsAlternatingCycle G H c C ∧ C.toSubgraph = S }

private theorem walk_eq_of_toSubgraph_eq_of_snd_eq {V : Type*} {G : SimpleGraph V} {v : V}
    {A B : G.Walk v v} (hA : A.IsCycle) (hB : B.IsCycle) (hAB : A.toSubgraph = B.toSubgraph)
    (hsnd : A.snd = B.snd) : A = B := by
  have hget : ∀ k ≤ min A.length B.length, A.getVert k = B.getVert k := fun k hk ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · rw [show k = 0 by omega, A.getVert_zero, B.getVert_zero]
    · exact hsnd
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hm := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
      have hset : ({A.getVert m, A.getVert (m + 2)} : Set V) = {B.getVert m, B.getVert (m + 2)} :=
        (hA.neighborSet_toSubgraph_internal (by omega : m + 1 ≠ 0) (by omega)).symm.trans (by
          rw [hAB, hm1, hB.neighborSet_toSubgraph_internal (by omega : m + 1 ≠ 0) (by omega)]; simp)
      have hneA : A.getVert m ≠ A.getVert (m + 2) := by
        simpa using hA.getVert_sub_one_ne_getVert_add_one (i := m + 1) (by omega)
      have hmem : A.getVert (m + 2) ∈ ({B.getVert m, B.getVert (m + 2)} : Set V) := by
        rw [← hset]; exact Set.mem_insert_of_mem _ rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      exact hmem.resolve_left fun hbad ↦ hneA (hm.trans hbad.symm)
  have hlen : A.length = B.length := by
    rcases le_total A.length B.length with hle | hle
    · have h1 := hget A.length (le_min le_rfl hle); rw [A.getVert_length] at h1
      exact ((hB.getVert_endpoint_iff hle).mp h1.symm).resolve_left
        (by have := hA.three_le_length; omega)
    · have h1 := hget B.length (le_min hle le_rfl); rw [B.getVert_length] at h1
      exact (((hA.getVert_endpoint_iff hle).mp h1).resolve_left
        (by have := hB.three_le_length; omega)).symm
  exact SimpleGraph.Walk.ext_getVert_le_length hlen fun k hk ↦ hget k (le_min hk (hlen ▸ hk))

/-- Two cycles have equal subgraphs iff their dart lists agree up to rotation and reversal. -/
theorem isCycle_toSubgraph_eq_iff {V : Type*} {G : SimpleGraph V} {v₁ v₂ : V}
    {C₁ : G.Walk v₁ v₁} {C₂ : G.Walk v₂ v₂} (h₁ : C₁.IsCycle) (h₂ : C₂.IsCycle) :
    C₁.toSubgraph = C₂.toSubgraph ↔
      C₁.darts.IsRotated C₂.darts ∨ C₁.darts.IsRotated C₂.reverse.darts := by
  classical
  constructor
  · intro hsub
    have hv₂ : v₂ ∈ C₁.support := by
      rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hsub, SimpleGraph.Walk.mem_verts_toSubgraph]
      exact C₂.start_mem_support
    let C₁' := C₁.rotate v₂ hv₂; have h₁' : C₁'.IsCycle := h₁.rotate hv₂
    have hsub' : C₁'.toSubgraph = C₂.toSubgraph := by simpa [C₁'] using hsub
    have hsnd : C₂.snd ∈ C₁'.toSubgraph.neighborSet v₂ := hsub' ▸ C₂.toSubgraph_adj_snd h₂.not_nil
    rw [h₁'.neighborSet_toSubgraph_endpoint] at hsnd
    rcases (by simpa using hsnd : C₂.snd = C₁'.snd ∨ C₂.snd = C₁'.penultimate) with h_eq | h_eq
    · rw [← walk_eq_of_toSubgraph_eq_of_snd_eq h₁' h₂ hsub' h_eq.symm]
      exact Or.inl (C₁.rotate_darts v₂ hv₂).symm
    · have heq := walk_eq_of_toSubgraph_eq_of_snd_eq h₁'.reverse h₂ (by simpa using hsub')
        (by simpa [SimpleGraph.Walk.snd_reverse] using h_eq.symm)
      rw [← heq, SimpleGraph.Walk.reverse_reverse]; exact Or.inr (C₁.rotate_darts v₂ hv₂).symm
  · rintro (h | h)
    · obtain ⟨_, heq⟩ := (isCycle_exists_rotate_iff_darts_isRotated h₁ h₂).mpr h
      rw [← heq, SimpleGraph.Walk.toSubgraph_rotate]
    · obtain ⟨_, heq⟩ := (isCycle_exists_rotate_iff_darts_isRotated h₁ h₂.reverse).mpr h
      rw [← C₂.toSubgraph_reverse, ← heq, SimpleGraph.Walk.toSubgraph_rotate]

private theorem cycleToDartSeq_reverse_darts_eq {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C) :
    (cycleToDartSeq C.reverse ((isAlternatingCycle_reverse C).mpr hC)).darts =
      revDartsList (cycleToDartSeq C hC).darts := by
  classical
  have aux : ∀ {w : L2Vert G} (A : (L2H G H c).Walk w w) (hA : IsAlternatingCycle G H c A)
      (_ : StartsWithMJ G H c A), (cycleToDartSeq A.reverse ((isAlternatingCycle_reverse A).mpr
        hA)).darts = revDartsList (cycleToDartSeq A hA).darts := fun {w} A hA h0 ↦ by
    have hA_rev := (isAlternatingCycle_reverse A).mpr hA
    have hpos : 0 < A.length := lt_of_lt_of_le (by omega) hA.isCycle.three_le_length
    have hj : A.length - 1 < A.length := Nat.sub_lt hpos zero_lt_one
    obtain ⟨q, _⟩ := hA.even_length
    have hnot0 : ¬ StartsWithMJ G H c A.reverse := fun hrev0 ↦ by
      have h0m := (hA_rev.startsWithMJ_iff_even_mem.mp hrev0 0 (by simpa using hpos)).mp Even.zero
      have hre : A.reverse.edges[0]'(by simpa using hpos) =
          A.edges[A.length - 1]'(by simpa using hj) := by
        simp [SimpleGraph.Walk.edges_reverse, List.getElem_reverse]
      obtain ⟨r, _⟩ := (hA.startsWithMJ_iff_even_mem.mp h0 (A.length - 1) hj).mpr (hre ▸ h0m)
      omega
    rw [cycleToDartSeq_of_not_startsWithMJ A.reverse hA_rev hnot0,
      cycleToDartSeq_of_startsWithMJ A hA h0, cycleToDartSeqOfStartsWithMJ_darts,
      cycleToDartSeqOfStartsWithMJ_darts]
    let A' := A.reverse.rotate A.reverse.snd (A.reverse.getVert_mem_support 1)
    have hA' : A'.darts = A.reverse.darts.rotate 1 := isCycle_rotate_darts_eq hA.isCycle.reverse
      (lt_of_lt_of_le (by omega) hA.isCycle.reverse.three_le_length)
    have hlenA' : A'.length = A.length := by simp [A']
    refine List.ext_getElem (by simp [revDartsList]) fun i hi1 hi2 ↦ ?_
    rw [cycleDartsOfMJ_length, hlenA'] at hi1
    have hri : A.length / 2 - 1 - i < A.length / 2 := by omega
    rw [cycleDartsOfMJ_getElem A' (by rwa [hlenA'])]
    simp only [revDartsList, List.getElem_reverse, List.length_map, cycleDartsOfMJ_length,
      List.getElem_map, cycleDartsOfMJ_getElem A hri]
    have hde : A'.darts[2 * i]'(by simp [hA']; omega) =
        (A.darts[2 * (A.length / 2 - 1 - i)]'(by simp; omega)).symm := by
      have hm1 : (2 * i + 1) % A.length = 2 * i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [A', hA', List.getElem_rotate, SimpleGraph.Walk.darts_reverse, List.length_reverse,
        List.length_map, SimpleGraph.Walk.length_darts, hm1, List.getElem_reverse, List.getElem_map]
      congr 2; omega
    have h1 : A'.getVert (2 * i) = A.getVert (2 * (A.length / 2 - 1 - i) + 1) := by
      simpa [SimpleGraph.Walk.darts_getElem_eq_getVert] using
        congrArg (fun d : (L2H G H c).Dart ↦ d.fst) hde
    have h2 : A'.getVert (2 * i + 1) = A.getVert (2 * (A.length / 2 - 1 - i)) := by
      simpa [SimpleGraph.Walk.darts_getElem_eq_getVert] using
        congrArg (fun d : (L2H G H c).Dart ↦ d.snd) hde
    rw [h1, h2, ← (cycleDartsOfMJ_edge_eq_next A hA h0 hri).1]
  by_cases h0 : StartsWithMJ G H c C
  · exact aux C hC h0
  · have hC_rev := (isAlternatingCycle_reverse C).mpr hC
    have h0_rev : StartsWithMJ G H c C.reverse := by
      have hpos : 0 < C.length := lt_of_lt_of_le (by omega) hC.isCycle.three_le_length
      have hj : C.length - 1 < C.length := Nat.sub_lt hpos zero_lt_one
      obtain ⟨q, _⟩ := hC.even_length
      have := (hC.not_startsWithMJ_iff_odd_mem.mp h0 (C.length - 1) hj).mp ⟨q - 1, by omega⟩
      rw [startsWithMJ_iff_getElem_zero hC_rev.isCycle.ne_nil]
      rwa [show C.reverse.edges[0]'(by simpa using hpos) =
        C.edges[C.length - 1]'(by simpa using hj) by
          simp [SimpleGraph.Walk.edges_reverse, List.getElem_reverse]]
    have haux := aux C.reverse hC_rev h0_rev
    rw [show (cycleToDartSeq C.reverse.reverse ((isAlternatingCycle_reverse _).mpr hC_rev)).darts =
        (cycleToDartSeq C hC).darts by simp [SimpleGraph.Walk.reverse_reverse]] at haux
    simpa [revDartsList, List.map_reverse, List.map_map, Function.comp_def] using
      (congrArg revDartsList haux).symm

private theorem trailToCycle_reverse_darts_isRotated [G.Loopless] (W : DynamicHWalk G H c)
    (htr : W.IsTrail) (hcl : W.IsClosed) : (trailToCycle W htr hcl).reverse.darts.IsRotated
      (trailToCycle W.reverse ((DynamicHWalk.isTrail_reverse W).mpr htr)
        ((DynamicHWalk.isClosed_reverse W).mpr hcl)).darts := by
  have hc1 : (cycleToDartSeq (trailToCycle W htr hcl).reverse ((isAlternatingCycle_reverse _).mpr
      (trailToCycle_isAlternatingCycle W htr hcl))).darts = (toDartSeq W.reverse
        ((DynamicHWalk.isTrail_reverse W).mpr htr)
        ((DynamicHWalk.isClosed_reverse W).mpr hcl)).darts := by
    rw [cycleToDartSeq_reverse_darts_eq _ (trailToCycle_isAlternatingCycle W htr hcl)]
    rw [congrArg DynamicDartSeq.darts (cycleToDartSeq_trailToCycle W htr hcl)]
    simp [toDartSeq_darts, revDartsList, DynamicHWalk.darts_reverse]
  have hd2 := dartSeqToCycle_isRotated
    (show (cycleToDartSeq (trailToCycle W htr hcl).reverse ((isAlternatingCycle_reverse _).mpr
      (trailToCycle_isAlternatingCycle W htr hcl))).darts.IsRotated (toDartSeq W.reverse
        ((DynamicHWalk.isTrail_reverse W).mpr htr)
        ((DynamicHWalk.isClosed_reverse W).mpr hcl)).darts by rw [hc1])
  have hrc := dartSeqToCycle_cycleToDartSeq_isRotated (trailToCycle W htr hcl).reverse
    ((isAlternatingCycle_reverse _).mpr (trailToCycle_isAlternatingCycle W htr hcl))
  rw [trailToCycle_darts]; exact hrc.symm.trans hd2

/-- Helper establishing `left_inv` for `alternatingCycleSubgraphEquiv`. -/
theorem alternatingCycleSubgraphEquiv_left_inv [G.Loopless]
    (W : { W : DynamicHWalk G H c // W.IsTrail ∧ W.IsClosed }) {v : L2Vert G}
    (C : (L2H G H c).Walk v v) (hC : IsAlternatingCycle G H c C)
    (hsub : C.toSubgraph = (trailToCycle W.1 W.2.1 W.2.2).toSubgraph) :
    (closedDynamicHTrailUndirSetoid G H c).r
      ⟨cycleToTrail C hC, cycleToTrail_isTrail C hC, cycleToTrail_isClosed C hC⟩ W := by
  have hrot := (isCycle_toSubgraph_eq_iff hC.isCycle (trailToCycle_isCycle W.1 W.2.1 W.2.2)).mp hsub
  have ht : (cycleToDartSeq (trailToCycle W.1 W.2.1 W.2.2)
      (trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2)).darts = W.1.darts := by
    rw [← cycleToTrail_darts]; exact congrArg DynamicHWalk.darts (cycleToTrail_trailToCycle W.1 _ _)
  change (cycleToTrail C hC).darts.IsRotated W.1.darts ∨
    (cycleToTrail C hC).darts.IsRotated W.1.reverse.darts
  rcases hrot with h | h
  · rw [cycleToTrail_darts, ← ht]
    exact Or.inl (cycleToDartSeq_isRotated hC (trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2) h)
  · have hc := cycleToDartSeq_isRotated hC
      ((isAlternatingCycle_reverse _).mpr (trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2)) h
    rw [cycleToDartSeq_reverse_darts_eq _ (trailToCycle_isAlternatingCycle W.1 _ _), ht] at hc
    dsimp only [revDartsList] at hc
    rw [cycleToTrail_darts, DynamicHWalk.darts_reverse]; exact Or.inr hc

/-- Bijection between closed dynamic `H`-trails modulo cyclic rotation and reversal and
alternating cycle subgraphs in `L₂^H(G)`. -/
noncomputable def alternatingCycleSubgraphEquiv [G.Loopless] :
    ClosedDynamicHTrailUndirClass G H c ≃ AlternatingCycleSubgraph G H c where
  toFun := Quotient.lift
    (fun W ↦ ⟨(trailToCycle W.1 W.2.1 W.2.2).toSubgraph, ⟨W.1.headL2Vert,
      trailToCycle W.1 W.2.1 W.2.2, trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2, rfl⟩⟩)
    (fun W₁ W₂ h ↦ Subtype.ext (by
      dsimp only; rw [isCycle_toSubgraph_eq_iff (trailToCycle_isCycle W₁.1 W₁.2.1 W₁.2.2)
        (trailToCycle_isCycle W₂.1 W₂.2.1 W₂.2.2)]
      rcases h with h | h
      · rw [trailToCycle_darts, trailToCycle_darts]
        exact Or.inl (dartSeqToCycle_isRotated (by simpa [toDartSeq_darts] using h))
      · refine Or.inr ?_
        have hrot : (trailToCycle W₁.1 W₁.2.1 W₁.2.2).darts.IsRotated
            (trailToCycle W₂.1.reverse ((DynamicHWalk.isTrail_reverse W₂.1).mpr W₂.2.1)
              ((DynamicHWalk.isClosed_reverse W₂.1).mpr W₂.2.2)).darts := by
          rw [trailToCycle_darts, trailToCycle_darts]
          exact dartSeqToCycle_isRotated (by simpa [toDartSeq_darts] using h)
        exact hrot.trans (trailToCycle_reverse_darts_isRotated W₂.1 W₂.2.1 W₂.2.2).symm))
  invFun S := ⟦⟨cycleToTrail S.2.choose_spec.choose S.2.choose_spec.choose_spec.1,
    cycleToTrail_isTrail _ _, cycleToTrail_isClosed _ _⟩⟧
  left_inv q := Quotient.inductionOn q fun W ↦ Quotient.sound
    (alternatingCycleSubgraphEquiv_left_inv W _ _
      (⟨(trailToCycle W.1 W.2.1 W.2.2).toSubgraph, ⟨W.1.headL2Vert, trailToCycle W.1 W.2.1 W.2.2,
        trailToCycle_isAlternatingCycle W.1 W.2.1 W.2.2, rfl⟩⟩ :
        AlternatingCycleSubgraph G H c).2.choose_spec.choose_spec.2)
  right_inv S := Subtype.ext (by
    dsimp only; let C := S.2.choose_spec.choose; have hC := S.2.choose_spec.choose_spec.1
    have h2 : toDartSeq (cycleToTrail C hC) (cycleToTrail_isTrail C hC)
        (cycleToTrail_isClosed C hC) = cycleToDartSeq C hC := by
      dsimp only [cycleToTrail]; exact toDartSeq_ofDartSeq _
    have hrot : (trailToCycle (cycleToTrail C hC) (cycleToTrail_isTrail C hC)
        (cycleToTrail_isClosed C hC)).darts.IsRotated C.darts := by
      rw [trailToCycle_darts, h2]; exact dartSeqToCycle_cycleToDartSeq_isRotated C hC
    exact ((isCycle_toSubgraph_eq_iff (trailToCycle_isCycle _ _ _) hC.isCycle).mpr
      (Or.inl hrot)).trans S.2.choose_spec.choose_spec.2)

end BijectionTheorem

/-! ### Perfect Matchings of `L₂^H(G) \ M_J` and Closed Dynamic `H`-Trail Partitions -/

section MatchingPartitionTheorem

variable {G : Graph α β} {H : Graph γ δ} {c : E(G) → V(H)}

/-- Forward direction: a perfect matching `M` disjoint from `M_J` induces an edge partition of
`E(G)` into closed dynamic `H`-trails whose alternating cycles yield `M`. -/
theorem partition_of_perfectMatching_disjoint [Finite E(G)] [G.Loopless]
    {M : (L2H G H c).Subgraph} (hM : M.IsPerfectMatching)
    (hdisj : Disjoint M.edgeSet (jointMatching G H c).edgeSet) :
    ∃ (k : ℕ) (W : Fin k → { w : DynamicHWalk G H c // w.IsTrail ∧ w.IsClosed }),
      Pairwise (fun i j ↦ List.Disjoint (W i).1.edges (W j).1.edges) ∧
      (∀ e ∈ E(G), ∃ i, e ∈ (W i).1.edges) ∧ M.edgeSet = (⋃ i,
        { e ∈ (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet |
          e ∉ (jointMatching G H c).edgeSet }) ∧
      (∀ i e, e ∈ (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet →
        e ∉ (jointMatching G H c).edgeSet → e ∈ M.edgeSet) ∧
      (∀ e ∈ M.edgeSet, ∃! i, e ∈ (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet) := by
  classical
  obtain ⟨k, v, C, hcyc, heven, hdisj_supp, hcov_supp, hpar⟩ :=
    union_perfect_matchings (L2H G H c) hM (jointMatching_isPerfectMatching G H c) hdisj
  have hAlt : ∀ i : Fin k, IsAlternatingCycle G H c (C i) := fun i ↦ by
    rw [isAlternatingCycle_iff_edges_alternating]; refine ⟨hcyc i, fun j hj ↦ ?_⟩
    have hj' : (j + 1) % (C i).length < (C i).length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
    rw [(C i).getElem_edges (by simpa using hj), (C i).getElem_edges (by simpa using hj')]
    rcases Nat.even_or_odd j with hevj | hoddj
    · have h1 := Set.disjoint_left.mp hdisj ((hpar i j hj).1 hevj)
      have hodd : Odd ((j + 1) % (C i).length) := by
        by_cases hlt : j + 1 < (C i).length
        · rw [Nat.mod_eq_of_lt hlt]; exact hevj.add_one
        · obtain ⟨q, _⟩ := heven i; obtain ⟨t, _⟩ := hevj; exfalso; omega
      have h2 := (hpar i ((j + 1) % (C i).length) hj').2 hodd; tauto
    · have h1 := (hpar i j hj).2 hoddj
      have hev : Even ((j + 1) % (C i).length) := by
        by_cases hlt : j + 1 < (C i).length
        · rw [Nat.mod_eq_of_lt hlt]; exact hoddj.add_one
        · rw [show j + 1 = (C i).length by omega, Nat.mod_self]; exact Even.zero
      have h2 := Set.disjoint_left.mp hdisj ((hpar i ((j + 1) % (C i).length) hj').1 hev); tauto
  let W : Fin k → { w : DynamicHWalk G H c // w.IsTrail ∧ w.IsClosed } := fun i ↦
    ⟨cycleToTrail (C i) (hAlt i), cycleToTrail_isTrail _ _, cycleToTrail_isClosed _ _⟩
  have hsub_eq : ∀ i, (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet = (C i).edgeSet :=
    fun i ↦ by
      have h2 : toDartSeq (W i).1 (W i).2.1 (W i).2.2 = cycleToDartSeq (C i) (hAlt i) := by
        dsimp [W, cycleToTrail]; exact toDartSeq_ofDartSeq _
      have hrot : (trailToCycle (W i).1 (W i).2.1 (W i).2.2).darts.IsRotated (C i).darts := by
        rw [trailToCycle_darts, h2]; exact dartSeqToCycle_cycleToDartSeq_isRotated (C i) (hAlt i)
      ext e; simp only [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_eq_map_darts]
      exact (hrot.map _).mem_iff
  have hdisj_W : Pairwise fun i j ↦ List.Disjoint (W i).1.edges (W j).1.edges :=
    fun i j hij e hei hej ↦ by
      obtain ⟨u, hu, rfl⟩ := (mem_cycleToTrail_edges_iff (C i) (hAlt i) e).mp hei
      exact Set.disjoint_left.mp (hdisj_supp hij) hu
        (mem_support_of_edge_mem_cycleToTrail (C j) (hAlt j) hej u rfl)
  have hcov_E : ∀ e ∈ E(G), ∃ i, e ∈ (W i).1.edges := fun e he ↦ by
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    obtain ⟨i, hi⟩ := hcov_supp ⟨x, e, hxy.inc_left⟩
    exact ⟨i, (mem_cycleToTrail_edges_iff (C i) (hAlt i) e).mpr ⟨_, hi, rfl⟩⟩
  have hnonMJ : ∀ i e, e ∈ (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet →
      e ∉ (jointMatching G H c).edgeSet → e ∈ M.edgeSet := fun i e he hnot ↦ by
    rw [hsub_eq i, SimpleGraph.Walk.mem_edgeSet, List.mem_iff_getElem] at he
    obtain ⟨j, hj, rfl⟩ := he; have hj' : j < (C i).length := by simpa using hj
    rw [(C i).getElem_edges hj] at hnot ⊢
    exact (Nat.even_or_odd j).elim (hpar i j hj').1 fun h ↦ (hnot ((hpar i j hj').2 h)).elim
  have huniq : ∀ e ∈ M.edgeSet, ∃! i, e ∈ (trailToCycle (W i).1 (W i).2.1 (W i).2.2).edgeSet :=
    fun e he ↦ by
    induction e using Sym2.ind with | _ u w =>
    have hadj : M.Adj u w := he; obtain ⟨i, hi⟩ := hcov_supp u
    have he_Ci : s(u, w) ∈ (C i).edgeSet := by
      obtain ⟨j, hj, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
      have hj' : ∃ j' < (C i).length, (C i).getVert j' = u := hjl.eq_or_lt.elim (fun h ↦ ⟨0,
        lt_of_lt_of_le (by omega) (hcyc i).three_le_length,
        (C i).getVert_zero.trans ((C i).getVert_length.symm.trans (h ▸ hj))⟩) fun h ↦ ⟨j, h, hj⟩
      obtain ⟨j', hj', rfl⟩ := hj'
      obtain ⟨m, hm, hmM, hu_mem⟩ : ∃ m < (C i).length,
          s((C i).getVert m, (C i).getVert (m + 1)) ∈ M.edgeSet ∧
          (C i).getVert j' ∈ s((C i).getVert m, (C i).getVert (m + 1)) := by
        rcases Nat.even_or_odd j' with hevj | hoddj
        · exact ⟨j', hj', (hpar i j' hj').1 hevj, Sym2.mem_mk_left _ _⟩
        · obtain ⟨t, _⟩ := hoddj; have hm : j' - 1 < (C i).length := by omega
          exact ⟨j' - 1, hm, (hpar i (j' - 1) hm).1 ⟨t, by omega⟩,
            by rw [Nat.sub_add_cancel (by omega : 1 ≤ j')]; exact Sym2.mem_mk_right _ _⟩
      obtain ⟨w', hw'M, heqw'⟩ : ∃ w', M.Adj ((C i).getVert j') w' ∧
          s((C i).getVert j', w') = s((C i).getVert m, (C i).getVert (m + 1)) := by
        rcases Sym2.mem_iff.mp hu_mem with hfst | hsnd
        · rw [← hfst] at hmM; exact ⟨(C i).getVert (m + 1), hmM, by rw [← hfst]⟩
        · rw [← hsnd] at hmM; exact ⟨(C i).getVert m, hmM.symm, by rw [← hsnd, Sym2.eq_swap]⟩
      rw [← (hM.1 (hM.2 ((C i).getVert j'))).unique hw'M hadj, heqw',
        SimpleGraph.Walk.mem_edgeSet, List.mem_iff_getElem]
      exact ⟨m, by simpa using hm, (C i).getElem_edges (by simpa using hm)⟩
    refine ⟨i, by dsimp only; rw [hsub_eq i]; exact he_Ci, fun j hj ↦ ?_⟩
    dsimp only at hj; rw [hsub_eq j] at hj; by_contra hne
    exact Set.disjoint_left.mp (hdisj_supp hne)
      (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hj) hi
  refine ⟨k, W, hdisj_W, hcov_E, ?_, hnonMJ, huniq⟩
  ext e; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun he ↦ let ⟨i, hi, _⟩ := huniq e he; ⟨i, hi, Set.disjoint_left.mp hdisj he⟩,
    fun ⟨i, hi, hnot⟩ ↦ hnonMJ i e hi hnot⟩

/-- Backward direction: a finite partition of `E(G)` into closed dynamic `H`-trails induces a
perfect matching `M` of `L₂^H(G)` disjoint from `jointMatching G H c`. -/
theorem perfectMatching_of_partition [G.Loopless] (k : ℕ) (W : Fin k → DynamicHWalk G H c)
    (hW : ∀ i, (W i).IsTrail ∧ (W i).IsClosed)
    (hdisj : Pairwise fun i j ↦ List.Disjoint (W i).edges (W j).edges)
    (hcov : ∀ e ∈ E(G), ∃ i, e ∈ (W i).edges) : ∃ M : (L2H G H c).Subgraph,
      M.IsPerfectMatching ∧ Disjoint M.edgeSet (jointMatching G H c).edgeSet ∧
      ∀ u v : L2Vert G, M.Adj u v ↔ ∃ i, s(u, v) ∈ (trailToCycle (W i) (hW i).1 (hW i).2).edgeSet ∧
        s(u, v) ∉ (jointMatching G H c).edgeSet := by
  let C : ∀ i : Fin k, (L2H G H c).Walk (W i).headL2Vert (W i).headL2Vert := fun i ↦
    trailToCycle (W i) (hW i).1 (hW i).2
  let M : (L2H G H c).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ ∃ i, s(u, v) ∈ (C i).edgeSet ∧ s(u, v) ∉ (jointMatching G H c).edgeSet
      adj_sub := fun ⟨i, hi, _⟩ ↦ (C i).edges_subset_edgeSet hi
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨i, hi1, hi2⟩ ↦ ⟨i, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩ }
  refine ⟨M, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; intro u
    obtain ⟨i, hi⟩ := hcov u.edge u.edge_mem
    have hu_supp : u ∈ (C i).support := (trailToCycle_mem_support_iff (W i) _ _ u).mpr hi
    have hC_alt := trailToCycle_isAlternatingCycle (W i) (hW i).1 (hW i).2
    obtain ⟨w₁, w₂, hne, hpair⟩ := Set.ncard_eq_two.mp
      (hC_alt.isCycle.ncard_neighborSet_toSubgraph_eq_two hu_supp)
    have hw₁ : (C i).toSubgraph.Adj u w₁ := by
      rw [← SimpleGraph.Subgraph.mem_neighborSet, hpair]; exact Set.mem_insert _ _
    have hw₂ : (C i).toSubgraph.Adj u w₂ := by
      rw [← SimpleGraph.Subgraph.mem_neighborSet, hpair]; exact Set.mem_insert_of_mem _ rfl
    have halt := hC_alt.isAlternating hne hw₁ hw₂
    simp only [SimpleGraph.Subgraph.spanningCoe_adj, ← SimpleGraph.Subgraph.mem_edgeSet] at halt
    have huniq_w : ∀ w, M.Adj u w → w = w₁ ∨ w = w₂ := fun w ⟨j, hj1, _⟩ ↦ by
      have hed_j := (trailToCycle_mem_support_iff (W j) (hW j).1 (hW j).2 u).mp
        (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hj1)
      obtain rfl : i = j := by_contra fun hij ↦ hdisj hij hi hed_j
      have hw_nb : w ∈ (C i).toSubgraph.neighborSet u :=
        (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).mpr hj1
      rw [hpair] at hw_nb; simpa using hw_nb
    by_cases hm₁ : s(u, w₁) ∈ (jointMatching G H c).edgeSet
    · refine ⟨w₂, ⟨i, (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).mp hw₂, halt.mp hm₁⟩,
        fun w hw ↦ (huniq_w w hw).elim (fun h ↦ (hw.choose_spec.2 (h ▸ hm₁)).elim) id⟩
    · refine ⟨w₁, ⟨i, (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges).mp hw₁, hm₁⟩,
        fun w hw ↦ (huniq_w w hw).elim id fun h ↦
          (hw.choose_spec.2 (by rw [h]; tauto : s(u, w) ∈ (jointMatching G H c).edgeSet)).elim⟩
  · rw [Set.disjoint_left]; intro e he
    induction e using Sym2.ind with | _ u v => exact he.choose_spec.2

/-- A finite `L₂^H(G)` admits a perfect matching disjoint from `jointMatching G H c` iff `E(G)`
can be partitioned into closed dynamic `H`-trails. -/
theorem exists_perfectMatching_disjoint_jointMatching_iff [Finite E(G)] [G.Loopless] :
    (∃ M : (L2H G H c).Subgraph,
        M.IsPerfectMatching ∧ Disjoint M.edgeSet (jointMatching G H c).edgeSet) ↔
      ∃ (k : ℕ) (W : Fin k → DynamicHWalk G H c), (∀ i, (W i).IsTrail ∧ (W i).IsClosed) ∧
        Pairwise (fun i j ↦ List.Disjoint (W i).edges (W j).edges) ∧
        (∀ e ∈ E(G), ∃ i, e ∈ (W i).edges) :=
  ⟨fun ⟨_, hM, hdisj⟩ ↦ by
      obtain ⟨k, W, hd, hc, _, _, _⟩ := partition_of_perfectMatching_disjoint hM hdisj
      exact ⟨k, fun i ↦ (W i).1, fun i ↦ (W i).2, hd, hc⟩,
   fun ⟨k, W, hW, hd, hc⟩ ↦ by
      obtain ⟨M, hM, hdisj, _⟩ := perfectMatching_of_partition k W hW hd hc
      exact ⟨M, hM, hdisj⟩⟩

end MatchingPartitionTheorem

end Papers.arxiv_2207_03623
