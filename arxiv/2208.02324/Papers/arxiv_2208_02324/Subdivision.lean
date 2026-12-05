module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.SegmentCrossings

/-!
# Planarization Subdivision Graph and Per-Edge Decomposition

Constructs the planarization subdivision graph `subdivisionGraph` of a straight-line drawing
`ν : Fin N → ℂ` of `SimpleGraph.cycleGraph N` (placing vertices at cycle corners together with
all unique pairwise intersection points of distinct cycle edge segments) and develops the linear
order-embedding and subedge partition along each cycle edge segment.

## Main declarations

- Planarization vertices and subdivision graph:
  `subdivisionVertices`, `subdivisionVertices_def`, `mem_subdivisionVertices_iff`,
  `finite_subdivisionVertices`, `instFiniteSubdivisionVertices`,
  `mem_subdivisionVertices_of_vertex`,
  `IsStraightLineCycleDrawing.mem_subdivisionVertices_of_inter`,
  `IsStraightLineCycleDrawing.mem_subdivisionVertices_iff_exists_inter`,
  `IsStraightLineCycleDrawing.two_le_ncard_incident_edges`,
  `subdivisionGraph`, `subdivisionGraph_def`, `subdivisionGraph_adj_iff`.
- Per-edge vertices, subedges, and order-embedding parametrization:
  `edgeVertices`, `edgeVertices_def`, `mem_edgeVertices_iff`, `finite_edgeVertices`,
  `edgeSubedges`, `edgeSubedges_def`, `mem_edgeSubedges_iff`,
  `IsStraightLineCycleDrawing.exists_orderEmb_edge`, `mem_Icc_consecutive_of_orderEmb`,
  `exists_consecutive_of_adj_edge`, `IsStraightLineCycleDrawing.two_le_ncard_edgeVertices`,
  `IsStraightLineCycleDrawing.ncard_edgeSubedges_add_one`,
  `IsStraightLineCycleDrawing.disjoint_edgeSubedges`, `biUnion_edgeSubedges`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Footnote  (line 49): splitting cycle line-segments at corners and crossings into
  planarization vertices (`subdivisionVertices`, `edgeVertices`) and subedges
  (`subdivisionGraph`, `edgeSubedges`).
- Lines 77–82: `IsStraightLineCycleDrawing.ncard_edgeSubedges_add_one` (every segment with $k$
  planarization vertices splits into $k - 1$ subedges).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Planarization Vertices and Subdivision Graph -/

section SubdivisionDefs

/-- Vertices of the planarization subdivision graph of `cycleGraph N` under placement `ν`:
all placed cycle corners `Set.range ν` together with all unique pairwise intersection points of
distinct cycle edge segments. -/
noncomputable def subdivisionVertices (N : ℕ) (ν : Fin N → ℂ) : Set ℂ :=
  range ν ∪ {p : ℂ | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
    e₁ ≠ e₂ ∧ edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {p}}

/-- Definitional expansion of `subdivisionVertices`. -/
theorem subdivisionVertices_def (N : ℕ) (ν : Fin N → ℂ) :
    subdivisionVertices N ν =
      range ν ∪ {p : ℂ | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
        e₁ ≠ e₂ ∧ edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {p}} := by
  rfl

/-- Membership characterization for `subdivisionVertices`. -/
@[simp, grind =]
theorem mem_subdivisionVertices_iff {N : ℕ} {ν : Fin N → ℂ} {p : ℂ} :
    p ∈ subdivisionVertices N ν ↔
      p ∈ range ν ∨ ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
        e₁ ≠ e₂ ∧ edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {p} :=
  Iff.rfl

/-- The set of planarization vertices `subdivisionVertices N ν` is finite for every `N` and `ν`. -/
theorem finite_subdivisionVertices (N : ℕ) (ν : Fin N → ℂ) :
    (subdivisionVertices N ν).Finite := by
  refine (finite_range ν).union ?_
  have hsub : {p : ℂ | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
      e₁ ≠ e₂ ∧ edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {p}} ⊆
      ⋃ (e₁ : Sym2 (Fin N)) (e₂ : Sym2 (Fin N)),
        {p : ℂ | edgeSegment ν e₁ ∩ edgeSegment ν e₂ = {p}} := by
    rintro p ⟨e₁, -, e₂, -, -, hp⟩
    exact mem_iUnion₂.mpr ⟨e₁, e₂, hp⟩
  refine (finite_iUnion fun e₁ ↦ finite_iUnion fun e₂ ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun p hp q hq ↦
    singleton_eq_singleton_iff.mp (hp.symm.trans hq)

/-- Finiteness of the subtype `↥(subdivisionVertices N ν)`. -/
scoped instance instFiniteSubdivisionVertices (N : ℕ) (ν : Fin N → ℂ) :
    Finite ↥(subdivisionVertices N ν) :=
  (finite_subdivisionVertices N ν).to_subtype

/-- Every placed cycle corner `ν u` belongs to `subdivisionVertices N ν`. -/
theorem mem_subdivisionVertices_of_vertex {N : ℕ} (ν : Fin N → ℂ) (u : Fin N) :
    ν u ∈ subdivisionVertices N ν :=
  Or.inl ⟨u, rfl⟩

/-- In a straight-line cycle drawing, every intersection point of two distinct cycle edge segments
belongs to `subdivisionVertices N ν`. -/
theorem IsStraightLineCycleDrawing.mem_subdivisionVertices_of_inter {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e₁ e₂ : Sym2 (Fin N)}
    (he₁ : e₁ ∈ (cycleGraph N).edgeSet) (he₂ : e₂ ∈ (cycleGraph N).edgeSet) (hne : e₁ ≠ e₂)
    {p : ℂ} (hp : p ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂) :
    p ∈ subdivisionVertices N ν :=
  Or.inr ⟨e₁, he₁, e₂, he₂, hne,
    (hD.subsingleton_inter_edgeSegment he₁ he₂ hne).eq_singleton_of_mem hp⟩

/-- Every corner of a straight-line cycle drawing lies on exactly `2` cycle edge segments. -/
theorem IsStraightLineCycleDrawing.ncard_incident_edges_corner {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) (w : Fin N) :
    {e ∈ (cycleGraph N).edgeSet | ν w ∈ edgeSegment ν e}.ncard = 2 := by
  have hset : {e ∈ (cycleGraph N).edgeSet | ν w ∈ edgeSegment ν e} =
      (cycleGraph N).incidenceSet w := by
    ext e
    simp only [mem_ofPred_eq, incidenceSet]
    exact and_congr_right fun he ↦ hD.mem_edgeSegment_corner_iff he w
  rw [hset]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by have := hD.three_le; omega⟩
  have heqv : ((cycleGraph (m + 3)).incidenceSet w).ncard =
      ((cycleGraph (m + 3)).neighborSet w).ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_congr ((cycleGraph (m + 3)).incidenceSetEquivNeighborSet w)
  rw [heqv, ncard_neighborSet, cycleGraph_degree_three_le]

/-- In a straight-line cycle drawing, `p ∈ subdivisionVertices N ν` iff `p` lies on at least two
distinct cycle edge segments (since every corner is shared by its two incident cycle edges). -/
theorem IsStraightLineCycleDrawing.mem_subdivisionVertices_iff_exists_inter {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν) {p : ℂ} :
    p ∈ subdivisionVertices N ν ↔
      ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
        e₁ ≠ e₂ ∧ p ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂ := by
  constructor
  · rintro (⟨w, rfl⟩ | ⟨e₁, he₁, e₂, he₂, hne, heq⟩)
    · have hcard : 1 < {e ∈ (cycleGraph N).edgeSet | ν w ∈ edgeSegment ν e}.ncard := by
        rw [hD.ncard_incident_edges_corner w]
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hcard
      exact ⟨e₁, he₁.1, e₂, he₂.1, hne, he₁.2, he₂.2⟩
    · exact ⟨e₁, he₁, e₂, he₂, hne, heq ▸ mem_singleton p⟩
  · rintro ⟨e₁, he₁, e₂, he₂, hne, hp⟩
    exact hD.mem_subdivisionVertices_of_inter he₁ he₂ hne hp

/-- Every planarization vertex in a straight-line cycle drawing lies on at least `2` cycle edge
segments. -/
theorem IsStraightLineCycleDrawing.two_le_ncard_incident_edges {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {p : ℂ} (hp : p ∈ subdivisionVertices N ν) :
    2 ≤ {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard := by
  obtain ⟨e₁, he₁, e₂, he₂, hne, hp₁, hp₂⟩ :=
    hD.mem_subdivisionVertices_iff_exists_inter.mp hp
  have hsub : ({e₁, e₂} : Set (Sym2 (Fin N))) ⊆
      {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e} := by
    rintro e (rfl | rfl)
    · exact ⟨he₁, hp₁⟩
    · exact ⟨he₂, hp₂⟩
  simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Planarization subdivision graph of `cycleGraph N` under placement `ν` on vertex subtype
`↥(subdivisionVertices N ν)`: two distinct subdivision vertices `p, q` are adjacent when both lie on
a common cycle edge segment and `openSegment ℝ p.1 q.1` avoids `subdivisionVertices N ν`. -/
noncomputable def subdivisionGraph (N : ℕ) (ν : Fin N → ℂ) :
    SimpleGraph ↥(subdivisionVertices N ν) where
  Adj p q := p ≠ q ∧ ∃ e ∈ (cycleGraph N).edgeSet,
    p.1 ∈ edgeSegment ν e ∧ q.1 ∈ edgeSegment ν e ∧
      Disjoint (openSegment ℝ p.1 q.1) (subdivisionVertices N ν)
  symm := ⟨fun _ _ ⟨hne, e, he, hp, hq, hdisj⟩ ↦
    ⟨hne.symm, e, he, hq, hp, by rwa [openSegment_symm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `subdivisionGraph`. -/
theorem subdivisionGraph_def (N : ℕ) (ν : Fin N → ℂ) :
    subdivisionGraph N ν =
      { Adj := fun p q ↦ p ≠ q ∧ ∃ e ∈ (cycleGraph N).edgeSet,
          p.1 ∈ edgeSegment ν e ∧ q.1 ∈ edgeSegment ν e ∧
            Disjoint (openSegment ℝ p.1 q.1) (subdivisionVertices N ν)
        symm := ⟨fun _ _ ⟨hne, e, he, hp, hq, hdisj⟩ ↦
          ⟨hne.symm, e, he, hq, hp, by rwa [openSegment_symm]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Logical characterization of adjacency in `subdivisionGraph`. -/
@[simp, grind =]
theorem subdivisionGraph_adj_iff {N : ℕ} {ν : Fin N → ℂ}
    {p q : ↥(subdivisionVertices N ν)} :
    (subdivisionGraph N ν).Adj p q ↔
      p ≠ q ∧ ∃ e ∈ (cycleGraph N).edgeSet,
        p.1 ∈ edgeSegment ν e ∧ q.1 ∈ edgeSegment ν e ∧
          Disjoint (openSegment ℝ p.1 q.1) (subdivisionVertices N ν) :=
  Iff.rfl

end SubdivisionDefs

/-! ### 2. Per-Edge Order Embedding and Subedge Partition -/

section EdgeDecomposition

/-- Planarization vertices lying on the straight-line segment of a pair `e : Sym2 (Fin N)`. -/
noncomputable def edgeVertices (N : ℕ) (ν : Fin N → ℂ) (e : Sym2 (Fin N)) : Set ℂ :=
  subdivisionVertices N ν ∩ edgeSegment ν e

/-- Definitional expansion of `edgeVertices`. -/
theorem edgeVertices_def (N : ℕ) (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    edgeVertices N ν e = subdivisionVertices N ν ∩ edgeSegment ν e := by
  rfl

/-- Membership characterization for `edgeVertices`. -/
@[simp, grind =]
theorem mem_edgeVertices_iff {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)} {p : ℂ} :
    p ∈ edgeVertices N ν e ↔ p ∈ subdivisionVertices N ν ∧ p ∈ edgeSegment ν e :=
  Iff.rfl

/-- Finiteness of `edgeVertices N ν e`. -/
theorem finite_edgeVertices (N : ℕ) (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    (edgeVertices N ν e).Finite :=
  (finite_subdivisionVertices N ν).inter_of_left _

/-- Edges of `subdivisionGraph N ν` whose endpoints both lie on `edgeSegment ν e`. -/
noncomputable def edgeSubedges (N : ℕ) (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    Set (Sym2 ↥(subdivisionVertices N ν)) :=
  {f ∈ (subdivisionGraph N ν).edgeSet | ∀ p ∈ f, (p : ℂ) ∈ edgeSegment ν e}

/-- Definitional expansion of `edgeSubedges`. -/
theorem edgeSubedges_def (N : ℕ) (ν : Fin N → ℂ) (e : Sym2 (Fin N)) :
    edgeSubedges N ν e =
      {f ∈ (subdivisionGraph N ν).edgeSet | ∀ p ∈ f, (p : ℂ) ∈ edgeSegment ν e} := by
  rfl

/-- Membership characterization for `edgeSubedges`. -/
@[simp, grind =]
theorem mem_edgeSubedges_iff {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    {f : Sym2 ↥(subdivisionVertices N ν)} :
    f ∈ edgeSubedges N ν e ↔
      f ∈ (subdivisionGraph N ν).edgeSet ∧ ∀ p ∈ f, (p : ℂ) ∈ edgeSegment ν e :=
  Iff.rfl

/-- Along any cycle edge `u ~ v` in a straight-line cycle drawing, the planarization vertices on
`edgeSegment ν s(u, v)` are parametrized by an order embedding `τ : Fin (k + 1) ↪o ℝ` into
`[0, 1]` whose consecutive open subsegments are disjoint from `subdivisionVertices N ν`. -/
theorem IsStraightLineCycleDrawing.exists_orderEmb_edge {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {u v : Fin N} (hadj : (cycleGraph N).Adj u v) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (τ : Fin (k + 1) ↪o ℝ),
      τ 0 = 0 ∧ τ (Fin.last k) = 1 ∧
      range (fun j ↦ AffineMap.lineMap (ν u) (ν v) (τ j)) = edgeVertices N ν s(u, v) ∧
      ∀ i : Fin k,
        Disjoint (openSegment ℝ
          (AffineMap.lineMap (ν u) (ν v) (τ i.castSucc))
          (AffineMap.lineMap (ν u) (ν v) (τ i.succ))) (subdivisionVertices N ν) := by
  classical
  let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
  have hne_uv : ν u ≠ ν v := hD.injective_vertex.ne hadj.ne
  have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ hne_uv
  let T : Set ℝ := Icc (0 : ℝ) 1 ∩ φ ⁻¹' subdivisionVertices N ν
  have hT_fin : T.Finite :=
    ((finite_subdivisionVertices N ν).preimage hφ_inj.injOn).inter_of_right _
  have h0_mem : (0 : ℝ) ∈ T :=
    ⟨left_mem_Icc.mpr zero_le_one, by simp [φ]⟩
  have h1_mem : (1 : ℝ) ∈ T :=
    ⟨right_mem_Icc.mpr zero_le_one, by simp [φ]⟩
  let S : Finset ℝ := hT_fin.toFinset
  have h0S : (0 : ℝ) ∈ S := hT_fin.mem_toFinset.mpr h0_mem
  have h1S : (1 : ℝ) ∈ S := hT_fin.mem_toFinset.mpr h1_mem
  have hcard2 : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0S
      · rw [Finset.mem_singleton.mp hx]
        exact h1S
    simpa using Finset.card_le_card hsub
  obtain ⟨k, hk1, hk_eq⟩ : ∃ k : ℕ, 1 ≤ k ∧ S.card = k + 1 :=
    ⟨S.card - 1, by omega, by omega⟩
  let τ : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hk_eq
  have hτ_range : range τ = (S : Set ℝ) := Finset.range_orderEmbOfFin S hk_eq
  have hτ_mem : ∀ j : Fin (k + 1), τ j ∈ T := by
    intro j
    have hjS : τ j ∈ (S : Set ℝ) := by
      rw [← hτ_range]
      exact mem_range_self j
    exact hT_fin.mem_toFinset.mp (Finset.mem_coe.mp hjS)
  have hτ0 : τ 0 = 0 := by
    have h0_range : (0 : ℝ) ∈ range τ := by
      rw [hτ_range]
      exact Finset.mem_coe.mpr h0S
    obtain ⟨j₀, hj₀⟩ := h0_range
    exact le_antisymm (hj₀ ▸ τ.monotone (Fin.zero_le j₀)) (hτ_mem 0).1.1
  have hτlast : τ (Fin.last k) = 1 := by
    have h1_range : (1 : ℝ) ∈ range τ := by
      rw [hτ_range]
      exact Finset.mem_coe.mpr h1S
    obtain ⟨j₁, hj₁⟩ := h1_range
    exact le_antisymm (hτ_mem (Fin.last k)).1.2 (hj₁ ▸ τ.monotone (Fin.le_last j₁))
  refine ⟨k, hk1, τ, hτ0, hτlast, ?_, ?_⟩
  · ext z
    simp only [mem_range, mem_edgeVertices_iff, edgeSegment_mk, segment_eq_image_lineMap]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(hτ_mem j).2, ⟨τ j, (hτ_mem j).1, rfl⟩⟩
    · rintro ⟨hzV, t, htIcc, rfl⟩
      have ht_range : t ∈ range τ := by
        rw [hτ_range]
        exact Finset.mem_coe.mpr (hT_fin.mem_toFinset.mpr ⟨htIcc, hzV⟩)
      obtain ⟨j, hj⟩ := ht_range
      exact ⟨j, congrArg φ hj⟩
  · intro i
    rw [← _root_.image_openSegment ℝ φ, openSegment_eq_Ioo (τ.strictMono i.castSucc_lt_succ),
      Set.disjoint_left]
    rintro _ ⟨t, htIoo, rfl⟩ hzV
    have htIcc : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hτ0 ▸ τ.monotone (Fin.zero_le i.castSucc)).trans htIoo.1.le,
        htIoo.2.le.trans (hτlast ▸ τ.monotone (Fin.le_last i.succ))⟩
    have ht_range : t ∈ range τ := by
      rw [hτ_range]
      exact Finset.mem_coe.mpr (hT_fin.mem_toFinset.mpr ⟨htIcc, hzV⟩)
    obtain ⟨j, rfl⟩ := ht_range
    have hlt1 : i.castSucc < j := τ.lt_iff_lt.mp htIoo.1
    have hlt2 : j < i.succ := τ.lt_iff_lt.mp htIoo.2
    rw [Fin.lt_def, Fin.val_castSucc] at hlt1
    rw [Fin.lt_def, Fin.val_succ] at hlt2
    omega

/-- Any real parameter `t ∈ [τ 0, τ (Fin.last k)]` lies in a consecutive subinterval
`[τ i.castSucc, τ i.succ]`. -/
theorem mem_Icc_consecutive_of_orderEmb {k : ℕ} (hk : 1 ≤ k) (τ : Fin (k + 1) ↪o ℝ)
    {t : ℝ} (ht : t ∈ Icc (τ 0) (τ (Fin.last k))) :
    ∃ i : Fin k, t ∈ Icc (τ i.castSucc) (τ i.succ) := by
  let A : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ τ j ≤ t
  have h0A : (0 : Fin (k + 1)) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht.1⟩
  let j₀ : Fin (k + 1) := A.max' ⟨0, h0A⟩
  have hj₀_le : τ j₀ ≤ t := (Finset.mem_filter.mp (A.max'_mem ⟨0, h0A⟩)).2
  by_cases hlast : j₀ = Fin.last k
  · rw [hlast] at hj₀_le
    have hteq : t = τ (Fin.last k) := le_antisymm ht.2 hj₀_le
    let i : Fin k := ⟨k - 1, by omega⟩
    have hisucc : i.succ = Fin.last k := by ext; simp [i]; omega
    exact ⟨i, hteq ▸ hisucc ▸ ⟨(τ.monotone i.castSucc_lt_succ.le), le_rfl⟩⟩
  · have hj₀_lt : j₀.val < k := by
      have := j₀.isLt
      have hne : j₀.val ≠ k := fun h ↦ hlast (Fin.ext h)
      omega
    let i : Fin k := ⟨j₀.val, hj₀_lt⟩
    have hicast : i.castSucc = j₀ := Fin.ext rfl
    refine ⟨i, hicast ▸ hj₀_le, ?_⟩
    by_contra hnot
    have hisucc_mem : i.succ ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hnot).le⟩
    have hle_max : i.succ ≤ j₀ := A.le_max' i.succ hisucc_mem
    rw [← hicast] at hle_max
    exact absurd hle_max (not_le_of_gt i.castSucc_lt_succ)

private lemma consecutive_of_adj_on_orderEmb {k : ℕ} (τ : Fin (k + 1) ↪o ℝ)
    {a b : Fin (k + 1)} (hab : a < b)
    (hno : ∀ c : Fin (k + 1), τ c ∉ Ioo (τ a) (τ b)) :
    ∃ i : Fin k, a = i.castSucc ∧ b = i.succ := by
  have hsucc : b.val = a.val + 1 := by
    by_contra hne
    have hlt : a.val + 1 < b.val := by have := Fin.lt_def.mp hab; omega
    let c : Fin (k + 1) := ⟨a.val + 1, lt_trans hlt b.isLt⟩
    have hac : a < c := Fin.lt_def.mpr (Nat.lt_succ_self a.val)
    have hcb : c < b := Fin.lt_def.mpr hlt
    exact hno c ⟨τ.strictMono hac, τ.strictMono hcb⟩
  let i : Fin k := ⟨a.val, by have := b.isLt; omega⟩
  exact ⟨i, Fin.ext rfl, Fin.ext hsucc⟩

/-- Every cycle edge segment in a straight-line cycle drawing contains at least `2` planarization
vertices. -/
theorem IsStraightLineCycleDrawing.two_le_ncard_edgeVertices {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    2 ≤ (edgeVertices N ν e).ncard := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph N).Adj u v := he
  obtain ⟨k, hk1, τ, -, -, hrange, -⟩ := hD.exists_orderEmb_edge hadj
  have hinj : Injective (fun j ↦ AffineMap.lineMap (ν u) (ν v) (τ j)) :=
    (AffineMap.lineMap_injective ℝ (hD.injective_vertex.ne hadj.ne)).comp τ.injective
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  omega

/-- Any edge of `subdivisionGraph N ν` with both endpoints on `edgeSegment ν s(u, v)` connects two
consecutive parameter points of `τ`. -/
theorem exists_consecutive_of_adj_edge {N : ℕ} {ν : Fin N → ℂ} {u v : Fin N}
    {k : ℕ} (τ : Fin (k + 1) ↪o ℝ)
    (hrange : range (fun j ↦ AffineMap.lineMap (ν u) (ν v) (τ j)) = edgeVertices N ν s(u, v))
    {p q : ↥(subdivisionVertices N ν)} (hadj_pq : (subdivisionGraph N ν).Adj p q)
    (hp : p.1 ∈ edgeSegment ν s(u, v)) (hq : q.1 ∈ edgeSegment ν s(u, v)) :
    ∃ i : Fin k,
      s(p.1, q.1) = s(AffineMap.lineMap (ν u) (ν v) (τ i.castSucc),
        AffineMap.lineMap (ν u) (ν v) (τ i.succ)) ∧
      openSegment ℝ p.1 q.1 =
        AffineMap.lineMap (ν u) (ν v) '' Ioo (τ i.castSucc) (τ i.succ) := by
  let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
  have hmem_pt : ∀ j : Fin (k + 1), φ (τ j) ∈ edgeVertices N ν s(u, v) := by
    intro j
    rw [← hrange]
    exact mem_range_self j
  obtain ⟨hne_pq, -, -, -, -, hdisj_pq⟩ := subdivisionGraph_adj_iff.mp hadj_pq
  have hp_ev : p.1 ∈ edgeVertices N ν s(u, v) := ⟨p.2, hp⟩
  have hq_ev : q.1 ∈ edgeVertices N ν s(u, v) := ⟨q.2, hq⟩
  rw [← hrange] at hp_ev hq_ev
  obtain ⟨ja, hja⟩ := hp_ev
  obtain ⟨jb, hjb⟩ := hq_ev
  have hja' : φ (τ ja) = p.1 := hja
  have hjb' : φ (τ jb) = q.1 := hjb
  have hjne : ja ≠ jb := fun h ↦
    (Subtype.coe_ne_coe.mpr hne_pq) (hja'.symm.trans ((congrArg (fun j ↦ φ (τ j)) h).trans hjb'))
  have hno_mid : ∀ a b : Fin (k + 1), a < b →
      Disjoint (openSegment ℝ (φ (τ a)) (φ (τ b))) (subdivisionVertices N ν) →
      ∀ c : Fin (k + 1), τ c ∉ Ioo (τ a) (τ b) := by
    intro a b hab hd c hc
    rw [← openSegment_eq_Ioo (τ.strictMono hab)] at hc
    exact Set.disjoint_left.mp hd
      ((_root_.image_openSegment ℝ φ (τ a) (τ b)) ▸ mem_image_of_mem φ hc) (hmem_pt c).1
  rcases lt_trichotomy ja jb with hlt | rfl | hgt
  · have hd : Disjoint (openSegment ℝ (φ (τ ja)) (φ (τ jb))) (subdivisionVertices N ν) := by
      rwa [hja', hjb']
    obtain ⟨i, rfl, rfl⟩ := consecutive_of_adj_on_orderEmb τ hlt (hno_mid ja jb hlt hd)
    refine ⟨i, by rw [hja', hjb'], ?_⟩
    rw [← hja', ← hjb', ← _root_.image_openSegment ℝ φ,
      openSegment_eq_Ioo (τ.strictMono i.castSucc_lt_succ)]
  · exact (hjne rfl).elim
  · have hd : Disjoint (openSegment ℝ (φ (τ jb)) (φ (τ ja))) (subdivisionVertices N ν) := by
      rwa [hjb', hja', openSegment_symm]
    obtain ⟨i, rfl, rfl⟩ := consecutive_of_adj_on_orderEmb τ hgt (hno_mid jb ja hgt hd)
    refine ⟨i, by rw [← hja', ← hjb', Sym2.eq_swap], ?_⟩
    rw [← hja', ← hjb', openSegment_symm, ← _root_.image_openSegment ℝ φ,
      openSegment_eq_Ioo (τ.strictMono i.castSucc_lt_succ)]

/-- Along every cycle edge `e`, the number of subdivision subedges plus `1` equals the number of
planarization vertices on `e`. -/
theorem IsStraightLineCycleDrawing.ncard_edgeSubedges_add_one {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    (edgeSubedges N ν e).ncard + 1 = (edgeVertices N ν e).ncard := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph N).Adj u v := he
  obtain ⟨k, _, τ, _, _, hrange, hdisj⟩ := hD.exists_orderEmb_edge hadj
  let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
  have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ (hD.injective_vertex.ne hadj.ne)
  have hinj_pts : Injective (fun j ↦ φ (τ j)) := hφ_inj.comp τ.injective
  have hv_card : (edgeVertices N ν s(u, v)).ncard = k + 1 := by
    rw [← hrange, Set.ncard_range_of_injective hinj_pts, Nat.card_fin]
  have hmem_pt : ∀ j : Fin (k + 1), φ (τ j) ∈ edgeVertices N ν s(u, v) := by
    intro j
    rw [← hrange]
    exact mem_range_self j
  let pt : Fin (k + 1) → ↥(subdivisionVertices N ν) := fun j ↦ ⟨φ (τ j), (hmem_pt j).1⟩
  have hpt_inj : Injective pt := fun i j hij ↦ hinj_pts (congrArg Subtype.val hij)
  let segMap : Fin k → Sym2 ↥(subdivisionVertices N ν) := fun i ↦ s(pt i.castSucc, pt i.succ)
  have hseg_inj : Injective segMap := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp (hpt_inj h1)
    · have hc1 := congrArg Fin.val (hpt_inj h1)
      have hc2 := congrArg Fin.val (hpt_inj h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at hc1 hc2
      omega
  have hseg_range : range segMap = edgeSubedges N ν s(u, v) := by
    ext f
    simp only [mem_range, mem_edgeSubedges_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hadj_i : (subdivisionGraph N ν).Adj (pt i.castSucc) (pt i.succ) :=
        ⟨hpt_inj.ne (ne_of_lt i.castSucc_lt_succ), s(u, v), he,
          (hmem_pt i.castSucc).2, (hmem_pt i.succ).2, hdisj i⟩
      refine ⟨hadj_i, fun p hp ↦ ?_⟩
      rcases Sym2.mem_iff.mp hp with rfl | rfl
      · exact (hmem_pt i.castSucc).2
      · exact (hmem_pt i.succ).2
    · rintro ⟨hfE, hfp⟩
      induction f using Sym2.ind with | _ p q =>
      obtain ⟨i, hpair, -⟩ := exists_consecutive_of_adj_edge τ hrange hfE
        (hfp p (Sym2.mem_mk_left p q)) (hfp q (Sym2.mem_mk_right p q))
      refine ⟨i, ?_⟩
      rcases Sym2.eq_iff.mp hpair.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
  rw [hv_card, ← hseg_range, Set.ncard_range_of_injective hseg_inj, Nat.card_fin]

/-- Distinct cycle edges have disjoint sets of subdivision subedges. -/
theorem IsStraightLineCycleDrawing.disjoint_edgeSubedges {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e₁ e₂ : Sym2 (Fin N)}
    (he₁ : e₁ ∈ (cycleGraph N).edgeSet) (he₂ : e₂ ∈ (cycleGraph N).edgeSet) (hne : e₁ ≠ e₂) :
    Disjoint (edgeSubedges N ν e₁) (edgeSubedges N ν e₂) := by
  rw [Set.disjoint_left]
  intro f hf₁ hf₂
  induction f using Sym2.ind with | _ p q =>
  have hadj : (subdivisionGraph N ν).Adj p q := hf₁.1
  have hpq_ne : p.1 ≠ q.1 := Subtype.coe_ne_coe.mpr hadj.1
  have hp_mem : p.1 ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂ :=
    ⟨hf₁.2 p (Sym2.mem_mk_left p q), hf₂.2 p (Sym2.mem_mk_left p q)⟩
  have hq_mem : q.1 ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂ :=
    ⟨hf₁.2 q (Sym2.mem_mk_right p q), hf₂.2 q (Sym2.mem_mk_right p q)⟩
  exact hpq_ne (hD.subsingleton_inter_edgeSegment he₁ he₂ hne hp_mem hq_mem)

/-- Every edge of `subdivisionGraph N ν` belongs to `edgeSubedges N ν e` for some cycle edge `e`. -/
theorem biUnion_edgeSubedges (N : ℕ) (ν : Fin N → ℂ) :
    ⋃ e ∈ (cycleGraph N).edgeSet, edgeSubedges N ν e = (subdivisionGraph N ν).edgeSet := by
  ext f
  simp only [mem_iUnion, exists_prop, mem_edgeSubedges_iff]
  constructor
  · rintro ⟨_, -, hf, -⟩
    exact hf
  · intro hf
    induction f using Sym2.ind with | _ p q =>
    obtain ⟨-, e, he, hp, hq, -⟩ := subdivisionGraph_adj_iff.mp hf
    refine ⟨e, he, hf, fun r hr ↦ ?_⟩
    rcases Sym2.mem_iff.mp hr with rfl | rfl
    · exact hp
    · exact hq

end EdgeDecomposition

end Papers.arxiv_2208_02324

end
