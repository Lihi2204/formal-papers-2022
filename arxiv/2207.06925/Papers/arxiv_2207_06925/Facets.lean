module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.CubeAndDimension

/-!
# Corridors and Basic Faces of Flow Polytopes

Foundational reduced-network degree, corridor-partition, flow-equality, walk-splicing, and
coordinate-face API for Sections 6–7 of Jean-Paul Doignon and Kota Saito, *Adjacencies on random
ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».redInDeg_source_eq_zero`,
  `Papers.«arxiv-2207.06925».redOutDeg_sink_eq_zero`,
  `Papers.«arxiv-2207.06925».one_le_redInDeg_of_mem_redNodes`,
  `Papers.«arxiv-2207.06925».one_le_redOutDeg_of_mem_redNodes`:
  reduced in- and out-degree API on `redArcs` and `redNodes` (defined in `CubeAndDimension`).
- `Papers.«arxiv-2207.06925».IsCorridorBetween`, `Papers.«arxiv-2207.06925».IsCorridor`,
  `Papers.«arxiv-2207.06925».IsGoodCorridor`, `Papers.«arxiv-2207.06925».IsGoodArc`,
  `Papers.«arxiv-2207.06925».corridorOf`, `Papers.«arxiv-2207.06925».corridorInit`,
  `Papers.«arxiv-2207.06925».corridorTerm`, `Papers.«arxiv-2207.06925».eq_equalities`:
  corridors, good arcs, unique corridor partition, and flow conservation equalities along corridors.
- `Papers.«arxiv-2207.06925».arcZeroFace`, `Papers.«arxiv-2207.06925».isFace_arcZeroFace`,
  `Papers.«arxiv-2207.06925».extremePoints_arcZeroFace`,
  `Papers.«arxiv-2207.06925».arcZeroFace_eq_flowPolytope_iff`:
  coordinate nonnegativity faces `x(a) ≥ 0` of `flowPolytope D s t`.

## Source correspondence

- `se_Facets` (`DEF_corridor`, `EQ_equalities`): `IsCorridorBetween`, `IsCorridor`,
  `IsGoodCorridor`, `IsGoodArc`, `corridorOf`, `existsUnique_isCorridor_of_mem_redArcs`,
  `isSTPath_subset_of_inter_isCorridor`, `eq_equalities`.
- `arcZeroFace`, `isFace_arcZeroFace`, `extremePoints_arcZeroFace`: basic nonnegativity faces.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Reduced-degree properties and walk splicing -/

section ReducedNetwork

variable {N : Type*}

/-- Endpoints of an arc on `arcSetOfWalk p` lie in `p.vertices`. -/
lemma endpoints_mem_walk {D : Digraph N} {u v : N}
    {p : ArrowWalk D.AdjHom u v} {a : Arc D} (ha : a ∈ arcSetOfWalk p) :
    a.1.1 ∈ p.vertices ∧ a.1.2 ∈ p.vertices := by
  rw [mem_arcSetOfWalk_iff] at ha
  refine ⟨ArrowWalk.source_mem_vertices_of_mem_arrows p ha, ?_⟩
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)

/-- Splitting an `ArrowWalk` at an internal arc `a ∈ arcSetOfWalk p` gives walks to `a.1.1` and
from `a.1.2`. -/
lemma walk_split_at_arc {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) {a : Arc D} (ha : a ∈ arcSetOfWalk p) :
    ∃ (p₁ : ArrowWalk D.AdjHom u a.1.1) (p₂ : ArrowWalk D.AdjHom a.1.2 v),
      p = p₁.comp (((ArrowWalk.nil a.1.1).cons ⟨a.2⟩).comp p₂) ∧
      arcSetOfWalk p = insert a (arcSetOfWalk p₁ ∪ arcSetOfWalk p₂) := by
  rw [mem_arcSetOfWalk_iff] at ha
  obtain ⟨p₁, p₂, hp⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  refine ⟨p₁, p₂, hp, ?_⟩
  rw [hp, arcSetOfWalk_comp, arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_nil]
  ext b
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false]
  tauto

/-- Splitting an `ArrowWalk` at a vertex `v ∈ p.vertices`. -/
lemma walk_split_at_vertex {D : Digraph N} {u w : N}
    (p : ArrowWalk D.AdjHom u w) {v : N} (hv : v ∈ p.vertices) :
    ∃ (p₁ : ArrowWalk D.AdjHom u v) (p₂ : ArrowWalk D.AdjHom v w),
      p = p₁.comp p₂ ∧ arcSetOfWalk p = arcSetOfWalk p₁ ∪ arcSetOfWalk p₂ := by
  obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hv
  exact ⟨p₁, p₂, hp, by rw [hp, arcSetOfWalk_comp]⟩

/-- Any arc in `redArcs D s t` yields walks from `s` to its tail and from its head to `t`. -/
lemma exists_walks_of_mem_redArcs {D : Digraph N} {s t : N} {a : Arc D}
    (ha : a ∈ redArcs D s t) :
    s ≠ t ∧ ∃ (p₁ : ArrowWalk D.AdjHom s a.1.1) (p₂ : ArrowWalk D.AdjHom a.1.2 t),
      arcSetOfWalk p₁ ⊆ redArcs D s t ∧ arcSetOfWalk p₂ ⊆ redArcs D s t := by
  obtain ⟨P, hP, haP⟩ := ha
  have hst := isSTPath_ne hP
  obtain ⟨p, hp_pos, hp_path, rfl⟩ := hP
  obtain ⟨p₁, p₂, _, heq⟩ := walk_split_at_arc p haP
  have hsub : arcSetOfWalk p ⊆ redArcs D s t := fun b hb ↦
    ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩, hb⟩
  refine ⟨hst, p₁, p₂, ?_, ?_⟩
  · intro b hb; apply hsub; rw [heq]; exact Set.mem_insert_of_mem _ (Or.inl hb)
  · intro b hb; apply hsub; rw [heq]; exact Set.mem_insert_of_mem _ (Or.inr hb)

/-- Any node in `redNodes D s t` lies on an `s`–`t` path and splits into `s`-to-`v` and `v`-to-`t`
walks in `redArcs D s t`. -/
lemma exists_walks_of_mem_redNodes {D : Digraph N} {s t v : N}
    (hv : v ∈ redNodes D s t) :
    s ≠ t ∧ ∃ (p₁ : ArrowWalk D.AdjHom s v) (p₂ : ArrowWalk D.AdjHom v t),
      arcSetOfWalk p₁ ⊆ redArcs D s t ∧ arcSetOfWalk p₂ ⊆ redArcs D s t := by
  obtain ⟨a, ⟨P, hP, haP⟩, hav⟩ := hv
  have hst := isSTPath_ne hP
  obtain ⟨p, hp_pos, hp_path, rfl⟩ := hP
  have hvp : v ∈ p.vertices := by
    have he := endpoints_mem_walk haP
    rcases hav with rfl | rfl <;> [exact he.1; exact he.2]
  obtain ⟨p₁, p₂, _, heq⟩ := walk_split_at_vertex p hvp
  have hsub : arcSetOfWalk p ⊆ redArcs D s t := fun b hb ↦
    ⟨arcSetOfWalk p, ⟨p, hp_pos, hp_path, rfl⟩, hb⟩
  refine ⟨hst, p₁, p₂, ?_, ?_⟩
  · intro b hb; apply hsub; rw [heq]; exact Or.inl hb
  · intro b hb; apply hsub; rw [heq]; exact Or.inr hb

/-- Concatenating walks `s →* v` and `v →* t` in an acyclic digraph yields an `s`–`t` path. -/
lemma isSTPath_comp {D : Digraph N} (hD : D.IsAcyclic) {s t v : N} (hst : s ≠ t)
    (p₁ : ArrowWalk D.AdjHom s v) (p₂ : ArrowWalk D.AdjHom v t) :
    IsSTPath D s t (arcSetOfWalk p₁ ∪ arcSetOfWalk p₂) := by
  rw [← arcSetOfWalk_comp]
  exact isSTPath_arcSetOfWalk hD hst (p₁.comp p₂)

/-- Every arc of an `s`–`t` walk in an acyclic digraph (`s ≠ t`) lies in `redArcs D s t`. -/
lemma arcSetOfWalk_subset_redArcs {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    (hst : s ≠ t) (p : ArrowWalk D.AdjHom s t) :
    arcSetOfWalk p ⊆ redArcs D s t := fun _ ha ↦
  ⟨arcSetOfWalk p, isSTPath_arcSetOfWalk hD hst p, ha⟩

/-- In an acyclic digraph, no arc in `redArcs D s t` enters `s`. -/
theorem redInDeg_source_eq_zero [Finite N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    redInDeg D s t s = 0 := by
  rw [redInDeg_def, Set.ncard_eq_zero (hs := Set.toFinite _)]
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ha hhead
  obtain ⟨_, p₁, _, _, _⟩ := exists_walks_of_mem_redArcs ha
  have h1 : Relation.ReflTransGen D.Adj s a.1.1 :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩
  have h2 : Relation.TransGen D.Adj s a.1.2 := Relation.TransGen.trans_right h1 (.single a.2)
  exact hD.not_transGen_self s (hhead ▸ h2)

/-- In an acyclic digraph, no arc in `redArcs D s t` leaves `t`. -/
theorem redOutDeg_sink_eq_zero [Finite N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    redOutDeg D s t t = 0 := by
  rw [redOutDeg_def, Set.ncard_eq_zero (hs := Set.toFinite _)]
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ha htail
  obtain ⟨_, _, p₂, _, _⟩ := exists_walks_of_mem_redArcs ha
  have h2 : Relation.ReflTransGen D.Adj a.1.2 t :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩
  have h1 : Relation.TransGen D.Adj a.1.1 t := Relation.TransGen.head' a.2 h2
  exact hD.not_transGen_self t (htail ▸ h1)

/-- Every vertex in `redNodes D s t` other than `s` has `1 ≤ redInDeg D s t v`. -/
lemma one_le_redInDeg_of_mem_redNodes [Finite N] {D : Digraph N} {s t v : N}
    (hv : v ∈ redNodes D s t) (hvs : v ≠ s) : 1 ≤ redInDeg D s t v := by
  obtain ⟨_, p₁, _, hp₁, _⟩ := exists_walks_of_mem_redNodes hv
  cases p₁ with
  | nil => exact absurd rfl hvs
  | @cons u _ p₁' e =>
    change D.AdjHom u v at e
    refine Set.ncard_pos (Set.toFinite _) |>.mpr ⟨⟨(u, v), e.down⟩, ?_, rfl⟩
    apply hp₁
    rw [arcSetOfWalk_cons]
    exact Set.mem_insert _ _

/-- Every vertex in `redNodes D s t` other than `t` has `1 ≤ redOutDeg D s t v`. -/
lemma one_le_redOutDeg_of_mem_redNodes [Finite N] {D : Digraph N} {s t v : N}
    (hv : v ∈ redNodes D s t) (hvt : v ≠ t) : 1 ≤ redOutDeg D s t v := by
  obtain ⟨_, _, p₂, _, hp₂⟩ := exists_walks_of_mem_redNodes hv
  obtain ⟨x, y, e, ha, hxs, _⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂ (Set.mem_singleton v)
      (by simpa [Set.mem_singleton_iff] using hvt.symm)
  rw [Set.mem_singleton_iff] at hxs
  refine Set.ncard_pos (Set.toFinite _) |>.mpr ⟨⟨(x, y), e.down⟩, ?_, hxs⟩
  exact hp₂ (mem_arcSetOfWalk_iff p₂ _ |>.mpr ha)

/-- An arc in `redArcs D s t` implies `1 ≤ redInDeg` at its head and `1 ≤ redOutDeg` at its tail.
-/
lemma redArcs_deg_pos [Finite N] {D : Digraph N} {s t : N} {a : Arc D}
    (ha : a ∈ redArcs D s t) : 1 ≤ redInDeg D s t a.1.2 ∧ 1 ≤ redOutDeg D s t a.1.1 :=
  ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha, rfl⟩,
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha, rfl⟩⟩

/-- When `2 ≤ redInDeg D s t v`, any arc has a distinct reduced arc entering `v`. -/
lemma exists_ne_redIn_of_two_le [Finite N] {D : Digraph N} {s t v : N}
    (hdeg : 2 ≤ redInDeg D s t v) (a : Arc D) :
    ∃ b ∈ redArcs D s t, b.1.2 = v ∧ b ≠ a := by
  have hlt : ({a} : Set (Arc D)).ncard < ({b : Arc D | b ∈ redArcs D s t ∧ b.1.2 = v}).ncard := by
    rw [Set.ncard_singleton]; exact hdeg
  obtain ⟨b, hb, hba⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  exact ⟨b, hb.1, hb.2, by simpa using hba⟩

/-- When `2 ≤ redOutDeg D s t v`, any arc has a distinct reduced arc leaving `v`. -/
lemma exists_ne_redOut_of_two_le [Finite N] {D : Digraph N} {s t v : N}
    (hdeg : 2 ≤ redOutDeg D s t v) (a : Arc D) :
    ∃ b ∈ redArcs D s t, b.1.1 = v ∧ b ≠ a := by
  have hlt : ({a} : Set (Arc D)).ncard < ({b : Arc D | b ∈ redArcs D s t ∧ b.1.1 = v}).ncard := by
    rw [Set.ncard_singleton]; exact hdeg
  obtain ⟨b, hb, hba⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  exact ⟨b, hb.1, hb.2, by simpa using hba⟩

/-- When `redInDeg D s t v = 1`, all reduced arcs entering `v` are equal. -/
lemma eq_of_redInDeg_eq_one {D : Digraph N} {s t v : N}
    (hdeg : redInDeg D s t v = 1) {a b : Arc D}
    (ha : a ∈ redArcs D s t) (ha_h : a.1.2 = v) (hb : b ∈ redArcs D s t) (hb_h : b.1.2 = v) :
    a = b := by
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hdeg
  have ha' : a ∈ ({x : Arc D | x ∈ redArcs D s t ∧ x.1.2 = v}) := ⟨ha, ha_h⟩
  have hb' : b ∈ ({x : Arc D | x ∈ redArcs D s t ∧ x.1.2 = v}) := ⟨hb, hb_h⟩
  rw [hc] at ha' hb'
  exact ha'.trans hb'.symm

/-- When `redOutDeg D s t v = 1`, all reduced arcs leaving `v` are equal. -/
lemma eq_of_redOutDeg_eq_one {D : Digraph N} {s t v : N}
    (hdeg : redOutDeg D s t v = 1) {a b : Arc D}
    (ha : a ∈ redArcs D s t) (ha_t : a.1.1 = v) (hb : b ∈ redArcs D s t) (hb_t : b.1.1 = v) :
    a = b := by
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hdeg
  have ha' : a ∈ ({x : Arc D | x ∈ redArcs D s t ∧ x.1.1 = v}) := ⟨ha, ha_t⟩
  have hb' : b ∈ ({x : Arc D | x ∈ redArcs D s t ∧ x.1.1 = v}) := ⟨hb, hb_t⟩
  rw [hc] at ha' hb'
  exact ha'.trans hb'.symm

/-- In an acyclic digraph, any `s`–`t` path `P` passing through `v ≠ t` has a unique arc leaving
`v`, and passing through `v ≠ s` has a unique arc entering `v`. -/
lemma isSTPath_arc_at_vertex {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {P : Set (Arc D)} (hP : IsSTPath D s t P) :
    (∀ a ∈ P, ∀ b ∈ P, a.1.1 = b.1.1 → a = b) ∧
      (∀ a ∈ P, ∀ b ∈ P, a.1.2 = b.1.2 → a = b) ∧
      (∀ v, (∃ c ∈ P, c.1.1 = v ∨ c.1.2 = v) → v ≠ t → ∃ a ∈ P, a.1.1 = v) ∧
      (∀ v, (∃ c ∈ P, c.1.1 = v ∨ c.1.2 = v) → v ≠ s → ∃ a ∈ P, a.1.2 = v) := by
  obtain ⟨p, _, _, rfl⟩ := hP
  have huniq_out : ∀ a ∈ arcSetOfWalk p, ∀ b ∈ arcSetOfWalk p, a.1.1 = b.1.1 → a = b := by
    intro a ha b hb heq
    by_contra hne
    obtain ⟨p₁, p₂, _, hsplit⟩ := walk_split_at_arc p ha
    rw [hsplit, Set.mem_insert_iff, Set.mem_union] at hb
    rcases hb with rfl | hb₁ | hb₂
    · exact hne rfl
    · obtain ⟨_, q₂, _, _⟩ := walk_split_at_arc p₁ hb₁
      have h1 : Relation.ReflTransGen D.Adj b.1.2 a.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
      have h2 : Relation.TransGen D.Adj b.1.1 a.1.1 := Relation.TransGen.head' b.2 h1
      exact hD.not_transGen_self a.1.1 (heq ▸ h2)
    · obtain ⟨q₁, _, _, _⟩ := walk_split_at_arc p₂ hb₂
      have h1 : Relation.ReflTransGen D.Adj a.1.2 b.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
      have h2 : Relation.TransGen D.Adj a.1.1 b.1.1 := Relation.TransGen.head' a.2 h1
      exact hD.not_transGen_self a.1.1 (heq ▸ h2)
  have huniq_in : ∀ a ∈ arcSetOfWalk p, ∀ b ∈ arcSetOfWalk p, a.1.2 = b.1.2 → a = b := by
    intro a ha b hb heq
    by_contra hne
    obtain ⟨p₁, p₂, _, hsplit⟩ := walk_split_at_arc p ha
    rw [hsplit, Set.mem_insert_iff, Set.mem_union] at hb
    rcases hb with rfl | hb₁ | hb₂
    · exact hne rfl
    · obtain ⟨_, q₂, _, _⟩ := walk_split_at_arc p₁ hb₁
      have h1 : Relation.ReflTransGen D.Adj b.1.2 a.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
      have h2 : Relation.TransGen D.Adj b.1.2 a.1.2 :=
        Relation.TransGen.tail' h1 a.2
      exact hD.not_transGen_self a.1.2 (heq ▸ h2)
    · obtain ⟨q₁, _, _, _⟩ := walk_split_at_arc p₂ hb₂
      have h1 : Relation.ReflTransGen D.Adj a.1.2 b.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
      have h2 : Relation.TransGen D.Adj a.1.2 b.1.2 :=
        Relation.TransGen.tail' h1 b.2
      exact hD.not_transGen_self b.1.2 (heq ▸ h2)
  refine ⟨huniq_out, huniq_in, ?_, ?_⟩
  · intro v ⟨c, hc, hcv⟩ hvt
    have hvp : v ∈ p.vertices := by
      rcases hcv with rfl | rfl
      · exact (endpoints_mem_walk hc).1
      · exact (endpoints_mem_walk hc).2
    obtain ⟨_, p₂, _, heq⟩ := walk_split_at_vertex p hvp
    obtain ⟨x, y, e, ha, hxs, _⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₂ (Set.mem_singleton v)
        (by simpa [Set.mem_singleton_iff] using hvt.symm)
    rw [Set.mem_singleton_iff] at hxs
    refine ⟨⟨(x, y), e.down⟩, ?_, hxs⟩
    rw [heq]; exact Or.inr (mem_arcSetOfWalk_iff p₂ _ |>.mpr ha)
  · intro v ⟨c, hc, hcv⟩ hvs
    have hvp : v ∈ p.vertices := by
      rcases hcv with rfl | rfl
      · exact (endpoints_mem_walk hc).1
      · exact (endpoints_mem_walk hc).2
    obtain ⟨p₁, _, _, heq⟩ := walk_split_at_vertex p hvp
    cases p₁ with
    | nil => exact absurd rfl hvs
    | @cons u _ p₁' e =>
      change D.AdjHom u v at e
      refine ⟨⟨(u, v), e.down⟩, ?_, rfl⟩
      rw [heq]; apply Or.inl; rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _

/-- Acyclicity helper: an edge `x → y` together with a walk `y →* x` is impossible. -/
lemma false_of_cycle_mid {D : Digraph N} (hD : D.IsAcyclic) {x y : N}
    (hxy : D.Adj x y) (hyx : Relation.ReflTransGen D.Adj y x) : False :=
  hD.not_transGen_self y (Relation.TransGen.tail' hyx hxy)

/-- For `x : Arc D → ℝ` vanishing outside `redArcs D s t`, `netOutflow x v` is the difference of
sums over reduced outgoing and incoming arcs at `v`. -/
lemma netOutflow_eq_redSum [Fintype N] {D : Digraph N} {s t : N} {x : Arc D → ℝ}
    (hx_off : ∀ a : Arc D, a ∉ redArcs D s t → x a = 0) (v : N) :
    let _ : Fintype (Arc D) := Fintype.ofFinite _
    netOutflow x v =
      (∑ a : Arc D, @ite ℝ (a ∈ redArcs D s t ∧ a.1.1 = v) (Classical.propDecidable _) (x a) 0) -
        (∑ a : Arc D,
          @ite ℝ (a ∈ redArcs D s t ∧ a.1.2 = v) (Classical.propDecidable _) (x a) 0) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  change (∑ a : Arc D, if a.1.1 = v then x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a else 0) = _
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ redArcs D s t <;> by_cases hv : a.1.1 = v <;> simp [ha, hv, hx_off]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ redArcs D s t <;> by_cases hv : a.1.2 = v <;> simp [ha, hv, hx_off]

/-- When `x` vanishes outside `redArcs D s t`, `netOutflow x v = 0` at `v`, `redInDeg D s t v = 1`
with incoming arc `a_in`, and `redOutDeg D s t v = 1` with outgoing arc `a_out`, we have
`x a_in = x a_out`. -/
private lemma eq_of_redDeg_one_one [Fintype N] {D : Digraph N} {s t v : N}
    {x : Arc D → ℝ} (hx_off : ∀ a, a ∉ redArcs D s t → x a = 0) (hx_v : netOutflow x v = 0)
    (hin1 : redInDeg D s t v = 1) (hout1 : redOutDeg D s t v = 1)
    {a_in a_out : Arc D} (hin : a_in ∈ redArcs D s t) (hin_h : a_in.1.2 = v)
    (hout : a_out ∈ redArcs D s t) (hout_t : a_out.1.1 = v) :
    x a_in = x a_out := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have hnet := netOutflow_eq_redSum hx_off v
  rw [hx_v] at hnet
  have hsum_out :
      (∑ a : Arc D, @ite ℝ (a ∈ redArcs D s t ∧ a.1.1 = v) (Classical.propDecidable _)
        (x a) 0) = x a_out := by
    rw [Finset.sum_eq_single a_out]
    · simp only [hout, hout_t, and_self, ↓reduceIte]
    · intro b _ hba
      by_cases hb : b ∈ redArcs D s t ∧ b.1.1 = v
      · exact absurd (eq_of_redOutDeg_eq_one hout1 hb.1 hb.2 hout hout_t) hba
      · simp only [hb, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_in :
      (∑ a : Arc D, @ite ℝ (a ∈ redArcs D s t ∧ a.1.2 = v) (Classical.propDecidable _)
        (x a) 0) = x a_in := by
    rw [Finset.sum_eq_single a_in]
    · simp only [hin, hin_h, and_self, ↓reduceIte]
    · intro b _ hba
      by_cases hb : b ∈ redArcs D s t ∧ b.1.2 = v
      · exact absurd (eq_of_redInDeg_eq_one hin1 hb.1 hb.2 hin hin_h) hba
      · simp only [hb, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (0 : ℝ) =
    (∑ a : Arc D, @ite ℝ (a ∈ redArcs D s t ∧ a.1.1 = v) (Classical.propDecidable _) (x a) 0) -
    (∑ a : Arc D, @ite ℝ (a ∈ redArcs D s t ∧ a.1.2 = v) (Classical.propDecidable _) (x a) 0)
    at hnet
  rw [hsum_out, hsum_in] at hnet
  linarith

end ReducedNetwork

/-! ### Corridors and good arcs -/

section Corridors

variable {N : Type*}

/-- A corridor from `u₁` to `uₘ` in `D` with respect to `(s, t)` (`DEF_corridor`): a positive-length
simple directed walk in `redArcs D s t` whose internal vertices all have `redInDeg = 1` and
`redOutDeg = 1`, and whose endpoints `u₁, uₘ` satisfy `redInDeg ≠ 1 ∨ redOutDeg ≠ 1`. -/
def IsCorridorBetween (D : Digraph N) (s t u₁ uₘ : N) (C : Set (Arc D)) : Prop :=
  ∃ p : ArrowWalk D.AdjHom u₁ uₘ, 0 < p.length ∧ p.IsPath ∧ C = arcSetOfWalk p ∧
    (∀ a ∈ C, a ∈ redArcs D s t) ∧
    (∀ v ∈ p.vertices, v ≠ u₁ → v ≠ uₘ → redInDeg D s t v = 1 ∧ redOutDeg D s t v = 1) ∧
    (redInDeg D s t u₁ ≠ 1 ∨ redOutDeg D s t u₁ ≠ 1) ∧
    (redInDeg D s t uₘ ≠ 1 ∨ redOutDeg D s t uₘ ≠ 1)

lemma isCorridorBetween_def (D : Digraph N) (s t u₁ uₘ : N) (C : Set (Arc D)) :
    IsCorridorBetween D s t u₁ uₘ C =
      (∃ p : ArrowWalk D.AdjHom u₁ uₘ, 0 < p.length ∧ p.IsPath ∧ C = arcSetOfWalk p ∧
        (∀ a ∈ C, a ∈ redArcs D s t) ∧
        (∀ v ∈ p.vertices, v ≠ u₁ → v ≠ uₘ → redInDeg D s t v = 1 ∧ redOutDeg D s t v = 1) ∧
        (redInDeg D s t u₁ ≠ 1 ∨ redOutDeg D s t u₁ ≠ 1) ∧
        (redInDeg D s t uₘ ≠ 1 ∨ redOutDeg D s t uₘ ≠ 1)) := rfl

/-- A corridor of `D` with respect to `(s, t)`. -/
def IsCorridor (D : Digraph N) (s t : N) (C : Set (Arc D)) : Prop :=
  ∃ u₁ uₘ : N, IsCorridorBetween D s t u₁ uₘ C

lemma isCorridor_def (D : Digraph N) (s t : N) (C : Set (Arc D)) :
    IsCorridor D s t C = ∃ u₁ uₘ : N, IsCorridorBetween D s t u₁ uₘ C := rfl

/-- A corridor is **good** if its initial node has `2 ≤ redOutDeg` and its terminal node has
`2 ≤ redInDeg`. -/
def IsGoodCorridor (D : Digraph N) (s t : N) (C : Set (Arc D)) : Prop :=
  ∃ u₁ uₘ : N, IsCorridorBetween D s t u₁ uₘ C ∧ 2 ≤ redOutDeg D s t u₁ ∧ 2 ≤ redInDeg D s t uₘ

lemma isGoodCorridor_def (D : Digraph N) (s t : N) (C : Set (Arc D)) :
    IsGoodCorridor D s t C =
      (∃ u₁ uₘ : N, IsCorridorBetween D s t u₁ uₘ C ∧
        2 ≤ redOutDeg D s t u₁ ∧ 2 ≤ redInDeg D s t uₘ) := rfl

/-- An arc is **good** if it belongs to some good corridor. -/
def IsGoodArc (D : Digraph N) (s t : N) (a : Arc D) : Prop :=
  ∃ C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C ∧ IsGoodCorridor D s t C

lemma isGoodArc_def (D : Digraph N) (s t : N) (a : Arc D) :
    IsGoodArc D s t a =
      (∃ C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C ∧ IsGoodCorridor D s t C) := rfl

lemma IsGoodCorridor.isCorridor {D : Digraph N} {s t : N} {C : Set (Arc D)}
    (hC : IsGoodCorridor D s t C) : IsCorridor D s t C :=
  let ⟨u₁, uₘ, h, _⟩ := hC; ⟨u₁, uₘ, h⟩

lemma IsCorridorBetween.subset_redArcs {D : Digraph N} {s t u₁ uₘ : N} {C : Set (Arc D)}
    (hC : IsCorridorBetween D s t u₁ uₘ C) : C ⊆ redArcs D s t :=
  let ⟨_, _, _, _, hred, _⟩ := hC; hred

lemma IsCorridor.subset_redArcs {D : Digraph N} {s t : N} {C : Set (Arc D)}
    (hC : IsCorridor D s t C) : C ⊆ redArcs D s t :=
  let ⟨_, _, h⟩ := hC; h.subset_redArcs

lemma IsCorridorBetween.nonempty {D : Digraph N} {s t u₁ uₘ : N} {C : Set (Arc D)}
    (hC : IsCorridorBetween D s t u₁ uₘ C) : C.Nonempty := by
  obtain ⟨p, hp_pos, _, rfl, _⟩ := hC
  cases p with
  | nil => simp at hp_pos
  | @cons w _ p' e =>
    change D.AdjHom w uₘ at e
    exact ⟨⟨(w, uₘ), e.down⟩, by rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _⟩

lemma IsCorridorBetween.ne_endpoints {D : Digraph N} (hD : D.IsAcyclic) {s t u₁ uₘ : N}
    {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C) : u₁ ≠ uₘ := by
  obtain ⟨p, hp_pos, _, _, _⟩ := hC
  rintro rfl
  exact hp_pos.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u₁ p)

/-- In an acyclic digraph, the initial and terminal vertices of a corridor are uniquely
determined, and `C` has unique arcs leaving `u₁` and entering `uₘ`. -/
lemma isCorridorBetween_endpoints {D : Digraph N} (hD : D.IsAcyclic) {s t u₁ uₘ : N}
    {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C) :
    (∃ a₁ ∈ C, a₁.1.1 = u₁ ∧ ∀ b ∈ C, b.1.1 = u₁ → b = a₁) ∧
      (∃ aₘ ∈ C, aₘ.1.2 = uₘ ∧ ∀ b ∈ C, b.1.2 = uₘ → b = aₘ) ∧
      (∀ b ∈ C, b.1.2 ≠ u₁ ∧ b.1.1 ≠ uₘ) := by
  obtain ⟨p, hp_pos, _, rfl, _, _, _⟩ := hC
  have h1 : ∃ a₁ ∈ arcSetOfWalk p, a₁.1.1 = u₁ := by
    have hne : u₁ ≠ uₘ := fun h ↦ by
      subst h
      exact hp_pos.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u₁ p)
    obtain ⟨x, y, e, ha, hx, _⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton u₁)
        (by simpa [Set.mem_singleton_iff] using hne.symm)
    exact ⟨⟨(x, y), e.down⟩, (mem_arcSetOfWalk_iff p _).mpr ha, by simpa using hx⟩
  have hm : ∃ aₘ ∈ arcSetOfWalk p, aₘ.1.2 = uₘ := by
    cases p with
    | nil => simp at hp_pos
    | @cons w _ p' e =>
      change D.AdjHom w uₘ at e
      exact ⟨⟨(w, uₘ), e.down⟩, by rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _, rfl⟩
  have hno : ∀ b ∈ arcSetOfWalk p, b.1.2 ≠ u₁ ∧ b.1.1 ≠ uₘ := by
    intro b hb
    obtain ⟨p₁, p₂, _, _⟩ := walk_split_at_arc p hb
    have h1' : Relation.ReflTransGen D.Adj u₁ b.1.1 :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩
    have h2' : Relation.ReflTransGen D.Adj b.1.2 uₘ :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩
    exact ⟨fun heq ↦ false_of_cycle_mid hD b.2 (heq ▸ h1'),
      fun heq ↦ false_of_cycle_mid hD b.2 (heq ▸ h2')⟩
  have huniq₁ : ∀ a ∈ arcSetOfWalk p, ∀ b ∈ arcSetOfWalk p, a.1.1 = u₁ → b.1.1 = u₁ → b = a := by
    intro a ha b hb hau hbu
    by_contra hba
    obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_arc p ha
    rw [hsp, Set.mem_insert_iff, Set.mem_union] at hb
    rcases hb with rfl | hb₁ | hb₂
    · exact hba rfl
    · obtain ⟨_, q₂, _, _⟩ := walk_split_at_arc p₁ hb₁
      have hr : Relation.ReflTransGen D.Adj b.1.2 a.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
      rw [hau, ← hbu] at hr
      exact false_of_cycle_mid hD b.2 hr
    · obtain ⟨q₁, _, _, _⟩ := walk_split_at_arc p₂ hb₂
      have hr : Relation.ReflTransGen D.Adj a.1.2 b.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
      rw [hbu, ← hau] at hr
      exact false_of_cycle_mid hD a.2 hr
  have huniqm : ∀ a ∈ arcSetOfWalk p, ∀ b ∈ arcSetOfWalk p, a.1.2 = uₘ → b.1.2 = uₘ → b = a := by
    intro a ha b hb ham hbm
    by_contra hba
    obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_arc p ha
    rw [hsp, Set.mem_insert_iff, Set.mem_union] at hb
    rcases hb with rfl | hb₁ | hb₂
    · exact hba rfl
    · obtain ⟨_, q₂, _, _⟩ := walk_split_at_arc p₁ hb₁
      have hr : Relation.ReflTransGen D.Adj b.1.2 a.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
      exact false_of_cycle_mid hD a.2 (ham ▸ hbm ▸ hr)
    · obtain ⟨q₁, _, _, _⟩ := walk_split_at_arc p₂ hb₂
      have hr : Relation.ReflTransGen D.Adj a.1.2 b.1.1 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
      exact false_of_cycle_mid hD b.2 (hbm ▸ ham ▸ hr)
  obtain ⟨a₁, ha₁, ha₁_t⟩ := h1
  obtain ⟨aₘ, haₘ, haₘ_h⟩ := hm
  exact ⟨⟨a₁, ha₁, ha₁_t, fun b hb hbt ↦ huniq₁ a₁ ha₁ b hb ha₁_t hbt⟩,
    ⟨aₘ, haₘ, haₘ_h, fun b hb hbh ↦ huniqm aₘ haₘ b hb haₘ_h hbh⟩, hno⟩

lemma IsCorridorBetween.endpoints_unique {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ v₁ vₘ : N} {C : Set (Arc D)}
    (h1 : IsCorridorBetween D s t u₁ uₘ C) (h2 : IsCorridorBetween D s t v₁ vₘ C) :
    u₁ = v₁ ∧ uₘ = vₘ := by
  obtain ⟨⟨a₁, ha₁, ha₁_t, _⟩, ⟨aₘ, haₘ, haₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD h1
  obtain ⟨⟨b₁, hb₁, hb₁_t, _⟩, ⟨bₘ, hbₘ, hbₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD h2
  obtain ⟨p, _, _, hC1, _⟩ := h1
  obtain ⟨q, _, _, hC2, _⟩ := h2
  have hhead1 : ∀ x ∈ C,
      Relation.ReflTransGen D.Adj u₁ x.1.1 ∧ Relation.ReflTransGen D.Adj x.1.2 uₘ := by
    intro x hx; rw [hC1] at hx; obtain ⟨p₁, p₂, _, _⟩ := walk_split_at_arc p hx
    exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩
  have hhead2 : ∀ x ∈ C,
      Relation.ReflTransGen D.Adj v₁ x.1.1 ∧ Relation.ReflTransGen D.Adj x.1.2 vₘ := by
    intro x hx; rw [hC2] at hx; obtain ⟨q₁, q₂, _, _⟩ := walk_split_at_arc q hx
    exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩,
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩⟩
  refine ⟨hD.eq_of_reflTransGen (hb₁_t ▸ (hhead1 b₁ hb₁).1) (ha₁_t ▸ (hhead2 a₁ ha₁).1),
    hD.eq_of_reflTransGen (haₘ_h ▸ (hhead2 aₘ haₘ).2) (hbₘ_h ▸ (hhead1 bₘ hbₘ).2)⟩

/-- Any `s`–`t` path meeting a corridor contains the entire corridor. -/
theorem isSTPath_subset_of_inter_isCorridorBetween [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C P : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    (hP : IsSTPath D s t P) (hinter : (P ∩ C).Nonempty) : C ⊆ P := by
  obtain ⟨a, haP, haC⟩ := hinter
  obtain ⟨p, _, _, rfl, hred, hint, _⟩ := hC
  obtain ⟨p₁, p₂, hp, hsplit⟩ := walk_split_at_arc p haC
  have hp_verts : p.vertices = p₁.vertices.dropLast ++ (a.1.1 :: p₂.vertices) := by
    conv_lhs => rw [hp, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
  have hp₁_sub : ∀ w ∈ p₁.vertices, w ∈ p.vertices := fun w hw ↦ by
    have hdrop : p₁.vertices.dropLast ++ [a.1.1] = p₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq N ⟨D.AdjHom⟩ u₁ a.1.1 p₁
    rw [← hdrop, List.mem_append, List.mem_singleton] at hw
    rw [hp_verts, List.mem_append]
    rcases hw with hw | rfl
    · exact Or.inl hw
    · exact Or.inr List.mem_cons_self
  have hp₂_sub : ∀ w ∈ p₂.vertices, w ∈ p.vertices := fun w hw ↦ by
    rw [hp_verts, List.mem_append]
    exact Or.inr (List.mem_cons_of_mem _ hw)
  have hp₁_ne_um : ∀ w ∈ p₁.vertices, w ≠ uₘ := by
    intro w hw hwm
    have h1 : Relation.ReflTransGen D.Adj w a.1.1 := by
      obtain ⟨_, q₂, _⟩ := walk_split_at_vertex p₁ hw
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
    have h2 : Relation.ReflTransGen D.Adj a.1.2 uₘ :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩
    exact false_of_cycle_mid hD a.2 (h2.trans (hwm ▸ h1))
  have hp₂_ne_u1 : ∀ w ∈ p₂.vertices, w ≠ u₁ := by
    intro w hw hw1
    have h1 : Relation.ReflTransGen D.Adj u₁ a.1.1 :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩
    have h2 : Relation.ReflTransGen D.Adj a.1.2 w := by
      obtain ⟨q₁, _, _⟩ := walk_split_at_vertex p₂ hw
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
    exact false_of_cycle_mid hD a.2 ((hw1 ▸ h2).trans h1)
  have hsub₁ : arcSetOfWalk p₁ ⊆ P := by
    have haux : ∀ {z : N} (q : ArrowWalk D.AdjHom u₁ z),
        arcSetOfWalk q ⊆ arcSetOfWalk p →
        (∀ w ∈ q.vertices, w ≠ u₁ → redInDeg D s t w = 1) →
        (∃ c ∈ P, c.1.1 = z) → arcSetOfWalk q ⊆ P := by
      intro z q hq hdeg hc
      induction q with
      | nil => rw [arcSetOfWalk_nil]; exact empty_subset _
      | @cons w z' q' e ih =>
        change ArrowWalk D.AdjHom u₁ w at q'
        change D.AdjHom w z' at e
        let arc_e : Arc D := ⟨(w, z'), e.down⟩
        have he_mem : arc_e ∈ arcSetOfWalk (q'.cons e) := by
          rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
        have he_red : arc_e ∈ redArcs D s t := hred arc_e (hq he_mem)
        have hzs : z' ≠ s := by
          intro h
          have h0 := redInDeg_source_eq_zero hD s t
          have hpos := (redArcs_deg_pos he_red).1
          change 1 ≤ redInDeg D s t z' at hpos
          rw [h, h0] at hpos; omega
        have hz_ne_u₁ : z' ≠ u₁ := by
          intro h
          have h1 : Relation.ReflTransGen D.Adj u₁ w :=
            Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
          exact false_of_cycle_mid hD e.down (h ▸ h1)
        have hzin : redInDeg D s t z' = 1 :=
          hdeg z' (by rw [ArrowWalk.vertices_cons, List.concat_eq_append]; simp) hz_ne_u₁
        obtain ⟨c, hcP, hct⟩ := hc
        obtain ⟨b, hbP, hbh⟩ := (isSTPath_arc_at_vertex hD hP).2.2.2 z' ⟨c, hcP, Or.inl hct⟩ hzs
        have hbeq : b = arc_e := eq_of_redInDeg_eq_one hzin ⟨P, hP, hbP⟩ hbh he_red rfl
        have heP : arc_e ∈ P := hbeq ▸ hbP
        have ih' := ih (fun x hx ↦ hq (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hx))
          (fun v hv hv1 ↦ hdeg v (by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hv)
            hv1)
          ⟨arc_e, heP, rfl⟩
        intro x hx
        rw [arcSetOfWalk_cons, Set.mem_insert_iff] at hx
        exact hx.elim (fun h ↦ h ▸ heP) (fun h ↦ ih' h)
    exact haux p₁ (fun b hb ↦ by rw [hsplit]; exact Set.mem_insert_of_mem _ (Or.inl hb))
      (fun w hw hw1 ↦ (hint w (hp₁_sub w hw) hw1 (hp₁_ne_um w hw)).1) ⟨a, haP, rfl⟩
  have hsub₂ : arcSetOfWalk p₂ ⊆ P := by
    have haux : ∀ {z : N} (q : ArrowWalk D.AdjHom a.1.2 z),
        arcSetOfWalk q ⊆ arcSetOfWalk p →
        (∀ w ∈ q.vertices, w ≠ z → redOutDeg D s t w = 1) →
        arcSetOfWalk q ⊆ P ∧ ∃ c ∈ P, c.1.2 = z := by
      intro z q hq hdeg
      induction q with
      | nil => exact ⟨by rw [arcSetOfWalk_nil]; exact empty_subset _, ⟨a, haP, rfl⟩⟩
      | @cons w z' q' e ih =>
        change ArrowWalk D.AdjHom a.1.2 w at q'
        change D.AdjHom w z' at e
        let arc_e : Arc D := ⟨(w, z'), e.down⟩
        have he_mem : arc_e ∈ arcSetOfWalk (q'.cons e) := by
          rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
        have he_red : arc_e ∈ redArcs D s t := hred arc_e (hq he_mem)
        have hwt : w ≠ t := by
          intro h
          have h0 := redOutDeg_sink_eq_zero hD s t
          have hpos := (redArcs_deg_pos he_red).2
          change 1 ≤ redOutDeg D s t w at hpos
          rw [h, h0] at hpos; omega
        have hw_ne_z' : w ≠ z' := hD.isLoopless.ne_of_adj e.down
        have hwout : redOutDeg D s t w = 1 :=
          hdeg w (by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ q')) hw_ne_z'
        have hq'sub : arcSetOfWalk q' ⊆ arcSetOfWalk p := fun x hx ↦
          hq (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hx)
        have hq'deg : ∀ v ∈ q'.vertices, v ≠ w → redOutDeg D s t v = 1 := by
          intro v hv hvw
          refine hdeg v (by
            rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl hv) ?_
          intro hveq
          obtain ⟨_, r₂, _⟩ := walk_split_at_vertex q' hv
          have hr : Relation.ReflTransGen D.Adj v w :=
            Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩
          exact false_of_cycle_mid hD e.down (hveq ▸ hr)
        obtain ⟨ih_sub, c, hcP, hch⟩ := ih hq'sub hq'deg
        obtain ⟨b, hbP, hbt⟩ := (isSTPath_arc_at_vertex hD hP).2.2.1 w ⟨c, hcP, Or.inr hch⟩ hwt
        have hbeq : b = arc_e := eq_of_redOutDeg_eq_one hwout ⟨P, hP, hbP⟩ hbt he_red rfl
        have heP : arc_e ∈ P := hbeq ▸ hbP
        refine ⟨fun x hx ↦ ?_, ⟨arc_e, heP, rfl⟩⟩
        rw [arcSetOfWalk_cons, Set.mem_insert_iff] at hx
        exact hx.elim (fun h ↦ h ▸ heP) (fun h ↦ ih_sub h)
    exact (haux p₂ (fun b hb ↦ by rw [hsplit]; exact Set.mem_insert_of_mem _ (Or.inr hb))
      (fun w hw hwm ↦ (hint w (hp₂_sub w hw) (hp₂_ne_u1 w hw) hwm).2)).1
  intro b hb
  rw [hsplit, Set.mem_insert_iff, Set.mem_union] at hb
  rcases hb with rfl | hb | hb
  · exact haP
  · exact hsub₁ hb
  · exact hsub₂ hb

/-- Any `s`–`t` path meeting a corridor `C` contains `C`. -/
theorem isSTPath_subset_of_inter_isCorridor [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {C P : Set (Arc D)} (hC : IsCorridor D s t C) (hP : IsSTPath D s t P)
    (hinter : (P ∩ C).Nonempty) : C ⊆ P :=
  let ⟨_, _, hC'⟩ := hC; isSTPath_subset_of_inter_isCorridorBetween hD hC' hP hinter

/-- Splitting off the first arc of a positive-length walk in an acyclic digraph. -/
private lemma walk_uncons_of_pos {D : Digraph N} (hD : D.IsAcyclic) {u v : N}
    (p : ArrowWalk D.AdjHom u v) (hp : 0 < p.length) :
    ∃ (w : N) (e : D.AdjHom u w) (q : ArrowWalk D.AdjHom w v),
      p = ((ArrowWalk.nil u).cons e).comp q ∧
      q.length < p.length ∧ arcSetOfWalk p = insert ⟨(u, w), e.down⟩ (arcSetOfWalk q) := by
  have huv : u ≠ v := fun h ↦ by
    subst h
    exact hp.ne' (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD u p)
  obtain ⟨x, w, e, ha, hxu, _⟩ :=
    ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton u)
      (by simpa [Set.mem_singleton_iff] using huv.symm)
  rw [Set.mem_singleton_iff] at hxu
  subst hxu
  let a : Arc D := ⟨(x, w), e.down⟩
  have ha_mem : a ∈ arcSetOfWalk p := (mem_arcSetOfWalk_iff p a).mpr ha
  obtain ⟨p₁, p₂, hp_eq, hsplit⟩ := walk_split_at_arc p ha_mem
  have hp₁_len : p₁.length = 0 :=
    Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD x p₁
  cases p₁ with
  | cons _ _ => simp at hp₁_len
  | nil =>
    have hp_eq' : p = ((ArrowWalk.nil x).cons e).comp p₂ := by
      simpa [ArrowWalk.comp, ArrowWalk.nil, @Quiver.Path.nil_comp N ⟨D.AdjHom⟩] using hp_eq
    have hlen : p₂.length < p.length := by
      have hlen' := congrArg (fun r : ArrowWalk D.AdjHom x v ↦ r.length) hp_eq'
      dsimp only [ArrowWalk.length, ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons] at hlen' ⊢
      rw [@Quiver.Path.length_comp N ⟨D.AdjHom⟩, @Quiver.Path.length_cons N ⟨D.AdjHom⟩,
        @Quiver.Path.length_nil N ⟨D.AdjHom⟩] at hlen'
      omega
    refine ⟨w, e, p₂, hp_eq', hlen, ?_⟩
    rw [hsplit, arcSetOfWalk_nil, Set.empty_union]

/-- Reachability from endpoints for any vertex on an `ArrowWalk`. -/
lemma reach_of_mem_vertices {D : Digraph N} {u v w : N}
    (p : ArrowWalk D.AdjHom u v) (hw : w ∈ p.vertices) :
    Relation.ReflTransGen D.Adj u w ∧ Relation.ReflTransGen D.Adj w v := by
  obtain ⟨p₁, p₂, _⟩ := walk_split_at_vertex p hw
  exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩,
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩⟩

/-- Two corridors sharing an arc are equal. -/
theorem corridor_eq_of_mem {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {C₁ C₂ : Set (Arc D)} (h1 : IsCorridor D s t C₁) (h2 : IsCorridor D s t C₂)
    {a : Arc D} (ha1 : a ∈ C₁) (ha2 : a ∈ C₂) : C₁ = C₂ := by
  have hsub : ∀ {X Y : Set (Arc D)}, IsCorridor D s t X → IsCorridor D s t Y →
      a ∈ X → a ∈ Y → X ⊆ Y := by
    intro X Y ⟨u₁, uₘ, hp, _, _, hX, hred1, hint1, _, _⟩
      ⟨v₁, vₘ, hq, _, _, hY, hred2, hint2, hmax2_l, hmax2_r⟩ haX haY
    subst hX hY
    obtain ⟨p₁, p₂, hp_eq, hsp1⟩ := walk_split_at_arc hp haX
    obtain ⟨q₁, q₂, hq_eq, hsp2⟩ := walk_split_at_arc hq haY
    have hp_verts : hp.vertices = p₁.vertices.dropLast ++ (a.1.1 :: p₂.vertices) := by
      conv_lhs => rw [hp_eq, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    have hq_verts : hq.vertices = q₁.vertices.dropLast ++ (a.1.1 :: q₂.vertices) := by
      conv_lhs => rw [hq_eq, ArrowWalk.vertices_comp, ArrowWalk.vertices_nil_cons_comp]
    have hp₁_sub : ∀ w ∈ p₁.vertices, w ∈ hp.vertices := fun w hw ↦ by
      have hd : p₁.vertices.dropLast ++ [a.1.1] = p₁.vertices :=
        @Quiver.Path.dropLast_append_end_eq N ⟨D.AdjHom⟩ u₁ a.1.1 p₁
      rw [← hd, List.mem_append, List.mem_singleton] at hw
      rw [hp_verts, List.mem_append]
      rcases hw with hw | rfl
      · exact Or.inl hw
      · exact Or.inr List.mem_cons_self
    have hp₂_sub : ∀ w ∈ p₂.vertices, w ∈ hp.vertices := fun w hw ↦ by
      rw [hp_verts, List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ hw)
    have hback : ∀ {z : N} (r₁ : ArrowWalk D.AdjHom u₁ z) (r₂ : ArrowWalk D.AdjHom v₁ z),
        arcSetOfWalk r₁ ⊆ arcSetOfWalk hp → arcSetOfWalk r₂ ⊆ arcSetOfWalk hq →
        (∀ w ∈ r₁.vertices, w ≠ u₁ → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) →
        z ∈ hp.vertices → z ∈ hq.vertices → arcSetOfWalk r₁ ⊆ arcSetOfWalk r₂ := by
      intro z r₁
      induction r₁ with
      | nil => intro _ _ _ _ _ _; rw [arcSetOfWalk_nil]; exact empty_subset _
      | @cons w₁ z' r₁' e₁ ih =>
        change ArrowWalk D.AdjHom u₁ w₁ at r₁'; change D.AdjHom w₁ z' at e₁
        intro r₂ hr₁ hr₂ hdeg1 hzp hzq
        cases r₂ with
        | nil =>
          have hne : v₁ ≠ u₁ := fun h ↦
            false_of_cycle_mid hD e₁.down (h ▸ (reach_of_mem_vertices r₁'
              (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ r₁')).1)
          have hdeg := hdeg1 v₁ (by rw [ArrowWalk.vertices_cons, List.concat_eq_append]; simp) hne
          exfalso; rcases hmax2_l with h | h <;> [exact h hdeg.1; exact h hdeg.2]
        | @cons w₂ _ r₂' e₂ =>
          change ArrowWalk D.AdjHom v₁ w₂ at r₂'; change D.AdjHom w₂ z' at e₂
          let a₁ : Arc D := ⟨(w₁, z'), e₁.down⟩
          let a₂ : Arc D := ⟨(w₂, z'), e₂.down⟩
          have ha₁_m : a₁ ∈ arcSetOfWalk (r₁'.cons e₁) := by
            rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
          have ha₂_m : a₂ ∈ arcSetOfWalk (r₂'.cons e₂) := by
            rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
          have hne : z' ≠ u₁ := fun h ↦
            false_of_cycle_mid hD e₁.down (h ▸ (reach_of_mem_vertices r₁'
              (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ r₁')).1)
          have hz_in1 := (hdeg1 z' (by rw [ArrowWalk.vertices_cons, List.concat_eq_append]; simp)
            hne).1
          have hw_eq : w₁ = w₂ := congrArg (fun x : Arc D ↦ x.1.1)
            (eq_of_redInDeg_eq_one hz_in1 (hred1 a₁ (hr₁ ha₁_m)) rfl (hred2 a₂ (hr₂ ha₂_m)) rfl)
          subst hw_eq
          have hrec := ih r₂'
            (fun b hb ↦ hr₁ (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hb))
            (fun b hb ↦ hr₂ (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hb))
            (fun w hw hw1 ↦ hdeg1 w (by
              rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
              exact Or.inl hw) hw1)
            (endpoints_mem_walk (hr₁ ha₁_m)).1 (endpoints_mem_walk (hr₂ ha₂_m)).1
          intro b hb
          rw [arcSetOfWalk_cons, Set.mem_insert_iff] at hb ⊢
          rcases hb with rfl | hb
          · exact Or.inl (by rw [Subsingleton.elim e₁ e₂])
          · exact Or.inr (hrec hb)
    have hf_aux : ∀ (n : ℕ) {z : N} (r₁ : ArrowWalk D.AdjHom z uₘ) (r₂ : ArrowWalk D.AdjHom z vₘ),
        r₁.length ≤ n → arcSetOfWalk r₁ ⊆ arcSetOfWalk hp → arcSetOfWalk r₂ ⊆ arcSetOfWalk hq →
        (∀ w ∈ r₁.vertices, w ≠ uₘ → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) →
        z ∈ hp.vertices → z ∈ hq.vertices → arcSetOfWalk r₁ ⊆ arcSetOfWalk r₂ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z r₁ r₂ hlen hr₁ hr₂ hdeg1 hzp hzq
        rcases Nat.eq_zero_or_pos r₁.length with hr₁0 | hr₁_pos
        · cases r₁ with
          | nil => rw [arcSetOfWalk_nil]; exact empty_subset _
          | cons _ _ => simp at hr₁0
        · obtain ⟨w₁, e₁, t₁, hcomp1, hlt1, hsp_t1⟩ := walk_uncons_of_pos hD r₁ hr₁_pos
          have hne1 : z ≠ uₘ := fun h ↦
            false_of_cycle_mid hD e₁.down (h ▸ (reach_of_mem_vertices t₁
              (@Quiver.Path.start_mem_vertices N ⟨D.AdjHom⟩ _ _ t₁)).2)
          have hdeg1' := hdeg1 z (@Quiver.Path.start_mem_vertices N ⟨D.AdjHom⟩ _ _ r₁) hne1
          rcases Nat.eq_zero_or_pos r₂.length with hr₂0 | hr₂_pos
          · cases r₂ with
            | nil => exfalso; rcases hmax2_r with h | h <;> [exact h hdeg1'.1; exact h hdeg1'.2]
            | cons _ _ => simp at hr₂0
          · obtain ⟨w₂, e₂, t₂, _, _, hsp_t2⟩ := walk_uncons_of_pos hD r₂ hr₂_pos
            let a₁ : Arc D := ⟨(z, w₁), e₁.down⟩
            let a₂ : Arc D := ⟨(z, w₂), e₂.down⟩
            have ha₁_r : a₁ ∈ arcSetOfWalk r₁ := by rw [hsp_t1]; exact Set.mem_insert _ _
            have ha₂_r : a₂ ∈ arcSetOfWalk r₂ := by rw [hsp_t2]; exact Set.mem_insert _ _
            have hw_eq : w₁ = w₂ := congrArg (fun x : Arc D ↦ x.1.2)
              (eq_of_redOutDeg_eq_one hdeg1'.2 (hred1 a₁ (hr₁ ha₁_r)) rfl
                (hred2 a₂ (hr₂ ha₂_r)) rfl)
            subst hw_eq
            have hrec := ih t₁.length (Nat.lt_of_lt_of_le hlt1 hlen) t₁ t₂ le_rfl
              (fun x hx ↦ hr₁ (by rw [hsp_t1]; exact Set.mem_insert_of_mem _ hx))
              (fun x hx ↦ hr₂ (by rw [hsp_t2]; exact Set.mem_insert_of_mem _ hx))
              (fun w hw hwm ↦ hdeg1 w (by
                rw [hcomp1, ArrowWalk.vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hw) hwm)
              (endpoints_mem_walk (hr₁ ha₁_r)).2 (endpoints_mem_walk (hr₂ ha₂_r)).2
            intro b hb
            rw [hsp_t1, Set.mem_insert_iff] at hb
            rw [hsp_t2, Set.mem_insert_iff]
            rcases hb with rfl | hb
            · exact Or.inl (by rw [Subsingleton.elim e₁ e₂])
            · exact Or.inr (hrec hb)
    have h1sub := hback p₁ q₁
      (fun b hb ↦ by rw [hsp1]; exact Set.mem_insert_of_mem _ (Or.inl hb))
      (fun b hb ↦ by rw [hsp2]; exact Set.mem_insert_of_mem _ (Or.inl hb))
      (fun w hw hw1 ↦ hint1 w (hp₁_sub w hw) hw1 (fun hm ↦
        false_of_cycle_mid hD a.2 ((reach_of_mem_vertices p₂
          (@Quiver.Path.start_mem_vertices N ⟨D.AdjHom⟩ _ _ p₂)).2.trans
          (hm ▸ (reach_of_mem_vertices p₁ hw).2))))
      (endpoints_mem_walk haX).1 (endpoints_mem_walk haY).1
    have h2sub := hf_aux p₂.length p₂ q₂ le_rfl
      (fun b hb ↦ by rw [hsp1]; exact Set.mem_insert_of_mem _ (Or.inr hb))
      (fun b hb ↦ by rw [hsp2]; exact Set.mem_insert_of_mem _ (Or.inr hb))
      (fun w hw hwm ↦ hint1 w (hp₂_sub w hw) (fun h1 ↦
        false_of_cycle_mid hD a.2 ((h1 ▸ (reach_of_mem_vertices p₂ hw).1).trans
          (reach_of_mem_vertices p₁
            (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ p₁)).1)) hwm)
      (endpoints_mem_walk haX).2 (endpoints_mem_walk haY).2
    intro b hb
    rw [hsp1, Set.mem_insert_iff, Set.mem_union] at hb
    rw [hsp2, Set.mem_insert_iff, Set.mem_union]
    rcases hb with rfl | hb | hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h1sub hb))
    · exact Or.inr (Or.inr (h2sub hb))
  exact Subset.antisymm (hsub h1 h2 ha1 ha2) (hsub h2 h1 ha2 ha1)

/-- A reduced arc belongs to at least one corridor. -/
theorem exists_isCorridor_of_mem_redArcs [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a : Arc D} (ha : a ∈ redArcs D s t) :
    ∃ C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  have hpath_le : ∀ {x y : N} (q : ArrowWalk D.AdjHom x y), q.length < Fintype.card N := by
    intro x y q
    have hcard := ((ArrowWalk.isPath_def q).mp (hD.isPath_arrowWalk q)).length_le_card
    rwa [@Quiver.Path.vertices_length N ⟨D.AdjHom⟩ _ _ q] at hcard
  have hleft : ∀ (k : ℕ) {x y : N} (q : ArrowWalk D.AdjHom x y), Fintype.card N - q.length ≤ k →
      0 < q.length → a ∈ arcSetOfWalk q → arcSetOfWalk q ⊆ redArcs D s t →
      (∀ w ∈ q.vertices, w ≠ x → w ≠ y → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) →
      ∃ (u₁ : N) (q' : ArrowWalk D.AdjHom u₁ y), 0 < q'.length ∧ a ∈ arcSetOfWalk q' ∧
        arcSetOfWalk q' ⊆ redArcs D s t ∧
        (∀ w ∈ q'.vertices, w ≠ u₁ → w ≠ y → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) ∧
        (redInDeg D s t u₁ ≠ 1 ∨ redOutDeg D s t u₁ ≠ 1) := by
    intro k; induction k with
    | zero => intro x y q hk; have := hpath_le q; omega
    | succ k ih =>
      intro x y q hk hpos haq hred hint
      by_cases hmax : redInDeg D s t x ≠ 1 ∨ redOutDeg D s t x ≠ 1
      · exact ⟨x, q, hpos, haq, hred, hint, hmax⟩
      · push Not at hmax
        obtain ⟨b, hb_red, hb_h⟩ :=
          Set.nonempty_of_ncard_ne_zero (by rw [← redInDeg_def, hmax.1]; omega)
        let b' : Arc D := ⟨(b.1.1, x), hb_h ▸ b.2⟩
        have hb'_red : b' ∈ redArcs D s t :=
          (by ext <;> simp [b', hb_h] : b' = b) ▸ hb_red
        let q' : ArrowWalk D.AdjHom b.1.1 y := ((ArrowWalk.nil b.1.1).cons ⟨hb_h ▸ b.2⟩).comp q
        have hq'_len : q'.length = q.length + 1 := by
          dsimp only [q', ArrowWalk.length, ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons]
          rw [@Quiver.Path.length_comp N ⟨D.AdjHom⟩, @Quiver.Path.length_cons N ⟨D.AdjHom⟩,
            @Quiver.Path.length_nil N ⟨D.AdjHom⟩]; omega
        have hq'_sub : arcSetOfWalk q' = insert b' (arcSetOfWalk q) := by
          dsimp only [q']; rw [arcSetOfWalk_comp, arcSetOfWalk_cons, arcSetOfWalk_nil]
          ext c; simp [b']
        have hq'_verts : q'.vertices = b.1.1 :: q.vertices := ArrowWalk.vertices_nil_cons_comp _ _
        refine ih q' (by have := hpath_le q'; omega) (by omega)
          (by rw [hq'_sub]; exact Set.mem_insert_of_mem _ haq)
          (by rw [hq'_sub]; exact Set.insert_subset hb'_red hred) ?_
        intro w hw hwb hwy
        rw [hq'_verts, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact absurd rfl hwb
        · by_cases hwx : w = x
          · subst hwx; exact hmax
          · exact hint w hw hwx hwy
  have hright : ∀ (k : ℕ) {u₁ y : N} (q : ArrowWalk D.AdjHom u₁ y), Fintype.card N - q.length ≤ k →
      0 < q.length → a ∈ arcSetOfWalk q → arcSetOfWalk q ⊆ redArcs D s t →
      (∀ w ∈ q.vertices, w ≠ u₁ → w ≠ y → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) →
      (redInDeg D s t u₁ ≠ 1 ∨ redOutDeg D s t u₁ ≠ 1) →
      ∃ (uₘ : N) (q' : ArrowWalk D.AdjHom u₁ uₘ),
        IsCorridorBetween D s t u₁ uₘ (arcSetOfWalk q') ∧ a ∈ arcSetOfWalk q' := by
    intro k; induction k with
    | zero => intro u₁ y q hk; have := hpath_le q; omega
    | succ k ih =>
      intro u₁ y q hk hpos haq hred hint hmax1
      by_cases hmax : redInDeg D s t y ≠ 1 ∨ redOutDeg D s t y ≠ 1
      · exact ⟨y, q, ⟨q, hpos, hD.isPath_arrowWalk q, rfl, hred, hint, hmax1, hmax⟩, haq⟩
      · push Not at hmax
        obtain ⟨b, hb_red, hb_t⟩ :=
          Set.nonempty_of_ncard_ne_zero (by rw [← redOutDeg_def, hmax.2]; omega)
        let b' : Arc D := ⟨(y, b.1.2), hb_t ▸ b.2⟩
        have hb'_red : b' ∈ redArcs D s t := (by ext <;> simp [b', hb_t] : b' = b) ▸ hb_red
        let q' : ArrowWalk D.AdjHom u₁ b.1.2 := q.cons ⟨hb_t ▸ b.2⟩
        have hq'_len : q'.length = q.length + 1 := by
          dsimp only [q', ArrowWalk.length, ArrowWalk.cons]
          exact @Quiver.Path.length_cons N ⟨D.AdjHom⟩ u₁ y b.1.2 q ⟨hb_t ▸ b.2⟩
        have hq'_sub : arcSetOfWalk q' = insert b' (arcSetOfWalk q) := by
          dsimp only [q']; rw [arcSetOfWalk_cons]
        refine ih q' (by have := hpath_le q'; omega) (by omega)
          (by rw [hq'_sub]; exact Set.mem_insert_of_mem _ haq)
          (by rw [hq'_sub]; exact Set.insert_subset hb'_red hred) ?_ hmax1
        intro w hw hwu hwb
        have hw' : w ∈ q.vertices ∨ w = b.1.2 := by
          simpa [q', ArrowWalk.vertices_cons, List.concat_eq_append] using hw
        rcases hw' with hw | rfl
        · by_cases hwy : w = y
          · subst hwy; exact hmax
          · exact hint w hw hwu hwy
        · exact absurd rfl hwb
  let q₀ : ArrowWalk D.AdjHom a.1.1 a.1.2 := (ArrowWalk.nil a.1.1).cons ⟨a.2⟩
  have haq₀ : a ∈ arcSetOfWalk q₀ := by
    dsimp only [q₀]; rw [arcSetOfWalk_cons, arcSetOfWalk_nil]; exact Set.mem_insert _ _
  have hsub₀ : arcSetOfWalk q₀ ⊆ redArcs D s t := fun b hb ↦ by
    dsimp only [q₀] at hb
    rw [arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff, Set.mem_empty_iff_false,
      or_false] at hb; exact hb ▸ ha
  have hint₀ : ∀ w ∈ q₀.vertices, w ≠ a.1.1 → w ≠ a.1.2 →
      redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1 := fun w hw hw1 hw2 ↦ by
    dsimp only [q₀] at hw
    rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
      List.singleton_append, List.mem_cons, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> contradiction
  obtain ⟨u₁, q₁, hpos₁, haq₁, hred₁, hint₁, hmax₁⟩ :=
    hleft (Fintype.card N) q₀ (Nat.sub_le _ _) (by simp [q₀]) haq₀ hsub₀ hint₀
  obtain ⟨uₘ, q₂, hcorr, haq₂⟩ :=
    hright (Fintype.card N) q₁ (Nat.sub_le _ _) hpos₁ haq₁ hred₁ hint₁ hmax₁
  exact ⟨arcSetOfWalk q₂, ⟨u₁, uₘ, hcorr⟩, haq₂⟩

/-- Every reduced arc belongs to a unique corridor. -/
theorem existsUnique_isCorridor_of_mem_redArcs [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a : Arc D} (ha : a ∈ redArcs D s t) :
    ∃! C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C := by
  obtain ⟨C, hC, haC⟩ := exists_isCorridor_of_mem_redArcs hD ha
  exact ⟨C, ⟨hC, haC⟩, fun C' ⟨hC', haC'⟩ ↦ corridor_eq_of_mem hD hC' hC haC' haC⟩

/-- The unique corridor containing a reduced arc `a` (and `∅` otherwise). -/
noncomputable def corridorOf (D : Digraph N) (s t : N) (a : Arc D) : Set (Arc D) :=
  let _ : Decidable (∃ C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C) := Classical.propDecidable _
  if h : ∃ C : Set (Arc D), IsCorridor D s t C ∧ a ∈ C then Classical.choose h else ∅

/-- Initial node of the corridor containing `a` (or `a.1.1` if `a` is not in any corridor). -/
noncomputable def corridorInit (D : Digraph N) (s t : N) (a : Arc D) : N :=
  let _ : Decidable (∃ u₁ uₘ, IsCorridorBetween D s t u₁ uₘ (corridorOf D s t a)) :=
    Classical.propDecidable _
  if h : ∃ u₁ uₘ, IsCorridorBetween D s t u₁ uₘ (corridorOf D s t a) then
    Classical.choose h else a.1.1

/-- Terminal node of the corridor containing `a` (or `a.1.2` if `a` is not in any corridor). -/
noncomputable def corridorTerm (D : Digraph N) (s t : N) (a : Arc D) : N :=
  let _ : Decidable (∃ u₁ uₘ, IsCorridorBetween D s t u₁ uₘ (corridorOf D s t a)) :=
    Classical.propDecidable _
  if h : ∃ u₁ uₘ, IsCorridorBetween D s t u₁ uₘ (corridorOf D s t a) then
    Classical.choose (Classical.choose_spec h) else a.1.2

lemma corridorOf_spec [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a : Arc D} (ha : a ∈ redArcs D s t) :
    IsCorridorBetween D s t (corridorInit D s t a) (corridorTerm D s t a) (corridorOf D s t a) ∧
      a ∈ corridorOf D s t a := by
  have hex := exists_isCorridor_of_mem_redArcs hD ha
  have hC : IsCorridor D s t (corridorOf D s t a) ∧ a ∈ corridorOf D s t a := by
    dsimp only [corridorOf]; split_ifs; exact Classical.choose_spec hex
  have hhex : ∃ u₁ uₘ, IsCorridorBetween D s t u₁ uₘ (corridorOf D s t a) := hC.1
  have hinit : corridorInit D s t a = Classical.choose hhex := by
    dsimp only [corridorInit]; split_ifs; rfl
  have hterm : corridorTerm D s t a = Classical.choose (Classical.choose_spec hhex) := by
    dsimp only [corridorTerm]; split_ifs; rfl
  rw [hinit, hterm]
  exact ⟨Classical.choose_spec (Classical.choose_spec hhex), hC.2⟩

lemma corridorOf_eq_of_mem [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {C : Set (Arc D)} (hC : IsCorridor D s t C) {a : Arc D} (ha : a ∈ C) :
    corridorOf D s t a = C := by
  have hc := corridorOf_spec hD (hC.subset_redArcs ha)
  exact corridor_eq_of_mem hD ⟨_, _, hc.1⟩ hC hc.2 ha

lemma corridorOf_eq_iff [Finite N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {a b : Arc D} (ha : a ∈ redArcs D s t) (hb : b ∈ redArcs D s t) :
    corridorOf D s t a = corridorOf D s t b ↔ b ∈ corridorOf D s t a :=
  ⟨fun h ↦ h ▸ (corridorOf_spec hD hb).2, fun h ↦ by
    have hca := corridorOf_spec hD ha; have hcb := corridorOf_spec hD hb
    exact corridor_eq_of_mem hD ⟨_, _, hca.1⟩ ⟨_, _, hcb.1⟩ h hcb.2⟩

lemma isCorridorBetween_corridorInit_term [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    {a : Arc D} (ha : a ∈ C) :
    corridorInit D s t a = u₁ ∧ corridorTerm D s t a = uₘ := by
  have hc := corridorOf_spec hD (hC.subset_redArcs ha)
  rw [corridorOf_eq_of_mem hD ⟨u₁, uₘ, hC⟩ ha] at hc
  exact hc.1.endpoints_unique hD hC

lemma isGoodCorridor_iff {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C) :
    IsGoodCorridor D s t C ↔ 2 ≤ redOutDeg D s t u₁ ∧ 2 ≤ redInDeg D s t uₘ :=
  ⟨fun ⟨_, _, hv, hv1, hvm⟩ ↦ by obtain ⟨rfl, rfl⟩ := hv.endpoints_unique hD hC; exact ⟨hv1, hvm⟩,
    fun h ↦ ⟨u₁, uₘ, hC, h.1, h.2⟩⟩

lemma isGoodArc_iff [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a : Arc D} (ha : a ∈ redArcs D s t) :
    IsGoodArc D s t a ↔
      2 ≤ redOutDeg D s t (corridorInit D s t a) ∧
        2 ≤ redInDeg D s t (corridorTerm D s t a) := by
  have hc := corridorOf_spec hD ha
  refine ⟨fun ⟨C, hC, haC, hgood⟩ ↦ ?_,
    fun h ↦ ⟨corridorOf D s t a, ⟨_, _, hc.1⟩, hc.2, _, _, hc.1, h⟩⟩
  rw [← corridorOf_eq_of_mem hD hC haC] at hgood
  exact (isGoodCorridor_iff hD hc.1).mp hgood

/-- Flow conservation implies constant flow along every corridor (`EQ_equalities`). -/
theorem eq_equalities [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {C : Set (Arc D)} (hC : IsCorridor D s t C) {x : Arc D → ℝ}
    (hx_off : ∀ e, e ∉ redArcs D s t → x e = 0)
    (hx_cons : ∀ v ∈ redNodes D s t, v ≠ s → v ≠ t → netOutflow x v = 0)
    {a b : Arc D} (ha : a ∈ C) (hb : b ∈ C) : x a = x b := by
  obtain ⟨u₁, uₘ, p, _, _, rfl, hred, hint, _, _⟩ := hC
  have hconst : ∀ {z : N} (q : ArrowWalk D.AdjHom u₁ z), arcSetOfWalk q ⊆ arcSetOfWalk p →
      (∀ w ∈ q.vertices, w ≠ u₁ → w ≠ z → redInDeg D s t w = 1 ∧ redOutDeg D s t w = 1) →
      ∀ c₁ ∈ arcSetOfWalk q, ∀ c₂ ∈ arcSetOfWalk q, x c₁ = x c₂ := by
    intro z q; induction q with
    | nil => simp [arcSetOfWalk_nil]
    | @cons w z' q' e ih =>
      change ArrowWalk D.AdjHom u₁ w at q'; change D.AdjHom w z' at e
      intro hq hdeg c₁ hc₁ c₂ hc₂
      let arc_e : Arc D := ⟨(w, z'), e.down⟩
      have he_mem : arc_e ∈ arcSetOfWalk (q'.cons e) := by
        rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
      have he_red := hred arc_e (hq he_mem)
      have hq'sub : arcSetOfWalk q' ⊆ arcSetOfWalk p := fun y hy ↦
        hq (by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hy)
      have ih' := ih hq'sub fun v hv hv1 hvw ↦ hdeg v (by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact Or.inl hv)
        hv1 (fun hveq ↦ false_of_cycle_mid hD e.down (hveq ▸ (reach_of_mem_vertices q' hv).2))
      cases q' with
      | nil =>
        rw [arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff, Set.mem_empty_iff_false,
          or_false] at hc₁ hc₂
        rw [hc₁, hc₂]
      | @cons u w' q'' e' =>
        change ArrowWalk D.AdjHom u₁ u at q''; change D.AdjHom u w at e'
        let arc_e' : Arc D := ⟨(u, w), e'.down⟩
        have he'_mem : arc_e' ∈ arcSetOfWalk (q''.cons e') := by
          rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _
        have hwu₁ : w ≠ u₁ := fun h ↦ false_of_cycle_mid hD e'.down
          (h ▸ (reach_of_mem_vertices q'' (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ q'')).1)
        have hwdeg := hdeg w (by
          rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
          exact Or.inl (@Quiver.Path.end_mem_vertices N ⟨D.AdjHom⟩ _ _ (q''.cons e')))
          hwu₁ (hD.isLoopless.ne_of_adj e.down)
        have hws : w ≠ s := fun h ↦ by
          have := redInDeg_source_eq_zero hD s t; rw [h, this] at hwdeg; omega
        have hwt : w ≠ t := fun h ↦ by
          have := redOutDeg_sink_eq_zero hD s t; rw [h, this] at hwdeg; omega
        have hstep : x arc_e' = x arc_e := eq_of_redDeg_one_one hx_off
          (hx_cons w ⟨arc_e, he_red, Or.inl rfl⟩ hws hwt) hwdeg.1 hwdeg.2
          (hred arc_e' (hq'sub he'_mem)) rfl he_red rfl
        have hlast : ∀ c ∈ arcSetOfWalk ((q''.cons e').cons e), x c = x arc_e := fun c hc ↦ by
          rw [arcSetOfWalk_cons, Set.mem_insert_iff] at hc
          exact hc.elim (fun h ↦ h ▸ rfl) fun hc' ↦ (ih' c hc' arc_e' he'_mem).trans hstep
        exact (hlast c₁ hc₁).trans (hlast c₂ hc₂).symm
  exact hconst p Subset.rfl hint a ha b hb

/-- Flow conservation on `flowPolytope D s t` implies constant flow along every corridor. -/
theorem eq_equalities_flowPolytope [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {C : Set (Arc D)} (hC : IsCorridor D s t C) {x : Arc D → ℝ} (hx : x ∈ flowPolytope D s t)
    {a b : Arc D} (ha : a ∈ C) (hb : b ∈ C) : x a = x b :=
  eq_equalities hD hC (fun _ he ↦ flowPolytope_eq_zero_of_notMem_redArcs hD hx he)
    (fun v _ hvs hvt ↦ hx.2.1 v hvs hvt) ha hb

/-- Splitting an `s`–`t` walk `p` whose arc set contains a corridor `C` from `u₁` to `uₘ` into
prefix `s →* u₁`, corridor `C`, and suffix `uₘ →* t`. -/
lemma isSTPath_split_at_corridor {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    (p : ArrowWalk D.AdjHom s t) (hpP : IsSTPath D s t (arcSetOfWalk p))
    (hsub : C ⊆ arcSetOfWalk p) :
    ∃ (p₁ : ArrowWalk D.AdjHom s u₁) (p₂ : ArrowWalk D.AdjHom uₘ t),
      u₁ ∈ p.vertices ∧ uₘ ∈ p.vertices ∧
      arcSetOfWalk p = arcSetOfWalk p₁ ∪ C ∪ arcSetOfWalk p₂ ∧
      (∀ b ∈ arcSetOfWalk p₁, Relation.ReflTransGen D.Adj b.1.2 u₁) ∧
      (∀ b ∈ arcSetOfWalk p₂, Relation.ReflTransGen D.Adj uₘ b.1.1) := by
  obtain ⟨⟨a₁, ha₁, ha₁_t, _⟩, ⟨aₘ, haₘ, haₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hC
  have hu₁ : u₁ ∈ p.vertices := ha₁_t ▸ (endpoints_mem_walk (hsub ha₁)).1
  obtain ⟨p₁, q, _, hsp₁⟩ := walk_split_at_vertex p hu₁
  have haₘ_q : aₘ ∈ arcSetOfWalk q := by
    have hmem := hsub haₘ; rw [hsp₁, Set.mem_union] at hmem
    refine hmem.resolve_left fun h ↦ ?_
    obtain ⟨_, _, _, _⟩ := walk_split_at_arc p₁ h
    have h1 : Relation.ReflTransGen D.Adj aₘ.1.2 u₁ :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨Classical.choose (Classical.choose_spec
        (walk_split_at_arc p₁ h))⟩
    obtain ⟨pC, _, _, hCeq, _⟩ := hC
    rw [hCeq] at haₘ
    exact false_of_cycle_mid hD aₘ.2
      (h1.trans (reach_of_mem_vertices pC (endpoints_mem_walk haₘ).1).1)
  have huₘ_q : uₘ ∈ q.vertices := haₘ_h ▸ (endpoints_mem_walk haₘ_q).2
  have huₘ_p : uₘ ∈ p.vertices := haₘ_h ▸ (endpoints_mem_walk (hsub haₘ)).2
  obtain ⟨pM, p₂, _, hsp₂⟩ := walk_split_at_vertex q huₘ_q
  obtain ⟨pC, _, _, rfl, _⟩ := hC
  have huniq_out := (isSTPath_arc_at_vertex hD hpP).1
  have hpMC : arcSetOfWalk pM = arcSetOfWalk pC := by
    have haux : ∀ (n : ℕ) {z : N} (r₁ r₂ : ArrowWalk D.AdjHom z uₘ), r₁.length ≤ n →
        arcSetOfWalk r₁ ⊆ arcSetOfWalk p → arcSetOfWalk r₂ ⊆ arcSetOfWalk p →
        arcSetOfWalk r₁ = arcSetOfWalk r₂ := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z r₁ r₂ hlen hr₁ hr₂
        rcases Nat.eq_zero_or_pos r₁.length with h10 | h1pos
        · cases r₁ with
          | nil =>
            rcases Nat.eq_zero_or_pos r₂.length with h20 | h2pos
            · cases r₂ with | nil => rfl | cons _ _ => simp at h20
            · obtain ⟨w, e, t₂, _, _, ht₂⟩ := walk_uncons_of_pos hD r₂ h2pos
              exact absurd ((reach_of_mem_vertices t₂ (@Quiver.Path.start_mem_vertices N
                ⟨D.AdjHom⟩ _ _ t₂)).2) (fun h ↦ false_of_cycle_mid hD e.down h)
          | cons _ _ => simp at h10
        · obtain ⟨w₁, e₁, t₁, _, hlt1, hs1⟩ := walk_uncons_of_pos hD r₁ h1pos
          rcases Nat.eq_zero_or_pos r₂.length with h20 | h2pos
          · cases r₂ with
            | nil =>
              exact absurd ((reach_of_mem_vertices t₁ (@Quiver.Path.start_mem_vertices N
                ⟨D.AdjHom⟩ _ _ t₁)).2) (fun h ↦ false_of_cycle_mid hD e₁.down h)
            | cons _ _ => simp at h20
          · obtain ⟨w₂, e₂, t₂, _, _, hs2⟩ := walk_uncons_of_pos hD r₂ h2pos
            have heq : (⟨(z, w₁), e₁.down⟩ : Arc D) = ⟨(z, w₂), e₂.down⟩ :=
              huniq_out _ (hr₁ (by rw [hs1]; exact Set.mem_insert _ _)) _
                (hr₂ (by rw [hs2]; exact Set.mem_insert _ _)) rfl
            have hw : w₁ = w₂ := congrArg (fun x : Arc D ↦ x.1.2) heq
            subst hw
            have hrec := ih t₁.length (Nat.lt_of_lt_of_le hlt1 hlen) t₁ t₂ le_rfl
              (fun b hb ↦ hr₁ (by rw [hs1]; exact Set.mem_insert_of_mem _ hb))
              (fun b hb ↦ hr₂ (by rw [hs2]; exact Set.mem_insert_of_mem _ hb))
            rw [hs1, hs2, hrec, Subsingleton.elim e₁ e₂]
    refine haux pM.length pM pC le_rfl ?_ hsub
    intro b hb; rw [hsp₁, hsp₂]; exact Or.inr (Or.inl hb)
  refine ⟨p₁, p₂, hu₁, huₘ_p, ?_, ?_, ?_⟩
  · rw [hsp₁, hsp₂, hpMC]; ext b; simp [or_assoc]
  · intro b hb; obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc p₁ hb
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩
  · intro b hb; obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ hb
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩

/-- Given a corridor `C` from `u₁` to `uₘ`, an `s`–`t` walk `p` through `uₘ`, and a reduced arc `e`
entering `uₘ` outside `C`, there is an `s`–`t` path `R` containing `e` and all arcs of `p` after
`uₘ` while avoiding `C` completely. -/
lemma exists_path_avoiding_corridor_after [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    (p : ArrowWalk D.AdjHom s t) (hpP : IsSTPath D s t (arcSetOfWalk p)) (huₘ : uₘ ∈ p.vertices)
    {e : Arc D} (he : e ∈ redArcs D s t) (he_h : e.1.2 = uₘ) (he_not : e ∉ C) :
    ∃ (p₂ : ArrowWalk D.AdjHom uₘ t) (R : Set (Arc D)),
      IsSTPath D s t R ∧ e ∈ R ∧ arcSetOfWalk p₂ ⊆ arcSetOfWalk p ∧
      arcSetOfWalk p₂ ⊆ R ∧ Disjoint R C ∧
      (∀ b ∈ arcSetOfWalk p, Relation.ReflTransGen D.Adj uₘ b.1.1 → b ∈ arcSetOfWalk p₂) ∧
      (∀ b ∈ R, b ∉ arcSetOfWalk p₂ → Relation.ReflTransGen D.Adj b.1.2 uₘ) := by
  obtain ⟨⟨_, _, _, _⟩, ⟨aₘ, haₘC, haₘ_h, _⟩, _⟩ := isCorridorBetween_endpoints hD hC
  obtain ⟨Q, hQ, heQ⟩ := he
  obtain ⟨q, _, _, rfl⟩ := hQ
  have hst := isSTPath_ne hpP
  obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_vertex p huₘ
  have huₘ_q : uₘ ∈ q.vertices := he_h ▸ (endpoints_mem_walk heQ).2
  obtain ⟨q₁, q₂, _, hsq⟩ := walk_split_at_vertex q huₘ_q
  have he_q₁ : e ∈ arcSetOfWalk q₁ := by
    have hmem := heQ; rw [hsq, Set.mem_union] at hmem
    refine hmem.resolve_right fun h ↦ ?_
    obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc q₂ h
    exact false_of_cycle_mid hD e.2 (he_h ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩)
  let R : Set (Arc D) := arcSetOfWalk q₁ ∪ arcSetOfWalk p₂
  refine ⟨p₂, R, isSTPath_comp hD hst q₁ p₂, Or.inl he_q₁,
    fun b hb ↦ by rw [hsp]; exact Or.inr hb, fun _ hb ↦ Or.inr hb, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro c hcR hcC
    rcases hcR with hc_q₁ | hc_p₂
    · have hsubQ : C ⊆ arcSetOfWalk q := isSTPath_subset_of_inter_isCorridorBetween hD hC
        (isSTPath_arcSetOfWalk hD hst q) ⟨c, by rw [hsq]; exact Or.inl hc_q₁, hcC⟩
      have haₘ_eq : aₘ = e := (isSTPath_arc_at_vertex hD (isSTPath_arcSetOfWalk hD hst q)).2.1
        aₘ (hsubQ haₘC) e heQ (haₘ_h.trans he_h.symm)
      exact he_not (haₘ_eq ▸ haₘC)
    · obtain ⟨pC, _, _, hCeq, _⟩ := hC
      rw [hCeq] at hcC
      obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ hc_p₂
      exact false_of_cycle_mid hD c.2 ((reach_of_mem_vertices pC (endpoints_mem_walk hcC).2).2.trans
        (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩))
  · intro b hb hbu
    rw [hsp, Set.mem_union] at hb
    refine hb.resolve_left fun h1 ↦ ?_
    obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc p₁ h1
    exact false_of_cycle_mid hD b.2
      ((Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩).trans hbu)
  · intro b hb hnp₂
    rcases hb with h1 | h2
    · obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc q₁ h1
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩
    · exact absurd h2 hnp₂

/-- Dual of `exists_path_avoiding_corridor_after` at the initial node `u₁` using a reduced arc `e`
leaving `u₁` outside `C`. -/
lemma exists_path_avoiding_corridor_before [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t u₁ uₘ : N} {C : Set (Arc D)} (hC : IsCorridorBetween D s t u₁ uₘ C)
    (p : ArrowWalk D.AdjHom s t) (hpP : IsSTPath D s t (arcSetOfWalk p)) (hu₁ : u₁ ∈ p.vertices)
    {e : Arc D} (he : e ∈ redArcs D s t) (he_t : e.1.1 = u₁) (he_not : e ∉ C) :
    ∃ (p₁ : ArrowWalk D.AdjHom s u₁) (R : Set (Arc D)),
      IsSTPath D s t R ∧ e ∈ R ∧ arcSetOfWalk p₁ ⊆ arcSetOfWalk p ∧
      arcSetOfWalk p₁ ⊆ R ∧ Disjoint R C ∧
      (∀ b ∈ arcSetOfWalk p, Relation.ReflTransGen D.Adj b.1.2 u₁ → b ∈ arcSetOfWalk p₁) ∧
      (∀ b ∈ R, b ∉ arcSetOfWalk p₁ → Relation.ReflTransGen D.Adj u₁ b.1.1) := by
  obtain ⟨⟨a₁, ha₁C, ha₁_t, _⟩, _, _⟩ := isCorridorBetween_endpoints hD hC
  obtain ⟨Q, hQ, heQ⟩ := he
  obtain ⟨q, _, _, rfl⟩ := hQ
  have hst := isSTPath_ne hpP
  obtain ⟨p₁, p₂, _, hsp⟩ := walk_split_at_vertex p hu₁
  have hu₁_q : u₁ ∈ q.vertices := he_t ▸ (endpoints_mem_walk heQ).1
  obtain ⟨q₁, q₂, _, hsq⟩ := walk_split_at_vertex q hu₁_q
  have he_q₂ : e ∈ arcSetOfWalk q₂ := by
    have hmem := heQ; rw [hsq, Set.mem_union] at hmem
    refine hmem.resolve_left fun h ↦ ?_
    obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc q₁ h
    exact false_of_cycle_mid hD e.2 (he_t ▸ Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩)
  let R : Set (Arc D) := arcSetOfWalk p₁ ∪ arcSetOfWalk q₂
  refine ⟨p₁, R, isSTPath_comp hD hst p₁ q₂, Or.inr he_q₂,
    fun b hb ↦ by rw [hsp]; exact Or.inl hb, fun _ hb ↦ Or.inl hb, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro c hcR hcC
    rcases hcR with hc_p₁ | hc_q₂
    · obtain ⟨pC, _, _, hCeq, _⟩ := hC
      rw [hCeq] at hcC
      obtain ⟨_, r₂, _, _⟩ := walk_split_at_arc p₁ hc_p₁
      exact false_of_cycle_mid hD c.2 ((Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩).trans
        (reach_of_mem_vertices pC (endpoints_mem_walk hcC).1).1)
    · have hsubQ : C ⊆ arcSetOfWalk q := isSTPath_subset_of_inter_isCorridorBetween hD hC
        (isSTPath_arcSetOfWalk hD hst q) ⟨c, by rw [hsq]; exact Or.inr hc_q₂, hcC⟩
      have ha₁_eq : a₁ = e := (isSTPath_arc_at_vertex hD (isSTPath_arcSetOfWalk hD hst q)).1
        a₁ (hsubQ ha₁C) e heQ (ha₁_t.trans he_t.symm)
      exact he_not (ha₁_eq ▸ ha₁C)
  · intro b hb hbu
    rw [hsp, Set.mem_union] at hb
    refine hb.resolve_right fun h2 ↦ ?_
    obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc p₂ h2
    exact false_of_cycle_mid hD b.2
      (hbu.trans (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩))
  · intro b hb hnp₁
    rcases hb with h1 | h2
    · exact absurd h1 hnp₁
    · obtain ⟨r₁, _, _, _⟩ := walk_split_at_arc q₂ h2
      exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₁⟩

end Corridors

/-! ### Facets of a flow polytope (Section 6) -/

section Facets

variable {N : Type*}

/-- The face `{x ∈ flowPolytope D s t | x a = 0}` defined by `x(a) ≥ 0`. -/
def arcZeroFace [Fintype N] (D : Digraph N) (s t : N) (a : Arc D) : Set (Arc D → ℝ) :=
  {x ∈ flowPolytope D s t | x a = 0}

lemma arcZeroFace_def [Fintype N] (D : Digraph N) (s t : N) (a : Arc D) :
    arcZeroFace D s t a = {x ∈ flowPolytope D s t | x a = 0} := rfl

@[simp, grind =] theorem mem_arcZeroFace_iff [Fintype N] {D : Digraph N} {s t : N} {a : Arc D}
    {x : Arc D → ℝ} : x ∈ arcZeroFace D s t a ↔ x ∈ flowPolytope D s t ∧ x a = 0 := Iff.rfl

/-- Every `arcZeroFace` is a convex face of `flowPolytope D s t`. -/
theorem isFace_arcZeroFace [Fintype N] (D : Digraph N) (s t : N) (a : Arc D) :
    Convex.IsFace (flowPolytope D s t) (arcZeroFace D s t a) := by
  classical
  rintro ⟨x₀, hx₀P, hx₀a⟩
  let l : StrongDual ℝ (Arc D → ℝ) := -(ContinuousLinearMap.proj (R := ℝ) a)
  refine ⟨l, ?_⟩
  ext x
  simp only [mem_arcZeroFace_iff, Set.mem_ofPred_eq, l, neg_apply,
    ContinuousLinearMap.proj_apply, neg_le_neg_iff]
  refine ⟨fun ⟨hxP, hxa⟩ ↦ ⟨hxP, fun y hy ↦ by rw [hxa]; exact hy.1 a⟩,
    fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (by simpa [hx₀a] using hmax x₀ hx₀P) (hxP.1 a)⟩⟩

/-- Extreme points of `arcZeroFace D s t a` are `χ^P` for `s`–`t` paths `P` avoiding `a`. -/
theorem extremePoints_arcZeroFace [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N)
    (a : Arc D) :
    (arcZeroFace D s t a).extremePoints ℝ =
      {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P) (_ : a ∉ P)} := by
  rw [(isFace_arcZeroFace D s t a).extremePoints_eq, thm_geometric_reformulation hD]
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_arcZeroFace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨P, hP, rfl⟩, _, hzero⟩
    exact ⟨P, hP, fun haP ↦ by simp [charVec_apply, haP] at hzero, rfl⟩
  · rintro ⟨P, hP, haP, rfl⟩
    exact ⟨⟨P, hP, rfl⟩, charVec_mem_flowPolytope hP, by simp [charVec_apply, haP]⟩

/-- For an arc `a`, `arcZeroFace D s t a = flowPolytope D s t` iff `a ∉ redArcs D s t`. -/
theorem arcZeroFace_eq_flowPolytope_iff [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {a : Arc D} :
    arcZeroFace D s t a = flowPolytope D s t ↔ a ∉ redArcs D s t := by
  constructor
  · intro h ⟨P, hP, haP⟩
    have := (h ▸ charVec_mem_flowPolytope hP).2
    simp [charVec_apply, haP] at this
  · intro ha
    exact Subset.antisymm (fun _ hx ↦ hx.1)
      (fun _ hx ↦ ⟨hx, flowPolytope_eq_zero_of_notMem_redArcs hD hx ha⟩)

end Facets

end Papers.arxiv_2207_06925
