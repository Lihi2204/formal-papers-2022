module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.SphericalVoronoiCells

/-!
# Spherical Order-$k$ Voronoi Skeleton Vertices, Regions, and Edge Sets (`arXiv:2204.01077`, §2.4)

Defines the old/new vertex finsets `sphericalVoronoiOldVertices`, `sphericalVoronoiNewVertices`,
`sphericalVoronoiVertices`, the region finset `sphericalVoronoiRegions`, the open/closed edge
traces `openEdgeSet`, `closedEdgeSet`, and the indexing finset `sphericalVoronoiEdgePairs`.
Proves disjointness of open edge interiors from vertices, open cells, and other open edges.

## Main declarations

- `sphericalVoronoiOldVertices`, `sphericalVoronoiNewVertices`, `sphericalVoronoiVertices`,
  `sphericalVoronoiRegions`
- `openEdgeSet`, `closedEdgeSet`, `sphericalVoronoiEdgePairs`
- `disjoint_openEdgeSet`, `disjoint_sphericalVoronoiVertices_openEdgeSet`,
  `disjoint_openCell_closedEdgeSet`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Vertices, Regions, and Edge Sets -/

section SkeletonDefs

theorem sphericalVoronoiVertexSet_eq_empty_of_lt {j : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hlt : A.card < j + 3) :
    sphericalVoronoiVertexSet j A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_sphericalVoronoiVertexSet_iff] at hp
  rcases hp with ⟨_, T, hT, c, hcT, hcard, -⟩
  have hsub : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c) ∪ T ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.mem_powersetCard.1 hT).1
  have hdisj : Disjoint (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < c) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    linarith [(Finset.mem_filter.1 hx).2, hcT x hxT]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard, (Finset.mem_powersetCard.1 hT).2] at hle
  omega

/-- Old vertices of the spherical order-$k$ Voronoi tessellation (`V_{k-2}` for `2 ≤ k`). -/
noncomputable def sphericalVoronoiOldVertices (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  if 2 ≤ k then sphericalVoronoiVertexSet (k - 2) A else ∅

theorem sphericalVoronoiOldVertices_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiOldVertices k A =
      if 2 ≤ k then sphericalVoronoiVertexSet (k - 2) A else ∅ := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiOldVertices_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiOldVertices k A ↔
      2 ≤ k ∧ p ∈ sphericalVoronoiVertexSet (k - 2) A := by
  rw [sphericalVoronoiOldVertices_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- New vertices of the spherical order-$k$ Voronoi tessellation (`V_{k-1}`). -/
noncomputable def sphericalVoronoiNewVertices (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  sphericalVoronoiVertexSet (k - 1) A

theorem sphericalVoronoiNewVertices_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiNewVertices k A = sphericalVoronoiVertexSet (k - 1) A := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiNewVertices_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiNewVertices k A ↔ p ∈ sphericalVoronoiVertexSet (k - 1) A :=
  Iff.rfl

/-- All vertices of the spherical order-$k$ Voronoi tessellation (`old ∪ new`). -/
noncomputable def sphericalVoronoiVertices (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  sphericalVoronoiOldVertices k A ∪ sphericalVoronoiNewVertices k A

theorem sphericalVoronoiVertices_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiVertices k A =
      sphericalVoronoiOldVertices k A ∪ sphericalVoronoiNewVertices k A := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiVertices_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ sphericalVoronoiVertices k A ↔
      (2 ≤ k ∧ p ∈ sphericalVoronoiVertexSet (k - 2) A) ∨
        p ∈ sphericalVoronoiVertexSet (k - 1) A := by
  rw [sphericalVoronoiVertices_def, Finset.mem_union, mem_sphericalVoronoiOldVertices_iff,
    mem_sphericalVoronoiNewVertices_iff]

theorem disjoint_sphericalVoronoiOld_new_Vertices (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (sphericalVoronoiOldVertices k A) (sphericalVoronoiNewVertices k A) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_sphericalVoronoiOldVertices_iff] at hp1
  rw [mem_sphericalVoronoiNewVertices_iff] at hp2
  have hk1 : k - 2 + 1 = k - 1 := by omega
  have hdisj := sphericalVoronoiVertexSet_disjoint_succ (k - 2) A
  rw [hk1] at hdisj
  exact Finset.disjoint_left.1 hdisj hp1.2 hp2

theorem card_sphericalVoronoiVertices (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    (sphericalVoronoiVertices k A).card =
      (sphericalVoronoiOldVertices k A).card + (sphericalVoronoiNewVertices k A).card := by
  rw [sphericalVoronoiVertices_def,
    Finset.card_union_of_disjoint (disjoint_sphericalVoronoiOld_new_Vertices k A)]

/-- Regions of the spherical order-$k$ Voronoi tessellation: `k`-subsets with nonempty open
cell. -/
noncomputable def sphericalVoronoiRegions (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact (A.powersetCard k).filter fun Q ↦ (sphericalVoronoiOpenCell A Q).Nonempty

theorem sphericalVoronoiRegions_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiRegions k A = by
      classical
      exact (A.powersetCard k).filter fun Q ↦ (sphericalVoronoiOpenCell A Q).Nonempty := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiRegions_iff {k : ℕ}
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} :
    Q ∈ sphericalVoronoiRegions k A ↔
      Q ∈ A.powersetCard k ∧ (sphericalVoronoiOpenCell A Q).Nonempty := by
  classical
  simp [sphericalVoronoiRegions_def]

/-- Open spherical Voronoi edge trace cut out by a lower set `S` and an equidistant pair `P`. -/
noncomputable def openEdgeSet (A S P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∃ c : ℝ,
      (∀ s ∈ S, inner ℝ p (siteLiftVec s) < c) ∧
      (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
      (∀ y ∈ A \ (S ∪ P), c < inner ℝ p (siteLiftVec y))}

theorem openEdgeSet_def (A S P : Finset (EuclideanSpace ℝ (Fin 2))) :
    openEdgeSet A S P =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∃ c : ℝ,
          (∀ s ∈ S, inner ℝ p (siteLiftVec s) < c) ∧
          (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
          (∀ y ∈ A \ (S ∪ P), c < inner ℝ p (siteLiftVec y))} := by
  rfl

@[simp, grind =]
theorem mem_openEdgeSet_iff {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ openEdgeSet A S P ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ∃ c : ℝ,
        (∀ s ∈ S, inner ℝ p (siteLiftVec s) < c) ∧
        (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
        (∀ y ∈ A \ (S ∪ P), c < inner ℝ p (siteLiftVec y)) :=
  Iff.rfl

/-- Closed spherical Voronoi edge trace cut out by a lower set `S` and an equidistant pair
`P`. -/
noncomputable def closedEdgeSet (A S P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∃ c : ℝ,
      (∀ s ∈ S, inner ℝ p (siteLiftVec s) ≤ c) ∧
      (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
      (∀ y ∈ A \ (S ∪ P), c ≤ inner ℝ p (siteLiftVec y))}

theorem closedEdgeSet_def (A S P : Finset (EuclideanSpace ℝ (Fin 2))) :
    closedEdgeSet A S P =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∃ c : ℝ,
          (∀ s ∈ S, inner ℝ p (siteLiftVec s) ≤ c) ∧
          (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
          (∀ y ∈ A \ (S ∪ P), c ≤ inner ℝ p (siteLiftVec y))} := by
  rfl

@[simp, grind =]
theorem mem_closedEdgeSet_iff {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ closedEdgeSet A S P ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ∃ c : ℝ,
        (∀ s ∈ S, inner ℝ p (siteLiftVec s) ≤ c) ∧
        (∀ x ∈ P, inner ℝ p (siteLiftVec x) = c) ∧
        (∀ y ∈ A \ (S ∪ P), c ≤ inner ℝ p (siteLiftVec y)) :=
  Iff.rfl

theorem openEdgeSet_subset_closedEdgeSet (A S P : Finset (EuclideanSpace ℝ (Fin 2))) :
    openEdgeSet A S P ⊆ closedEdgeSet A S P := by
  rintro p ⟨hp, c, hs, hx, hy⟩
  exact ⟨hp, c, fun s h ↦ (hs s h).le, hx, fun y h ↦ (hy y h).le⟩

theorem isClosed_closedEdgeSet {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : P.Nonempty) : IsClosed (closedEdgeSet A S P) := by
  obtain ⟨a, ha⟩ := hP
  have heq : closedEdgeSet A S P = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      ((⋂ s ∈ S, {p | inner ℝ p (siteLiftVec s) ≤ inner ℝ p (siteLiftVec a)}) ∩
      (⋂ x ∈ P, {p | inner ℝ p (siteLiftVec x) = inner ℝ p (siteLiftVec a)}) ∩
      (⋂ y ∈ A \ (S ∪ P), {p | inner ℝ p (siteLiftVec a) ≤ inner ℝ p (siteLiftVec y)})) := by
    ext p
    simp only [mem_closedEdgeSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hp, c, hs, hx, hy⟩ ↦ ⟨hp, ⟨⟨fun s h ↦ ?_, fun x h ↦ ?_⟩, fun y h ↦ ?_⟩⟩,
      fun ⟨hp, ⟨⟨hs, hx⟩, hy⟩⟩ ↦ ⟨hp, inner ℝ p (siteLiftVec a), hs, hx, hy⟩⟩
    · rw [hx a ha]; exact hs s h
    · rw [hx a ha, hx x h]
    · rw [hx a ha]; exact hy y h
  rw [heq]
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isClosed.inter
    (((isClosed_biInter fun _ _ ↦ isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_biInter fun _ _ ↦ isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_biInter fun _ _ ↦ isClosed_le (by fun_prop) (by fun_prop)))

/-- The finite set of `(S, P)` pairs indexing edges of the spherical order-$k$ Voronoi
tessellation. -/
noncomputable def sphericalVoronoiEdgePairs (k : ℕ)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ((A.powersetCard (k - 1)).biUnion fun S ↦
    ((A \ S).powersetCard 2).image (S, ·)).filter fun sp ↦
      (openEdgeSet A sp.1 sp.2).Nonempty

theorem sphericalVoronoiEdgePairs_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    sphericalVoronoiEdgePairs k A = by
      classical
      exact ((A.powersetCard (k - 1)).biUnion fun S ↦
        ((A \ S).powersetCard 2).image (S, ·)).filter fun sp ↦
          (openEdgeSet A sp.1 sp.2).Nonempty := by
  rfl

@[simp, grind =]
theorem mem_sphericalVoronoiEdgePairs_iff {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {sp : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))} :
    sp ∈ sphericalVoronoiEdgePairs k A ↔
      sp.1 ∈ A.powersetCard (k - 1) ∧ sp.2 ∈ (A \ sp.1).powersetCard 2 ∧
        (openEdgeSet A sp.1 sp.2).Nonempty := by
  classical
  simp only [sphericalVoronoiEdgePairs_def, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨⟨S, hS, P, hP, rfl, rfl⟩, hne⟩
    exact ⟨hS, hP, hne⟩
  · rintro ⟨hS, hP, hne⟩
    exact ⟨⟨sp.1, hS, sp.2, hP, rfl, rfl⟩, hne⟩

end SkeletonDefs

/-! ### Disjointness of Open Edges, Vertices, and Open Cells -/

section Disjointness

theorem disjoint_openEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {e₁ e₂ : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ sphericalVoronoiEdgePairs k A) (he₂ : e₂ ∈ sphericalVoronoiEdgePairs k A)
    (hne : e₁ ≠ e₂) :
    Disjoint (openEdgeSet A e₁.1 e₁.2) (openEdgeSet A e₂.1 e₂.2) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he₁ with ⟨hS₁, hP₁, -⟩
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he₂ with ⟨hS₂, hP₂, -⟩
  rcases hp₁ with ⟨_, c₁, hs₁, hx₁, hy₁⟩
  rcases hp₂ with ⟨_, c₂, hs₂, hx₂, hy₂⟩
  have hc_eq : c₁ = c₂ := by
    by_contra hne_c
    rcases lt_or_gt_of_ne hne_c with hlt | hgt
    · have hsub : e₁.1 ∪ e₁.2 ⊆ e₂.1 := by
        intro x hx
        have hxA : x ∈ A := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (Finset.mem_powersetCard.1 hS₁).1 h
          · exact Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP₁).1 h)
        have hlt2 : inner ℝ p (siteLiftVec x) < c₂ := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (hs₁ x h).trans hlt
          · rw [hx₁ x h]; exact hlt
        by_contra hxS₂
        by_cases hxP₂ : x ∈ e₂.2
        · linarith [hx₂ x hxP₂]
        · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₂, hxP₂]⟩)) hlt2.not_gt
      have hdisj : Disjoint e₁.1 e₁.2 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.1 hP₁).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.1 hS₁).2,
        (Finset.mem_powersetCard.1 hP₁).2, (Finset.mem_powersetCard.1 hS₂).2] at hcard
      omega
    · have hsub : e₂.1 ∪ e₂.2 ⊆ e₁.1 := by
        intro x hx
        have hxA : x ∈ A := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (Finset.mem_powersetCard.1 hS₂).1 h
          · exact Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP₂).1 h)
        have hlt1 : inner ℝ p (siteLiftVec x) < c₁ := by
          rcases Finset.mem_union.1 hx with h | h
          · exact (hs₂ x h).trans hgt
          · rw [hx₂ x h]; exact hgt
        by_contra hxS₁
        by_cases hxP₁ : x ∈ e₁.2
        · linarith [hx₁ x hxP₁]
        · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₁, hxP₁]⟩)) hlt1.not_gt
      have hdisj : Disjoint e₂.1 e₂.2 :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.1 hP₂).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.1 hS₂).2,
        (Finset.mem_powersetCard.1 hP₂).2, (Finset.mem_powersetCard.1 hS₁).2] at hcard
      omega
  subst hc_eq
  have hS_eq : e₁.1 = e₂.1 := by
    ext x
    constructor
    · intro hx
      have hxA := (Finset.mem_powersetCard.1 hS₁).1 hx
      have hlt := hs₁ x hx
      by_contra hxS₂
      by_cases hxP₂ : x ∈ e₂.2
      · linarith [hx₂ x hxP₂]
      · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₂, hxP₂]⟩)) hlt.not_gt
    · intro hx
      have hxA := (Finset.mem_powersetCard.1 hS₂).1 hx
      have hlt := hs₂ x hx
      by_contra hxS₁
      by_cases hxP₁ : x ∈ e₁.2
      · linarith [hx₁ x hxP₁]
      · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₁, hxP₁]⟩)) hlt.not_gt
  have hP_eq : e₁.2 = e₂.2 := by
    ext x
    constructor
    · intro hx
      have hxA := Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP₁).1 hx)
      have heq := hx₁ x hx
      by_contra hxP₂
      by_cases hxS₂ : x ∈ e₂.1
      · linarith [hs₂ x hxS₂]
      · exact absurd (hy₂ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₂, hxP₂]⟩)) (by linarith)
    · intro hx
      have hxA := Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP₂).1 hx)
      have heq := hx₂ x hx
      by_contra hxP₁
      by_cases hxS₁ : x ∈ e₁.1
      · linarith [hs₁ x hxS₁]
      · exact absurd (hy₁ x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS₁, hxP₁]⟩)) (by linarith)
  exact hne (Prod.ext hS_eq hP_eq)

theorem disjoint_sphericalVoronoiVertices_openEdgeSet {k : ℕ}
    {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A) :
    Disjoint (sphericalVoronoiVertices k A : Set (EuclideanSpace ℝ (Fin 3)))
      (openEdgeSet A S P) := by
  rw [Set.disjoint_left]
  intro p hpV hpE
  rw [Finset.mem_coe, mem_sphericalVoronoiVertices_iff] at hpV
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he with ⟨hS, hP, -⟩
  rcases hpE with ⟨_, cE, hsE, hxE, hyE⟩
  have hcore : ∀ j, j ≤ k - 1 → k ≤ j + 2 → p ∉ sphericalVoronoiVertexSet j A := by
    intro j hj hj2 hpj
    rw [mem_sphericalVoronoiVertexSet_iff] at hpj
    rcases hpj with ⟨_, T, hT, cT, hcT, hcardT, hneT⟩
    rcases lt_trichotomy cT cE with hlt | rfl | hgt
    · have hsub : T ⊆ S := fun t ht ↦ by
        by_contra htS
        have htA := (Finset.mem_powersetCard.1 hT).1 ht
        by_cases htP : t ∈ P
        · linarith [hcT t ht, hxE t htP]
        · linarith [hcT t ht, hyE t (Finset.mem_sdiff.2 ⟨htA, by simp [htS, htP]⟩)]
      have hdisj : Disjoint (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cT) T := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        linarith [(Finset.mem_filter.1 hx).2, hcT x hxT]
      have hfilt : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < cT) ⊆ S := by
        intro x hx
        have hxA := (Finset.mem_filter.1 hx).1
        have hlt_x := (Finset.mem_filter.1 hx).2
        by_contra hxS
        by_cases hxP : x ∈ P
        · linarith [hxE x hxP]
        · linarith [hyE x (Finset.mem_sdiff.2 ⟨hxA, by simp [hxS, hxP]⟩)]
      have hle := Finset.card_le_card (Finset.union_subset hfilt hsub)
      rw [Finset.card_union_of_disjoint hdisj, hcardT, (Finset.mem_powersetCard.1 hT).2,
        (Finset.mem_powersetCard.1 hS).2] at hle
      omega
    · have hsub : T ⊆ P := fun t ht ↦ by
        have htA := (Finset.mem_powersetCard.1 hT).1 ht
        by_contra htP
        by_cases htS : t ∈ S
        · linarith [hcT t ht, hsE t htS]
        · linarith [hcT t ht, hyE t (Finset.mem_sdiff.2 ⟨htA, by simp [htS, htP]⟩)]
      have hle := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.1 hT).2, (Finset.mem_powersetCard.1 hP).2] at hle
      omega
    · have hsub : S ∪ P ⊆ A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cT := by
        intro x hx
        rw [Finset.mem_filter]
        rcases Finset.mem_union.1 hx with h | h
        · exact ⟨(Finset.mem_powersetCard.1 hS).1 h, (hsE x h).trans hgt⟩
        · exact ⟨Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP).1 h),
            (hxE x h).symm ▸ hgt⟩
      have hdisj : Disjoint S P :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.1 hP).1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.1 hS).2,
        (Finset.mem_powersetCard.1 hP).2, hcardT] at hle
      omega
  rcases hpV with ⟨hk2, hp1⟩ | hp2
  · exact hcore (k - 2) (by omega) (by omega) hp1
  · exact hcore (k - 1) le_rfl (by omega) hp2

theorem disjoint_openCell_closedEdgeSet {k : ℕ} (hk : 1 ≤ k)
    {A Q S P : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : Q ∈ A.powersetCard k)
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A) :
    Disjoint (sphericalVoronoiOpenCell A Q) (closedEdgeSet A S P) := by
  rw [Set.disjoint_left]
  intro p hpQ hpE
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he with ⟨hS, hP, -⟩
  rcases hpE with ⟨_, c, hs, hx, hy⟩
  rw [mem_sphericalVoronoiOpenCell_iff] at hpQ
  have hdisj : Disjoint S P :=
    Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.1 hP).1
  by_cases hPQ : P ⊆ Q
  · have hcard_lt : Q.card < (S ∪ P).card := by
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.1 hS).2,
        (Finset.mem_powersetCard.1 hP).2, (Finset.mem_powersetCard.1 hQ).2]
      omega
    obtain ⟨z, hzSP, hzQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hzS : z ∈ S := by
      rcases Finset.mem_union.1 hzSP with h | h
      · exact h
      · exact False.elim (hzQ (hPQ h))
    have hzA := (Finset.mem_powersetCard.1 hS).1 hzS
    obtain ⟨a, haP⟩ := Finset.card_pos.1
      (by rw [(Finset.mem_powersetCard.1 hP).2]; omega : 0 < P.card)
    have hlt := hpQ.2 a (hPQ haP) z (Finset.mem_sdiff.2 ⟨hzA, hzQ⟩)
    linarith [hx a haP, hs z hzS]
  · obtain ⟨b, hbP, hbQ⟩ := Finset.not_subset.1 hPQ
    have hbA := Finset.sdiff_subset ((Finset.mem_powersetCard.1 hP).1 hbP)
    by_cases hQP : ∃ q ∈ Q, q ∈ P
    · obtain ⟨q, hqQ, hqP⟩ := hQP
      have hlt := hpQ.2 q hqQ b (Finset.mem_sdiff.2 ⟨hbA, hbQ⟩)
      linarith [hx q hqP, hx b hbP]
    · push Not at hQP
      have hcard_lt : S.card < Q.card := by
        rw [(Finset.mem_powersetCard.1 hS).2, (Finset.mem_powersetCard.1 hQ).2]
        omega
      obtain ⟨q, hqQ, hqS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hqA := (Finset.mem_powersetCard.1 hQ).1 hqQ
      have hlt := hpQ.2 q hqQ b (Finset.mem_sdiff.2 ⟨hbA, hbQ⟩)
      have hge := hy q (Finset.mem_sdiff.2 ⟨hqA, by simp [hqS, hQP q hqQ]⟩)
      linarith [hx b hbP]

end Disjointness

end Papers.arxiv_2204_01077

end
