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

public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import Mathlib.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Polytope Facets, Vertex Adjacency, and Facet Adjacency

Foundational polytope geometry for Section 2.1, Section 4, and Section 7 of Jean-Paul Doignon
and Kota Saito, *Adjacencies on random ordering polytopes and flow polytopes*
(`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».signedAffineDim`: signed affine dimension assigning `-1` to `∅`.
- `Papers.«arxiv-2207.06925».IsPaperFacet`: proper maximal faces of a polytope (including `∅` when
  the polytope is a singleton).
- `Papers.«arxiv-2207.06925».IsAdjacentVertices`: adjacency of extreme points via `1`-faces.
- `Papers.«arxiv-2207.06925».IsAdjacentFacets`: adjacency of facets via codimension-`2`
  intersection.
- `Papers.«arxiv-2207.06925».isAdjacentVertices_iff_smallest_face`: vertex adjacency
  characterization via extreme points in the smallest containing face.
- `Papers.«arxiv-2207.06925».not_isAdjacentFacets_iff_exists_facet`: characterization of
  non-adjacent facets via a third facet containing their intersection.

## Source correspondence

- `SEC_Basic` (`sub_Polytopes`): `signedAffineDim`, `IsPaperFacet`, `IsAdjacentVertices`,
  `IsAdjacentFacets`, `isPaperFacet_iff_isFacet`, `isAdjacentVertices_iff_smallest_face`,
  `not_isAdjacentFacets_iff_exists_facet`.

## Formalization notes

None.
-/

@[expose] public section

open Set Finset Function

namespace Papers.arxiv_2207_06925

section PolytopeAdjacency

variable {E : Type*}

/-- Signed affine dimension, assigning `-1` to the empty set and `Convex.affineDim S` to
nonempty sets. -/
noncomputable def signedAffineDim [AddCommGroup E] [Module ℝ E] (S : Set E) : ℤ :=
  @ite ℤ S.Nonempty (Classical.propDecidable _) (Convex.affineDim S : ℤ) (-1)

lemma signedAffineDim_def [AddCommGroup E] [Module ℝ E] (S : Set E) :
    signedAffineDim S =
      @ite ℤ S.Nonempty (Classical.propDecidable _) (Convex.affineDim S : ℤ) (-1) := rfl

@[simp] theorem signedAffineDim_empty [AddCommGroup E] [Module ℝ E] :
    signedAffineDim (∅ : Set E) = -1 := by
  classical simp [signedAffineDim]

theorem signedAffineDim_nonempty [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : S.Nonempty) : signedAffineDim S = (Convex.affineDim S : ℤ) := by
  classical rw [signedAffineDim]; split_ifs; rfl

/-- A facet of `P` in the proper maximal face convention, which coincides with `Convex.IsFacet`
for `1 ≤ Convex.affineDim P` and makes `∅` the unique facet when `Convex.affineDim P = 0`. -/
def IsPaperFacet [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) : Prop :=
  Convex.IsFace P F ∧ F ≠ P ∧ ∀ G, Convex.IsFace P G → G ≠ P → F ⊆ G → G = F

lemma isPaperFacet_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P F : Set E) :
    IsPaperFacet P F =
      (Convex.IsFace P F ∧ F ≠ P ∧ ∀ G, Convex.IsFace P G → G ≠ P → F ⊆ G → G = F) := rfl

/-- Two vertices `p` and `q` of `P` are adjacent if they are distinct extreme points whose closed
segment is a `1`-face of `P`. -/
def IsAdjacentVertices [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (p q : E) : Prop :=
  p ∈ P.extremePoints ℝ ∧ q ∈ P.extremePoints ℝ ∧ p ≠ q ∧
    Convex.IsEdge P (convexHull ℝ ({p, q} : Set E))

lemma isAdjacentVertices_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (p q : E) :
    IsAdjacentVertices P p q =
      (p ∈ P.extremePoints ℝ ∧ q ∈ P.extremePoints ℝ ∧ p ≠ q ∧
        Convex.IsEdge P (convexHull ℝ ({p, q} : Set E))) := rfl

/-- Two distinct facets `F` and `G` of `P` are adjacent if their intersection has signed affine
dimension `signedAffineDim P - 2`. -/
def IsAdjacentFacets [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P F G : Set E) : Prop :=
  IsPaperFacet P F ∧ IsPaperFacet P G ∧ F ≠ G ∧
    signedAffineDim (F ∩ G) + 2 = signedAffineDim P

lemma isAdjacentFacets_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P F G : Set E) :
    IsAdjacentFacets P F G =
      (IsPaperFacet P F ∧ IsPaperFacet P G ∧ F ≠ G ∧
        signedAffineDim (F ∩ G) + 2 = signedAffineDim P) := rfl

theorem IsPaperFacet.isFace [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F : Set E} (h : IsPaperFacet P F) : Convex.IsFace P F := h.1
theorem IsPaperFacet.ne_self [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F : Set E} (h : IsPaperFacet P F) : F ≠ P := h.2.1

theorem IsPaperFacet.eq_of_subset [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P F G : Set E} (h : IsPaperFacet P F)
    (hG : Convex.IsFace P G) (hGP : G ≠ P) (hFG : F ⊆ G) : G = F := h.2.2 G hG hGP hFG

theorem isAdjacentVertices_symm [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {p q : E} :
    IsAdjacentVertices P p q → IsAdjacentVertices P q p := by
  rintro ⟨hp, hq, hpq, hedge⟩
  exact ⟨hq, hp, hpq.symm, by rw [Set.pair_comm]; exact hedge⟩

theorem isPaperFacet_singleton_iff [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {x : E} {F : Set E} :
    IsPaperFacet ({x} : Set E) F ↔ F = ∅ := by
  refine ⟨fun ⟨hF, hFP, _⟩ ↦ ?_, ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · rfl
    · have hyx : y = x := hF.subset hy
      exfalso; apply hFP
      exact Subset.antisymm hF.subset (Set.singleton_subset_iff.mpr (hyx ▸ hy))
  · rintro rfl
    refine ⟨Convex.isFace_empty _, ?_, fun G hG hGP _ ↦ ?_⟩
    · intro h; exact (Set.singleton_nonempty x).ne_empty h.symm
    · rcases G.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · rfl
      · exfalso; apply hGP
        exact Subset.antisymm hG.subset (Set.singleton_subset_iff.mpr ((hG.subset hy : y = x) ▸ hy))

section NormedPolytope

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope of positive affine dimension, `IsPaperFacet` agrees with `Convex.IsFacet`.
-/
theorem isPaperFacet_iff_isFacet {P F : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) : IsPaperFacet P F ↔ Convex.IsFacet P F := by
  constructor
  · rintro ⟨hF, hFP, hmax⟩
    have hFne : F.Nonempty := by
      by_contra hFe
      rw [Set.not_nonempty_iff_eq_empty] at hFe; subst hFe
      have hne : (P.extremePoints ℝ).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have heq := hP.convexHull_extremePoints
        rw [hempty, convexHull_empty] at heq; subst heq; simp at hdim
      obtain ⟨w, hw⟩ := hne
      have hw_face : Convex.IsFace P ({w} : Set E) :=
        (hP.isFace_iff_isExtreme (convex_singleton w)).mpr (isExtreme_singleton.mpr hw)
      have hneP : ({w} : Set E) ≠ P := fun heq ↦ by
        have := congrArg Convex.affineDim heq
        rw [Convex.affineDim_singleton] at this; omega
      have hsub := hmax {w} hw_face hneP (empty_subset _)
      exact (Set.singleton_nonempty w).ne_empty hsub
    obtain ⟨H, hH, hFH⟩ := Convex.exists_isFacet_superset hP hF hFne hFP
    exact (hmax H hH.1 hH.2.2.1 hFH) ▸ hH
  · rintro ⟨hF, hFne, hFP, hdimF⟩
    refine ⟨hF, hFP, fun G hG hGP hFG ↦ ?_⟩
    have hlt := Convex.affineDim_lt_of_isFace_ne hP.convex hG (hFne.mono hFG) hGP
    have hle := Convex.affineDim_mono hFG
    by_contra hGF
    have hFltG := Convex.affineDim_lt_of_isFace_ne (hG.convex hP.convex)
      (hF.mono hG.subset hFG) hFne (Ne.symm hGF)
    omega

theorem affineDim_isPaperFacet {P F : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) (hF : IsPaperFacet P F) :
    Convex.affineDim F + 1 = Convex.affineDim P :=
  ((isPaperFacet_iff_isFacet hP hdim).mp hF).2.2.2

theorem IsPaperFacet.nonempty_of_dim_pos {P F : Set E} (hP : Convex.IsPolytope P)
    (hdim : 1 ≤ Convex.affineDim P) (hF : IsPaperFacet P F) : F.Nonempty :=
  ((isPaperFacet_iff_isFacet hP hdim).mp hF).2.1

omit [FiniteDimensional ℝ E] in
/-- Affine dimension of the segment between two distinct points is `1`. -/
private lemma affineDim_convexHull_pair {p q : E} (hpq : p ≠ q) :
    Convex.affineDim (convexHull ℝ ({p, q} : Set E)) = 1 := by
  rw [Convex.affineDim_def, ← direction_affineSpan ℝ, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (sub_ne_zero.mpr hpq)

omit [FiniteDimensional ℝ E] in
/-- Characterization of vertex adjacency via extreme points in the smallest containing face. -/
theorem isAdjacentVertices_iff_smallest_face {P : Set E} (hP : Convex.IsPolytope P) {p q : E}
    (hp : p ∈ P.extremePoints ℝ) (hq : q ∈ P.extremePoints ℝ) (hpq : p ≠ q) :
    IsAdjacentVertices P p q ↔
      ∀ r ∈ P.extremePoints ℝ,
        (∀ F, Convex.IsFace P F → p ∈ F → q ∈ F → r ∈ F) → r = p ∨ r = q := by
  classical
  constructor
  · rintro ⟨-, -, -, hF, -, -⟩ r hr hmin
    have hr_conv : r ∈ convexHull ℝ ({p, q} : Set E) :=
      hmin _ hF (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    have hr_ext : r ∈ (convexHull ℝ ({p, q} : Set E)).extremePoints ℝ := by
      rw [hF.extremePoints_eq]; exact ⟨hr, hr_conv⟩
    have hr_sub := extremePoints_convexHull_subset hr_ext
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr_sub
  · intro hmin
    refine ⟨hp, hq, hpq, ?_⟩
    let S : Set (Set E) := {F : Set E | Convex.IsFace P F ∧ p ∈ F ∧ q ∈ F}
    have hSfin : S.Finite := hP.finite_faces.subset fun _ h ↦ h.1
    let M : Set E := ⋂₀ S
    have hPmem : P ∈ S := ⟨Convex.isFace_self P, hp.1, hq.1⟩
    have hMface : Convex.IsFace P M := by
      have hMeq_sInter : M = ⋂₀ (hSfin.toFinset : Set (Set E)) := by simp [M]
      rw [hMeq_sInter]
      exact IsExposed.sInter ⟨P, hSfin.mem_toFinset.mpr hPmem⟩
        fun _ hF ↦ (hSfin.mem_toFinset.mp hF).1
    have hpM : p ∈ M := fun _ hF ↦ hF.2.1
    have hqM : q ∈ M := fun _ hF ↦ hF.2.2
    have hMext : P.extremePoints ℝ ∩ M = {p, q} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hr, hrM⟩ ↦ hmin r hr fun F hF hpF hqF ↦ hrM F ⟨hF, hpF, hqF⟩, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨hp, hpM⟩
      · exact ⟨hq, hqM⟩
    have hMeq : M = convexHull ℝ ({p, q} : Set E) := by
      rw [hMface.eq_convexHull_extremePoints hP, hMext]
    rw [← hMeq]
    refine ⟨hMface, ⟨p, hpM⟩, ?_⟩
    rw [hMeq]
    exact affineDim_convexHull_pair hpq

/-- A `(d - 2)`-face of a convex polytope lies in at most two distinct facets. -/
private lemma not_three_facets_of_isKFace_sub_two {P R F₁ F₂ F₃ : Set E}
    (hP : Convex.IsPolytope P) (hdim : 2 ≤ Convex.affineDim P)
    (hR : Convex.IsKFace P (Convex.affineDim P - 2) R)
    (hF₁ : IsPaperFacet P F₁) (hF₂ : IsPaperFacet P F₂) (hF₃ : IsPaperFacet P F₃)
    (h12 : F₁ ≠ F₂) (h13 : F₁ ≠ F₃) (h23 : F₂ ≠ F₃)
    (hRF₁ : R ⊆ F₁) (hRF₂ : R ⊆ F₂) (hRF₃ : R ⊆ F₃) : False := by
  classical
  have hdim1 : 1 ≤ Convex.affineDim P := by omega
  have hF₁' := (isPaperFacet_iff_isFacet hP hdim1).mp hF₁
  have hF₂' := (isPaperFacet_iff_isFacet hP hdim1).mp hF₂
  have hF₃' := (isPaperFacet_iff_isFacet hP hdim1).mp hF₃
  obtain ⟨x₀, hx₀R⟩ := hR.2.1
  let V : Submodule ℝ E := vectorSpan ℝ P
  let V₀ : Submodule ℝ E := vectorSpan ℝ R
  have hV₀V : V₀ ≤ V := vectorSpan_mono ℝ hR.1.subset
  let W : Submodule ℝ V := V₀.comap V.subtype
  let Q := V ⧸ W
  have hW_map : W.map V.subtype = V₀ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hV₀V]
  have hfinW : Module.finrank ℝ W = Convex.affineDim R := by
    rw [← Submodule.finrank_map_subtype_eq V W, hW_map, Convex.affineDim_def]
  have hfinQ : Module.finrank ℝ Q = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [hfinW, hR.2.2] at hadd
    change Module.finrank ℝ Q + (Convex.affineDim P - 2) = Convex.affineDim P at hadd
    omega
  have hex_witness : ∀ (A B C : Set E), Convex.IsFacet P A → Convex.IsFacet P B →
      Convex.IsFacet P C → A ≠ B → A ≠ C → ∃ y ∈ A, y ∉ B ∧ y ∉ C := by
    intro A B C hA hB hC hAB hAC
    have hnotB : ¬ affineSpan ℝ A ≤ affineSpan ℝ (A ∩ B) := by
      intro hle
      have hdim_sub : Convex.affineDim A ≤ Convex.affineDim (A ∩ B) := by
        rw [Convex.affineDim_eq_finrank_direction_affineSpan,
          Convex.affineDim_eq_finrank_direction_affineSpan]
        exact Submodule.finrank_mono (AffineSubspace.direction_le hle)
      have hAB_ne : A ∩ B ≠ A := by
        intro heq; apply hAB
        have hsub : A ⊆ B := heq ▸ inter_subset_right
        have hdim_lt := hB.2.2.2; have hdimA := hA.2.2.2
        by_contra hne
        have := Convex.affineDim_lt_of_isFace_ne (hB.1.convex hP.convex)
          (hA.1.mono hB.1.subset hsub) hA.2.1 hne
        omega
      rcases (A ∩ B).eq_empty_or_nonempty with hEmp | hNe
      · rw [hEmp, Convex.affineDim_empty] at hdim_sub
        have := hA.2.2.2; omega
      · have hlt := Convex.affineDim_lt_of_isFace_ne (hA.1.convex hP.convex)
          ((hA.1.inter hB.1).mono hA.1.subset inter_subset_left) hNe hAB_ne
        omega
    have hnotC : ¬ affineSpan ℝ A ≤ affineSpan ℝ (A ∩ C) := by
      intro hle
      have hdim_sub : Convex.affineDim A ≤ Convex.affineDim (A ∩ C) := by
        rw [Convex.affineDim_eq_finrank_direction_affineSpan,
          Convex.affineDim_eq_finrank_direction_affineSpan]
        exact Submodule.finrank_mono (AffineSubspace.direction_le hle)
      have hAC_ne : A ∩ C ≠ A := by
        intro heq; apply hAC
        have hsub : A ⊆ C := heq ▸ inter_subset_right
        have hdim_lt := hC.2.2.2; have hdimA := hA.2.2.2
        by_contra hne
        have := Convex.affineDim_lt_of_isFace_ne (hC.1.convex hP.convex)
          (hA.1.mono hC.1.subset hsub) hA.2.1 hne
        omega
      rcases (A ∩ C).eq_empty_or_nonempty with hEmp | hNe
      · rw [hEmp, Convex.affineDim_empty] at hdim_sub
        have := hA.2.2.2; omega
      · have hlt := Convex.affineDim_lt_of_isFace_ne (hA.1.convex hP.convex)
          ((hA.1.inter hC.1).mono hA.1.subset inter_subset_left) hNe hAC_ne
        omega
    obtain ⟨y, hyint, hynot⟩ := Convex.exists_mem_intrinsicInterior_not_mem_biUnion
      hA.2.1 (hA.1.convex hP.convex) {affineSpan ℝ (A ∩ B), affineSpan ℝ (A ∩ C)}
      (fun S hS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl <;> assumption)
    refine ⟨y, intrinsicInterior_subset hyint, ?_, ?_⟩
    · intro hyB
      exact hynot _ (Finset.mem_insert_self _ _)
        (subset_affineSpan ℝ _ ⟨intrinsicInterior_subset hyint, hyB⟩)
    · intro hyC
      exact hynot _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (subset_affineSpan ℝ _ ⟨intrinsicInterior_subset hyint, hyC⟩)
  obtain ⟨y₁, hy₁F₁, hy₁nF₂, hy₁nF₃⟩ := hex_witness F₁ F₂ F₃ hF₁' hF₂' hF₃' h12 h13
  obtain ⟨y₂, hy₂F₂, hy₂nF₁, hy₂nF₃⟩ := hex_witness F₂ F₁ F₃ hF₂' hF₁' hF₃' h12.symm h23
  obtain ⟨y₃, hy₃F₃, hy₃nF₁, hy₃nF₂⟩ := hex_witness F₃ F₁ F₂ hF₃' hF₁' hF₂' h13.symm h23.symm
  obtain ⟨l₁, hl₁⟩ := hF₁'.1 hF₁'.2.1
  obtain ⟨l₂, hl₂⟩ := hF₂'.1 hF₂'.2.1
  obtain ⟨l₃, hl₃⟩ := hF₃'.1 hF₃'.2.1
  have hmk_psi : ∀ (F : Set E) (l : StrongDual ℝ E),
      F = {x ∈ P | ∀ y ∈ P, l y ≤ l x} → R ⊆ F →
      ∃ ψ : Q →ₗ[ℝ] ℝ, ∀ (v : V), ψ (W.mkQ v) = l v.1 := by
    intro F l hl hRF
    have hker : W ≤ LinearMap.ker (l.toLinearMap.domRestrict V) := by
      intro ⟨v, hv⟩ hvW
      change v ∈ V₀ at hvW
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      change l v = 0
      have hconst : ∀ a ∈ R, l a = l x₀ := fun a ha ↦ by
        have haF : a ∈ F := hRF ha; have hxF : x₀ ∈ F := hRF hx₀R
        rw [hl] at haF hxF
        exact le_antisymm (hxF.2 a haF.1) (haF.2 x₀ hxF.1)
      have hvanish : ∀ u ∈ V₀, l u = 0 := by
        intro u hu
        dsimp only [V₀] at hu
        rw [vectorSpan_def, Submodule.mem_span] at hu
        exact hu (LinearMap.ker l.toLinearMap) fun z hz ↦ by
          obtain ⟨a, ha, b, hb, rfl⟩ := hz
          change l (a - b) = 0
          rw [map_sub, hconst a ha, hconst b hb, sub_self]
      exact hvanish v hvW
    exact ⟨W.liftQ (l.toLinearMap.domRestrict V) hker, fun _ ↦ rfl⟩
  obtain ⟨ψ₁, hψ₁⟩ := hmk_psi F₁ l₁ hl₁ hRF₁
  obtain ⟨ψ₂, hψ₂⟩ := hmk_psi F₂ l₂ hl₂ hRF₂
  obtain ⟨ψ₃, hψ₃⟩ := hmk_psi F₃ l₃ hl₃ hRF₃
  let mkq (y : E) (hy : y ∈ P) : Q := W.mkQ ⟨y - x₀, vsub_mem_vectorSpan ℝ hy (hR.1.subset hx₀R)⟩
  let u₁ := mkq y₁ (hF₁'.1.subset hy₁F₁)
  let u₂ := mkq y₂ (hF₂'.1.subset hy₂F₂)
  let u₃ := mkq y₃ (hF₃'.1.subset hy₃F₃)
  have heval_zero : ∀ (F : Set E) (l : StrongDual ℝ E) (hl : F = {x ∈ P | ∀ y ∈ P, l y ≤ l x})
      (hRF : R ⊆ F) (ψ : Q →ₗ[ℝ] ℝ) (hψ : ∀ v : V, ψ (W.mkQ v) = l v.1)
      {y : E} (hyP : y ∈ P),
      (y ∈ F → ψ (mkq y hyP) = 0) ∧ (y ∉ F → ψ (mkq y hyP) < 0) := by
    intro F l hl hRF ψ hψ y hyP
    have hx₀F : x₀ ∈ F := hRF hx₀R
    rw [hl] at hx₀F
    have hval : ψ (mkq y hyP) = l y - l x₀ := by
      rw [hψ]; change l (y - x₀) = l y - l x₀; exact map_sub l y x₀
    rw [hval]
    refine ⟨fun hyF ↦ ?_, fun hynF ↦ ?_⟩
    · rw [hl] at hyF; linarith [hx₀F.2 y hyP, hyF.2 x₀ hx₀F.1]
    · have hle : l y ≤ l x₀ := hx₀F.2 y hyP
      have hne : l y ≠ l x₀ := fun heq ↦ hynF <| by
        rw [hl]; exact ⟨hyP, fun z hzP ↦ heq ▸ hx₀F.2 z hzP⟩
      linarith [lt_of_le_of_ne hle hne]
  have h11 : ψ₁ u₁ = 0 := (heval_zero F₁ l₁ hl₁ hRF₁ ψ₁ hψ₁ (hF₁'.1.subset hy₁F₁)).1 hy₁F₁
  have h22 : ψ₂ u₂ = 0 := (heval_zero F₂ l₂ hl₂ hRF₂ ψ₂ hψ₂ (hF₂'.1.subset hy₂F₂)).1 hy₂F₂
  have h33 : ψ₃ u₃ = 0 := (heval_zero F₃ l₃ hl₃ hRF₃ ψ₃ hψ₃ (hF₃'.1.subset hy₃F₃)).1 hy₃F₃
  have h12_neg : ψ₁ u₂ < 0 := (heval_zero F₁ l₁ hl₁ hRF₁ ψ₁ hψ₁ (hF₂'.1.subset hy₂F₂)).2 hy₂nF₁
  have h13_neg : ψ₁ u₃ < 0 := (heval_zero F₁ l₁ hl₁ hRF₁ ψ₁ hψ₁ (hF₃'.1.subset hy₃F₃)).2 hy₃nF₁
  have h21_neg : ψ₂ u₁ < 0 := (heval_zero F₂ l₂ hl₂ hRF₂ ψ₂ hψ₂ (hF₁'.1.subset hy₁F₁)).2 hy₁nF₂
  have h23_neg : ψ₂ u₃ < 0 := (heval_zero F₂ l₂ hl₂ hRF₂ ψ₂ hψ₂ (hF₃'.1.subset hy₃F₃)).2 hy₃nF₂
  have h31_neg : ψ₃ u₁ < 0 := (heval_zero F₃ l₃ hl₃ hRF₃ ψ₃ hψ₃ (hF₁'.1.subset hy₁F₁)).2 hy₁nF₃
  have h32_neg : ψ₃ u₂ < 0 := (heval_zero F₃ l₃ hl₃ hRF₃ ψ₃ hψ₃ (hF₂'.1.subset hy₂F₂)).2 hy₂nF₃
  have hli : LinearIndependent ℝ ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc1 := congrArg ψ₁ hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, h11, mul_zero, zero_add, map_zero] at hc1
    have hc2 := congrArg ψ₂ hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, h22, mul_zero, add_zero, map_zero] at hc2
    intro i; fin_cases i
    · exact (mul_eq_zero.mp hc2).resolve_right h21_neg.ne
    · exact (mul_eq_zero.mp hc1).resolve_right h12_neg.ne
  have hspan : Submodule.span ℝ (Set.range ![u₁, u₂]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfinQ]
  have hu₃_mem : u₃ ∈ Submodule.span ℝ (Set.range ![u₁, u₂]) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hu₃_mem
  obtain ⟨c, hc⟩ := hu₃_mem
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hp1 : c 1 * ψ₁ u₂ = ψ₁ u₃ := by
    have := congrArg ψ₁ hc
    simpa [map_add, map_smul, smul_eq_mul, h11] using this
  have hp2 : c 0 * ψ₂ u₁ = ψ₂ u₃ := by
    have := congrArg ψ₂ hc
    simpa [map_add, map_smul, smul_eq_mul, h22] using this
  have hp3 : c 0 * ψ₃ u₁ + c 1 * ψ₃ u₂ = 0 := by
    have := congrArg ψ₃ hc
    simpa [map_add, map_smul, smul_eq_mul, h33] using this
  have hc0_pos : 0 < c 0 := by
    by_contra hle; push Not at hle
    have : 0 ≤ c 0 * ψ₂ u₁ := mul_nonneg_of_nonpos_of_nonpos hle h21_neg.le
    linarith [hp2, h23_neg]
  have hc1_pos : 0 < c 1 := by
    by_contra hle; push Not at hle
    have : 0 ≤ c 1 * ψ₁ u₂ := mul_nonneg_of_nonpos_of_nonpos hle h12_neg.le
    linarith [hp1, h13_neg]
  have hm1 : c 0 * ψ₃ u₁ < 0 := mul_neg_of_pos_of_neg hc0_pos h31_neg
  have hm2 : c 1 * ψ₃ u₂ < 0 := mul_neg_of_pos_of_neg hc1_pos h32_neg
  linarith

/-- Every `(d - 2)`-face of a convex polytope (`d ≥ 2`) is contained in at least two distinct
facets. -/
private lemma exists_two_facets_of_isKFace_sub_two {P R : Set E}
    (hP : Convex.IsPolytope P) (hdim : 2 ≤ Convex.affineDim P)
    (hR : Convex.IsKFace P (Convex.affineDim P - 2) R) :
    ∃ F₁ F₂ : Set E, IsPaperFacet P F₁ ∧ IsPaperFacet P F₂ ∧ F₁ ≠ F₂ ∧ R ⊆ F₁ ∧ R ⊆ F₂ := by
  classical
  have hdim1 : 1 ≤ Convex.affineDim P := by omega
  have hRP : R ≠ P := by intro heq; rw [heq] at hR; have := hR.2.2; omega
  obtain ⟨F₁, hF₁, hRF₁⟩ := Convex.exists_isFacet_superset hP hR.1 hR.2.1 hRP
  have hPne : P.Nonempty := hR.2.1.mono hR.1.subset
  have hPcp := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp hPcp.isConvexPolyhedron
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ P, g j p < 0)
  have hP_I : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hxP ↦ ⟨subset_affineSpan ℝ P hxP, fun j _ ↦ by rw [hPeq] at hxP; exact hxP j⟩,
      fun ⟨hxA, hI⟩ ↦ ?_⟩
    rw [hPeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : E →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm (by rw [hPeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) hxA)
  let valid := I.powerset.filter (fun J ↦ P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {x | x ∈ affineSpan ℝ P ∧ ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  let W := (vectorSpan ℝ P).dualAnnihilator
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian W
  let d := S.card
  let e := S.equivFin
  have ⟨p₀, hp₀P⟩ := hPne
  let mkAff (φ : E →ₗ[ℝ] ℝ) (sgn : ℝ) : E →ᴬ[ℝ] ℝ :=
    { toAffineMap :=
        { toFun := fun x ↦ sgn * φ (x - p₀)
          linear := sgn • φ
          map_vadd' := fun p v ↦ by
            simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul]
            rw [show v + p - p₀ = v + (p - p₀) by abel, map_add, mul_add] }
      cont := by
        have hcont : Continuous (φ.toContinuousLinearMap) := φ.toContinuousLinearMap.continuous
        exact continuous_const.mul (hcont.comp (continuous_id.sub continuous_const)) }
  let hfun : Fin (2 * d) → (E →ᴬ[ℝ] ℝ) := fun i ↦
    if hi : i.1 < d then mkAff (e.symm ⟨i.1, hi⟩).1 1
    else mkAff (e.symm ⟨i.1 - d, by omega⟩).1 (-1)
  have hA_eq : (affineSpan ℝ P : Set E) = {x | ∀ i, hfun i x ≤ 0} := by
    ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hxA i
      have hsub : x - p₀ ∈ vectorSpan ℝ P := by
        rw [← direction_affineSpan ℝ P]
        exact AffineSubspace.vsub_mem_direction hxA (subset_affineSpan ℝ P hp₀P)
      by_cases hi : i.1 < d
      · have hmemW : (e.symm ⟨i.1, hi⟩).1 ∈ W := hS ▸ Submodule.subset_span (e.symm ⟨i.1, hi⟩).2
        have hz := (Submodule.mem_dualAnnihilator _).mp hmemW (x - p₀) hsub
        change (if hi' : i.1 < d then mkAff (e.symm ⟨i.1, hi'⟩).1 1
          else mkAff (e.symm ⟨i.1 - d, by omega⟩).1 (-1)) x ≤ 0
        simp only [hi, ↓reduceDIte]
        change 1 * (e.symm ⟨i.1, hi⟩).1 (x - p₀) ≤ 0
        rw [hz, mul_zero]
      · have hmemW : (e.symm ⟨i.1 - d, by omega⟩).1 ∈ W :=
          hS ▸ Submodule.subset_span (e.symm ⟨i.1 - d, by omega⟩).2
        have hz := (Submodule.mem_dualAnnihilator _).mp hmemW (x - p₀) hsub
        change (if hi' : i.1 < d then mkAff (e.symm ⟨i.1, hi'⟩).1 1
          else mkAff (e.symm ⟨i.1 - d, by omega⟩).1 (-1)) x ≤ 0
        simp only [hi, ↓reduceDIte]
        change -1 * (e.symm ⟨i.1 - d, by omega⟩).1 (x - p₀) ≤ 0
        rw [hz, mul_zero]
    · intro hle
      have hmem_ann : ∀ φ ∈ W, φ (x - p₀) = 0 := by
        intro φ hφ
        rw [← hS, Submodule.mem_span_finset] at hφ
        obtain ⟨c, -, rfl⟩ := hφ
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
        have h1 := hle ⟨(e ⟨ψ, hψ⟩).1, Nat.lt_of_lt_of_le (e ⟨ψ, hψ⟩).2 (by dsimp [d]; omega)⟩
        have h2 := hle ⟨(e ⟨ψ, hψ⟩).1 + d, by dsimp [d]; omega⟩
        change (if hi' : (e ⟨ψ, hψ⟩).1 < d then mkAff (e.symm ⟨(e ⟨ψ, hψ⟩).1, hi'⟩).1 1
          else mkAff _ (-1)) x ≤ 0 at h1
        split_ifs at h1 with hlt
        · change (1 : ℝ) * (e.symm ⟨(e ⟨ψ, hψ⟩).1, hlt⟩).1 (x - p₀) ≤ 0 at h1
          have hidx1 : (⟨(e ⟨ψ, hψ⟩).1, hlt⟩ : Fin d) = e ⟨ψ, hψ⟩ := by ext; simp
          rw [hidx1] at h1
          have hnot : ¬ (e ⟨ψ, hψ⟩).1 + d < d := by omega
          change (if hi' : (e ⟨ψ, hψ⟩).1 + d < d then mkAff _ 1
            else mkAff (e.symm ⟨(e ⟨ψ, hψ⟩).1 + d - d, by omega⟩).1 (-1)) x ≤ 0 at h2
          split_ifs at h2
          have hidx : (⟨(e ⟨ψ, hψ⟩).1 + d - d, by omega⟩ : Fin d) = e ⟨ψ, hψ⟩ := by
            ext; simp
          change (-1 : ℝ) * (e.symm ⟨(e ⟨ψ, hψ⟩).1 + d - d, by omega⟩).1 (x - p₀) ≤ 0 at h2
          rw [hidx] at h2
          have h0 : (e.symm (e ⟨ψ, hψ⟩)).1 (x - p₀) = 0 := by linarith
          simp only [Equiv.symm_apply_apply] at h0
          rw [h0, mul_zero]
        · exact absurd (e ⟨ψ, hψ⟩).2 hlt
      have hsub : x - p₀ ∈ vectorSpan ℝ P :=
        (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (vectorSpan ℝ P) _).mp
          fun φ hφ ↦ hmem_ann φ hφ
      rw [← vsub_vadd x p₀, vsub_eq_sub]
      exact AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ P ▸ hsub)
        (subset_affineSpan ℝ P hp₀P)
  have hA_zero : ∀ x ∈ affineSpan ℝ P, ∀ i, hfun i x = 0 := by
    intro x hxA i
    have hsub : x - p₀ ∈ vectorSpan ℝ P := by
      rw [← direction_affineSpan ℝ P]
      exact AffineSubspace.vsub_mem_direction hxA (subset_affineSpan ℝ P hp₀P)
    by_cases hi : i.1 < d
    · have hmemW : (e.symm ⟨i.1, hi⟩).1 ∈ W := hS ▸ Submodule.subset_span (e.symm ⟨i.1, hi⟩).2
      have hz := (Submodule.mem_dualAnnihilator _).mp hmemW (x - p₀) hsub
      change (if hi' : i.1 < d then mkAff (e.symm ⟨i.1, hi'⟩).1 1 else mkAff _ (-1)) x = 0
      simp only [hi, ↓reduceDIte]
      change (1 : ℝ) * (e.symm ⟨i.1, hi⟩).1 (x - p₀) = 0
      rw [hz, mul_zero]
    · have hmemW : (e.symm ⟨i.1 - d, by omega⟩).1 ∈ W :=
        hS ▸ Submodule.subset_span (e.symm ⟨i.1 - d, by omega⟩).2
      have hz := (Submodule.mem_dualAnnihilator _).mp hmemW (x - p₀) hsub
      change (if hi' : i.1 < d then mkAff _ 1
        else mkAff (e.symm ⟨i.1 - d, by omega⟩).1 (-1)) x = 0
      simp only [hi, ↓reduceDIte]
      change (-1 : ℝ) * (e.symm ⟨i.1 - d, by omega⟩).1 (x - p₀) = 0
      rw [hz, mul_zero]
  let gAll : (Fin n ⊕ Fin (2 * d)) → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun j ↦ if j ∈ J then g j else 0) hfun
  have hP_all : P = {x | ∀ i, gAll i x ≤ 0} := by
    rw [hPJ]; ext x; simp only [Set.mem_ofPred_eq, Sum.forall, gAll]
    refine ⟨fun ⟨hxA, hxJ⟩ ↦ ⟨fun j ↦ ?_, fun k ↦ (hA_zero x hxA k).le⟩, fun ⟨hxJ, hxA⟩ ↦ ?_⟩
    · simp only [Sum.elim_inl]
      split_ifs with hj
      · exact hxJ j hj
      · exact le_rfl
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · have hxA' : x ∈ (affineSpan ℝ P : Set E) := by rw [hA_eq]; exact hxA
        exact hxA'
      · have := hxJ j; simp only [Sum.elim_inl, hj, ↓reduceIte] at this; exact this
  have hR_tight := Convex.isFace_eq_inter_tight_defining gAll hP_all hR.1 hR.2.1
  obtain ⟨j₀, hj₀J, hj₀R, hj₀F₁⟩ :
      ∃ j₀ ∈ J, (∀ y ∈ R, g j₀ y = 0) ∧ ¬ (∀ y ∈ F₁, g j₀ y = 0) := by
    by_contra hnone; push Not at hnone
    have hF₁R : F₁ ⊆ R := by
      intro x hxF₁
      rw [hR_tight]
      refine ⟨hF₁.1.subset hxF₁, ?_⟩
      rintro (j | k) htight
      · by_cases hj : j ∈ J
        · have hjR : ∀ y ∈ R, g j y = 0 := fun y hy ↦ by simpa [gAll, hj] using htight y hy
          simpa [gAll, hj] using hnone j hj hjR x hxF₁
        · simp [gAll, hj]
      · exact hA_zero x (subset_affineSpan ℝ P (hF₁.1.subset hxF₁)) k
    have hlt := Convex.affineDim_lt_of_isFace_ne (hF₁.1.convex hP.convex)
      (hR.1.mono hF₁.1.subset hRF₁) hR.2.1
      (by intro heq; rw [heq] at hR; have := hR.2.2; have := hF₁.2.2.2; omega)
    have hle := Convex.affineDim_mono hF₁R
    omega
  have hz_ex : ∃ z ∈ affineSpan ℝ P, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
    by_contra hall; push Not at hall
    have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
       Subset.antisymm (fun x hx ↦ by rw [hPJ] at hx; exact ⟨hx.1, fun j hj ↦
         hx.2 j (Finset.mem_of_mem_erase hj)⟩) fun x ⟨hxA, hxJ⟩ ↦ by
           rw [hPJ]; exact ⟨hxA, fun j hj ↦ if h : j = j₀ then h ▸ hall x hxA hxJ
             else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩⟩
    linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀J]
  obtain ⟨q₀, hq₀int⟩ := hPne.intrinsicInterior hP.convex
  have hq₀_lt : ∀ j ∈ J, g j q₀ < 0 := fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq).mp hq₀int).2 j
      (Finset.mem_filter.mp (hJI hj)).2
  obtain ⟨z, hzA, hzerase, hgz_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ q₀ := by linarith [hq₀_lt j₀ hj₀J]
  let t : ℝ := (-g j₀ q₀) / (g j₀ z - g j₀ q₀)
  let y : E := AffineMap.lineMap q₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hq₀_lt j₀ hj₀J]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hyA : y ∈ affineSpan ℝ P :=
    AffineMap.lineMap_mem t (subset_affineSpan ℝ P (intrinsicInterior_subset hq₀int)) hzA
  have hgy (j : Fin n) : g j y = (1 - t) * g j q₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap q₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hq₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by
    rw [hPJ]; refine ⟨hyA, fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le⟩
  let H : Set E := {x ∈ P | g j₀ x = 0}
  have hHface : Convex.IsFace P H := by
    rintro ⟨_, hx₀P, hx₀eq⟩
    refine ⟨(g j₀).contLinear, ?_⟩
    have hval (w : E) : g j₀ w = (g j₀).contLinear w + g j₀ 0 := by
      have := (g j₀).contLinear_apply_vsub w 0
      simp only [vsub_eq_sub, sub_zero] at this; linarith
    have hleP : ∀ w ∈ P, g j₀ w ≤ 0 := fun w hw ↦ by rw [hPeq] at hw; exact hw j₀
    ext w; exact and_congr_right fun hwP ↦
      ⟨fun hgw u huP ↦ by have := hleP u huP; rw [hval u] at this; rw [hval w] at hgw; linarith,
       fun hmax ↦ by
         have := hleP w hwP; have := hmax y hyP
         rw [hval y] at hgy₀; rw [hval w] at *; linarith⟩
  have hHne : H.Nonempty := ⟨y, hyP, hgy₀⟩
  have hHP : H ≠ P := fun heq ↦ (hq₀_lt j₀ hj₀J).ne (heq ▸ (intrinsicInterior_subset hq₀int)).2
  obtain ⟨F₂, hF₂, hHF₂⟩ := Convex.exists_isFacet_superset hP hHface hHne hHP
  have hRF₂ : R ⊆ F₂ := fun r hrR ↦ hHF₂ ⟨hR.1.subset hrR, hj₀R r hrR⟩
  have hF₁_tight := Convex.isFace_eq_inter_tight_defining gAll hP_all hF₁.1 hF₁.2.1
  obtain ⟨j₁, hj₁J, hj₁F₁⟩ : ∃ j₁ ∈ J, ∀ w ∈ F₁, g j₁ w = 0 := by
    by_contra hnone; push Not at hnone
    have hPF₁ : P ⊆ F₁ := by
      intro w hwP; rw [hF₁_tight]; refine ⟨hwP, ?_⟩
      rintro (j | k) htight
      · by_cases hj : j ∈ J
        · obtain ⟨u, huF₁, hgu⟩ := hnone j hj
          exact absurd (by simpa [gAll, hj] using htight u huF₁) hgu
        · simp [gAll, hj]
      · exact hA_zero w (subset_affineSpan ℝ P hwP) k
    exact hF₁.2.2.1 (Subset.antisymm hF₁.1.subset hPF₁)
  have hj₁_ne : j₁ ≠ j₀ := fun heq ↦ hj₀F₁ (heq ▸ hj₁F₁)
  have hF₁F₂ : F₁ ≠ F₂ := fun heq ↦ by
    have hyF₁ : y ∈ F₁ := heq ▸ hHF₂ ⟨hyP, hgy₀⟩
    have := hj₁F₁ y hyF₁
    have := hgy_erase j₁ (Finset.mem_erase.mpr ⟨hj₁_ne, hj₁J⟩)
    linarith
  exact ⟨F₁, F₂, (isPaperFacet_iff_isFacet hP hdim1).mpr hF₁,
    (isPaperFacet_iff_isFacet hP hdim1).mpr hF₂, hF₁F₂, hRF₁, hRF₂⟩

/-- In a 1-dimensional convex polytope, any two distinct facets are adjacent and there is no third
facet. -/
private lemma isAdjacentFacets_of_dim_one {P F G : Set E} (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P = 1) (hF : IsPaperFacet P F) (hG : IsPaperFacet P G)
    (hFG : F ≠ G) : IsAdjacentFacets P F G ∧ ¬ ∃ K, IsPaperFacet P K ∧ K ≠ F ∧ K ≠ G := by
  have hdim1 : 1 ≤ Convex.affineDim P := by omega
  have hF' := (isPaperFacet_iff_isFacet hP hdim1).mp hF
  have hG' := (isPaperFacet_iff_isFacet hP hdim1).mp hG
  have hFdim0 : Convex.affineDim F = 0 := by have := hF'.2.2.2; omega
  have hGdim0 : Convex.affineDim G = 0 := by have := hG'.2.2.2; omega
  obtain ⟨x, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨hF'.2.1, Convex.affineDim_eq_zero_iff_subsingleton.mp hFdim0⟩
  obtain ⟨y, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨hG'.2.1, Convex.affineDim_eq_zero_iff_subsingleton.mp hGdim0⟩
  have hxy : x ≠ y := fun h ↦ hFG (by subst h; rfl)
  have hinter : ({x} ∩ {y} : Set E) = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, rfl⟩; exact hxy rfl
  have hadj : IsAdjacentFacets P {x} {y} := by
    refine ⟨hF, hG, hFG, ?_⟩
    rw [hinter, signedAffineDim_empty, signedAffineDim_nonempty (hF'.2.1.mono hF'.1.subset), hdim]
    norm_num
  refine ⟨hadj, ?_⟩
  rintro ⟨K, hK, hKF, hKG⟩
  have hK' := (isPaperFacet_iff_isFacet hP hdim1).mp hK
  have hKdim0 : Convex.affineDim K = 0 := by have := hK'.2.2.2; omega
  obtain ⟨z, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨hK'.2.1, Convex.affineDim_eq_zero_iff_subsingleton.mp hKdim0⟩
  have hxz : x ≠ z := fun h ↦ hKF (by subst h; rfl)
  have hyz : y ≠ z := fun h ↦ hKG (by subst h; rfl)
  have hx_ext : x ∈ P.extremePoints ℝ :=
    exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hF'.1)
  have hy_ext : y ∈ P.extremePoints ℝ :=
    exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hG'.1)
  have hz_ext : z ∈ P.extremePoints ℝ :=
    exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.mpr hK'.1)
  have hdir1 : Module.finrank ℝ (vectorSpan ℝ P) = 1 := by rw [← Convex.affineDim_def, hdim]
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hspan_v : Submodule.span ℝ ({y - x} : Set E) = vectorSpan ℝ P := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact vsub_mem_vectorSpan ℝ hy_ext.1 hx_ext.1
    · rw [finrank_span_singleton hyx_ne, hdir1]
  have hzx : z - x ∈ Submodule.span ℝ ({y - x} : Set E) := by
    rw [hspan_v]; exact vsub_mem_vectorSpan ℝ hz_ext.1 hx_ext.1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hzx
  have hz_eq : z = (1 - t) • x + t • y := by
    have : z - x = t • (y - x) := ht.symm
    rw [smul_sub] at this
    calc z = x + (z - x) := by abel
      _ = x + (t • y - t • x) := by rw [this]
      _ = (1 - t) • x + t • y := by rw [sub_smul, one_smul]; abel
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h1t : 1 - t ≠ 0 := by linarith
    have hmem : x = (1 / (1 - t)) • z + (-t / (1 - t)) • y := by
      rw [hz_eq]
      apply smul_right_injective E h1t
      simp only [smul_add, smul_smul]
      rw [show (1 - t) * (1 / (1 - t) * (1 - t)) = 1 - t by field_simp,
        show (1 - t) * (1 / (1 - t) * t) = t by field_simp,
        show (1 - t) * (-t / (1 - t)) = -t by field_simp]
      module
    have hx_open : x ∈ openSegment ℝ z y :=
      ⟨1 / (1 - t), -t / (1 - t), div_pos zero_lt_one (by linarith),
        div_pos (by linarith) (by linarith),
        by field_simp; ring, hmem.symm⟩
    exact hxz (hx_ext.2 hz_ext.1 hy_ext.1 hx_open).symm
  · apply hxz; rw [hz_eq]; simp
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have hz_open : z ∈ openSegment ℝ x y :=
        ⟨1 - t, t, by linarith, ht_pos, by ring, hz_eq.symm⟩
      exact hxz (hz_ext.2 hx_ext.1 hy_ext.1 hz_open)
    · apply hyz; rw [hz_eq]; simp
    · have ht0 : t ≠ 0 := by linarith
      have hmem : y = ((t - 1) / t) • x + (1 / t) • z := by
        rw [hz_eq]
        apply smul_right_injective E ht0
        simp only [smul_add, smul_smul]
        rw [show t * (1 / t * (1 - t)) = 1 - t by field_simp,
          show t * (1 / t * t) = t by field_simp,
          show t * ((t - 1) / t) = t - 1 by field_simp]
        module
      have hy_open : y ∈ openSegment ℝ x z :=
        ⟨(t - 1) / t, 1 / t, div_pos (by linarith) ht_pos, div_pos zero_lt_one ht_pos,
          by field_simp; ring, hmem.symm⟩
      exact hxy (hy_ext.2 hx_ext.1 hz_ext.1 hy_open)

/-- Characterization of non-adjacent facets of a convex polytope: two distinct facets `F` and `G`
are non-adjacent if and only if there exists a third facet `K ≠ F, G` containing `F ∩ G`. -/
theorem not_isAdjacentFacets_iff_exists_facet {P F G : Set E} (hP : Convex.IsPolytope P)
    (hF : IsPaperFacet P F) (hG : IsPaperFacet P G) (hFG : F ≠ G) :
    ¬ IsAdjacentFacets P F G ↔ ∃ K : Set E, IsPaperFacet P K ∧ K ≠ F ∧ K ≠ G ∧ F ∩ G ⊆ K := by
  by_cases hdim0 : Convex.affineDim P = 0
  · exfalso
    have hPne : P.Nonempty := by
      by_contra hPe; rw [Set.not_nonempty_iff_eq_empty] at hPe; subst hPe
      have hFe := subset_empty_iff.mp hF.1.subset
      have hGe := subset_empty_iff.mp hG.1.subset
      exact hFG (hFe.trans hGe.symm)
    obtain ⟨x, rfl⟩ := exists_eq_singleton_iff_nonempty_subsingleton.mpr
      ⟨hPne, Convex.affineDim_eq_zero_iff_subsingleton.mp hdim0⟩
    rw [isPaperFacet_singleton_iff] at hF hG
    exact hFG (hF.trans hG.symm)
  by_cases hdim1 : Convex.affineDim P = 1
  · obtain ⟨hadj, hno⟩ := isAdjacentFacets_of_dim_one hP hdim1 hF hG hFG
    refine ⟨fun hn ↦ (hn hadj).elim, fun ⟨K, hK, hKF, hKG, _⟩ ↦ (hno ⟨K, hK, hKF, hKG⟩).elim⟩
  have hdim2 : 2 ≤ Convex.affineDim P := by omega
  have hdim_pos : 1 ≤ Convex.affineDim P := by omega
  have hF' := (isPaperFacet_iff_isFacet hP hdim_pos).mp hF
  have hG' := (isPaperFacet_iff_isFacet hP hdim_pos).mp hG
  have hPne : P.Nonempty := hF'.2.1.mono hF'.1.subset
  constructor
  · intro hnadj
    rcases (F ∩ G).eq_empty_or_nonempty with hEmp | hNe
    · have hFpoly : Convex.IsPolytope F := hP.of_isFace hF'.1
      have hFext_ne : (F.extremePoints ℝ).Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        have := hFpoly.convexHull_extremePoints
        rw [he, convexHull_empty] at this
        exact hF'.2.1.ne_empty this
      obtain ⟨v, hvF⟩ := hFext_ne
      have hv_ext : v ∈ P.extremePoints ℝ := by
        rw [hF'.1.extremePoints_eq] at hvF; exact hvF.1
      have hv_face : Convex.IsKFace F 0 ({v} : Set E) :=
        ⟨(hFpoly.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hvF),
          Set.singleton_nonempty v, Convex.affineDim_singleton v⟩
      have hFdim_pos : 0 < Convex.affineDim F := by have := hF'.2.2.2; omega
      have h_iter : ∀ k ≤ Convex.affineDim F,
          ∃ R : Set E, v ∈ R ∧ Convex.IsKFace F k R := by
        intro k hk
        induction k with
        | zero => exact ⟨{v}, Set.mem_singleton v, hv_face⟩
        | succ k ih =>
          obtain ⟨R, hvR, hR⟩ := ih (by omega)
          obtain ⟨R', hRR', hR'⟩ := Convex.exists_isKFace_succ_of_isKFace hFpoly hR (by omega)
          exact ⟨R', hRR' hvR, hR'⟩
      have hFdim1 : Convex.affineDim F = Convex.affineDim P - 1 := by have := hF'.2.2.2; omega
      obtain ⟨R₀, hvR₀, hR₀F⟩ := h_iter (Convex.affineDim P - 2) (by omega)
      have hR₀P : Convex.IsKFace P (Convex.affineDim P - 2) R₀ :=
        ⟨hF'.1.trans hP hR₀F.1, hR₀F.2⟩
      obtain ⟨K₁, K₂, hK₁, hK₂, h12, hRK₁, hRK₂⟩ :=
        exists_two_facets_of_isKFace_sub_two hP hdim2 hR₀P
      have hvG : v ∉ G := fun hvG ↦ by
        have : v ∈ F ∩ G := ⟨hR₀F.1.subset hvR₀, hvG⟩
        rw [hEmp] at this; exact this
      have hK₁G : K₁ ≠ G := fun heq ↦ hvG (heq ▸ hRK₁ hvR₀)
      have hK₂G : K₂ ≠ G := fun heq ↦ hvG (heq ▸ hRK₂ hvR₀)
      by_cases hK₁F : K₁ = F
      · exact ⟨K₂, hK₂, fun h ↦ h12 (hK₁F.trans h.symm), hK₂G, hEmp ▸ empty_subset _⟩
      · exact ⟨K₁, hK₁, hK₁F, hK₁G, hEmp ▸ empty_subset _⟩
    · have hFG_face : Convex.IsFace P (F ∩ G) := hF'.1.inter hG'.1
      have hFG_neF : F ∩ G ≠ F := fun heq ↦ by
        have hsub : F ⊆ G := heq ▸ inter_subset_right
        exact hFG (hF.eq_of_subset hG.1 hG.2.1 hsub).symm
      have hFG_ltF : Convex.affineDim (F ∩ G) < Convex.affineDim F :=
        Convex.affineDim_lt_of_isFace_ne (hF'.1.convex hP.convex)
          (hFG_face.mono hF'.1.subset inter_subset_left) hNe hFG_neF
      have hFG_lt2 : Convex.affineDim (F ∩ G) < Convex.affineDim P - 2 := by
        have hadj_iff : Convex.affineDim (F ∩ G) + 2 = Convex.affineDim P ↔
            IsAdjacentFacets P F G :=
          ⟨fun h ↦ ⟨hF, hG, hFG, by
            rw [signedAffineDim_nonempty hNe, signedAffineDim_nonempty hPne]; exact_mod_cast h⟩,
           fun h ↦ by
            have := h.2.2.2
            rw [signedAffineDim_nonempty hNe, signedAffineDim_nonempty hPne] at this
            exact_mod_cast this⟩
        have hne2 : Convex.affineDim (F ∩ G) + 2 ≠ Convex.affineDim P := mt hadj_iff.mp hnadj
        have := hF'.2.2.2
        omega
      have h_step : ∀ k ≤ Convex.affineDim P - 2, Convex.affineDim (F ∩ G) ≤ k →
          ∃ R : Set E, F ∩ G ⊆ R ∧ Convex.IsKFace P k R := by
        intro k hk hge
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
        subst hm
        induction m with
        | zero => exact ⟨F ∩ G, Subset.rfl, hFG_face, hNe, rfl⟩
        | succ m ih =>
          obtain ⟨R, hsub, hR⟩ := ih (by omega) (by omega)
          obtain ⟨R', hRR', hR'⟩ := Convex.exists_isKFace_succ_of_isKFace hP hR (by omega)
          exact ⟨R', hsub.trans hRR', hR'⟩
      obtain ⟨R, hsubR, hR⟩ := h_step (Convex.affineDim P - 2) le_rfl (by omega)
      obtain ⟨K₁, K₂, hK₁, hK₂, h12, hRK₁, hRK₂⟩ :=
        exists_two_facets_of_isKFace_sub_two hP hdim2 hR
      by_cases h1F : K₁ = F
      · refine ⟨K₂, hK₂, fun h ↦ h12 (h1F.trans h.symm), fun h2G ↦ ?_, hsubR.trans hRK₂⟩
        have hRFG : R ⊆ F ∩ G := subset_inter (h1F ▸ hRK₁) (h2G ▸ hRK₂)
        have := Convex.affineDim_mono hRFG
        rw [hR.2.2] at this; omega
      · by_cases h1G : K₁ = G
        · refine ⟨K₂, hK₂, fun h2F ↦ ?_, fun h ↦ h12 (h1G.trans h.symm), hsubR.trans hRK₂⟩
          have hRFG : R ⊆ F ∩ G := subset_inter (h2F ▸ hRK₂) (h1G ▸ hRK₁)
          have := Convex.affineDim_mono hRFG
          rw [hR.2.2] at this; omega
        · exact ⟨K₁, hK₁, h1F, h1G, hsubR.trans hRK₁⟩
  · rintro ⟨K, hK, hKF, hKG, hsubK⟩ hadj
    rcases (F ∩ G).eq_empty_or_nonempty with hEmp | hNe
    · rw [IsAdjacentFacets, hEmp, signedAffineDim_empty, signedAffineDim_nonempty hPne] at hadj
      omega
    · have hadj_dim : Convex.affineDim (F ∩ G) = Convex.affineDim P - 2 := by
        have := hadj.2.2.2
        rw [signedAffineDim_nonempty hNe, signedAffineDim_nonempty hPne] at this
        omega
      exact not_three_facets_of_isKFace_sub_two hP hdim2
        ⟨hF'.1.inter hG'.1, hNe, hadj_dim⟩ hF hG hK hFG hKF.symm hKG.symm
        inter_subset_left inter_subset_right hsubK

end NormedPolytope

end PolytopeAdjacency

end Papers.arxiv_2207_06925
