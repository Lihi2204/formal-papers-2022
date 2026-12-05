module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolyhedralFan.Basic
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Papers.arxiv_2212_11104.FundamentalTriple

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Inward Normal Fans of Polytopes

Section 2.1 polytope-to-fan theory for Battaglia–Prato (`arXiv:2212.11104`):

- **Inward normal cones and inward normal fans** (`inwardNormalCone`, `inwardNormalPointedCone`,
  `inwardNormalFan`): obtained from the outward normal fan via sign reversal (`-P`), with
  completeness, convex full-dimensional support, the inclusion-reversing face-to-cone order
  isomorphism (`inwardNormalFanFaceOrderIso`), dimension complementarity, and the equivalence
  `(inwardNormalFan hP hInt).IsSimplicial ↔ Convex.IsSimplePolytope P`.
- **Rational and quasirational polytopes** (`IsRationalPolytope`, `IsQuasirationalPolytope`):
  defined via rationality and quasirationality of the inward normal fan.

## Main declarations

- `Papers.arxiv_2212_11104.inwardNormalCone`, `inwardNormalPointedCone`, `inwardNormalFan`,
  `mem_inwardNormalFan_cones`, `isComplete_inwardNormalFan`,
  `hasConvexFullSupport_inwardNormalFan`, `inwardNormalFanFaceOrderIso`,
  `coneDim_inwardNormalPointedCone_add_finrank`,
  `isSimplicial_inwardNormalFan_iff_isSimplePolytope`.
- `Papers.arxiv_2212_11104.IsRationalPolytope`, `IsQuasirationalPolytope`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`).
- Section 2.1 (lines 397–428): inward normal fan `Σ_Δ`, face-cone inclusion-reversing bijection,
  simpliciality iff simple polytope, completeness, rational and quasirational polytopes.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped Pointwise InnerProductSpace

/-! ### 1. Inward Normal Cones and Inward Normal Fans -/

section InwardNormalCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **inward normal cone** of a set `P` along a subset `F`, consisting of all `u` minimizing
`⟪·, u⟫_ℝ` over `P` along `F`. -/
def inwardNormalCone (P F : Set E) : Set E :=
  -Convex.normalCone P F

/-- Definitional unfolding of `inwardNormalCone`. -/
theorem inwardNormalCone_def (P F : Set E) :
    inwardNormalCone P F = -Convex.normalCone P F := by rfl

/-- The inward normal cone is the negation of the outward normal cone. -/
theorem inwardNormalCone_eq_neg_normalCone (P F : Set E) :
    inwardNormalCone P F = -Convex.normalCone P F := by rfl

/-- The inward normal cone of `(P, F)` equals the outward normal cone of `(-P, -F)`. -/
theorem inwardNormalCone_eq_normalCone_neg (P F : Set E) :
    inwardNormalCone P F = Convex.normalCone (-P) (-F) :=
  (Convex.normalCone_neg P F).symm

/-- Membership in `inwardNormalCone P F` is equivalent to `-u ∈ Convex.normalCone P F`. -/
@[simp]
theorem mem_inwardNormalCone_iff {P F : Set E} {u : E} :
    u ∈ inwardNormalCone P F ↔ -u ∈ Convex.normalCone P F := Iff.rfl

/-- Elementwise characterization of `inwardNormalCone P F` when `F ⊆ P`. -/
theorem mem_inwardNormalCone_iff_forall {P F : Set E} (hFK : F ⊆ P) {u : E} :
    u ∈ inwardNormalCone P F ↔ ∀ x ∈ F, ∀ y ∈ P, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
  rw [mem_inwardNormalCone_iff, Convex.mem_normalCone_iff_forall hFK]
  constructor
  · intro h x hx y hy
    have h' := h x hx y hy
    rw [inner_neg_right, inner_neg_right, neg_le_neg_iff] at h'
    exact h'
  · intro h x hx y hy
    rw [inner_neg_right, inner_neg_right, neg_le_neg_iff]
    exact h x hx y hy

/-- The inward normal cone of `(P, F)` bundled as a `PointedCone ℝ E`. -/
def inwardNormalPointedCone (P F : Set E) (hFK : F ⊆ P) : PointedCone ℝ E :=
  Convex.normalPointedCone (-P) (-F) (Set.neg_subset_neg.mpr hFK)

/-- Definitional unfolding of `inwardNormalPointedCone`. -/
theorem inwardNormalPointedCone_def (P F : Set E) (hFK : F ⊆ P) :
    inwardNormalPointedCone P F hFK =
      Convex.normalPointedCone (-P) (-F) (Set.neg_subset_neg.mpr hFK) := by rfl

/-- The underlying set of `inwardNormalPointedCone P F hFK` is `inwardNormalCone P F`. -/
@[simp]
theorem coe_inwardNormalPointedCone (P F : Set E) (hFK : F ⊆ P) :
    (inwardNormalPointedCone P F hFK : Set E) = inwardNormalCone P F := by
  rw [inwardNormalPointedCone_def, Convex.coe_normalPointedCone,
    inwardNormalCone_eq_normalCone_neg]

/-- Membership in `inwardNormalPointedCone P F hFK` coincides with `inwardNormalCone P F`. -/
@[simp]
theorem mem_inwardNormalPointedCone_iff {P F : Set E} {hFK : F ⊆ P} {u : E} :
    u ∈ inwardNormalPointedCone P F hFK ↔ u ∈ inwardNormalCone P F := by
  rw [inwardNormalPointedCone_def, Convex.mem_normalPointedCone_iff,
    inwardNormalCone_eq_normalCone_neg]

/-- Elementwise characterization of membership in `inwardNormalPointedCone P F hFK`. -/
theorem mem_inwardNormalPointedCone_iff_forall {P F : Set E} {hFK : F ⊆ P} {u : E} :
    u ∈ inwardNormalPointedCone P F hFK ↔ ∀ x ∈ F, ∀ y ∈ P, ⟪x, u⟫_ℝ ≤ ⟪y, u⟫_ℝ := by
  rw [mem_inwardNormalPointedCone_iff, mem_inwardNormalCone_iff_forall hFK]

/-- Negation preserves the convex polytope property. -/
theorem isPolytope_neg {P : Set E} (hP : Convex.IsPolytope P) : Convex.IsPolytope (-P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  refine ⟨S.image (-·), ?_⟩
  have hneg : ((-LinearMap.id (R := ℝ) (M := E)) '' (S : Set E)) = -(S : Set E) := by
    ext x
    simp
  have hneg2 : ((-LinearMap.id (R := ℝ) (M := E)) '' convexHull ℝ (S : Set E)) =
      -convexHull ℝ (S : Set E) := by
    ext x
    simp
  rw [Finset.coe_image, show (-· : E → E) '' (S : Set E) =
      (-LinearMap.id (R := ℝ) (M := E)) '' (S : Set E) from rfl,
    ← LinearMap.image_convexHull, hneg2]

omit [InnerProductSpace ℝ E] in
/-- Negation preserves nonemptiness of the interior. -/
theorem interior_neg_nonempty {P : Set E} (hInt : (interior P).Nonempty) :
    (interior (-P)).Nonempty := by
  obtain ⟨x, hx⟩ := hInt
  refine ⟨-x, ?_⟩
  have h := (Homeomorph.neg E).image_interior P
  have hmem : -x ∈ (Homeomorph.neg E) '' interior P := ⟨x, hx, rfl⟩
  rw [h] at hmem
  simpa [Set.image_neg_eq_neg] using hmem

/-- A subset `F` is a face of `P` if and only if `-F` is a face of `-P`. -/
theorem isFace_neg_iff {P F : Set E} : Convex.IsFace (-P) (-F) ↔ Convex.IsFace P F := by
  have hdir : ∀ A B : Set E, Convex.IsFace A B → Convex.IsFace (-A) (-B) := by
    intro A B hAB
    rw [Convex.isFace_iff] at hAB ⊢
    intro hBne
    have hBne' : B.Nonempty := by
      obtain ⟨y, hy⟩ := hBne
      exact ⟨-y, by simpa using hy⟩
    obtain ⟨l, hl⟩ := hAB hBne'
    refine ⟨-l, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : -x ∈ B := hx
      rw [hl] at hx'
      refine ⟨by simpa using hx'.1, fun y hy ↦ ?_⟩
      have hle := hx'.2 (-y) (by simpa using hy)
      simp only [neg_apply, map_neg] at hle ⊢
      linarith
    · rintro ⟨hxA, hmax⟩
      change -x ∈ B
      rw [hl]
      refine ⟨by simpa using hxA, fun y hy ↦ ?_⟩
      have hle := hmax (-y) (by simpa using hy)
      simp only [neg_apply, map_neg] at hle ⊢
      linarith
  exact ⟨fun h ↦ by simpa using hdir (-P) (-F) h, hdir P F⟩

end InwardNormalCones

section InwardNormalFan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **inward normal fan** `Σ_Δ` of a full-dimensional convex polytope `P`, defined as the
outward normal fan of `-P`. -/
def inwardNormalFan {P : Set E} (hP : Convex.IsPolytope P) (hInt : (interior P).Nonempty) :
    Convex.PolyhedralFan E :=
  (isPolytope_neg hP).normalFan (interior_neg_nonempty hInt)

/-- Definitional unfolding of `inwardNormalFan`. -/
theorem inwardNormalFan_def {P : Set E} (hP : Convex.IsPolytope P) (hInt : (interior P).Nonempty) :
    inwardNormalFan hP hInt = (isPolytope_neg hP).normalFan (interior_neg_nonempty hInt) := by rfl

/-- The cones of `inwardNormalFan hP hInt` are precisely the inward normal pointed cones of
nonempty faces of `P`. -/
theorem mem_inwardNormalFan_cones {P : Set E} {hP : Convex.IsPolytope P}
    {hInt : (interior P).Nonempty} {σ : PointedCone ℝ E} :
    σ ∈ (inwardNormalFan hP hInt).cones ↔
      ∃ (F : Set E) (hF : Convex.IsFace P F),
        F.Nonempty ∧ σ = inwardNormalPointedCone P F hF.subset := by
  rw [inwardNormalFan_def, Convex.IsPolytope.mem_normalFan_cones]
  constructor
  · rintro ⟨G, hG, hGne, rfl⟩
    have hF : Convex.IsFace P (-G) := by
      rw [← isFace_neg_iff, neg_neg]
      exact hG
    have hFne : (-G).Nonempty := hGne.neg
    refine ⟨-G, hF, hFne, ?_⟩
    ext u
    simp [inwardNormalPointedCone_def]
  · rintro ⟨F, hF, hFne, rfl⟩
    exact ⟨-F, isFace_neg_iff.mpr hF, hFne.neg, rfl⟩

/-- The inward normal fan is obtained from the outward normal fan via the linear involution
`-id`. -/
theorem inwardNormalFan_eq_mapEquiv_normalFan {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    inwardNormalFan hP hInt = (hP.normalFan hInt).mapEquiv (LinearEquiv.neg ℝ) := by
  ext σ
  rw [mem_inwardNormalFan_cones, Convex.PolyhedralFan.mem_mapEquiv_cones]
  constructor
  · rintro ⟨F, hF, hFne, rfl⟩
    refine ⟨Convex.normalPointedCone P F hF.subset,
      Convex.IsPolytope.mem_normalFan_cones.mpr ⟨F, hF, hFne, rfl⟩, ?_⟩
    ext u
    simp only [PointedCone.mem_map, LinearEquiv.coe_coe, LinearEquiv.neg_apply,
      Convex.mem_normalPointedCone_iff, mem_inwardNormalPointedCone_iff,
      mem_inwardNormalCone_iff]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ by rwa [← hvu, neg_neg], fun hu ↦ ⟨-u, hu, neg_neg u⟩⟩
  · rintro ⟨τ, hτ, rfl⟩
    rw [Convex.IsPolytope.mem_normalFan_cones] at hτ
    obtain ⟨F, hF, hFne, rfl⟩ := hτ
    refine ⟨F, hF, hFne, ?_⟩
    ext u
    simp only [PointedCone.mem_map, LinearEquiv.coe_coe, LinearEquiv.neg_apply,
      Convex.mem_normalPointedCone_iff, mem_inwardNormalPointedCone_iff,
      mem_inwardNormalCone_iff]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ by rwa [← hvu, neg_neg], fun hu ↦ ⟨-u, hu, neg_neg u⟩⟩

/-- The inward normal fan of a full-dimensional convex polytope is complete. -/
theorem isComplete_inwardNormalFan {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    (inwardNormalFan hP hInt).IsComplete :=
  (isPolytope_neg hP).isComplete_normalFan (interior_neg_nonempty hInt)

/-- The inward normal fan of a full-dimensional convex polytope has convex full-dimensional
support. -/
theorem hasConvexFullSupport_inwardNormalFan {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    HasConvexFullSupport (inwardNormalFan hP hInt) :=
  isComplete_hasConvexFullSupport (isComplete_inwardNormalFan hP hInt)

/-- Inclusion of inward normal cones reverses inclusion of nonempty faces of a polytope. -/
theorem inwardNormalPointedCone_le_iff {P F₁ F₂ : Set E} (hP : Convex.IsPolytope P)
    (hF₁ : Convex.IsFace P F₁)
    (hF₂ : Convex.IsFace P F₂) (hF₂ne : F₂.Nonempty) :
    inwardNormalPointedCone P F₂ hF₂.subset ≤ inwardNormalPointedCone P F₁ hF₁.subset ↔
      F₁ ⊆ F₂ := by
  constructor
  · intro hle
    have hnegP : Convex.IsPolytope (-P) := isPolytope_neg hP
    have hF₂' : Convex.IsFace (-P) (-F₂) := isFace_neg_iff.mpr hF₂
    have hcone_ne : (Convex.normalCone (-P) (-F₂)).Nonempty :=
      Convex.normalCone_nonempty (Set.neg_subset_neg.mpr hF₂.subset)
    obtain ⟨u, hu_int⟩ := hcone_ne.intrinsicInterior (Convex.convex_normalCone (-P) (-F₂))
    have hsupp : -F₂ = Convex.supportFaceSet (-P) u :=
      (hnegP.mem_intrinsicInterior_normalCone_iff hF₂' hF₂ne.neg).mp hu_int
    have hu_mem : u ∈ inwardNormalPointedCone P F₂ hF₂.subset := by
      rw [inwardNormalPointedCone_def, Convex.mem_normalPointedCone_iff]
      exact intrinsicInterior_subset hu_int
    have hu₁ : u ∈ Convex.normalCone (-P) (-F₁) := by
      have h1 := hle hu_mem
      rwa [inwardNormalPointedCone_def, Convex.mem_normalPointedCone_iff] at h1
    rw [Convex.mem_normalCone_iff, ← hsupp] at hu₁
    intro x hx
    have hx' : -x ∈ -F₂ := hu₁ (Set.neg_mem_neg.mpr hx)
    exact Set.neg_mem_neg.mp hx'
  · intro hsub u hu
    rw [inwardNormalPointedCone_def, Convex.mem_normalPointedCone_iff] at hu ⊢
    exact Convex.normalCone_antitone (-P) (Set.neg_subset_neg.mpr hsub) hu

/-- Inclusion-reversing order isomorphism between nonempty faces of `P` and cones of
`inwardNormalFan hP hInt`. -/
noncomputable def inwardNormalFanFaceOrderIso {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    {F : Set E // Convex.IsFace P F ∧ F.Nonempty} ≃o
      ({σ : PointedCone ℝ E // σ ∈ (inwardNormalFan hP hInt).cones})ᵒᵈ :=
  OrderIso.ofRelIsoLT
    { toFun := fun F ↦ OrderDual.toDual
        ⟨inwardNormalPointedCone P F.1 F.2.1.subset,
          (mem_inwardNormalFan_cones (hP := hP) (hInt := hInt)).mpr ⟨F.1, F.2.1, F.2.2, rfl⟩⟩
      invFun := fun σ ↦
        let h := mem_inwardNormalFan_cones.mp (OrderDual.ofDual σ).2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
      left_inv := fun F ↦ by
        ext1
        dsimp only
        set h := (mem_inwardNormalFan_cones (hP := hP) (hInt := hInt)).mp
          ((mem_inwardNormalFan_cones (hP := hP) (hInt := hInt)).mpr ⟨F.1, F.2.1, F.2.2, rfl⟩)
        have heq : inwardNormalPointedCone P F.1 F.2.1.subset =
            inwardNormalPointedCone P h.choose h.choose_spec.1.subset := h.choose_spec.2.2
        have h1 : h.choose ⊆ F.1 :=
          (inwardNormalPointedCone_le_iff hP h.choose_spec.1 F.2.1 F.2.2).mp heq.le
        have h2 : F.1 ⊆ h.choose :=
          (inwardNormalPointedCone_le_iff hP F.2.1 h.choose_spec.1 h.choose_spec.2.1).mp heq.ge
        exact Set.Subset.antisymm h1 h2
      right_inv := fun σ ↦ by
        apply OrderDual.ofDual.injective
        ext1
        dsimp only
        exact (mem_inwardNormalFan_cones.mp (OrderDual.ofDual σ).2).choose_spec.2.2.symm
      map_rel_iff' := fun {F₁ F₂} ↦ by
        dsimp only
        change (inwardNormalPointedCone P F₂.1 F₂.2.1.subset <
          inwardNormalPointedCone P F₁.1 F₁.2.1.subset) ↔ F₁.1 ⊂ F₂.1
        rw [lt_iff_le_not_ge, Set.ssubset_iff_subset_ne]
        have hle := inwardNormalPointedCone_le_iff hP F₁.2.1 F₂.2.1 F₂.2.2
        have hge := inwardNormalPointedCone_le_iff hP F₂.2.1 F₁.2.1 F₁.2.2
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨hle.mp h1, fun heq ↦ h2 ?_⟩
          rw [hge, heq]
        · rintro ⟨h1, hne⟩
          exact ⟨hle.mpr h1, fun h2 ↦ hne (Set.Subset.antisymm h1 (hge.mp h2))⟩ }

/-- Evaluation of `inwardNormalFanFaceOrderIso`. -/
@[simp]
theorem inwardNormalFanFaceOrderIso_apply {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) (F : {F : Set E // Convex.IsFace P F ∧ F.Nonempty}) :
    (OrderDual.ofDual (inwardNormalFanFaceOrderIso hP hInt F)).1 =
      inwardNormalPointedCone P F.1 F.2.1.subset := by
  simp [inwardNormalFanFaceOrderIso]

/-- Dimension complementarity between a nonempty face `F` of a polytope `P` and its inward normal
cone: `coneDim (inwardNormalPointedCone P F _) + finrank (vectorSpan ℝ F) = finrank E`. -/
theorem coneDim_inwardNormalPointedCone_add_finrank {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) :
    coneDim (inwardNormalPointedCone P F hF.subset) + Module.finrank ℝ (vectorSpan ℝ F) =
      Module.finrank ℝ E := by
  have hnegP : Convex.IsPolytope (-P) := isPolytope_neg hP
  have hnegF : Convex.IsFace (-P) (-F) := isFace_neg_iff.mpr hF
  rw [coneDim_def, coe_inwardNormalPointedCone, inwardNormalCone_eq_normalCone_neg,
    hnegP.span_normalCone_eq_orthogonal_vectorSpan hnegF hFne.neg]
  have hvs : vectorSpan ℝ (-F) = vectorSpan ℝ F := by
    rw [vectorSpan_def, vectorSpan_def]
    have hsub : (-F : Set E) -ᵥ (-F : Set E) = -(F -ᵥ F) := by
      ext x
      simp only [Set.mem_vsub, Set.mem_neg, vsub_eq_sub]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨-a, ha, -b, hb, by abel⟩
      · rintro ⟨a, ha, b, hb, h⟩
        refine ⟨-a, by simpa using ha, -b, by simpa using hb, ?_⟩
        have h' := congrArg (-·) h
        simpa [neg_sub, sub_eq_add_neg, add_comm] using h'
    rw [hsub]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x hx
      have hx' : -x ∈ F -ᵥ F := hx
      simpa using Submodule.neg_mem _ (Submodule.subset_span hx')
    · rw [Submodule.span_le]
      intro x hx
      have hx' : -x ∈ -(F -ᵥ F) := by simpa using hx
      simpa using Submodule.neg_mem _ (Submodule.subset_span hx')
  rw [hvs, add_comm]
  exact Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ F)

/-! #### Simpliciality of the inward normal fan vs. simplicity of the polytope -/

private lemma normalFan_vadd_eq {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) (v : E)
    (hPv : Convex.IsPolytope (v +ᵥ P)) (hIntv : (interior (v +ᵥ P)).Nonempty) :
    hPv.normalFan hIntv = hP.normalFan hInt := by
  ext σ
  rw [Convex.IsPolytope.mem_normalFan_cones, Convex.IsPolytope.mem_normalFan_cones]
  have hvadd_face : ∀ A B : Set E, Convex.IsFace (v +ᵥ A) (v +ᵥ B) ↔ Convex.IsFace A B := by
    intro A B
    have hdir : ∀ (w : E) (X Y : Set E), Convex.IsFace X Y → Convex.IsFace (w +ᵥ X) (w +ᵥ Y) := by
      intro w X Y hXY
      rw [Convex.isFace_iff] at hXY ⊢
      intro hYne
      have hYne' : Y.Nonempty := by
        obtain ⟨y, hy⟩ := hYne
        obtain ⟨z, hz, rfl⟩ := hy
        exact ⟨z, hz⟩
      obtain ⟨l, hl⟩ := hXY hYne'
      refine ⟨l, ?_⟩
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hl] at hz
        refine ⟨Set.vadd_mem_vadd_set hz.1, fun y hy ↦ ?_⟩
        obtain ⟨y', hy', rfl⟩ := hy
        simp only [vadd_eq_add, map_add, add_le_add_iff_left]
        exact hz.2 y' hy'
      · rintro ⟨hx, hmax⟩
        obtain ⟨z, hz, rfl⟩ := hx
        refine ⟨z, ?_, rfl⟩
        rw [hl]
        refine ⟨hz, fun y hy ↦ ?_⟩
        have hle := hmax (w +ᵥ y) (Set.vadd_mem_vadd_set hy)
        simpa only [vadd_eq_add, map_add, add_le_add_iff_left] using hle
    exact ⟨fun h ↦ by simpa [vadd_vadd] using hdir (-v) (v +ᵥ A) (v +ᵥ B) h, hdir v A B⟩
  constructor
  · rintro ⟨G, hG, hGne, rfl⟩
    refine ⟨(-v) +ᵥ G, ?_, hGne.vadd_set, ?_⟩
    · rw [← hvadd_face P ((-v) +ᵥ G), vadd_vadd, add_neg_cancel, zero_vadd]
      exact hG
    · ext u
      rw [Convex.mem_normalPointedCone_iff, Convex.mem_normalPointedCone_iff]
      have h := Convex.normalCone_vadd P ((-v) +ᵥ G) v
      rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
      rw [h]
  · rintro ⟨F, hF, hFne, rfl⟩
    refine ⟨v +ᵥ F, (hvadd_face P F).mpr hF, hFne.vadd_set, ?_⟩
    ext u
    rw [Convex.mem_normalPointedCone_iff, Convex.mem_normalPointedCone_iff,
      Convex.normalCone_vadd]

omit [FiniteDimensional ℝ E] in
private lemma inner_pos_of_mem_normalCone_of_zero_mem_interior {P F : Set E}
    (h0 : (0 : E) ∈ interior P) (hFK : F ⊆ P) {x u : E}
    (hx : x ∈ F) (hu : u ∈ Convex.normalCone P F) (hne : u ≠ 0) :
    0 < ⟪x, u⟫_ℝ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
  let t : ℝ := r / (2 * ‖u‖)
  have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hne))
  have htu : t • u ∈ P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
    field_simp
    linarith
  have hle : ⟪t • u, u⟫_ℝ ≤ ⟪x, u⟫_ℝ :=
    (Convex.mem_normalCone_iff_forall hFK).mp hu x hx (t • u) htu
  have hpos : 0 < ⟪t • u, u⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hne))
  exact hpos.trans_le hle

omit [FiniteDimensional ℝ E] in
private lemma normalPointedCone_eq_hull_dualFace {P F : Set E}
    (h0 : (0 : E) ∈ interior P) (hFK : F ⊆ P) (hFne : F.Nonempty) :
    Convex.normalPointedCone P F hFK =
      PointedCone.hull ℝ (Convex.dualFace (InnerProductSpace.oneSidedPolar P) F) := by
  let P' := InnerProductSpace.oneSidedPolar P
  refine le_antisymm ?_ ?_
  · intro u hu
    by_cases hu0 : u = 0
    · rw [hu0]
      exact zero_mem _
    · obtain ⟨x₀, hx₀⟩ := hFne
      have hpos : 0 < ⟪x₀, u⟫_ℝ :=
        inner_pos_of_mem_normalCone_of_zero_mem_interior h0 hFK hx₀ hu hu0
      let c : ℝ := ⟪x₀, u⟫_ℝ
      have hy_mem : c⁻¹ • u ∈ Convex.dualFace P' F := by
        rw [Convex.mem_dualFace_iff]
        refine ⟨?_, ?_⟩
        · rw [InnerProductSpace.mem_oneSidedPolar]
          intro z hz
          rw [real_inner_smul_right]
          have hle : ⟪z, u⟫_ℝ ≤ c :=
            (Convex.mem_normalCone_iff_forall hFK).mp hu x₀ hx₀ z hz
          calc c⁻¹ * ⟪z, u⟫_ℝ ≤ c⁻¹ * c :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
            _ = 1 := inv_mul_cancel₀ hpos.ne'
        · intro x hx
          rw [real_inner_smul_right]
          have h1 : ⟪x, u⟫_ℝ ≤ c :=
            (Convex.mem_normalCone_iff_forall hFK).mp hu x₀ hx₀ x (hFK hx)
          have h2 : c ≤ ⟪x, u⟫_ℝ :=
            (Convex.mem_normalCone_iff_forall hFK).mp hu x hx x₀ (hFK hx₀)
          rw [le_antisymm h1 h2, inv_mul_cancel₀ hpos.ne']
      have hu_eq : u = c • (c⁻¹ • u) := by
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hu_eq]
      exact (PointedCone.hull ℝ (Convex.dualFace P' F)).smul_mem hpos.le
        (PointedCone.subset_hull hy_mem)
  · rw [Submodule.span_le]
    intro y hy
    rw [Convex.mem_dualFace_iff, InnerProductSpace.mem_oneSidedPolar] at hy
    rw [SetLike.mem_coe, Convex.mem_normalPointedCone_iff,
      Convex.mem_normalCone_iff_forall hFK]
    intro x hx z hz
    rw [hy.2 x hx]
    exact hy.1 z hz

omit [FiniteDimensional ℝ E] in
private lemma linearIndepOn_of_affineIndep_hyperplane {s : Set E} {x₀ : E}
    (hs_hyp : ∀ y ∈ s, ⟪x₀, y⟫_ℝ = 1) (hs_aff : AffineIndependent ℝ (fun y : s ↦ y.1)) :
    LinearIndepOn ℝ id s := by
  rw [LinearIndepOn, linearIndependent_iff']
  intro t g hg i hi
  have hsum_eq : ∑ j ∈ t, g j = 0 := by
    have h0 := congrArg (fun z : E ↦ ⟪x₀, z⟫_ℝ) hg
    simp only [inner_zero_right, inner_sum, real_inner_smul_right, id_eq] at h0
    have h1 : ∑ j ∈ t, g j * ⟪x₀, j.1⟫_ℝ = ∑ j ∈ t, g j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hs_hyp j.1 j.2, mul_one]
    rwa [h1] at h0
  exact affineIndependent_iff.mp hs_aff t g hsum_eq (by simpa using hg) i hi

private lemma isSimplicial_normalFan_iff_isSimplicialPolytope_polar {P : Set E}
    (hP : Convex.IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    (hP.normalFan (⟨0, h0⟩ : (interior P).Nonempty)).IsSimplicial ↔
      Convex.IsSimplicialPolytope (InnerProductSpace.oneSidedPolar P) := by
  classical
  let P' := InnerProductSpace.oneSidedPolar P
  obtain ⟨hP'_poly, h0', hP''⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  constructor
  · intro hSimp
    rw [Convex.isSimplicialPolytope_iff]
    refine ⟨hP'_poly, fun H hH ↦ ?_⟩
    obtain ⟨v, hv_ext, hdualH⟩ :=
      Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP'_poly h0' hH
    rw [hP''] at hv_ext hdualH
    have hH_eq : H = Convex.dualFace P' {v} := by
      have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hP'_poly h0' hH.isFace
      rw [hP''] at hinv
      change Convex.dualFace P' (Convex.dualFace P H) = H at hinv
      rw [hdualH] at hinv
      exact hinv.symm
    have hv_mem : v ∈ P := hv_ext.1
    have hv_face : Convex.IsFace P {v} := by
      have hmin := Convex.isFace_minimalFace hP hv_mem
      rwa [(Convex.minimalFace_eq_singleton_iff hP hv_mem).mpr hv_ext] at hmin
    have hσ_mem : Convex.normalPointedCone P {v} hv_face.subset ∈
        (hP.normalFan (⟨0, h0⟩ : (interior P).Nonempty)).cones :=
      Convex.IsPolytope.mem_normalFan_cones.mpr ⟨{v}, hv_face, Set.singleton_nonempty v, rfl⟩
    obtain ⟨s, hs_fin, hs_li, hs_hull⟩ := hSimp hσ_mem
    have hpos_s : ∀ w ∈ s, 0 < ⟪v, w⟫_ℝ := by
      intro w hw
      have hw_mem : w ∈ Convex.normalCone P {v} := by
        have h1 : w ∈ Convex.normalPointedCone P {v} hv_face.subset := by
          rw [← hs_hull]
          exact PointedCone.subset_hull hw
        exact h1
      have hw_ne : w ≠ 0 := hs_li.ne_zero hw
      exact inner_pos_of_mem_normalCone_of_zero_mem_interior h0 hv_face.subset rfl hw_mem hw_ne
    let f : E → E := fun w ↦ (⟪v, w⟫_ℝ)⁻¹ • w
    let s' : Set E := f '' s
    have hs'_sub : s' ⊆ H := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hH_eq, Convex.mem_dualFace_iff]
      have hpos := hpos_s w hw
      have hw_mem : w ∈ Convex.normalCone P {v} := by
        have h1 : w ∈ Convex.normalPointedCone P {v} hv_face.subset := by
          rw [← hs_hull]
          exact PointedCone.subset_hull hw
        exact h1
      refine ⟨?_, ?_⟩
      · rw [InnerProductSpace.mem_oneSidedPolar]
        intro z hz
        dsimp [f]
        rw [real_inner_smul_right]
        have hle : ⟪z, w⟫_ℝ ≤ ⟪v, w⟫_ℝ :=
          (Convex.mem_normalCone_iff_forall hv_face.subset).mp hw_mem v rfl z hz
        calc (⟪v, w⟫_ℝ)⁻¹ * ⟪z, w⟫_ℝ ≤ (⟪v, w⟫_ℝ)⁻¹ * ⟪v, w⟫_ℝ :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      · rintro x rfl
        dsimp [f]
        rw [real_inner_smul_right, inv_mul_cancel₀ hpos.ne']
    have hs'_hull : PointedCone.hull ℝ s' = Convex.normalPointedCone P {v} hv_face.subset := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        have hpos := hpos_s w hw
        have hw_mem : w ∈ Convex.normalPointedCone P {v} hv_face.subset := by
          rw [← hs_hull]
          exact PointedCone.subset_hull hw
        exact (Convex.normalPointedCone P {v} hv_face.subset).smul_mem
          (inv_nonneg.mpr hpos.le) hw_mem
      · rw [← hs_hull, Submodule.span_le]
        intro w hw
        have hpos := hpos_s w hw
        have hrew : w = ⟪v, w⟫_ℝ • f w := by
          dsimp [f]
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [SetLike.mem_coe, hrew]
        exact (PointedCone.hull ℝ s').smul_mem hpos.le (PointedCone.subset_hull ⟨w, hw, rfl⟩)
    have hH_eq_conv : H = convexHull ℝ s' := by
      refine Set.Subset.antisymm ?_ (convexHull_min hs'_sub (hH.isFace.convex hP'_poly.convex))
      intro y hyH
      have hy_cone : y ∈ PointedCone.hull ℝ s' := by
        rw [hs'_hull,
          normalPointedCone_eq_hull_dualFace h0 hv_face.subset (Set.singleton_nonempty v),
          ← hH_eq]
        exact PointedCone.subset_hull hyH
      rw [PointedCone.mem_hull_set] at hy_cone
      obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := hy_cone
      have hvy : ⟪v, y⟫_ℝ = 1 := by
        rw [hH_eq, Convex.mem_dualFace_iff] at hyH
        exact hyH.2 v rfl
      have hsum1 : ∑ w ∈ c.support, c w = 1 := by
        have hinner := congrArg (fun z : E ↦ ⟪v, z⟫_ℝ) hc_sum
        rw [hvy] at hinner
        change ⟪v, ∑ w ∈ c.support, c w • w⟫_ℝ = 1 at hinner
        rw [inner_sum] at hinner
        have hterm : ∑ w ∈ c.support, ⟪v, c w • w⟫_ℝ = ∑ w ∈ c.support, c w := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwH : w ∈ H := hs'_sub (hc_supp hw)
          rw [hH_eq, Convex.mem_dualFace_iff] at hwH
          rw [real_inner_smul_right, hwH.2 v rfl, mul_one]
        rwa [hterm] at hinner
      have hy_cm : c.support.centerMass (fun w ↦ c w) id = y := by
        simpa [Finset.centerMass, hsum1, Finsupp.sum] using hc_sum
      rw [← hy_cm]
      exact Finset.centerMass_mem_convexHull c.support (fun w _ ↦ hc_nn w) (by linarith)
        (fun w hw ↦ hc_supp hw)
    have hs'_li : LinearIndepOn ℝ id s' := by
      let c : s → ℝˣ := fun w ↦ Units.mk0 (⟪v, w.1⟫_ℝ)⁻¹ (inv_ne_zero (hpos_s w.1 w.2).ne')
      have hli_scaled : LinearIndependent ℝ (fun w : s ↦ c w • w.1) := hs_li.units_smul c
      rw [LinearIndepOn, linearIndependent_iff']
      intro t g hg i hi
      have hrange : ∀ y : s', ∃ w : s, c w • w.1 = y.1 := by
        rintro ⟨_, w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
      choose φ hφ using hrange
      have hφ_inj : Function.Injective φ := by
        intro y₁ y₂ heq
        ext1
        rw [← hφ y₁, ← hφ y₂, heq]
      let t' : Finset s := t.image φ
      let g' : s → ℝ := fun w ↦ if h : ∃ y ∈ t, φ y = w then g h.choose else 0
      have hsum' : ∑ w ∈ t', g' w • (c w • w.1) = 0 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
        have hcongr : ∑ y ∈ t, g' (φ y) • (c (φ y) • (φ y).1) = ∑ y ∈ t, g y • y.1 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hex : ∃ y' ∈ t, φ y' = φ y := ⟨y, hy, rfl⟩
          have hch : hex.choose = y := hφ_inj hex.choose_spec.2
          simp only [g', hex, ↓reduceDIte, hch, hφ y]
        rw [hcongr]
        exact hg
      have h0' :=
        linearIndependent_iff'.mp hli_scaled t' g' hsum' (φ i) (Finset.mem_image_of_mem φ hi)
      have hex : ∃ y' ∈ t, φ y' = φ i := ⟨i, hi, rfl⟩
      have hch : hex.choose = i := hφ_inj hex.choose_spec.2
      simpa only [g', hex, ↓reduceDIte, hch] using h0'
    have hs'_fin : s'.Finite := hs_fin.image f
    let S : Finset E := hs'_fin.toFinset
    have hS_coe : (S : Set E) = s' := hs'_fin.coe_toFinset
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hs'_emp : s' = ∅ := by simpa [hemp] using hS_coe.symm
      rw [hs'_emp, convexHull_empty] at hH_eq_conv
      exact hH.nonempty.ne_empty hH_eq_conv
    let k : ℕ := S.card - 1
    have hk_add : k + 1 = S.card := Nat.sub_add_cancel hS_ne.card_pos
    let e : Fin (k + 1) ≃ S := (finCongr hk_add).trans S.equivFin.symm
    let p : Fin (k + 1) → E := fun i ↦ (e i).1
    have hp_range : Set.range p = s' := by
      rw [← hS_coe]
      ext x
      simp only [Set.mem_range, Finset.mem_coe, p]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    have hp_li : LinearIndependent ℝ p := by
      let he' : Fin (k + 1) ≃ s' :=
        e.trans (Equiv.subtypeEquivRight fun x ↦ by rw [← Finset.mem_coe, hS_coe])
      have hp_eq : p = (fun y : s' ↦ y.1) ∘ he' := funext fun _ ↦ rfl
      rw [hp_eq]
      exact hs'_li.comp he' he'.injective
    have hp_aff : AffineIndependent ℝ p := hp_li.affineIndependent ℝ
    have hdimH : Module.finrank ℝ (vectorSpan ℝ H) = k := by
      have hvs : vectorSpan ℝ H = vectorSpan ℝ (Set.range p) := by
        rw [hH_eq_conv, ← hp_range, ← direction_affineSpan, ← direction_affineSpan,
          affineSpan_convexHull]
      rw [hvs]
      exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin (k + 1))).mp hp_aff
    let eDim : Fin (k + 1) ≃ Fin (Module.finrank ℝ (vectorSpan ℝ H) + 1) :=
      finCongr (congrArg (· + 1) hdimH.symm)
    refine ⟨(⟨p, hp_aff⟩ : Affine.Simplex ℝ E k).reindex eDim, ?_⟩
    rw [Affine.Simplex.closedSimplex_def]
    have hrange_re : Set.range ((⟨p, hp_aff⟩ : Affine.Simplex ℝ E k).reindex eDim).points =
        Set.range p := by
      ext x
      simp only [Set.mem_range, Affine.Simplex.reindex_points, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦ ⟨eDim j, by simpa using hj⟩⟩
    rw [hrange_re, hp_range, hH_eq_conv]
  · intro hSimpP' σ hσ
    obtain ⟨F, hF, hFne, rfl⟩ := Convex.IsPolytope.mem_normalFan_cones.mp hσ
    by_cases hFP : F = P
    · subst F
      have hcone_bot : Convex.normalPointedCone P P hF.subset = ⊥ := by
        ext u
        rw [Convex.mem_normalPointedCone_iff, Convex.normalCone_self_eq_orthogonal_vectorSpan]
        have htop : vectorSpan ℝ P = ⊤ := by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
          rw [eq_top_iff]
          intro w _
          let t : ℝ := r / (2 * (‖w‖ + 1))
          have ht : 0 < t := div_pos hr (by positivity)
          have hmem : t • w ∈ P := interior_subset <| hball <| by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
            dsimp [t]
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
            nlinarith [norm_nonneg w]
          have hsub : t • w ∈ vectorSpan ℝ P := by
            simpa using vsub_mem_vectorSpan ℝ hmem (interior_subset h0)
          simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub
        rw [htop, Submodule.top_orthogonal_eq_bot]
        rfl
      rw [hcone_bot]
      refine ⟨∅, Set.finite_empty, by simp [LinearIndepOn], ?_⟩
      simp
    · let G : Set E := Convex.dualFace P' F
      have hG_face : Convex.IsFace P' G := Convex.isFace_dualFace_of_isPolytope hP hF
      have hG_ne : G.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hinv := Convex.dualFace_dualFace_of_zero_mem_interior hP h0 hF
        rw [show Convex.dualFace P' F = G from rfl, hemp, Convex.dualFace_empty] at hinv
        exact hFP hinv.symm
      have hG_ne_P' : G ≠ P' := by
        intro heq
        obtain ⟨x₀, hx₀⟩ := hFne
        have h0G : (0 : E) ∈ G := heq.symm ▸ InnerProductSpace.zero_mem_oneSidedPolar P
        have h1 : ⟪x₀, (0 : E)⟫_ℝ = 1 := (Convex.mem_dualFace_iff.mp h0G).2 x₀ hx₀
        simp at h1
      obtain ⟨H, hH_facet, hGH⟩ := Convex.exists_isFacet_superset hP'_poly hG_face hG_ne hG_ne_P'
      obtain ⟨s, hH_eq⟩ := (Convex.isSimplicialPolytope_iff.mp hSimpP').2 H hH_facet
      have hG_poly : Convex.IsPolytope G := hP'_poly.of_isFace hG_face
      have hG_ext_sub : G.extremePoints ℝ ⊆ Set.range s.points := by
        have hsub : G.extremePoints ℝ ⊆ H.extremePoints ℝ := by
          rw [hG_face.extremePoints_eq, hH_facet.isFace.extremePoints_eq]
          exact Set.inter_subset_inter_right _ hGH
        rw [hH_eq, Affine.Simplex.closedSimplex_def] at hsub
        exact hsub.trans extremePoints_convexHull_subset
      have hG_ext_aff : AffineIndependent ℝ (fun y : G.extremePoints ℝ ↦ y.1) := by
        choose idx hidx using fun y : G.extremePoints ℝ ↦ hG_ext_sub y.2
        have hidx_inj : Function.Injective idx := by
          intro y₁ y₂ heq
          ext1
          rw [← hidx y₁, ← hidx y₂, heq]
        have hfun : (fun y : G.extremePoints ℝ ↦ y.1) = s.points ∘ idx :=
          funext fun y ↦ (hidx y).symm
        rw [hfun]
        exact s.independent.comp_embedding ⟨idx, hidx_inj⟩
      obtain ⟨x₀, hx₀⟩ := hFne
      have hG_ext_li : LinearIndepOn ℝ id (G.extremePoints ℝ) :=
        linearIndepOn_of_affineIndep_hyperplane
          (fun y hy ↦ (Convex.mem_dualFace_iff.mp (extremePoints_subset hy)).2 x₀ hx₀)
          hG_ext_aff
      have hcone_eq : Convex.normalPointedCone P F hF.subset =
          PointedCone.hull ℝ (G.extremePoints ℝ) := by
        rw [normalPointedCone_eq_hull_dualFace h0 hF.subset ⟨x₀, hx₀⟩]
        refine le_antisymm ?_ (Submodule.span_mono extremePoints_subset)
        rw [Submodule.span_le]
        calc Convex.dualFace P' F = G := rfl
          _ = convexHull ℝ (G.extremePoints ℝ) := hG_poly.convexHull_extremePoints
          _ ⊆ (PointedCone.hull ℝ (G.extremePoints ℝ) : Set E) :=
              convexHull_min PointedCone.subset_hull
                (PointedCone.hull ℝ (G.extremePoints ℝ)).convex
      rw [hcone_eq]
      exact PointedCone.IsSimplicial.hull hG_poly.extremePoints_finite hG_ext_li

/-- **Simpliciality of the inward normal fan**: the inward normal fan `Σ_Δ` of a full-dimensional
convex polytope `Δ` is simplicial if and only if `Δ` is simple. -/
theorem isSimplicial_inwardNormalFan_iff_isSimplePolytope {P : Set E}
    (hP : Convex.IsPolytope P) (hInt : (interior P).Nonempty) :
    (inwardNormalFan hP hInt).IsSimplicial ↔ Convex.IsSimplePolytope P := by
  rw [inwardNormalFan_eq_mapEquiv_normalFan hP hInt,
    Convex.PolyhedralFan.isSimplicial_mapEquiv_iff]
  obtain ⟨x₀, hx₀⟩ := hInt
  let P₀ : Set E := (-x₀) +ᵥ P
  have hP₀ : Convex.IsPolytope P₀ := by
    classical
    obtain ⟨S, rfl⟩ := hP
    refine ⟨S.image ((-x₀) +ᵥ ·), ?_⟩
    rw [Finset.coe_image]
    have h1 := (AffineEquiv.vaddConst ℝ (-x₀)).toAffineMap.image_convexHull (S : Set E)
    have h2 : ∀ A : Set E, (AffineEquiv.vaddConst ℝ (-x₀) '' A) = (-x₀) +ᵥ A := by
      intro A
      ext x
      simp only [Set.mem_image, AffineEquiv.vaddConst_apply, vadd_eq_add, Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm (-x₀) y).trans hyx⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (add_comm y (-x₀)).trans hyx⟩⟩
    simp only [AffineEquiv.coe_toAffineMap] at h1
    rw [h2, h2] at h1
    exact h1.symm
  have h0 : (0 : E) ∈ interior P₀ := by
    have h := (Homeomorph.addLeft (-x₀)).image_interior P
    have hmem : (-x₀) + x₀ ∈ (Homeomorph.addLeft (-x₀)) '' interior P := ⟨x₀, hx₀, rfl⟩
    rw [h, neg_add_cancel] at hmem
    have himg : (Homeomorph.addLeft (-x₀)) '' P = P₀ := by
      ext y
      simp only [Set.mem_image, Homeomorph.coe_addLeft, P₀, Set.mem_vadd_set, vadd_eq_add]
    rwa [himg] at hmem
  have hfan_eq : hP₀.normalFan ⟨0, h0⟩ = hP.normalFan ⟨x₀, hx₀⟩ :=
    normalFan_vadd_eq hP ⟨x₀, hx₀⟩ (-x₀) hP₀ ⟨0, h0⟩
  rw [← hfan_eq, isSimplicial_normalFan_iff_isSimplicialPolytope_polar hP₀ h0,
    Convex.isSimplicialPolytope_oneSidedPolar_iff_isSimplePolytope hP₀ h0,
    Convex.isSimplePolytope_vadd]

end InwardNormalFan

/-! ### 2. Rational and Quasirational Polytopes -/

section PolytopeRationality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A full-dimensional convex polytope `P` is **rational** if its inward normal fan is rational. -/
def IsRationalPolytope {P : Set E} (hP : Convex.IsPolytope P) (hInt : (interior P).Nonempty) :
    Prop :=
  IsRationalFan (inwardNormalFan hP hInt)

/-- Definitional unfolding of `IsRationalPolytope`. -/
theorem isRationalPolytope_def {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    IsRationalPolytope hP hInt = IsRationalFan (inwardNormalFan hP hInt) := by rfl

/-- Characterization of `IsRationalPolytope`. -/
@[simp]
theorem isRationalPolytope_iff {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    IsRationalPolytope hP hInt ↔ IsRationalFan (inwardNormalFan hP hInt) := Iff.rfl

/-- A full-dimensional convex polytope `P` is **quasirational** with respect to a quasilattice
`Q` if its inward normal fan is quasirational with respect to `Q`. -/
def IsQuasirationalPolytope {P : Set E} (hP : Convex.IsPolytope P) (hInt : (interior P).Nonempty)
    (Q : Submodule ℤ E) : Prop :=
  IsQuasirationalFan (inwardNormalFan hP hInt) Q

/-- Definitional unfolding of `IsQuasirationalPolytope`. -/
theorem isQuasirationalPolytope_def {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) (Q : Submodule ℤ E) :
    IsQuasirationalPolytope hP hInt Q = IsQuasirationalFan (inwardNormalFan hP hInt) Q := by rfl

/-- Characterization of `IsQuasirationalPolytope`. -/
@[simp]
theorem isQuasirationalPolytope_iff {P : Set E} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) {Q : Submodule ℤ E} :
    IsQuasirationalPolytope hP hInt Q ↔ IsQuasirationalFan (inwardNormalFan hP hInt) Q := Iff.rfl

/-- Every rational polytope is quasirational with respect to some quasilattice. -/
theorem IsRationalPolytope.exists_isQuasirationalPolytope {P : Set E} {hP : Convex.IsPolytope P}
    {hInt : (interior P).Nonempty} (h : IsRationalPolytope hP hInt) :
    ∃ Q : Submodule ℤ E, IsQuasirationalPolytope hP hInt Q :=
  h.exists_isQuasirationalFan

end PolytopeRationality

end Papers.arxiv_2212_11104
