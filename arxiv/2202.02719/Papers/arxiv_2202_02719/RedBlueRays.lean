module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Planar Ray Geometry and Claim 4.i

Formalization of planar ray geometry and Claim 4.i from Section 6 of Cheong--Goaoc--Holmsen
(`arXiv:2202.02719v12`, *No weak $\varepsilon$-nets for lines and convex sets in space*) over a
$2$-dimensional real inner product space $E$.

## Main declarations

- `Papers.arxiv_2202_02719.PlanarRay`, `Papers.arxiv_2202_02719.SeparatedTriple`: rays
  $\{b + t d \mid t \ge 0\}$ ($d \ne 0$) and separated triples (pairwise independent directions,
  no common line transversal).
- `Papers.arxiv_2202_02719.initTriangle`, `Papers.arxiv_2202_02719.oppSide`,
  `Papers.arxiv_2202_02719.halfStrip`, `Papers.arxiv_2202_02719.jointRegion`: initial triangle
  $X$, opposite sides $s_i$, half-strips $X_i$, joint region $Y = X_0 \cap X_1 \cap X_2$,
  convexity, `initPoints_affineIndependent`, and `disjoint_ray_oppSide`.
- `Papers.arxiv_2202_02719.jointRegion_subset_initTriangle`,
  `Papers.arxiv_2202_02719.mem_spannedTriangle_of_mem_jointRegion`,
  `Papers.arxiv_2202_02719.interior_jointRegion_subset_interior_spannedTriangle`: $Y \subseteq X$
  and containment of $Y$ (resp. $\mathrm{int}(Y)$) in every spanned triangle (resp. its interior).
- `Papers.arxiv_2202_02719.exists_perturbation_ball_subset_jointRegion`,
  `Papers.arxiv_2202_02719.exists_perturbation_mem_interior_jointRegion`: perturbation stability.
- `Papers.arxiv_2202_02719.witnessSeparatedRays`,
  `Papers.arxiv_2202_02719.separatedTriple_witnessSeparatedRays`,
  `Papers.arxiv_2202_02719.zero_mem_interior_jointRegion_witnessSeparatedRays`: witness in
  $\mathbb{R}^2$.

## Source correspondence

- `v12_arxiv.tex` (§6, lines 459--491, ): all
  above declarations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02719

open Filter Set
open scoped InnerProductSpace Topology

section PlanarRay

/-- A closed ray $\{b + t \cdot d \mid t \ge 0\}$ with basepoint `base` and nonzero `dir`. -/
@[ext]
structure PlanarRay (E : Type*) [Zero E] where
  /-- The initial point (apex) of the ray. -/
  base : E
  /-- A nonzero direction vector along the ray. -/
  dir : E
  /-- Proof that the direction vector is nonzero. -/
  dir_ne_zero : dir ≠ 0

section AddCommMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Underlying point set $\{r.\mathrm{base} + t \cdot r.\mathrm{dir} \mid t \ge 0\}$ of a ray. -/
def PlanarRay.toSet (r : PlanarRay E) : Set E := {x | ∃ t : ℝ, 0 ≤ t ∧ x = r.base + t • r.dir}

/-- Definitional unfolding of `PlanarRay.toSet`. -/
theorem PlanarRay.toSet_def (r : PlanarRay E) :
    r.toSet = {x | ∃ t : ℝ, 0 ≤ t ∧ x = r.base + t • r.dir} := rfl

attribute [coe] PlanarRay.toSet

/-- Canonical coercion from `PlanarRay E` to `Set E`. -/
instance instCoeOutPlanarRaySet : CoeOut (PlanarRay E) (Set E) where coe := PlanarRay.toSet

/-- Membership of a point in a `PlanarRay E`, defined via coercion to `Set E`. -/
instance instMembershipPlanarRay : Membership E (PlanarRay E) where mem r x := x ∈ (r : Set E)

/-- Coercion from `PlanarRay E` to the subtype of points lying on the ray. -/
instance instCoeSortPlanarRayType : CoeSort (PlanarRay E) (Type _) where
  coe r := {x : E // x ∈ r}

/-- Membership in `(r : Set E)` agrees with ray membership `x ∈ r`. -/
@[simp, grind =] theorem mem_planarRay_coe {r : PlanarRay E} {x : E} :
    x ∈ (r : Set E) ↔ x ∈ r := Iff.rfl

/-- Characterization of point membership in a ray `r`. -/
@[simp, grind =] theorem mem_planarRay_iff {r : PlanarRay E} {x : E} :
    x ∈ r ↔ ∃ t : ℝ, 0 ≤ t ∧ x = r.base + t • r.dir := Iff.rfl

/-- The initial point `r.base` always belongs to the ray `r`. -/
theorem PlanarRay.base_mem (r : PlanarRay E) : r.base ∈ r := ⟨0, le_rfl, by simp⟩

/-- Every nonnegative scalar translate `r.base + t • r.dir` lies on `r`. -/
theorem PlanarRay.add_smul_mem (r : PlanarRay E) {t : ℝ} (ht : 0 ≤ t) :
    r.base + t • r.dir ∈ r := ⟨t, ht, rfl⟩

/-- Every `PlanarRay E` is nonempty as a subset of `E`. -/
theorem PlanarRay.nonempty (r : PlanarRay E) : (r : Set E).Nonempty := ⟨r.base, r.base_mem⟩

/-- Every `PlanarRay E` is convex as a subset of `E`. -/
theorem PlanarRay.convex (r : PlanarRay E) : Convex ℝ (r : Set E) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_⟩
  simp only [smul_add, smul_smul]
  nth_rw 3 [← one_smul ℝ r.base]; rw [← hab, add_smul, add_smul]; abel

end AddCommMonoid
end PlanarRay

section Regions
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The triangle `initTriangle r` spanned by the initial points of the three rays. -/
def initTriangle (r : Fin 3 → PlanarRay E) : Set E := convexHull ℝ (Set.range fun i ↦ (r i).base)

/-- Definitional unfolding of `initTriangle`. -/
theorem initTriangle_def (r : Fin 3 → PlanarRay E) :
    initTriangle r = convexHull ℝ (Set.range fun i ↦ (r i).base) := rfl

/-- The side `oppSide r i` of `initTriangle r` opposite to `(r i).base`. -/
def oppSide (r : Fin 3 → PlanarRay E) (i : Fin 3) : Set E :=
  convexHull ℝ ((fun j ↦ (r j).base) '' {j | j ≠ i})

/-- Definitional unfolding of `oppSide`. -/
theorem oppSide_def (r : Fin 3 → PlanarRay E) (i : Fin 3) :
    oppSide r i = convexHull ℝ ((fun j ↦ (r j).base) '' {j | j ≠ i}) := rfl

/-- The half-strip `halfStrip r i` swept by translates of `r i` starting on `oppSide r i`. -/
def halfStrip (r : Fin 3 → PlanarRay E) (i : Fin 3) : Set E :=
  {x | ∃ q ∈ oppSide r i, ∃ t : ℝ, 0 ≤ t ∧ x = q + t • (r i).dir}

/-- Definitional unfolding of `halfStrip`. -/
theorem halfStrip_def (r : Fin 3 → PlanarRay E) (i : Fin 3) :
    halfStrip r i = {x | ∃ q ∈ oppSide r i, ∃ t : ℝ, 0 ≤ t ∧ x = q + t • (r i).dir} := rfl

/-- Membership characterization for `halfStrip`. -/
@[simp, grind =] theorem mem_halfStrip_iff {r : Fin 3 → PlanarRay E} {i : Fin 3} {x : E} :
    x ∈ halfStrip r i ↔ ∃ q ∈ oppSide r i, ∃ t : ℝ, 0 ≤ t ∧ x = q + t • (r i).dir := Iff.rfl

/-- The joint region `jointRegion r` defined as the intersection of the three half-strips. -/
def jointRegion (r : Fin 3 → PlanarRay E) : Set E := ⋂ i : Fin 3, halfStrip r i

/-- Definitional unfolding of `jointRegion`. -/
theorem jointRegion_def (r : Fin 3 → PlanarRay E) : jointRegion r = ⋂ i, halfStrip r i := rfl

/-- Membership characterization for `jointRegion`. -/
@[simp, grind =] theorem mem_jointRegion_iff {r : Fin 3 → PlanarRay E} {x : E} :
    x ∈ jointRegion r ↔ ∀ i : Fin 3, x ∈ halfStrip r i := by simp [jointRegion]

/-- `initTriangle r` is convex. -/
theorem convex_initTriangle (r : Fin 3 → PlanarRay E) : Convex ℝ (initTriangle r) :=
  convex_convexHull ℝ _

/-- Each opposite side `oppSide r i` is convex. -/
theorem convex_oppSide (r : Fin 3 → PlanarRay E) (i : Fin 3) : Convex ℝ (oppSide r i) :=
  convex_convexHull ℝ _

/-- Each half-strip `halfStrip r i` is convex. -/
theorem convex_halfStrip (r : Fin 3 → PlanarRay E) (i : Fin 3) : Convex ℝ (halfStrip r i) := by
  rintro _ ⟨q₁, hq₁, t₁, ht₁, rfl⟩ _ ⟨q₂, hq₂, t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a • q₁ + b • q₂, convex_oppSide r i hq₁ hq₂ ha hb hab,
    a * t₁ + b * t₂, add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_⟩
  simp only [smul_add, smul_smul, add_smul]; abel

/-- The joint region `jointRegion r` is convex. -/
theorem convex_jointRegion (r : Fin 3 → PlanarRay E) : Convex ℝ (jointRegion r) :=
  convex_iInter fun i ↦ convex_halfStrip r i

end Regions

section Separated
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Three rays form a separated triple if no two have collinear directions and no affine line
intersects all three rays. -/
def SeparatedTriple (r : Fin 3 → PlanarRay E) : Prop :=
  (∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![(r i).dir, (r j).dir]) ∧
    ¬ ∃ (ℓ : AffineSubspace ℝ E), Module.finrank ℝ ℓ.direction = 1 ∧
      ∀ i : Fin 3, ((ℓ : Set E) ∩ (r i : Set E)).Nonempty

/-- Definitional unfolding of `SeparatedTriple`. -/
theorem separatedTriple_def (r : Fin 3 → PlanarRay E) :
    SeparatedTriple r = ((∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![(r i).dir, (r j).dir]) ∧
      ¬ ∃ (ℓ : AffineSubspace ℝ E), Module.finrank ℝ ℓ.direction = 1 ∧
        ∀ i : Fin 3, ((ℓ : Set E) ∩ (r i : Set E)).Nonempty) := rfl

/-- Characterization of `SeparatedTriple`. -/
@[simp, grind =] theorem separatedTriple_iff (r : Fin 3 → PlanarRay E) :
    SeparatedTriple r ↔
      (∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![(r i).dir, (r j).dir]) ∧
        ¬ ∃ (ℓ : AffineSubspace ℝ E), Module.finrank ℝ ℓ.direction = 1 ∧
          ∀ i : Fin 3, ((ℓ : Set E) ∩ (r i : Set E)).Nonempty := Iff.rfl

private lemma finrank_line_eq_one_of_le_one {s : AffineSubspace ℝ E}
    [FiniteDimensional ℝ s.direction] (hsne : (s : Set E).Nonempty)
    (hdim : Module.finrank ℝ s.direction ≤ 1) {w : E} (hw : w ≠ 0) :
    ∃ ℓ : AffineSubspace ℝ E, s ≤ ℓ ∧ Module.finrank ℝ ℓ.direction = 1 := by
  by_cases h1 : Module.finrank ℝ s.direction = 1; · exact ⟨s, le_rfl, h1⟩
  have hbot : s.direction = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨p, hp⟩ := hsne
  refine ⟨AffineSubspace.mk' p (ℝ ∙ w), fun x hx ↦ ?_,
    by rw [AffineSubspace.direction_mk', finrank_span_singleton hw]⟩
  have hx0 := AffineSubspace.vsub_mem_direction hx hp
  rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hx0
  rw [hx0]; exact AffineSubspace.self_mem_mk' p _

/-- For a separated triple, any choice of one point per ray is affinely independent. -/
theorem affineIndependent_of_mem_ray {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    {v : Fin 3 → E} (hv : ∀ i, v i ∈ (r i : Set E)) : AffineIndependent ℝ v := by
  by_contra hnot
  have hle : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction ≤ 1 := by
    rw [direction_affineSpan]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ v (Fintype.card_fin 3)).mpr hnot
  have : FiniteDimensional ℝ (affineSpan ℝ (Set.range v)).direction := by
    rw [direction_affineSpan]; exact finiteDimensional_vectorSpan_of_finite ℝ (Set.finite_range v)
  obtain ⟨ℓ, hsℓ, hℓ⟩ := finrank_line_eq_one_of_le_one
    ⟨v 0, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩ hle (r 0).dir_ne_zero
  exact hr.2 ⟨ℓ, hℓ, fun i ↦ ⟨v i, hsℓ (subset_affineSpan ℝ _ (Set.mem_range_self i)), hv i⟩⟩

/-- The initial points of a separated triple are affinely independent. -/
theorem initPoints_affineIndependent {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r) :
    AffineIndependent ℝ (fun i ↦ (r i).base) :=
  affineIndependent_of_mem_ray hr fun i ↦ (r i).base_mem

private lemma oppSide_eq_segment (r : Fin 3 → PlanarRay E) (i : Fin 3) :
    oppSide r i = segment ℝ (r (i + 1)).base (r (i + 2)).base := by
  rw [oppSide_def, show ((fun j ↦ (r j).base) '' {j | j ≠ i}) =
      {(r (i + 1)).base, (r (i + 2)).base} by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ by fin_cases i <;> fin_cases j <;> simp_all,
      by rintro (rfl | rfl) <;> [exact ⟨i + 1, by fin_cases i <;> decide, rfl⟩;
        exact ⟨i + 2, by fin_cases i <;> decide, rfl⟩]⟩, convexHull_pair]

private lemma fin3_cases_add (i m : Fin 3) : m = i ∨ m = i + 1 ∨ m = i + 2 := by
  fin_cases i <;> fin_cases m <;> decide

private lemma fin3_sum_add {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∑ m : Fin 3, f m = f i + f (i + 1) + f (i + 2) := by
  fin_cases i
  · simp only [Fin.sum_univ_three]; rfl
  · simp only [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 1 + f 2 + f 0; ac_rfl
  · simp only [Fin.sum_univ_three]; change f 0 + f 1 + f 2 = f 2 + f 0 + f 1; ac_rfl

/-- For a separated triple, each ray `r i` is disjoint from its opposite side `oppSide r i`. -/
theorem disjoint_ray_oppSide {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r) (i : Fin 3) :
    Disjoint (r i : Set E) (oppSide r i) := by
  rw [Set.disjoint_left]; intro x hxr hxopp; rw [oppSide_eq_segment] at hxopp
  have hne : (r (i + 1)).base ≠ (r (i + 2)).base :=
    (initPoints_affineIndependent hr).injective.ne (by fin_cases i <;> decide)
  let ℓ := affineSpan ℝ {(r (i + 1)).base, (r (i + 2)).base}
  have hℓ : Module.finrank ℝ ℓ.direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hne.symm)]
  have hsub : segment ℝ (r (i + 1)).base (r (i + 2)).base ⊆ (ℓ : Set E) := by
    rw [← convexHull_pair]; exact convexHull_min (subset_affineSpan ℝ _) ℓ.convex
  refine hr.2 ⟨ℓ, hℓ, fun m ↦ ?_⟩
  rcases fin3_cases_add i m with rfl | rfl | rfl
  · exact ⟨x, hsub hxopp, hxr⟩
  · exact ⟨(r (i + 1)).base, subset_affineSpan ℝ _ (by simp), (r (i + 1)).base_mem⟩
  · exact ⟨(r (i + 2)).base, subset_affineSpan ℝ _ (by simp), (r (i + 2)).base_mem⟩

end Separated

section PlanarClaim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def affineBasisOfIndep (hd : Module.finrank ℝ E = 2)
    {p : Fin 3 → E} (hp : AffineIndependent ℝ p) : AffineBasis (Fin 3) ℝ E :=
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  ⟨p, hp, by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨p 0, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩, direction_affineSpan]
    exact hp.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp [hd])⟩

private lemma finrank_ker_dual_eq_one (hd : Module.finrank ℝ E = 2) {f : StrongDual ℝ E}
    (hf : f ≠ 0) : Module.finrank ℝ (LinearMap.ker f.toLinearMap) = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hrange : LinearMap.range f.toLinearMap = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hf
    exact ⟨(y / f v) • v, by
      change f ((y / f v) • v) = y; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
  rw [hrange, finrank_top, Module.finrank_self, hd] at hsum; omega

private lemma not_all_mem_ker_dual {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {f : StrongDual ℝ E} (hf : f ≠ 0)
    {v : Fin 3 → E} (hv : ∀ i, v i ∈ (r i : Set E)) (heq : ∀ i, f (v i) = f (v 0)) : False :=
  hr.2 ⟨AffineSubspace.mk' (v 0) (LinearMap.ker f.toLinearMap),
    by rw [AffineSubspace.direction_mk']; exact finrank_ker_dual_eq_one hd hf, fun i ↦
      ⟨v i, by change v i -ᵥ v 0 ∈ LinearMap.ker f.toLinearMap; rw [LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, vsub_eq_sub, map_sub, heq i, sub_self], hv i⟩⟩

private lemma initBasis_coord_linear_dir_nonneg {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) (i : Fin 3) :
    0 ≤ ((affineBasisOfIndep hd (initPoints_affineIndependent hr)).coord i).linear
      (r i).dir := by
  by_contra! hneg
  let b := affineBasisOfIndep hd (initPoints_affineIndependent hr)
  let d := (b.coord i).linear (r i).dir; let s := -d⁻¹
  have hd0 : d ≠ 0 := hneg.ne; have hs0 : 0 ≤ s := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
  let p := (r i).base + s • (r i).dir
  have hbp : b.coord i p = 0 := by
    have h2 := (b.coord i).map_vadd (r i).base (s • (r i).dir)
    rw [vadd_eq_add, vadd_eq_add, show b.coord i (r i).base = 1 from b.coord_apply_eq i,
      map_smul, smul_eq_mul] at h2
    have hzero : s * d + 1 = 0 := by dsimp [s]; rw [neg_mul, inv_mul_cancel₀ hd0, neg_add_cancel]
    simpa [p, add_comm] using h2.trans hzero
  let ℓ := affineSpan ℝ {(r (i + 1)).base, (r (i + 2)).base}
  have hne : (r (i + 1)).base ≠ (r (i + 2)).base :=
    (initPoints_affineIndependent hr).injective.ne (by fin_cases i <;> decide)
  have hℓ : Module.finrank ℝ ℓ.direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hne.symm)]
  have hpℓ : p ∈ (ℓ : Set E) := by
    have hsplit := fin3_sum_add (fun m ↦ b.coord m p • b m) i
    have hsum_split := fin3_sum_add (fun m ↦ b.coord m p) i
    rw [b.linear_combination_coord_eq_self p, hbp, zero_smul, zero_add] at hsplit
    rw [b.sum_coord_apply_eq_one p, hbp, zero_add] at hsum_split
    have hc1 : b.coord (i + 1) p = 1 - b.coord (i + 2) p := by linarith
    have hdiff : p -ᵥ b (i + 1) = b.coord (i + 2) p • (b (i + 2) -ᵥ b (i + 1)) := by
      rw [vsub_eq_sub, vsub_eq_sub]; nth_rw 1 [hsplit]; rw [hc1, sub_smul, one_smul, smul_sub]; abel
    have hdir_mem : p -ᵥ (r (i + 1)).base ∈ ℓ.direction := by
      rw [direction_affineSpan, vectorSpan_pair_rev]
      change p -ᵥ b (i + 1) ∈ ℝ ∙ (b (i + 2) -ᵥ b (i + 1))
      rw [hdiff]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir_mem
      (subset_affineSpan ℝ _ (by simp : (r (i + 1)).base ∈ _))
  refine hr.2 ⟨ℓ, hℓ, fun m ↦ ?_⟩
  rcases fin3_cases_add i m with rfl | rfl | rfl
  · exact ⟨p, hpℓ, (r m).add_smul_mem hs0⟩
  · exact ⟨(r (i + 1)).base, subset_affineSpan ℝ _ (by simp), (r (i + 1)).base_mem⟩
  · exact ⟨(r (i + 2)).base, subset_affineSpan ℝ _ (by simp), (r (i + 2)).base_mem⟩

/-- For any separated triple in a $2$-dimensional real inner product space, the joint region is
contained in the initial triangle `initTriangle r`. -/
theorem jointRegion_subset_initTriangle {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) : jointRegion r ⊆ initTriangle r := by
  intro x hx; let b := affineBasisOfIndep hd (initPoints_affineIndependent hr)
  rw [initTriangle_def]; change x ∈ convexHull ℝ (Set.range b)
  rw [b.convexHull_eq_nonneg_coord]; intro i
  obtain ⟨q, hq, t, ht, rfl⟩ := (mem_jointRegion_iff.mp hx) i
  have hq0 : b.coord i q = 0 := (convexHull_min (by
    rintro _ ⟨j, hj, rfl⟩; exact b.coord_apply_ne (Ne.symm hj))
    ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))) hq
  have hstep := (b.coord i).map_vadd q (t • (r i).dir)
  rw [vadd_eq_add, vadd_eq_add, hq0, map_smul, smul_eq_mul, add_zero, add_comm] at hstep
  rw [hstep]; exact mul_nonneg ht (initBasis_coord_linear_dir_nonneg hr hd i)

private lemma fin3_dichotomy (P : Fin 3 → Prop) :
    (∀ j, P j) ∨ (∃ i, ¬ P i ∧ ∀ j ≠ i, P j) ∨ (∃ i, ∀ j ≠ i, ¬ P j) := by
  classical
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2
  · exact Or.inl fun j ↦ by fin_cases j <;> assumption
  · exact Or.inr <| Or.inl ⟨2, h2, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inl ⟨1, h1, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inr ⟨0, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inl ⟨0, h0, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inr ⟨1, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inr ⟨2, fun j hj ↦ by fin_cases j <;> simp_all⟩
  · exact Or.inr <| Or.inr ⟨0, fun j hj ↦ by fin_cases j <;> simp_all⟩

/-- Every point in the joint region of a separated triple lies in every triangle spanned by
picking one point on each ray. -/
theorem mem_spannedTriangle_of_mem_jointRegion {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ jointRegion r)
    {v : Fin 3 → E} (hv : ∀ i, v i ∈ (r i : Set E)) :
    x ∈ convexHull ℝ (Set.range v) := by
  by_contra hxnot
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨f, u, hfxu, hfu⟩ := _root_.geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed hxnot
  have hfv : ∀ m : Fin 3, u < f (v m) := fun m ↦ hfu (v m) (subset_convexHull ℝ _ ⟨m, rfl⟩)
  have hf_ne : f ≠ 0 := fun h0 ↦ by have := hfxu.trans (hfv 0); simp [h0] at this
  have hdir_pos : ∀ m : Fin 3, f (r m).base ≤ u → 0 < f (r m).dir := fun m hm ↦ by
    obtain ⟨t, ht, hvm⟩ := mem_planarRay_coe.mp (hv m)
    have hlt := hm.trans_lt (hfv m); rw [hvm, map_add, map_smul, smul_eq_mul] at hlt
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos ht hle]
  rcases fin3_dichotomy (fun j ↦ u < f (r j).base) with hall | ⟨i, hbi, hbj⟩ | ⟨i, hbi⟩
  · have hsub : initTriangle r ⊆ {y | u < f y} := convexHull_min
      (by rintro _ ⟨j, rfl⟩; exact hall j) ((convex_Ioi u).linear_preimage f.toLinearMap)
    exact absurd (hsub (jointRegion_subset_initTriangle hr hd hx)) (not_lt.mpr hfxu.le)
  · have hdi := hdir_pos i (not_lt.mp hbi)
    obtain ⟨q, hq, s, hs, rfl⟩ := (mem_jointRegion_iff.mp hx) i
    have hfq : u < f q := (convexHull_min (by rintro _ ⟨j, hj, rfl⟩; exact hbj j hj)
      ((convex_Ioi u).linear_preimage f.toLinearMap)) hq
    rw [map_add, map_smul, smul_eq_mul] at hfxu
    linarith [mul_nonneg hs hdi.le]
  · classical
    let p : Fin 3 → E := fun m ↦ if m = i then v i else
      (r m).base + ((f (v i) - f (r m).base) / f (r m).dir) • (r m).dir
    have hp_mem : ∀ m, p m ∈ (r m : Set E) := fun m ↦ by
      dsimp [p]; split_ifs with hm
      · subst hm; exact hv m
      · exact (r m).add_smul_mem (div_nonneg (by linarith [hfv i, not_lt.mp (hbi m hm)])
          (hdir_pos m (not_lt.mp (hbi m hm))).le)
    have hfm (k : Fin 3) : f (p k) = f (v i) := by
      dsimp [p]; split_ifs with hk
      · rfl
      · rw [map_add, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ (hdir_pos k (not_lt.mp (hbi k hk))).ne']; ring
    exact not_all_mem_ker_dual hr hd hf_ne hp_mem fun m ↦ by rw [hfm m, hfm 0]

/-- Every point in the interior of the joint region of a separated triple lies in the interior of
every triangle spanned by one point on each ray. -/
theorem interior_jointRegion_subset_interior_spannedTriangle {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) {x : E}
    (hx : x ∈ interior (jointRegion r)) {v : Fin 3 → E} (hv : ∀ i, v i ∈ (r i : Set E)) :
    x ∈ interior (convexHull ℝ (Set.range v)) :=
  (interior_maximal (fun _ hy ↦ mem_spannedTriangle_of_mem_jointRegion hr hd
    (interior_subset hy) hv) isOpen_interior) hx

private lemma eq_zero_of_inner_pair_zero {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {u : E} (hu : u ≠ 0) {i j : Fin 3} (hij : i ≠ j)
    (hi : ⟪u, (r i).dir⟫_ℝ = 0) : ⟪u, (r j).dir⟫_ℝ ≠ 0 := fun hj ↦ by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsp := (hr.1 i j hij).span_eq_top_of_card_eq_finrank (by simp [hd])
  have h0 : ∀ z ∈ Submodule.span ℝ (Set.range ![(r i).dir, (r j).dir]), ⟪u, z⟫_ℝ = 0 :=
    fun z hz ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
      rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hi; exact hj]
  exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [← real_inner_self_eq_norm_sq]; exact h0 u (hsp ▸ Submodule.mem_top))))

private lemma exists_dual_pos_dir_of_notMem_interior {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2)
    (h0 : (0 : E) ∉ interior (convexHull ℝ (Set.range fun i ↦ (r i).dir))) :
    ∃ g : StrongDual ℝ E, ∀ i : Fin 3, 0 < g (r i).dir := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let D := convexHull ℝ (Set.range fun i ↦ (r i).dir)
  by_cases hmem : (0 : E) ∉ D
  · obtain ⟨f, u, hf0, hfu⟩ := _root_.geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range fun i ↦ (r i).dir).isCompact_convexHull (𝕜 := ℝ)).isClosed hmem
    rw [map_zero] at hf0
    exact ⟨f, fun i ↦ hf0.trans (hfu (r i).dir (subset_convexHull ℝ _ ⟨i, rfl⟩))⟩
  · push Not at hmem
    have hφ : ∃ φ : StrongDual ℝ E, φ ≠ 0 ∧ ∀ i : Fin 3, φ (r i).dir ≤ 0 := by
      by_cases hne : (interior D).Nonempty
      · obtain ⟨φ, hφne, hφle⟩ :=
          _root_.geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _) h0 hne
        exact ⟨φ, hφne, fun i ↦ by simpa using hφle (r i).dir (subset_convexHull ℝ _ ⟨i, rfl⟩)⟩
      · have hspan : affineSpan ℝ (Set.range fun i ↦ (r i).dir) ≠ ⊤ :=
          mt interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hne
        have hdir0 : (0 : E) ∈ (affineSpan ℝ (Set.range fun i ↦ (r i).dir) : Set E) :=
          convexHull_subset_affineSpan _ hmem
        let W := (affineSpan ℝ (Set.range fun i ↦ (r i).dir)).direction
        have hW : Submodule.span ℝ (Set.range fun i ↦ (r i).dir) ≤ W := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ (Set.mem_range_self i)) hdir0
        have hWtop : W ≠ ⊤ :=
          mt (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, hdir0⟩).mp hspan
        obtain ⟨z, hz⟩ : ∃ z : E, z ∉ W := by
          by_contra! hall; exact hWtop (eq_top_iff.mpr fun z _ ↦ hall z)
        obtain ⟨φ, u, hφW, hφz⟩ := _root_.geometric_hahn_banach_closed_point W.convex
          (Submodule.isClosed_of_finiteDimensional W) hz
        have hφ_zero (w : E) (hw : w ∈ W) : φ w = 0 := by
          by_contra hne0
          have hlt := hφW (((u + 1) / φ w) • w) (W.smul_mem _ hw)
          rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at hlt; linarith
        have hφne : φ ≠ 0 := fun h0φ ↦ by
          have h00 := hφW 0 W.zero_mem; simp [h0φ] at h00 hφz; linarith
        exact ⟨φ, hφne, fun i ↦ (hφ_zero _ (hW (Submodule.subset_span ⟨i, rfl⟩))).le⟩
    obtain ⟨φ, hφne, hφle⟩ := hφ
    have hatmost (i j : Fin 3) (hij : i ≠ j) (hi0 : φ (r i).dir = 0) : φ (r j).dir < 0 :=
      lt_of_le_of_ne (hφle j) fun hj0 ↦ hφne <| by
        have hsp := (hr.1 i j hij).span_eq_top_of_card_eq_finrank (by simp [hd])
        ext v; refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun a _ _ hx ↦ by simp [hx])
          (hsp ▸ Submodule.mem_top : v ∈ Submodule.span ℝ (Set.range ![(r i).dir, (r j).dir]))
        rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [hi0, hj0]
    by_cases hall : ∀ i : Fin 3, φ (r i).dir < 0; · exact ⟨-φ, fun i ↦ by simp [hall i]⟩
    push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hi₀_eq : φ (r i₀).dir = 0 := le_antisymm (hφle i₀) hi₀
    have hj_lt : ∀ j ≠ i₀, φ (r j).dir < 0 := fun j hj ↦ hatmost i₀ j hj.symm hi₀_eq
    let ψ : StrongDual ℝ E := innerSL ℝ (-(r i₀).dir)
    have hψi₀ : ψ (r i₀).dir < 0 := by
      have hpos : 0 < ‖(r i₀).dir‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (r i₀).dir_ne_zero)
      change ⟪-(r i₀).dir, (r i₀).dir⟫_ℝ < 0
      rw [inner_neg_left, real_inner_self_eq_norm_sq]; linarith
    let ε_of : Fin 3 → ℝ := fun k ↦ (-φ (r k).dir) / (|ψ (r k).dir| + 1)
    let ε := min (ε_of (i₀ + 1)) (ε_of (i₀ + 2))
    have hne1 : i₀ + 1 ≠ i₀ := by fin_cases i₀ <;> decide
    have hne2 : i₀ + 2 ≠ i₀ := by fin_cases i₀ <;> decide
    have hε : 0 < ε := lt_min (div_pos (neg_pos.mpr (hj_lt _ hne1)) (by positivity))
      (div_pos (neg_pos.mpr (hj_lt _ hne2)) (by positivity))
    have hstep (k : Fin 3) (hk : k ≠ i₀) (hle : ε ≤ ε_of k) :
        φ (r k).dir + ε * ψ (r k).dir < 0 := by
      have h3 : ε_of k * |ψ (r k).dir| < -φ (r k).dir := by
        dsimp [ε_of]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        linarith [neg_pos.mpr (hj_lt k hk)]
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (ψ (r k).dir)) hε.le,
        mul_le_mul_of_nonneg_right hle (abs_nonneg (ψ (r k).dir))]
    refine ⟨-(φ + ε • ψ), fun m ↦ ?_⟩
    change 0 < -(φ (r m).dir + ε * ψ (r m).dir)
    rcases fin3_cases_add i₀ m with rfl | rfl | rfl
    · rw [hi₀_eq, zero_add]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hε hψi₀)
    · exact neg_pos.mpr (hstep _ hne1 (min_le_left _ _))
    · exact neg_pos.mpr (hstep _ hne2 (min_le_right _ _))

/-- If the joint region of a separated triple in dimension $2$ is nonempty, then $0$ lies in the
interior of the convex hull of the three ray direction vectors. -/
theorem zero_mem_interior_convexHull_dir {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ jointRegion r) :
    (0 : E) ∈ interior (convexHull ℝ (Set.range fun i ↦ (r i).dir)) := by
  by_contra h0
  obtain ⟨g, hg⟩ := exists_dual_pos_dir_of_notMem_interior hr hd h0
  let v : Fin 3 → E := fun i ↦
    (r i).base + max 0 ((g x + 1 - g (r i).base) / g (r i).dir) • (r i).dir
  have hsub : convexHull ℝ (Set.range v) ⊆ {y | g x < g y} := by
    refine convexHull_min ?_ ((convex_Ioi (g x)).linear_preimage g.toLinearMap)
    rintro _ ⟨i, rfl⟩; dsimp [v]; rw [map_add, map_smul, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right
      (le_max_right 0 ((g x + 1 - g (r i).base) / g (r i).dir)) (hg i).le
    rw [div_mul_cancel₀ _ (hg i).ne'] at hmul; linarith
  exact lt_irrefl (g x) (hsub (mem_spannedTriangle_of_mem_jointRegion hr hd hx
    fun i ↦ (r i).add_smul_mem (le_max_left _ _)))

private def det2 (a₀ a₁ b₀ b₁ : ℝ) : ℝ := a₀ * b₁ - b₀ * a₁

private lemma linearIndependent_of_det2_ne_zero {a b : Fin 2 → ℝ}
    (hdet : det2 (a 0) (a 1) (b 0) (b 1) ≠ 0) : LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
    dsimp [det2]; linear_combination b 1 * h0 - b 0 * h1 :
      det2 _ _ _ _ * c 0 = 0)).resolve_left hdet
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
    dsimp [det2]; linear_combination a 0 * h1 - a 1 * h0 :
      det2 _ _ _ _ * c 1 = 0)).resolve_left hdet
  fin_cases k <;> assumption

private lemma cramer_solve_two {a b w : Fin 2 → ℝ}
    (hdet : det2 (a 0) (a 1) (b 0) (b 1) ≠ 0) :
    let d := det2 (a 0) (a 1) (b 0) (b 1)
    ((w 0 * b 1 - b 0 * w 1) / d) • a + ((a 0 * w 1 - w 0 * a 1) / d) • b = w := by
  intro d; ext k; rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  dsimp [d, det2] at hdet ⊢
  have hdet' : b 1 * a 0 - b 0 * a 1 ≠ 0 := fun h ↦ hdet (by linarith)
  rcases k with ⟨k, hk⟩; interval_cases k
  · rw [show (⟨0, hk⟩ : Fin 2) = 0 from rfl]; field_simp [hdet, hdet']; ring
  · rw [show (⟨1, hk⟩ : Fin 2) = 1 from rfl]; field_simp [hdet, hdet']; ring

private lemma linearIndependent_oppEdge_dir_of_interior {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) {x : E}
    (hx : x ∈ interior (jointRegion r)) (i : Fin 3) :
    LinearIndependent ℝ ![(r (i + 2)).base - (r (i + 1)).base, (r i).dir] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hu_ne : (r (i + 2)).base - (r (i + 1)).base ≠ 0 :=
    sub_ne_zero.mpr ((initPoints_affineIndependent hr).injective.ne (by fin_cases i <;> decide))
  by_contra hnot; let u := (r (i + 2)).base - (r (i + 1)).base
  have hdir_mem : (r i).dir ∈ ℝ ∙ u := by
    by_contra hnotin; apply hnot; rw [Fintype.linearIndependent_iff]; intro c hc k
    have hc1 : c 1 = 0 := by
      by_contra h1; apply hnotin
      have hc' : c 0 • u + c 1 • (r i).dir = 0 := by simpa [Fin.sum_univ_two] using hc
      have hsm : c 1 • (r i).dir = (-c 0) • u := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc'
      rw [show (r i).dir = (-(c 0 / c 1)) • u from calc
        (r i).dir = (c 1)⁻¹ • (c 1 • (r i).dir) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = (-(c 0 / c 1)) • u := by rw [hsm, smul_smul]; congr 1; ring]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have hc0 : c 0 = 0 := by
      have hc' : c 0 • u + c 1 • (r i).dir = 0 := by simpa [Fin.sum_univ_two] using hc
      rw [hc1, zero_smul, add_zero] at hc'; exact (smul_eq_zero.mp hc').resolve_right hu_ne
    fin_cases k <;> assumption
  let ℓ := AffineSubspace.mk' (r (i + 1)).base (ℝ ∙ u)
  have hsub : halfStrip r i ⊆ (ℓ : Set E) := by
    rintro y ⟨q, hq, t, _, rfl⟩; rw [oppSide_eq_segment] at hq
    obtain ⟨a, b, _, _, hab, hq_eq⟩ := hq
    have hq_mem : q ∈ (ℓ : Set E) := by
      have hq' : q -ᵥ (r (i + 1)).base ∈ ℓ.direction := by
        rw [AffineSubspace.direction_mk', vsub_eq_sub, ← hq_eq]
        have hdiff : a • (r (i + 1)).base + b • (r (i + 2)).base - (r (i + 1)).base = b • u := by
          nth_rw 2 [← one_smul ℝ (r (i + 1)).base]; rw [← hab, add_smul]
          simp only [u, smul_sub]; abel
        rw [hdiff]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hq'
        (AffineSubspace.self_mem_mk' (r (i + 1)).base (ℝ ∙ u))
    have hdir' : t • (r i).dir ∈ ℓ.direction := by
      rw [AffineSubspace.direction_mk']; exact Submodule.smul_mem _ t hdir_mem
    simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir' hq_mem
  have hspan_top :=
    isOpen_interior.affineSpan_eq_top ⟨x, interior_mono (iInter_subset (halfStrip r) i) hx⟩
  have hℓtop : ℓ = ⊤ := by
    rw [eq_top_iff, ← SetLike.coe_subset_coe, AffineSubspace.top_coe]
    have hsp := affineSpan_le.mpr (interior_subset.trans hsub)
    rw [hspan_top] at hsp; exact fun y _ ↦ hsp (AffineSubspace.mem_top ℝ E y)
  have hfin1 : Module.finrank ℝ ℓ.direction = 1 := by
    rw [AffineSubspace.direction_mk', finrank_span_singleton hu_ne]
  rw [hℓtop, AffineSubspace.direction_top, finrank_top, hd] at hfin1; omega

private noncomputable def basisEquiv2D (hd : Module.finrank ℝ E = 2) {u v : E}
    (hli : LinearIndependent ℝ ![u, v]) : E ≃L[ℝ] (Fin 2 → ℝ) :=
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])).equivFun.toContinuousLinearEquiv

private lemma basisEquiv2D_fst (hd : Module.finrank ℝ E = 2) {u v : E}
    (hli : LinearIndependent ℝ ![u, v]) : basisEquiv2D hd hli u = ![1, 0] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])
  have h0 : u = b 0 := by simp [b]
  ext k; change b.equivFun u k = ![1, 0] k
  rw [congrArg (fun z ↦ b.equivFun z k) h0, Module.Basis.equivFun_self]; fin_cases k <;> simp

private lemma basisEquiv2D_snd (hd : Module.finrank ℝ E = 2) {u v : E}
    (hli : LinearIndependent ℝ ![u, v]) : basisEquiv2D hd hli v = ![0, 1] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])
  have h1 : v = b 1 := by simp [b]
  ext k; change b.equivFun v k = ![0, 1] k
  rw [congrArg (fun z ↦ b.equivFun z k) h1, Module.Basis.equivFun_self]; fin_cases k <;> simp

private lemma continuous_det2_coords (c : E ≃L[ℝ] (Fin 2 → ℝ)) :
    Continuous (fun q : E × E ↦ det2 (c q.1 0) (c q.1 1) (c q.2 0) (c q.2 1)) := by
  have hc (k : Fin 2) : Continuous (fun z : E ↦ c z k) := (continuous_apply k).comp c.continuous
  exact (((hc 0).comp continuous_fst).mul ((hc 1).comp continuous_snd)).sub
    (((hc 0).comp continuous_snd).mul ((hc 1).comp continuous_fst))

private lemma halfStrip_ball_perturbation_one {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ interior (jointRegion r)) (i : Fin 3) :
    ∃ ρ > 0, ∃ η > 0, ∀ r' : Fin 3 → PlanarRay E,
      (∀ m, dist (r' m).base (r m).base < η ∧ dist (r' m).dir (r m).dir < η) →
      Metric.ball x ρ ⊆ halfStrip r' i := by
  let u₀ := (r (i + 2)).base - (r (i + 1)).base; let v₀ := (r i).dir
  let c := basisEquiv2D hd (linearIndependent_oppEdge_dir_of_interior hr hd hx i)
  have hc_u : c u₀ = ![1, 0] := basisEquiv2D_fst hd _
  have hc_v : c v₀ = ![0, 1] := basisEquiv2D_snd hd _
  have hmem_fwd : ∀ y ∈ halfStrip r i, 0 ≤ c (y - (r (i + 1)).base) 0 ∧
      c (y - (r (i + 1)).base) 0 ≤ 1 ∧ 0 ≤ c (y - (r (i + 1)).base) 1 := by
    rintro _ ⟨q, hq, t, ht, rfl⟩; rw [oppSide_eq_segment] at hq
    obtain ⟨α, β, _, hβ, hαβ, hq_eq⟩ := hq
    have hdec : q + t • (r i).dir - (r (i + 1)).base = β • u₀ + t • v₀ := by
      rw [← hq_eq]; nth_rw 2 [← one_smul ℝ (r (i + 1)).base]; rw [← hαβ, add_smul]
      simp only [u₀, v₀, smul_sub]; abel
    rw [show c (q + t • (r i).dir - (r (i + 1)).base) = ![β, t] by
      rw [hdec, map_add, map_smul, map_smul, hc_u, hc_v]; ext k; fin_cases k <;> simp]
    exact ⟨hβ, by simp [show β ≤ 1 by linarith], ht⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior x
    (interior_mono (iInter_subset (halfStrip r) i) hx)
  have h_shift (s : ℝ) (v : E) (hsv : ‖s • v‖ < δ) :
      0 ≤ c (x - (r (i + 1)).base + s • v) 0 ∧ c (x - (r (i + 1)).base + s • v) 0 ≤ 1 ∧
        0 ≤ c (x - (r (i + 1)).base + s • v) 1 := by
    simpa only [show x - (r (i + 1)).base + s • v = x + s • v - (r (i + 1)).base by abel] using
      hmem_fwd _ (interior_subset <| hδball <| by
        rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  have h_half (v : E) (hv : v ≠ 0) : ‖(δ / (2 * ‖v‖)) • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show δ / (2 * ‖v‖) * ‖v‖ = δ / 2 by field_simp [(norm_pos_iff.mpr hv).ne']]
    exact half_lt_self hδ
  have hu_ne : u₀ ≠ 0 := (linearIndependent_oppEdge_dir_of_interior hr hd hx i).ne_zero 0
  let s₀ := c (x - (r (i + 1)).base) 0; let t₀ := c (x - (r (i + 1)).base) 1
  let εu := δ / (2 * ‖u₀‖); let εv := δ / (2 * ‖v₀‖)
  have hεu : 0 < εu := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu_ne))
  have hεv : 0 < εv := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr (r i).dir_ne_zero))
  have hs0_pos : 0 < s₀ := by
    have h1 := (h_shift (-εu) u₀ (by simpa [neg_smul, norm_neg] using h_half u₀ hu_ne)).1
    simp only [map_add, map_smul, hc_u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one] at h1; linarith
  have hs0_lt : s₀ < 1 := by
    have h2 := (h_shift εu u₀ (h_half u₀ hu_ne)).2.1
    simp only [map_add, map_smul, hc_u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one] at h2; linarith
  have ht0_pos : 0 < t₀ := by
    have h3 := (h_shift (-εv) v₀
      (by simpa [neg_smul, norm_neg] using h_half v₀ (r i).dir_ne_zero)).2.2
    simp only [map_add, map_smul, hc_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at h3; linarith
  let w₀ := x - (r (i + 1)).base
  let gD : E × E → ℝ := fun q ↦ det2 (c q.1 0) (c q.1 1) (c q.2 0) (c q.2 1)
  let fDet : E × E × E → ℝ := fun p ↦ gD (p.1, p.2.1)
  let fS : E × E × E → ℝ := fun p ↦ gD (p.2.2, p.2.1) / fDet p
  let fT : E × E × E → ℝ := fun p ↦ gD (p.1, p.2.2) / fDet p
  have hfDet0 : fDet (u₀, v₀, w₀) = 1 := by simp [fDet, gD, det2, hc_u, hc_v]
  have hfS0 : fS (u₀, v₀, w₀) = s₀ := by simp [fS, gD, det2, hfDet0, hc_v, s₀, w₀]
  have hfT0 : fT (u₀, v₀, w₀) = t₀ := by simp [fT, gD, det2, hfDet0, hc_u, t₀, w₀]
  have hDet_cont : Continuous fDet := (continuous_det2_coords c).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hfS_cont : ContinuousAt fS (u₀, v₀, w₀) := ((continuous_det2_coords c).comp
    ((continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd))).continuousAt.div
    hDet_cont.continuousAt (by rw [hfDet0]; norm_num)
  have hfT_cont : ContinuousAt fT (u₀, v₀, w₀) := ((continuous_det2_coords c).comp
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousAt.div
    hDet_cont.continuousAt (by rw [hfDet0]; norm_num)
  obtain ⟨δ₁, hδ₁, hδ₁_mem⟩ := Metric.eventually_nhds_iff.mp <|
    (hDet_cont.continuousAt.eventually (Ioi_mem_nhds (by rw [hfDet0]; norm_num :
      (0 : ℝ) < fDet (u₀, v₀, w₀)))).and
      ((hfS_cont.eventually (Ioo_mem_nhds (by rwa [hfS0]) (by rwa [hfS0]))).and
        (hfT_cont.eventually (Ioi_mem_nhds (by rwa [hfT0]))))
  refine ⟨δ₁ / 2, by positivity, δ₁ / 2, by positivity, fun r' hr' y hy ↦ ?_⟩
  let u' := (r' (i + 2)).base - (r' (i + 1)).base; let v' := (r' i).dir
  let w' := y - (r' (i + 1)).base
  have hp1 : dist u' u₀ < δ₁ := by
    rw [dist_eq_norm, show u' - u₀ = ((r' (i + 2)).base - (r (i + 2)).base) -
        ((r' (i + 1)).base - (r (i + 1)).base) by dsimp [u', u₀]; abel]
    have h2 := (hr' (i + 2)).1; have h1 := (hr' (i + 1)).1; rw [dist_eq_norm] at h1 h2
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hp3 : dist w' w₀ < δ₁ := by
    rw [dist_eq_norm, show w' - w₀ = (y - x) - ((r' (i + 1)).base - (r (i + 1)).base) by
      dsimp [w', w₀]; abel]
    have hy' : ‖y - x‖ < δ₁ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h1 := (hr' (i + 1)).1; rw [dist_eq_norm] at h1
    exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨hdet_pos, ⟨hs_pos, hs_lt⟩, ht_pos⟩ := hδ₁_mem (y := (u', v', w')) (by
    simp only [Prod.dist_eq, max_lt_iff]; exact ⟨hp1, lt_trans (hr' i).2 (by linarith), hp3⟩)
  have hlin : fS (u', v', w') • u' + fT (u', v', w') • v' = w' := c.injective (by
    rw [map_add, map_smul, map_smul]; exact cramer_solve_two hdet_pos.ne')
  have hy_eq : y = ((1 - fS (u', v', w')) • (r' (i + 1)).base +
      fS (u', v', w') • (r' (i + 2)).base) + fT (u', v', w') • (r' i).dir := by
    simp only [u', v', w', smul_sub] at hlin; rw [sub_smul, one_smul]
    calc y = (r' (i + 1)).base + (y - (r' (i + 1)).base) := by abel
      _ = _ := by rw [← hlin]; abel
  refine ⟨_, ?_, fT (u', v', w'), ht_pos.le, hy_eq⟩
  rw [oppSide_eq_segment]
  exact ⟨1 - fS (u', v', w'), fS (u', v', w'), by linarith, hs_pos.le, by ring, rfl⟩

private lemma exists_eta_pairwise_linearIndependent {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) :
    ∃ η > 0, ∀ r' : Fin 3 → PlanarRay E, (∀ i, dist (r' i).dir (r i).dir < η) →
      ∀ i j : Fin 3, i ≠ j → LinearIndependent ℝ ![(r' i).dir, (r' j).dir] := by
  have hpair : ∀ p : Fin 3 × Fin 3, ∃ η > 0, p.1 ≠ p.2 → ∀ u v : E,
      dist u (r p.1).dir < η → dist v (r p.2).dir < η → LinearIndependent ℝ ![u, v] := by
    rintro ⟨i, j⟩; by_cases hij : i = j; · exact ⟨1, zero_lt_one, fun h ↦ absurd hij h⟩
    let c := basisEquiv2D hd (hr.1 i j hij)
    let gDet : E × E → ℝ := fun q ↦ det2 (c q.1 0) (c q.1 1) (c q.2 0) (c q.2 1)
    have hg0 : gDet ((r i).dir, (r j).dir) = 1 := by
      have hf := basisEquiv2D_fst hd (hr.1 i j hij); have hs := basisEquiv2D_snd hd (hr.1 i j hij)
      change det2 (c (r i).dir 0) (c (r i).dir 1) (c (r j).dir 0) (c (r j).dir 1) = 1
      rw [hf, hs]; simp [det2]
    obtain ⟨δ, hδ, hδpos⟩ := Metric.eventually_nhds_iff.mp
      ((continuous_det2_coords c).continuousAt.eventually
        (Ioi_mem_nhds (by rw [hg0]; norm_num : (0 : ℝ) < gDet ((r i).dir, (r j).dir))))
    refine ⟨δ, hδ, fun _ u v hu hv ↦ ?_⟩; dsimp only at hu hv
    have hlic := linearIndependent_of_det2_ne_zero
      ((hδpos (y := (u, v)) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hu, hv⟩)).ne')
    rw [show ![u, v] = c.symm ∘ ![c u, c v] by ext k; fin_cases k <;> simp]
    exact hlic.map' c.symm.toLinearEquiv.toLinearMap c.symm.toLinearEquiv.ker
  choose ηf hηpos hηprop using hpair
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ηf
  refine ⟨η, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hηpos p,
    fun r' hr' i j hij ↦ ?_⟩
  have hle : η ≤ ηf (i, j) := Finset.inf'_le _ (Finset.mem_univ (i, j))
  exact hηprop (i, j) hij _ _ ((hr' i).trans_le hle) ((hr' j).trans_le hle)

private lemma exists_unit_normal_of_line (hd : Module.finrank ℝ E = 2)
    {ℓ : AffineSubspace ℝ E} (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ y ∈ ℓ, ∀ z ∈ ℓ, ⟪u, y⟫_ℝ = ⟪u, z⟫_ℝ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hperp : Module.finrank ℝ ℓ.directionᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal ℓ.direction; rw [hℓ, hd] at hsum; omega
  have hne : ℓ.directionᗮ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hperp; norm_num at hperp
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖w‖⁻¹ • w, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)],
    fun y hy z hz ↦ ?_⟩
  have hsub := (Submodule.mem_orthogonal ℓ.direction w).mp hw_mem _
    (AffineSubspace.vsub_mem_direction hy hz)
  rw [vsub_eq_sub, real_inner_comm, inner_sub_right, sub_eq_zero] at hsub
  rw [real_inner_smul_left, real_inner_smul_left, hsub]

private lemma exists_pos_neg_inner_of_zero_mem_interior {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) {x u : E}
    (hx : x ∈ jointRegion r) (hu : ‖u‖ = 1) :
    (∃ i_pos : Fin 3, 0 < ⟪u, (r i_pos).dir⟫_ℝ) ∧ (∃ i_neg : Fin 3, ⟪u, (r i_neg).dir⟫_ℝ < 0) := by
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E)
    (zero_mem_interior_convexHull_dir hr hd hx)
  have hball_pt (s : ℝ) (hs : |s| < δ) : s • u ∈ convexHull ℝ (Set.range fun i ↦ (r i).dir) :=
    interior_subset <| hδball <| by
      rwa [Metric.mem_ball, dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs]
  constructor <;> by_contra! hle
  · have h1 : ⟪u, (δ / 2) • u⟫_ℝ ≤ 0 := (convexHull_min (Set.range_subset_iff.mpr hle)
      ((convex_Iic 0).linear_preimage (innerSL ℝ u).toLinearMap))
      (hball_pt (δ / 2) (by rw [abs_of_pos (by positivity)]; exact half_lt_self hδ))
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1; linarith
  · have h2 : 0 ≤ ⟪u, (-(δ / 2)) • u⟫_ℝ := (convexHull_min (Set.range_subset_iff.mpr hle)
      ((convex_Ici 0).linear_preimage (innerSL ℝ u).toLinearMap))
      (hball_pt (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; exact half_lt_self hδ))
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h2; linarith

private def mkTriple (i₀ : Fin 3) (a b c : E) : Fin 3 → E :=
  fun m ↦ if m = i₀ then a else if m = i₀ + 1 then b else c

private lemma mkTriple_mem {r : Fin 3 → PlanarRay E} {i₀ : Fin 3} {a b c : E}
    (ha : a ∈ (r i₀ : Set E)) (hb : b ∈ (r (i₀ + 1) : Set E))
    (hc : c ∈ (r (i₀ + 2) : Set E)) (m : Fin 3) : mkTriple i₀ a b c m ∈ (r m : Set E) := by
  rcases fin3_cases_add i₀ m with hm | hm | hm
  · rw [hm]; simp [mkTriple, ha]
  · rw [hm]; simp [mkTriple, (by fin_cases i₀ <;> decide : i₀ + 1 ≠ i₀), hb]
  · rw [hm]; simp [mkTriple, (by fin_cases i₀ <;> decide : i₀ + 2 ≠ i₀),
      (by fin_cases i₀ <;> decide : i₀ + 2 ≠ i₀ + 1), hc]

private lemma contra_parallel_ray_aux {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ interior (jointRegion r))
    (g : StrongDual ℝ E) (hg_ne : g ≠ 0) {K : ℝ} {i₀ : Fin 3}
    (hg_dir : g (r i₀).dir = 0) (hgbase : g (r i₀).base < K) {vj vk : E}
    (hvj_mem : vj ∈ (r (i₀ + 1) : Set E)) (hgvj : g vj = K)
    (hvk_mem : vk ∈ (r (i₀ + 2) : Set E)) (hgvk : g vk = K) : False := by
  have hgx_lt : g x < K := by
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.mp hg_ne
    let w₁ := if 0 < g w₀ then w₀ else -w₀
    have hgw₁ : 0 < g w₁ := by
      dsimp [w₁]; split_ifs with hp
      · exact hp
      · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hw₀)
    have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr fun h ↦ hgw₁.ne' (by simp [h])
    let w := (δ / (2 * ‖w₁‖)) • w₁
    have hw_norm : ‖w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hδ (by positivity)).le,
        show δ / (2 * ‖w₁‖) * ‖w₁‖ = δ / 2 by field_simp [hw₁_pos.ne']]; exact half_lt_self hδ
    have hgw_pos : 0 < g w := by
      rw [map_smul, smul_eq_mul]; exact mul_pos (div_pos hδ (by positivity)) hgw₁
    have hy_mem := interior_subset <| hδball <| by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hsub : convexHull ℝ (Set.range (mkTriple i₀ (r i₀).base vj vk)) ⊆ {y | g y ≤ K} := by
      refine convexHull_min ?_ ((convex_Iic K).linear_preimage g.toLinearMap)
      rintro _ ⟨m, rfl⟩; dsimp [mkTriple]
      split_ifs <;> [exact hgbase.le; exact hgvj.le; exact hgvk.le]
    have hgy_le := hsub (mem_spannedTriangle_of_mem_jointRegion hr hd hy_mem
      (mkTriple_mem (r i₀).base_mem hvj_mem hvk_mem))
    rw [Set.mem_ofPred_eq, map_add] at hgy_le; linarith
  let α₀ := (K - g x) / (K - g (r i₀).base)
  have hα₀ : 0 < α₀ := div_pos (by linarith) (by linarith)
  let h := innerSL ℝ (r i₀).dir
  have hdir_norm : 0 < ‖(r i₀).dir‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (r i₀).dir_ne_zero)
  have hh_dir : h (r i₀).dir = ‖(r i₀).dir‖ ^ 2 := by
    change ⟪(r i₀).dir, (r i₀).dir⟫_ℝ = ‖(r i₀).dir‖ ^ 2; exact real_inner_self_eq_norm_sq _
  let T := max 0 ((h x - α₀ * h (r i₀).base + |h vj| + |h vk| + 1) / (α₀ * ‖(r i₀).dir‖ ^ 2))
  let wT := (r i₀).base + T • (r i₀).dir; let vT := mkTriple i₀ wT vj vk
  have hvT : ∀ m, vT m ∈ (r m : Set E) :=
    mkTriple_mem ((r i₀).add_smul_mem (le_max_left _ _)) hvj_mem hvk_mem
  let bT := affineBasisOfIndep hd (affineIndependent_of_mem_ray hr hvT)
  have hx_conv := mem_spannedTriangle_of_mem_jointRegion hr hd (interior_subset hx) hvT
  change x ∈ convexHull ℝ (Set.range bT) at hx_conv; rw [bT.convexHull_eq_nonneg_coord] at hx_conv
  let μ : Fin 3 → ℝ := fun m ↦ bT.coord m x
  have hμ_nn : ∀ m, 0 ≤ μ m := hx_conv
  have hμ_sum := fin3_sum_add μ i₀; rw [bT.sum_coord_apply_eq_one x] at hμ_sum
  have hx_comb := bT.linear_combination_coord_eq_self x
  rw [fin3_sum_add (fun m ↦ bT.coord m x • bT m) i₀] at hx_comb
  have hbT0 : bT i₀ = wT := by change vT i₀ = wT; simp [vT, mkTriple]
  have hbT1 : bT (i₀ + 1) = vj := by
    change vT (i₀ + 1) = vj; simp [vT, mkTriple, (by fin_cases i₀ <;> decide : i₀ + 1 ≠ i₀)]
  have hbT2 : bT (i₀ + 2) = vk := by
    change vT (i₀ + 2) = vk; simp [vT, mkTriple, (by fin_cases i₀ <;> decide : i₀ + 2 ≠ i₀),
      (by fin_cases i₀ <;> decide : i₀ + 2 ≠ i₀ + 1)]
  change μ i₀ • bT i₀ + μ (i₀ + 1) • bT (i₀ + 1) + μ (i₀ + 2) • bT (i₀ + 2) = x at hx_comb
  rw [hbT0, hbT1, hbT2] at hx_comb
  have hgx_eq : g x = μ i₀ * g (r i₀).base + (μ (i₀ + 1) + μ (i₀ + 2)) * K := by
    have hgwT : g wT = g (r i₀).base := by
      dsimp [wT]; rw [map_add, map_smul, smul_eq_mul, hg_dir, mul_zero, add_zero]
    rw [← hx_comb, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hgwT, hgvj, hgvk]; ring
  have hμ0_eq : μ i₀ = α₀ := by
    rw [show μ (i₀ + 1) + μ (i₀ + 2) = 1 - μ i₀ by linarith] at hgx_eq
    have hsub_ne : K - g (r i₀).base ≠ 0 := sub_ne_zero.mpr hgbase.ne'
    dsimp [α₀]; field_simp [hsub_ne]; linarith
  have hh_eq : h x = α₀ * (h (r i₀).base + T * ‖(r i₀).dir‖ ^ 2) +
      μ (i₀ + 1) * h vj + μ (i₀ + 2) * h vk := by
    rw [← hx_comb, hμ0_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, show h wT = h (r i₀).base + T * ‖(r i₀).dir‖ ^ 2 by
        dsimp [wT]; rw [map_add, map_smul, smul_eq_mul, hh_dir]]
  have hb1 : -|h vj| ≤ μ (i₀ + 1) * h vj := by
    nlinarith [neg_abs_le (h vj), abs_nonneg (h vj), hμ_nn (i₀ + 1),
      show μ (i₀ + 1) ≤ 1 by linarith [hμ_nn i₀, hμ_nn (i₀ + 2)]]
  have hb2 : -|h vk| ≤ μ (i₀ + 2) * h vk := by
    nlinarith [neg_abs_le (h vk), abs_nonneg (h vk), hμ_nn (i₀ + 2),
      show μ (i₀ + 2) ≤ 1 by linarith [hμ_nn i₀, hμ_nn (i₀ + 1)]]
  have hT_mul := mul_le_mul_of_nonneg_right
    (le_max_right 0 ((h x - α₀ * h (r i₀).base + |h vj| + |h vk| + 1) / (α₀ * ‖(r i₀).dir‖ ^ 2)))
    (mul_nonneg hα₀.le hdir_norm.le)
  rw [div_mul_cancel₀ _ (mul_pos hα₀ hdir_norm).ne'] at hT_mul
  linarith [show α₀ * (h (r i₀).base + T * ‖(r i₀).dir‖ ^ 2) =
    α₀ * h (r i₀).base + T * (α₀ * ‖(r i₀).dir‖ ^ 2) by ring]

private lemma exists_eta_no_line_transversal {r : Fin 3 → PlanarRay E} (hr : SeparatedTriple r)
    (hd : Module.finrank ℝ E = 2) {x : E} (hx : x ∈ interior (jointRegion r)) :
    ∃ η > 0, ∀ r' : Fin 3 → PlanarRay E,
      (∀ i, dist (r' i).base (r i).base < η ∧ dist (r' i).dir (r i).dir < η) →
      ¬ ∃ ℓ : AffineSubspace ℝ E, Module.finrank ℝ ℓ.direction = 1 ∧
        ∀ i : Fin 3, ((ℓ : Set E) ∩ (r' i : Set E)).Nonempty := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  by_contra! hnot
  choose rn hrn_dist ℓn hℓn_dim hℓn_hit using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hv_ex : ∀ n i, ∃ t : ℝ, 0 ≤ t ∧ (rn n i).base + t • (rn n i).dir ∈ (ℓn n : Set E) :=
    fun n i ↦ by
      obtain ⟨p, hpℓ, hpr⟩ := hℓn_hit n i; obtain ⟨t, ht, rfl⟩ := mem_planarRay_coe.mp hpr
      exact ⟨t, ht, hpℓ⟩
  choose tn htn_nn hvn_mem using hv_ex
  choose un hun_norm hun_orth using fun n ↦ exists_unit_normal_of_line hd (hℓn_dim n)
  let cn : ℕ → ℝ := fun n ↦ ⟪un n, (rn n 0).base + tn n 0 • (rn n 0).dir⟫_ℝ
  have hcn_eq (n : ℕ) (i : Fin 3) : ⟪un n, (rn n i).base + tn n i • (rn n i).dir⟫_ℝ = cn n :=
    hun_orth n _ (hvn_mem n i) _ (hvn_mem n 0)
  obtain ⟨u, hu_sphere, φ₀, hφ₀_mono, hu_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (fun n ↦ mem_sphere_zero_iff_norm.mpr (hun_norm n))
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  obtain ⟨⟨i_pos, hi_pos⟩, ⟨i_neg, hi_neg⟩⟩ :=
    exists_pos_neg_inner_of_zero_mem_interior hr hd (interior_subset hx) hu_norm
  have hsub_lim (f : ℕ → Fin 3 → E) (g : Fin 3 → E)
      (hf : ∀ n m, dist (f n m) (g m) < 1 / ((n : ℝ) + 1)) :
      ∀ m, Tendsto (fun n ↦ f (φ₀ n) m) atTop (𝓝 (g m)) := fun m ↦ by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hf (φ₀ n) m).le.trans
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (hφ₀_mono.id_le n))))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hr_base₀ :=
    hsub_lim (fun n m ↦ (rn n m).base) (fun m ↦ (r m).base) fun n m ↦ (hrn_dist n m).1
  have hr_dir₀ :=
    hsub_lim (fun n m ↦ (rn n m).dir) (fun m ↦ (r m).dir) fun n m ↦ (hrn_dist n m).2
  let A := ⟪u, (r i_pos).base⟫_ℝ - 1; let B := ⟪u, (r i_neg).base⟫_ℝ + 1
  have hcn_ev : ∀ᶠ n in atTop, cn (φ₀ n) ∈ Set.Icc A B := by
    have h1 := (hu_lim.inner (hr_dir₀ i_pos)).eventually (lt_mem_nhds hi_pos)
    have h2 := (hu_lim.inner (hr_dir₀ i_neg)).eventually (gt_mem_nhds hi_neg)
    have h3 := (hu_lim.inner (hr_base₀ i_pos)).eventually
      (lt_mem_nhds (by change A < ⟪u, (r i_pos).base⟫_ℝ; dsimp [A]; linarith))
    have h4 := (hu_lim.inner (hr_base₀ i_neg)).eventually
      (gt_mem_nhds (by change ⟪u, (r i_neg).base⟫_ℝ < B; dsimp [B]; linarith))
    filter_upwards [h1, h2, h3, h4] with n hdp hdn hbp hbn
    dsimp only [Function.comp_apply] at hdp hdn hbp hbn
    have eq_pos := hcn_eq (φ₀ n) i_pos; have eq_neg := hcn_eq (φ₀ n) i_neg
    rw [inner_add_right, inner_smul_right] at eq_pos eq_neg
    exact ⟨by linarith [mul_nonneg (htn_nn (φ₀ n) i_pos) hdp.le],
      by linarith [mul_nonpos_of_nonneg_of_nonpos (htn_nn (φ₀ n) i_neg) hdn.le]⟩
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_mem⟩ := extraction_of_eventually_atTop hcn_ev
  obtain ⟨c, _, ψ₂, hψ₂_mono, hc_lim⟩ := isCompact_Icc.tendsto_subseq hψ₁_mem
  let φ : ℕ → ℕ := fun n ↦ φ₀ (ψ₁ (ψ₂ n))
  have hφ_sub : StrictMono (fun n ↦ ψ₁ (ψ₂ n)) := hψ₁_mono.comp hψ₂_mono
  have hu_lim' := hu_lim.comp hφ_sub.tendsto_atTop
  have hb_lim' (m : Fin 3) := (hr_base₀ m).comp hφ_sub.tendsto_atTop
  have hd_lim' (m : Fin 3) := (hr_dir₀ m).comp hφ_sub.tendsto_atTop
  have hlim_hit (m : Fin 3) (hm : ⟪u, (r m).dir⟫_ℝ ≠ 0) : ∃ v ∈ (r m : Set E), ⟪u, v⟫_ℝ = c := by
    let L := (c - ⟪u, (r m).base⟫_ℝ) / ⟪u, (r m).dir⟫_ℝ
    have hquot := (hc_lim.sub (hu_lim'.inner (hb_lim' m))).div (hu_lim'.inner (hd_lim' m)) hm
    have hev_t : ∀ᶠ n in atTop, tn (φ n) m = (cn (φ n) - ⟪un (φ n), (rn (φ n) m).base⟫_ℝ) /
        ⟪un (φ n), (rn (φ n) m).dir⟫_ℝ := by
      filter_upwards [(hu_lim'.inner (hd_lim' m)).eventually_ne hm] with n hne
      have eq_m := hcn_eq (φ n) m; rw [inner_add_right, inner_smul_right] at eq_m
      have hsub : cn (φ n) - ⟪un (φ n), (rn (φ n) m).base⟫_ℝ =
          tn (φ n) m * ⟪un (φ n), (rn (φ n) m).dir⟫_ℝ := by linarith
      change tn (φ n) m = _ / ⟪un (φ n), (rn (φ n) m).dir⟫_ℝ
      have hne' : ⟪un (φ n), (rn (φ n) m).dir⟫_ℝ ≠ 0 := hne
      rw [hsub, mul_div_cancel_right₀ _ hne']
    refine ⟨(r m).base + L • (r m).dir, (r m).add_smul_mem (ge_of_tendsto
      (hquot.congr' (hev_t.mono fun _ h ↦ h.symm))
      (Eventually.of_forall fun n ↦ htn_nn (φ n) m)), ?_⟩
    rw [inner_add_right, inner_smul_right]; dsimp [L]; field_simp [hm]; ring
  have hg_ne : (innerSL ℝ u : StrongDual ℝ E) ≠ 0 := fun h0 ↦ hu_ne <| by
    have h00 : (innerSL ℝ u : StrongDual ℝ E) u = 0 := by simp [h0]
    change ⟪u, u⟫_ℝ = 0 at h00; rw [real_inner_self_eq_norm_sq, hu_norm] at h00; norm_num at h00
  by_cases hall : ∀ m : Fin 3, ⟪u, (r m).dir⟫_ℝ ≠ 0
  · choose v hv_mem hv_eq using fun m ↦ hlim_hit m (hall m)
    exact not_all_mem_ker_dual hr hd hg_ne hv_mem fun m ↦ by
      change ⟪u, v m⟫_ℝ = ⟪u, v 0⟫_ℝ; rw [hv_eq m, hv_eq 0]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨vj, hvj_mem, hvj_eq⟩ := hlim_hit (i₀ + 1)
      (eq_zero_of_inner_pair_zero hr hd hu_ne (by fin_cases i₀ <;> decide) hi₀)
    obtain ⟨vk, hvk_mem, hvk_eq⟩ := hlim_hit (i₀ + 2)
      (eq_zero_of_inner_pair_zero hr hd hu_ne (by fin_cases i₀ <;> decide) hi₀)
    rcases lt_trichotomy ⟪u, (r i₀).base⟫_ℝ c with hlt | heq | hgt
    · exact contra_parallel_ray_aux hr hd hx (innerSL ℝ u) hg_ne hi₀ hlt
        hvj_mem hvj_eq hvk_mem hvk_eq
    · let v_pts := mkTriple i₀ (r i₀).base vj vk
      have heq_pts : ∀ m, (innerSL ℝ u : StrongDual ℝ E) (v_pts m) = c := fun m ↦ by
        dsimp [v_pts, mkTriple]; split_ifs <;> [exact heq; exact hvj_eq; exact hvk_eq]
      exact not_all_mem_ker_dual hr hd hg_ne (mkTriple_mem (r i₀).base_mem hvj_mem hvk_mem)
        fun m ↦ by rw [heq_pts m, heq_pts 0]
    · exact contra_parallel_ray_aux hr hd hx (-innerSL ℝ u) (neg_ne_zero.mpr hg_ne)
        (K := -c) (by rw [neg_apply, neg_eq_zero]; exact hi₀)
        (by rw [neg_apply, neg_lt_neg_iff]; exact hgt)
        hvj_mem (by rw [neg_apply]; change -⟪u, vj⟫_ℝ = -c; rw [hvj_eq])
        hvk_mem (by rw [neg_apply]; change -⟪u, vk⟫_ℝ = -c; rw [hvk_eq])

/-- Ball-inclusion stability for separated triples of planar rays: if `r` is a separated triple in
a $2$-dimensional real inner product space $E$ and $x \in \mathrm{int}(\mathrm{jointRegion}\,r)$,
then there exist $\rho > 0$ and $\eta > 0$ such that every perturbation $r'$ within $\eta$ of $r$
(on basepoints and directions) is again a separated triple and satisfies
$\mathrm{ball}(x, \rho) \subseteq \mathrm{jointRegion}\,r'$. -/
theorem exists_perturbation_ball_subset_jointRegion {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) {x : E}
    (hx : x ∈ interior (jointRegion r)) :
    ∃ ρ > 0, ∃ η > 0, ∀ r' : Fin 3 → PlanarRay E,
      (∀ i, dist (r' i).base (r i).base < η ∧ dist (r' i).dir (r i).dir < η) →
      SeparatedTriple r' ∧ Metric.ball x ρ ⊆ jointRegion r' := by
  obtain ⟨ρ₀, hρ₀, η₀, hη₀, hhs₀⟩ := halfStrip_ball_perturbation_one hr hd hx 0
  obtain ⟨ρ₁, hρ₁, η₁, hη₁, hhs₁⟩ := halfStrip_ball_perturbation_one hr hd hx 1
  obtain ⟨ρ₂, hρ₂, η₂, hη₂, hhs₂⟩ := halfStrip_ball_perturbation_one hr hd hx 2
  obtain ⟨η_lin, hη_lin, hlin⟩ := exists_eta_pairwise_linearIndependent hr hd
  obtain ⟨η_trans, hη_trans, htrans⟩ := exists_eta_no_line_transversal hr hd hx
  let ρ := min ρ₀ (min ρ₁ ρ₂); let η := min (min η₀ (min η₁ η₂)) (min η_lin η_trans)
  have h0 : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h1 : η ≤ η₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : η ≤ η₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, lt_min hρ₀ (lt_min hρ₁ hρ₂), η, lt_min (lt_min hη₀ (lt_min hη₁ hη₂))
    (lt_min hη_lin hη_trans), fun r' hr' ↦ ⟨⟨hlin r' fun i ↦ (hr' i).2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _)), htrans r' fun i ↦ ⟨(hr' i).1.trans_le
        ((min_le_right _ _).trans (min_le_right _ _)), (hr' i).2.trans_le
          ((min_le_right _ _).trans (min_le_right _ _))⟩⟩, fun y hy ↦ ?_⟩⟩
  rw [mem_jointRegion_iff]; intro i; fin_cases i
  · exact hhs₀ r' (fun m ↦ ⟨(hr' m).1.trans_le h0, (hr' m).2.trans_le h0⟩)
      (Metric.ball_subset_ball (min_le_left _ _) hy)
  · exact hhs₁ r' (fun m ↦ ⟨(hr' m).1.trans_le h1, (hr' m).2.trans_le h1⟩)
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)
  · exact hhs₂ r' (fun m ↦ ⟨(hr' m).1.trans_le h2, (hr' m).2.trans_le h2⟩)
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy)

/-- Pointwise interior stability for separated triples of planar rays: if `r` is a separated
triple in a $2$-dimensional real inner product space $E$ and
$x \in \mathrm{int}(\mathrm{jointRegion}\,r)$, then every sufficiently small perturbation $r'$ of
`r` is again a separated triple and satisfies $x \in \mathrm{int}(\mathrm{jointRegion}\,r')$. -/
theorem exists_perturbation_mem_interior_jointRegion {r : Fin 3 → PlanarRay E}
    (hr : SeparatedTriple r) (hd : Module.finrank ℝ E = 2) {x : E}
    (hx : x ∈ interior (jointRegion r)) :
    ∃ η > 0, ∀ r' : Fin 3 → PlanarRay E,
      (∀ i, dist (r' i).base (r i).base < η ∧ dist (r' i).dir (r i).dir < η) →
      SeparatedTriple r' ∧ x ∈ interior (jointRegion r') := by
  obtain ⟨ρ, hρ, η, hη, hprop⟩ := exists_perturbation_ball_subset_jointRegion hr hd hx
  exact ⟨η, hη, fun r' hr' ↦ ⟨(hprop r' hr').1,
    interior_maximal (hprop r' hr').2 Metric.isOpen_ball (Metric.mem_ball_self hρ)⟩⟩

end PlanarClaim

section Witness

/-- Explicit separated triple of planar rays in `EuclideanSpace ℝ (Fin 2)` with the origin in the
interior of its joint region. -/
noncomputable def witnessSeparatedRays : Fin 3 → PlanarRay (EuclideanSpace ℝ (Fin 2))
  | 0 => ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩
  | 1 => ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-3, 1],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1],
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  | 2 => ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, -3],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1],
      fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩

private lemma witness_coord0 (x y : ℝ) :
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]) 0 = x := rfl
private lemma witness_coord1 (x y : ℝ) :
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]) 1 = y := rfl

/-- The witness triple `witnessSeparatedRays` is a separated triple in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem separatedTriple_witnessSeparatedRays : SeparatedTriple witnessSeparatedRays := by
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc k
    have h0 : c 0 * (witnessSeparatedRays i).dir 0 + c 1 * (witnessSeparatedRays j).dir 0 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 : c 0 * (witnessSeparatedRays i).dir 1 + c 1 * (witnessSeparatedRays j).dir 1 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij <;>
      dsimp [witnessSeparatedRays] at h0 h1 <;> simp only [witness_coord0, witness_coord1] at h0 h1
    all_goals
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      fin_cases k <;> assumption
  · rintro ⟨ℓ, hℓ, hhit⟩
    have hne : ℓ.direction ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hℓ; norm_num at hℓ
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hℓ hw₀_mem hw₀_ne
    obtain ⟨p₀, hp₀ℓ, hp₀r⟩ := hhit 0; obtain ⟨t₀, ht₀, hp₀_eq⟩ := mem_planarRay_coe.mp hp₀r
    obtain ⟨p₁, hp₁ℓ, hp₁r⟩ := hhit 1; obtain ⟨t₁, ht₁, hp₁_eq⟩ := mem_planarRay_coe.mp hp₁r
    obtain ⟨p₂, hp₂ℓ, hp₂r⟩ := hhit 2; obtain ⟨t₂, ht₂, hp₂_eq⟩ := mem_planarRay_coe.mp hp₂r
    have hdet (p q : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ ℓ) (hq : q ∈ ℓ) :
        (p 0 - q 0) * w₀ 1 = (p 1 - q 1) * w₀ 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ AffineSubspace.vsub_mem_direction hp hq)
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
      simp only [vsub_eq_sub, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h0 h1
      rw [← h0, ← h1]; ring
    have hdet1 := hdet p₁ p₀ hp₁ℓ hp₀ℓ; have hdet2 := hdet p₂ p₀ hp₂ℓ hp₀ℓ
    have hdet3 := hdet p₂ p₁ hp₂ℓ hp₁ℓ
    have hc₀ : p₀ 0 = 1 + t₀ ∧ p₀ 1 = 2 := by rw [hp₀_eq]; simp [witnessSeparatedRays]
    have hc₁ : p₁ 0 = -3 - t₁ ∧ p₁ 1 = 1 + t₁ := by rw [hp₁_eq]; simp [witnessSeparatedRays]; ring
    have hc₂ : p₂ 0 = 2 ∧ p₂ 1 = -3 - t₂ := by rw [hp₂_eq]; simp [witnessSeparatedRays]; ring
    rw [hc₀.1, hc₀.2, hc₁.1, hc₁.2] at hdet1; rw [hc₀.1, hc₀.2, hc₂.1, hc₂.2] at hdet2
    rw [hc₁.1, hc₁.2, hc₂.1, hc₂.2] at hdet3
    have hw1_ne : w₀ 1 ≠ 0 := fun hw1 ↦ by
      rw [hw1, mul_zero] at hdet2
      have hneq : w₀ 0 ≠ 0 ∨ w₀ 1 ≠ 0 := by
        by_contra! h; apply hw₀_ne; ext k; fin_cases k <;> [exact h.1; exact h.2]
      rcases hneq with hw0 | h1; · exact hw0 (by nlinarith [ht₂])
      · exact h1 hw1
    let w := if 0 < w₀ 1 then w₀ else -w₀
    have hw1_pos : 0 < w 1 := by
      dsimp [w]; split_ifs with hp
      · exact hp
      · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hw1_ne)
    have hd1 : (-3 - t₁ - (1 + t₀)) * w 1 = (1 + t₁ - 2) * w 0 := by
      dsimp [w]; split_ifs <;> [exact hdet1; (simp only [PiLp.neg_apply]; linarith)]
    have hd2 : (2 - (1 + t₀)) * w 1 = (-3 - t₂ - 2) * w 0 := by
      dsimp [w]; split_ifs <;> [exact hdet2; (simp only [PiLp.neg_apply]; linarith)]
    have hd3 : (2 - (-3 - t₁)) * w 1 = (-3 - t₂ - (1 + t₁)) * w 0 := by
      dsimp [w]; split_ifs <;> [exact hdet3; (simp only [PiLp.neg_apply]; linarith)]
    have hw0_neg : w 0 < 0 := by nlinarith
    have ht₁_gt : 1 < t₁ := by nlinarith
    have hneg : (w 0 + w 1) * (t₁ - 1) < 0 := by nlinarith
    have hpos : 0 < (w 0 + w 1) * (5 + t₂) := by nlinarith
    nlinarith

/-- The origin $0 \in \mathbb{R}^2$ lies in the interior of the joint region of
`witnessSeparatedRays`. -/
theorem zero_mem_interior_jointRegion_witnessSeparatedRays :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (jointRegion witnessSeparatedRays) := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10 : ℝ) ⊆
      jointRegion witnessSeparatedRays := fun y hy ↦ by
    have hnorm : ‖y‖ < 1 / 10 := mem_ball_zero_iff.mp hy
    obtain ⟨hy0_lo, hy0_hi⟩ := abs_lt.mp ((PiLp.norm_apply_le y 0).trans_lt hnorm)
    obtain ⟨hy1_lo, hy1_hi⟩ := abs_lt.mp ((PiLp.norm_apply_le y 1).trans_lt hnorm)
    have hy0' : -(1 / 10 : ℝ) < y 0 ∧ y 0 < 1 / 10 := ⟨hy0_lo, hy0_hi⟩
    have hy1' : -(1 / 10 : ℝ) < y 1 ∧ y 1 < 1 / 10 := ⟨hy1_lo, hy1_hi⟩
    have hseg (p q : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
        (1 - s) • p + s • q ∈ segment ℝ p q := ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩
    rw [mem_jointRegion_iff]; intro i; fin_cases i
    · let s := (1 - y 1) / 4; let t := y 0 + (7 + 5 * y 1) / 4
      refine ⟨(1 - s) • (witnessSeparatedRays 1).base + s • (witnessSeparatedRays 2).base,
        ?_, t, by dsimp [t]; linarith [hy0'.1, hy1'.1], ?_⟩
      · rw [oppSide_eq_segment]; exact hseg _ _ (by dsimp [s]; linarith [hy1'.2])
          (by dsimp [s]; linarith [hy1'.1])
      · ext k; fin_cases k <;> simp [witnessSeparatedRays, s, t] <;> ring
    · let s := (1 + y 0 + y 1) / 4; let t := (7 - 5 * y 0 - y 1) / 4
      refine ⟨(1 - s) • (witnessSeparatedRays 2).base + s • (witnessSeparatedRays 0).base,
        ?_, t, by dsimp [t]; linarith [hy0'.2, hy1'.2], ?_⟩
      · rw [oppSide_eq_segment]; exact hseg _ _ (by dsimp [s]; linarith [hy0'.1, hy1'.1])
          (by dsimp [s]; linarith [hy0'.2, hy1'.2])
      · ext k; fin_cases k <;> simp [witnessSeparatedRays, s, t] <;> ring
    · let s := (1 - y 0) / 4; let t := (7 + y 0 - 4 * y 1) / 4
      refine ⟨(1 - s) • (witnessSeparatedRays 0).base + s • (witnessSeparatedRays 1).base,
        ?_, t, by dsimp [t]; linarith [hy0'.1, hy1'.2], ?_⟩
      · rw [oppSide_eq_segment]; exact hseg _ _ (by dsimp [s]; linarith [hy0'.2])
          (by dsimp [s]; linarith [hy0'.1])
      · ext k; fin_cases k <;> simp [witnessSeparatedRays, s, t] <;> ring
  exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

end Witness

end Papers.arxiv_2202_02719
