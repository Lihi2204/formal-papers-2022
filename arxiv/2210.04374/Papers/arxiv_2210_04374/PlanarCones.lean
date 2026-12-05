module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "The Fermat-Torricelli
   problem in the case of three-point sets in normed planes", arXiv:2210.04374,
   https://arxiv.org/abs/2210.04374. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04374.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Planar Supporting Cones and Convex Polygon Trichotomy

Planar supporting-cone geometry and polygon classification for the Fermat--Torricelli solution set
in two-dimensional real normed spaces, formalized under standard Lean axioms:

- **Convex polygons and segments**: definitions and basic properties of `IsConvexPolygon`,
  `IsNondegenerateConvexPolygon`, and `IsNondegenerateSegment`, together with
  `convexPolygon_trichotomy`, mutual exclusion lemmas, and the polyhedral representation theorem
  `isConvexPolygon_of_isCompact_iInter_halfSpaces`.
- **Unit-sphere slices and planar cones**: the unit-sphere slice `unitSlice`, its characterization
  `unitSlice_singleton_or_segment` as either a singleton or a closed segment on the unit sphere,
  the cone predicates `IsRayCone` and `IsNondegenerateAngle`, the dichotomy `ftCone_dichotomy`,
  interior and slice characterizations (`isNondegenerateAngle_iff_nonempty_interior`,
  `isNondegenerateAngle_iff_exists_ne_unitSlice`), and the three-half-space representation
  `ftCone_eq_iInter_three_halfSpaces`.
- **Fermat--Torricelli solution locus in normed planes**: existence of a solution outside `A` when
  the solution set is not a subsingleton (`exists_mem_ftSet_sdiff`), polyhedrality
  `isConvexPolygon_ftSet`, and the planar solution-set trichotomy `ftSet_trichotomy`.

## Main declarations

- `IsConvexPolygon`, `isConvexPolygon_def`, `isConvexPolygon_iff`, `IsConvexPolygon.nonempty`,
  `IsConvexPolygon.convex`, `IsConvexPolygon.isCompact`, `IsConvexPolygon.singleton`,
  `IsConvexPolygon.segment`
- `IsNondegenerateConvexPolygon`, `isNondegenerateConvexPolygon_def`,
  `isNondegenerateConvexPolygon_iff`, `IsNondegenerateConvexPolygon.isConvexPolygon`,
  `IsNondegenerateConvexPolygon.not_subsingleton`, `IsNondegenerateConvexPolygon.not_collinear`
- `IsNondegenerateSegment`, `isNondegenerateSegment_def`, `isNondegenerateSegment_iff`,
  `IsNondegenerateSegment.isConvexPolygon`, `IsNondegenerateSegment.not_subsingleton`,
  `IsNondegenerateSegment.interior_eq_empty`, `IsNondegenerateSegment.collinear`
- `convexPolygon_trichotomy`, `isConvexPolygon_of_isCompact_iInter_halfSpaces`
- `unitSlice`, `unitSlice_def`, `mem_unitSlice_iff`, `nonempty_unitSlice_of_norm_eq_one`,
  `convex_unitSlice_of_norm_eq_one`, `isCompact_unitSlice`
- `IsRayCone`, `isRayCone_def`, `IsRayCone.interior_eq_empty`, `IsRayCone.collinear`
- `IsNondegenerateAngle`, `isNondegenerateAngle_def`, `IsNondegenerateAngle.nonempty_interior`,
  `IsNondegenerateAngle.not_isRayCone`
- `unitSlice_singleton_or_segment`, `ftCone_dichotomy`,
  `isNondegenerateAngle_iff_nonempty_interior`, `isNondegenerateAngle_iff_exists_ne_unitSlice`,
  `ftCone_eq_iInter_three_halfSpaces`
- `exists_mem_ftSet_sdiff`, `isConvexPolygon_ftSet`, `ftSet_trichotomy`

## Source correspondence

Formalizes Section 2 (Proposition 2.8, `thm:fttypes`, and planar supporting-cone geometry) of
`main.tex` (`arXiv:2210.04374`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04374

open Affine Metric Set
open scoped NNReal

section ConvexPolygonsGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S` of a real normed space is a convex polygon if it is nonempty and equals the
convex hull of a finite set of points. -/
def IsConvexPolygon (S : Set E) : Prop :=
  S.Nonempty ∧ ∃ P : Finset E, S = convexHull ℝ (P : Set E)

/-- Definitional unfolding of `IsConvexPolygon`. -/
theorem isConvexPolygon_def (S : Set E) :
    IsConvexPolygon S ↔ S.Nonempty ∧ ∃ P : Finset E, S = convexHull ℝ (P : Set E) :=
  Iff.rfl

/-- Characterization of `IsConvexPolygon`. -/
theorem isConvexPolygon_iff {S : Set E} :
    IsConvexPolygon S ↔ S.Nonempty ∧ ∃ P : Finset E, S = convexHull ℝ (P : Set E) :=
  Iff.rfl

/-- A convex polygon is nonempty. -/
theorem IsConvexPolygon.nonempty {S : Set E} (hS : IsConvexPolygon S) : S.Nonempty :=
  hS.1

/-- A convex polygon is convex. -/
theorem IsConvexPolygon.convex {S : Set E} (hS : IsConvexPolygon S) : Convex ℝ S := by
  rcases hS with ⟨_, P, rfl⟩
  exact convex_convexHull ℝ (P : Set E)

/-- A convex polygon is compact. -/
theorem IsConvexPolygon.isCompact {S : Set E} (hS : IsConvexPolygon S) : IsCompact S := by
  rcases hS with ⟨_, P, rfl⟩
  exact P.finite_toSet.isCompact_convexHull ℝ

/-- Every singleton is a convex polygon. -/
theorem IsConvexPolygon.singleton (p : E) : IsConvexPolygon ({p} : Set E) :=
  ⟨Set.singleton_nonempty p, {p}, by simp⟩

/-- Every closed line segment is a convex polygon. -/
theorem IsConvexPolygon.segment (a b : E) : IsConvexPolygon (segment ℝ a b) := by
  classical
  refine ⟨⟨a, left_mem_segment ℝ a b⟩, {a, b}, ?_⟩
  simp [convexHull_pair]

/-- A convex polygon is nondegenerate if its interior is nonempty. -/
def IsNondegenerateConvexPolygon (S : Set E) : Prop :=
  IsConvexPolygon S ∧ (interior S).Nonempty

/-- Definitional unfolding of `IsNondegenerateConvexPolygon`. -/
theorem isNondegenerateConvexPolygon_def (S : Set E) :
    IsNondegenerateConvexPolygon S ↔ IsConvexPolygon S ∧ (interior S).Nonempty :=
  Iff.rfl

/-- Characterization of `IsNondegenerateConvexPolygon`. -/
theorem isNondegenerateConvexPolygon_iff {S : Set E} :
    IsNondegenerateConvexPolygon S ↔ IsConvexPolygon S ∧ (interior S).Nonempty :=
  Iff.rfl

/-- Every nondegenerate convex polygon is a convex polygon. -/
theorem IsNondegenerateConvexPolygon.isConvexPolygon {S : Set E}
    (hS : IsNondegenerateConvexPolygon S) : IsConvexPolygon S :=
  hS.1

/-- A set is a nondegenerate segment if it equals `segment ℝ a b` for two distinct points. -/
def IsNondegenerateSegment (S : Set E) : Prop :=
  ∃ a b : E, a ≠ b ∧ S = segment ℝ a b

/-- Definitional unfolding of `IsNondegenerateSegment`. -/
theorem isNondegenerateSegment_def (S : Set E) :
    IsNondegenerateSegment S ↔ ∃ a b : E, a ≠ b ∧ S = segment ℝ a b :=
  Iff.rfl

/-- Characterization of `IsNondegenerateSegment`. -/
theorem isNondegenerateSegment_iff {S : Set E} :
    IsNondegenerateSegment S ↔ ∃ a b : E, a ≠ b ∧ S = segment ℝ a b :=
  Iff.rfl

/-- Every nondegenerate segment is a convex polygon. -/
theorem IsNondegenerateSegment.isConvexPolygon {S : Set E}
    (hS : IsNondegenerateSegment S) : IsConvexPolygon S := by
  rcases hS with ⟨a, b, _, rfl⟩
  exact IsConvexPolygon.segment a b

/-- A nondegenerate segment is not a subsingleton. -/
theorem IsNondegenerateSegment.not_subsingleton {S : Set E}
    (hS : IsNondegenerateSegment S) : ¬ S.Subsingleton := by
  rcases hS with ⟨a, b, hab, rfl⟩
  intro hsub
  exact hab (hsub (left_mem_segment ℝ a b) (right_mem_segment ℝ a b))

/-- Every nondegenerate segment is collinear. -/
theorem IsNondegenerateSegment.collinear {S : Set E} (hS : IsNondegenerateSegment S) :
    Collinear ℝ S := by
  rcases hS with ⟨a, b, _, rfl⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp ↦ ?_⟩
  rw [segment_eq_image'] at hp
  rcases hp with ⟨t, _, rfl⟩
  exact ⟨t, by simp [vadd_eq_add, add_comm]⟩

/-- A nondegenerate segment is not a singleton. -/
theorem IsNondegenerateSegment.not_singleton {S : Set E}
    (h₁ : IsNondegenerateSegment S) : ¬ ∃ p : E, S = {p} := by
  rintro ⟨p, rfl⟩
  exact h₁.not_subsingleton Set.subsingleton_singleton

end ConvexPolygonsGeneral

section ConvexPolygons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

private theorem interior_eq_empty_of_collinear {S : Set E} (hS : Collinear ℝ S) :
    interior S = ∅ := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  by_contra h_ne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h_ne
  have hint : (interior (convexHull ℝ S)).Nonempty :=
    ⟨x, interior_mono (subset_convexHull ℝ S) hx⟩
  have hspan : affineSpan ℝ S = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hint
  have hvec : vectorSpan ℝ S = ⊤ := by
    rw [← direction_affineSpan ℝ S, hspan, AffineSubspace.direction_top]
  have hfin : Module.finrank ℝ (vectorSpan ℝ S) = 2 := by
    rw [hvec, finrank_top]
    exact Fact.out
  have hle := hS.finrank_le_one
  omega

/-- In a two-dimensional normed space, a nondegenerate convex polygon is not collinear. -/
theorem IsNondegenerateConvexPolygon.not_collinear {S : Set E}
    (hS : IsNondegenerateConvexPolygon S) : ¬ Collinear ℝ S := by
  intro hcol
  obtain ⟨x, hx⟩ := hS.2
  rw [interior_eq_empty_of_collinear hcol] at hx
  exact hx

/-- A nondegenerate convex polygon is not a subsingleton. -/
theorem IsNondegenerateConvexPolygon.not_subsingleton {S : Set E}
    (hS : IsNondegenerateConvexPolygon S) : ¬ S.Subsingleton := by
  intro hsub
  rcases hsub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact hS.not_collinear (collinear_empty ℝ E)
  · exact hS.not_collinear (collinear_singleton ℝ p)

/-- In a two-dimensional normed space, a nondegenerate segment has empty interior. -/
theorem IsNondegenerateSegment.interior_eq_empty {S : Set E}
    (hS : IsNondegenerateSegment S) : interior S = ∅ :=
  interior_eq_empty_of_collinear hS.collinear

/-- A nondegenerate convex polygon is not a nondegenerate segment. -/
theorem IsNondegenerateConvexPolygon.not_isNondegenerateSegment {S : Set E}
    (h₁ : IsNondegenerateConvexPolygon S) : ¬ IsNondegenerateSegment S := by
  intro h₂
  obtain ⟨x, hx⟩ := h₁.2
  rw [h₂.interior_eq_empty] at hx
  exact hx

/-- A nondegenerate convex polygon is not a singleton. -/
theorem IsNondegenerateConvexPolygon.not_singleton {S : Set E}
    (h₁ : IsNondegenerateConvexPolygon S) : ¬ ∃ p : E, S = {p} := by
  rintro ⟨p, rfl⟩
  exact h₁.not_subsingleton Set.subsingleton_singleton

/-- A nondegenerate segment is not a nondegenerate convex polygon. -/
theorem IsNondegenerateSegment.not_isNondegenerateConvexPolygon {S : Set E}
    (h₁ : IsNondegenerateSegment S) : ¬ IsNondegenerateConvexPolygon S :=
  fun h₂ ↦ h₂.not_isNondegenerateSegment h₁

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem eq_singleton_or_segment_of_nonempty_compact_convex_collinear {S : Set E}
    (hne : S.Nonempty) (hcpt : IsCompact S) (hconv : Convex ℝ S) (hcol : Collinear ℝ S) :
    IsNondegenerateSegment S ∨ ∃ p : E, S = {p} := by
  by_cases hsub : S.Subsingleton
  · obtain ⟨p, hp⟩ := hne
    exact Or.inr ⟨p, hsub.eq_singleton_of_mem hp⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := hsub
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₁).mp hcol
    have hv_ne : v ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr⟩ := hv p₂ hp₂
      simp at hr
      exact hp₁₂ hr.symm
    let γ : ℝ → E := fun r ↦ r • v + p₁
    let T : Set ℝ := γ ⁻¹' S
    have hγ_cont : Continuous γ :=
      (continuous_id.smul continuous_const).add continuous_const
    have h0T : (0 : ℝ) ∈ T := by
      change (0 : ℝ) • v + p₁ ∈ S
      simpa using hp₁
    have hT_conv : Convex ℝ T := by
      intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      change (a * r₁ + b * r₂) • v + p₁ ∈ S
      have h_eq : (a * r₁ + b * r₂) • v + p₁ = a • γ r₁ + b • γ r₂ := by
        calc
          (a * r₁ + b * r₂) • v + p₁
            = (a * r₁ + b * r₂) • v + (a + b) • p₁ := by rw [hab, one_smul]
          _ = a • (r₁ • v + p₁) + b • (r₂ • v + p₁) := by
            simp only [add_smul, smul_add, smul_smul]
            abel
      rw [h_eq]
      exact hconv hr₁ hr₂ ha hb hab
    have hT_closed : IsClosed T := hcpt.isClosed.preimage hγ_cont
    have hT_bdd : Bornology.IsBounded T := by
      obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall (0 : E)
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨(R + ‖p₁‖) / ‖v‖, fun r hr ↦ ?_⟩
      have h_norm : ‖γ r‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hr
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have h_mul : |r| * ‖v‖ ≤ R + ‖p₁‖ := by
        calc
          |r| * ‖v‖ = ‖r • v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖(r • v + p₁) - p₁‖ := by
            congr 1
            abel
          _ ≤ ‖r • v + p₁‖ + ‖p₁‖ := norm_sub_le _ _
          _ ≤ R + ‖p₁‖ := by gcongr
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (le_div_iff₀ hv_pos).mpr h_mul
    have hT_cpt : IsCompact T := isCompact_iff_isClosed_bounded.mpr ⟨hT_closed, hT_bdd⟩
    obtain ⟨r_min, hr_min, hmin⟩ := hT_cpt.exists_isMinOn ⟨0, h0T⟩ continuous_id.continuousOn
    obtain ⟨r_max, hr_max, hmax⟩ := hT_cpt.exists_isMaxOn ⟨0, h0T⟩ continuous_id.continuousOn
    have hr_lt : r_min < r_max := by
      obtain ⟨r₂, hr₂⟩ := hv p₂ hp₂
      have hr₂_mem : r₂ ∈ T := by
        change r₂ • v + p₁ ∈ S
        rw [vadd_eq_add] at hr₂
        rwa [← hr₂]
      have hr₂_ne : r₂ ≠ 0 := by
        rintro rfl
        simp at hr₂
        exact hp₁₂ hr₂.symm
      rcases lt_or_gt_of_ne hr₂_ne with hneg | hpos
      · exact (hmin hr₂_mem).trans_lt (hneg.trans_le (hmax h0T))
      · exact (hmin h0T).trans_lt (hpos.trans_le (hmax hr₂_mem))
    have hab : γ r_min ≠ γ r_max := by
      intro h_eq
      have h_sub : (r_max - r_min) • v = 0 := by
        calc
          (r_max - r_min) • v = γ r_max - γ r_min := by
            dsimp [γ]
            rw [sub_smul]
            abel
          _ = 0 := sub_eq_zero.mpr h_eq.symm
      rcases smul_eq_zero.mp h_sub with h0 | hv0
      · linarith
      · exact hv_ne hv0
    refine Or.inl ⟨γ r_min, γ r_max, hab, ?_⟩
    refine Subset.antisymm (fun p hp ↦ ?_) (hconv.segment_subset hr_min hr_max)
    obtain ⟨r, hr⟩ := hv p hp
    have hr_mem : r ∈ T := by
      change r • v + p₁ ∈ S
      rw [vadd_eq_add] at hr
      rwa [← hr]
    have hr_ge : r_min ≤ r := hmin hr_mem
    have hr_le : r ≤ r_max := hmax hr_mem
    have hden : 0 < r_max - r_min := sub_pos.mpr hr_lt
    let t : ℝ := (r - r_min) / (r_max - r_min)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr_ge) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr_le r_min)
    refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
    have h_comb : (1 - t) • γ r_min + t • γ r_max = γ r := by
      have h_sc : (1 - t) * r_min + t * r_max = r := by
        dsimp [t]
        field_simp [hden.ne']
        ring
      calc
        (1 - t) • γ r_min + t • γ r_max
          = ((1 - t) * r_min + t * r_max) • v + ((1 - t) + t) • p₁ := by
            dsimp [γ]
            simp only [smul_add, smul_smul, add_smul]
            abel
        _ = r • v + p₁ := by rw [h_sc, sub_add_cancel, one_smul]
    rw [h_comb]
    simpa [γ, vadd_eq_add] using hr.symm

/-- Every convex polygon in a two-dimensional real normed space is a nondegenerate convex polygon,
a nondegenerate segment, or a singleton. -/
theorem convexPolygon_trichotomy {S : Set E} (hS : IsConvexPolygon S) :
    IsNondegenerateConvexPolygon S ∨ IsNondegenerateSegment S ∨ ∃ p : E, S = {p} := by
  by_cases hint : (interior S).Nonempty
  · exact Or.inl ⟨hS, hint⟩
  · have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
    have hnot_top : affineSpan ℝ S ≠ ⊤ := by
      intro htop
      exact hint ((hS.convex.interior_nonempty_iff_affineSpan_eq_top).mpr htop)
    have hlt_top : affineSpan ℝ S < ⊤ := lt_top_iff_ne_top.mpr hnot_top
    have hfinDim : AffineSubspace.finDim (affineSpan ℝ S) <
        AffineSubspace.finDim (⊤ : AffineSubspace ℝ E) :=
      AffineSubspace.finDim_strictMono hlt_top
    have hne_bot : affineSpan ℝ S ≠ ⊥ := by
      rw [ne_eq, affineSpan_eq_bot]
      exact hS.nonempty.ne_empty
    rw [AffineSubspace.finDim_eq_finrank hne_bot,
      AffineSubspace.finDim_eq_finrank top_ne_bot,
      AffineSubspace.direction_top, direction_affineSpan, finrank_top, Nat.cast_lt] at hfinDim
    have hfin_le : Module.finrank ℝ (vectorSpan ℝ S) ≤ 1 := by
      have h2 : Module.finrank ℝ E = 2 := Fact.out
      omega
    have hcol : Collinear ℝ S := collinear_iff_finrank_le_one.mpr hfin_le
    exact Or.inr (eq_singleton_or_segment_of_nonempty_compact_convex_collinear
      hS.nonempty hS.isCompact hS.convex hcol)

/-- A nonempty compact intersection of finitely many closed half-spaces in a two-dimensional real
normed space is a convex polygon. -/
theorem isConvexPolygon_of_isCompact_iInter_halfSpaces {S : Set E} {ι : Type*} [Finite ι]
    (ψ : ι → StrongDual ℝ E) (c : ι → ℝ) (hne : S.Nonempty) (hcpt : IsCompact S)
    (hS : S = ⋂ i : ι, {x | ψ i x ≤ c i}) : IsConvexPolygon S := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have hconv : Convex ℝ S := by
    rw [hS]
    refine convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc
      ψ i (a • x + b • y) = a * ψ i x + b * ψ i y := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ ≤ a * c i + b * c i := by gcongr
      _ = c i := by linear_combination (c i) * hab
  let active : E → Finset ι := fun x ↦ Finset.univ.filter (fun i ↦ ψ i x = c i)
  have hinj : Set.InjOn active (S.extremePoints ℝ) := by
    intro x hx y hy hact
    by_contra hxy
    have hxS : x ∈ S := extremePoints_subset hx
    have hyS : y ∈ S := extremePoints_subset hy
    have hx_le : ∀ i : ι, ψ i x ≤ c i := by
      intro i
      have hx' := hxS
      rw [hS, Set.mem_iInter] at hx'
      exact hx' i
    have hy_le : ∀ i : ι, ψ i y ≤ c i := by
      intro i
      have hy' := hyS
      rw [hS, Set.mem_iInter] at hy'
      exact hy' i
    let J : Finset ι := Finset.univ.filter (fun i ↦ ψ i x < c i)
    let f : ι → ℝ := fun i ↦ (c i - ψ i x) / (|ψ i (y - x)| + 1)
    have hf_pos : ∀ i ∈ J, 0 < f i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      exact div_pos (sub_pos.mpr hi.2) (by positivity)
    have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ J, t ≤ f i := by
      by_cases hJ : J.Nonempty
      · exact ⟨J.inf' hJ f, (Finset.lt_inf'_iff hJ).mpr hf_pos, fun i hi ↦ Finset.inf'_le f hi⟩
      · refine ⟨1, zero_lt_one, fun i hi ↦ False.elim (hJ ⟨i, hi⟩)⟩
    obtain ⟨t, ht_pos, ht_le⟩ := ht_exists
    have h_step : ∀ i : ι,
        ψ i (x + t • (y - x)) ≤ c i ∧ ψ i (x - t • (y - x)) ≤ c i := by
      intro i
      by_cases hi_eq : ψ i x = c i
      · have hi_act : i ∈ active x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩
        rw [hact] at hi_act
        have hy_eq : ψ i y = c i := (Finset.mem_filter.mp hi_act).2
        have hdiff : ψ i (y - x) = 0 := by rw [map_sub, hy_eq, hi_eq, sub_self]
        rw [map_add, map_sub, map_smul, smul_eq_mul, hdiff, mul_zero, add_zero, sub_zero, hi_eq]
        exact ⟨le_rfl, le_rfl⟩
      · have hi_lt : ψ i x < c i := lt_of_le_of_ne (hx_le i) hi_eq
        have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩
        have hti : t ≤ f i := ht_le i hiJ
        have hden_pos : 0 < |ψ i (y - x)| + 1 := by positivity
        have h_mul : t * |ψ i (y - x)| ≤ c i - ψ i x := by
          calc
            t * |ψ i (y - x)| ≤ f i * (|ψ i (y - x)| + 1) := by
              gcongr
              linarith
            _ = c i - ψ i x := div_mul_cancel₀ _ hden_pos.ne'
        have h_plus : ψ i (x + t • (y - x)) ≤ c i := by
          calc
            ψ i (x + t • (y - x)) = ψ i x + t * ψ i (y - x) := by
              rw [map_add, map_smul, smul_eq_mul]
            _ ≤ ψ i x + t * |ψ i (y - x)| := by
              gcongr
              exact le_abs_self _
            _ ≤ c i := by linarith
        have h_minus : ψ i (x - t • (y - x)) ≤ c i := by
          calc
            ψ i (x - t • (y - x)) = ψ i x + t * (-ψ i (y - x)) := by
              rw [map_sub, map_smul, smul_eq_mul]
              ring
            _ ≤ ψ i x + t * |ψ i (y - x)| := by
              gcongr
              exact neg_le_abs _
            _ ≤ c i := by linarith
        exact ⟨h_plus, h_minus⟩
    have hx_plus : x + t • (y - x) ∈ S := by
      rw [hS, Set.mem_iInter]
      exact fun i ↦ (h_step i).1
    have hx_minus : x - t • (y - x) ∈ S := by
      rw [hS, Set.mem_iInter]
      exact fun i ↦ (h_step i).2
    have hmid : (2⁻¹ : ℝ) • (x + t • (y - x)) + (2⁻¹ : ℝ) • (x - t • (y - x)) = x := by
      rw [← smul_add]
      have hsum_x : (x + t • (y - x)) + (x - t • (y - x)) = (2 : ℝ) • x := by
        rw [two_smul]
        abel
      rw [hsum_x, smul_smul]
      norm_num
    have h_eq := (mem_extremePoints.mp hx).2 (x + t • (y - x)) hx_plus
      (x - t • (y - x)) hx_minus ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, hmid⟩
    have ht_zero : t • (y - x) = 0 := add_eq_left.mp h_eq.1
    rcases smul_eq_zero.mp ht_zero with ht0 | hyx0
    · exact ht_pos.ne' ht0
    · exact hxy (sub_eq_zero.mp hyx0).symm
  have hfin : (S.extremePoints ℝ).Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  have h_km : closure (convexHull ℝ (S.extremePoints ℝ)) = S :=
    closure_convexHull_extremePoints hcpt hconv
  have h_closed : IsClosed (convexHull ℝ (S.extremePoints ℝ)) := hfin.isClosed_convexHull ℝ
  rw [h_closed.closure_eq] at h_km
  refine ⟨hne, hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset, h_km]

end ConvexPolygons

section PlanarConesGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit-sphere slice `{u ∈ Metric.sphere (0 : E) 1 | φ u = 1}` of a continuous linear
functional `φ`. -/
def unitSlice (φ : StrongDual ℝ E) : Set E :=
  {u ∈ Metric.sphere (0 : E) 1 | φ u = 1}

/-- Definitional unfolding of `unitSlice`. -/
theorem unitSlice_def (φ : StrongDual ℝ E) :
    unitSlice φ = {u ∈ Metric.sphere (0 : E) 1 | φ u = 1} :=
  rfl

/-- Membership characterization for `unitSlice`. -/
@[simp, grind =]
theorem mem_unitSlice_iff {φ : StrongDual ℝ E} {u : E} :
    u ∈ unitSlice φ ↔ ‖u‖ = 1 ∧ φ u = 1 := by
  simp [unitSlice]

/-- For a continuous linear functional of unit norm, `unitSlice φ` is convex. -/
theorem convex_unitSlice_of_norm_eq_one {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    Convex ℝ (unitSlice φ) := by
  intro u hu v hv a b ha hb hab
  rw [mem_unitSlice_iff] at hu hv ⊢
  have hφ_comb : φ (a • u + b • v) = 1 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu.2, hv.2, mul_one, mul_one, hab]
  refine ⟨le_antisymm ?_ ?_, hφ_comb⟩
  · calc
      ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + b * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hu.1, hv.1, mul_one, mul_one, hab]
  · calc
      (1 : ℝ) = φ (a • u + b • v) := hφ_comb.symm
      _ ≤ |φ (a • u + b • v)| := le_abs_self _
      _ ≤ ‖φ‖ * ‖a • u + b • v‖ := φ.le_opNorm _
      _ = ‖a • u + b • v‖ := by rw [hφ, one_mul]

/-- A subset `C` of `E` is a ray cone if it is a closed half-line `{x - t • u | t ≥ 0}` for some
`x : E` and nonzero direction `u : E`. -/
def IsRayCone (C : Set E) : Prop :=
  ∃ (x u : E), u ≠ 0 ∧ C = (fun t : ℝ ↦ x - t • u) '' Set.Ici 0

/-- Definitional unfolding of `IsRayCone`. -/
theorem isRayCone_def (C : Set E) :
    IsRayCone C ↔ ∃ (x u : E), u ≠ 0 ∧ C = (fun t : ℝ ↦ x - t • u) '' Set.Ici 0 :=
  Iff.rfl

/-- Every ray cone is collinear. -/
theorem IsRayCone.collinear {C : Set E} (hC : IsRayCone C) : Collinear ℝ C := by
  rcases hC with ⟨x, u, _, rfl⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, -u, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact ⟨t, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩

/-- A subset `C` of `E` is a nondegenerate angle if it is the translate `x - K` of the positive
conic hull of two linearly independent vectors `u₁, u₂ : E`. -/
def IsNondegenerateAngle (C : Set E) : Prop :=
  ∃ (x u₁ u₂ : E), LinearIndependent ℝ ![u₁, u₂] ∧
    C = (fun p : ℝ × ℝ ↦ x - (p.1 • u₁ + p.2 • u₂)) '' (Set.Ici 0 ×ˢ Set.Ici 0)

/-- Definitional unfolding of `IsNondegenerateAngle`. -/
theorem isNondegenerateAngle_def (C : Set E) :
    IsNondegenerateAngle C ↔
      ∃ (x u₁ u₂ : E), LinearIndependent ℝ ![u₁, u₂] ∧
        C = (fun p : ℝ × ℝ ↦ x - (p.1 • u₁ + p.2 • u₂)) '' (Set.Ici 0 ×ˢ Set.Ici 0) :=
  Iff.rfl

end PlanarConesGeneral

section PlanarCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- In a two-dimensional real normed space, every continuous linear functional of operator norm `1`
attains `1` on the unit sphere. -/
theorem nonempty_unitSlice_of_norm_eq_one {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    (unitSlice φ).Nonempty := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let u₁ : E := ‖x‖⁻¹ • x
  have hu₁ : u₁ ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hcpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  obtain ⟨u₀, hu₀, hmax⟩ := hcpt.exists_isMaxOn ⟨u₁, hu₁⟩ φ.continuous.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
  have hu₁_neg : -u₁ ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]
    exact hu₁
  have h0_le : 0 ≤ φ u₀ := by
    have h1 : φ u₁ ≤ φ u₀ := hmax hu₁
    have h2 : φ (-u₁) ≤ φ u₀ := hmax hu₁_neg
    rw [map_neg] at h2
    linarith
  have hop_le : ‖φ‖ ≤ φ u₀ := by
    refine ContinuousLinearMap.opNorm_le_bound φ h0_le fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv
      simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_sph : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hv_neg_sph : -(‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]
        exact hv_sph
      have h1 : φ (‖v‖⁻¹ • v) ≤ φ u₀ := hmax hv_sph
      have h2 : -φ (‖v‖⁻¹ • v) ≤ φ u₀ := by
        rw [← map_neg]
        exact hmax hv_neg_sph
      have habs : |φ (‖v‖⁻¹ • v)| ≤ φ u₀ := abs_le.mpr ⟨by linarith, h1⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)] at habs
      calc
        |φ v| = ‖v‖ * (‖v‖⁻¹ * |φ v|) := (mul_inv_cancel_left₀ hv_pos.ne' |φ v|).symm
        _ ≤ ‖v‖ * φ u₀ := mul_le_mul_of_nonneg_left habs hv_pos.le
        _ = φ u₀ * ‖v‖ := mul_comm _ _
  have h_le_one : φ u₀ ≤ 1 := by
    calc
      φ u₀ ≤ |φ u₀| := le_abs_self _
      _ ≤ ‖φ‖ * ‖u₀‖ := φ.le_opNorm _
      _ = 1 := by rw [hφ, hu₀_norm, mul_one]
  refine ⟨u₀, ?_⟩
  rw [mem_unitSlice_iff]
  exact ⟨hu₀_norm, le_antisymm h_le_one (hφ ▸ hop_le)⟩

/-- For any continuous linear functional `φ`, `unitSlice φ` is compact. -/
theorem isCompact_unitSlice (φ : StrongDual ℝ E) : IsCompact (unitSlice φ) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have h_eq : unitSlice φ = Metric.sphere (0 : E) 1 ∩ {u | φ u = 1} := rfl
  rw [h_eq]
  exact (isCompact_sphere (0 : E) 1).inter_right (isClosed_eq φ.continuous continuous_const)

/-- In a two-dimensional real normed space, every ray cone has empty interior. -/
theorem IsRayCone.interior_eq_empty {C : Set E} (hC : IsRayCone C) : interior C = ∅ :=
  interior_eq_empty_of_collinear hC.collinear

private noncomputable def pairEquivOfLinearIndependent {u₁ u₂ : E}
    (hli : LinearIndependent ℝ ![u₁, u₂]) : (ℝ × ℝ) ≃L[ℝ] E := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  let f : (ℝ × ℝ) →ₗ[ℝ] E :=
    { toFun := fun p ↦ p.1 • u₁ + p.2 • u₂
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hfin : ∑ i : Fin 2, ![p.1, p.2] i • ![u₁, u₂] i = 0 := by
      rw [Fin.sum_univ_two]
      exact hp
    have h0 := Fintype.linearIndependent_iff.mp hli ![p.1, p.2] hfin
    ext
    · exact h0 0
    · exact h0 1
  have hfinrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, (Fact.out : Module.finrank ℝ E = 2)]
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  exact (LinearEquiv.ofBijective f hbij).toContinuousLinearEquiv

/-- In a two-dimensional real normed space, every nondegenerate angle has nonempty interior. -/
theorem IsNondegenerateAngle.nonempty_interior {C : Set E} (hC : IsNondegenerateAngle C) :
    (interior C).Nonempty := by
  rcases hC with ⟨x, u₁, u₂, hli, rfl⟩
  let e := pairEquivOfLinearIndependent hli
  let Φ : (ℝ × ℝ) ≃ₜ E := e.toHomeomorph.trans (Homeomorph.subLeft x)
  have hopen : IsOpen (Φ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :=
    Φ.isOpenMap _ (isOpen_Ioi.prod isOpen_Ioi)
  have hsub : Φ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ⊆
      (fun p : ℝ × ℝ ↦ x - (p.1 • u₁ + p.2 • u₂)) '' (Set.Ici 0 ×ˢ Set.Ici 0) :=
    Set.image_mono (Set.prod_mono Set.Ioi_subset_Ici_self Set.Ioi_subset_Ici_self)
  have hmem : Φ (1, 1) ∈ Φ '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.mem_image_of_mem Φ ⟨Set.mem_Ioi.mpr zero_lt_one, Set.mem_Ioi.mpr zero_lt_one⟩
  exact ⟨Φ (1, 1), mem_interior.mpr ⟨_, hsub, hopen, hmem⟩⟩

/-- A nondegenerate angle is not a ray cone. -/
theorem IsNondegenerateAngle.not_isRayCone {C : Set E} (hC : IsNondegenerateAngle C) :
    ¬ IsRayCone C := by
  intro hR
  obtain ⟨x, hx⟩ := hC.nonempty_interior
  rw [hR.interior_eq_empty] at hx
  exact hx

/-- In a two-dimensional real normed space, the unit-sphere slice of a continuous linear
functional of norm `1` is either a singleton or a closed segment between two distinct points on
the unit sphere. -/
theorem unitSlice_singleton_or_segment {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    (∃ u₀ : E, u₀ ∈ Metric.sphere (0 : E) 1 ∧ unitSlice φ = {u₀}) ∨
      (∃ a b : E, a ≠ b ∧ a ∈ Metric.sphere (0 : E) 1 ∧ b ∈ Metric.sphere (0 : E) 1 ∧
        unitSlice φ = segment ℝ a b) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have hne := nonempty_unitSlice_of_norm_eq_one hφ
  have hconv := convex_unitSlice_of_norm_eq_one hφ
  have hcpt := isCompact_unitSlice φ
  have hcol : Collinear ℝ (unitSlice φ) := by
    obtain ⟨u₀, hu₀⟩ := hne
    have hvec_le : vectorSpan ℝ (unitSlice φ) ≤ LinearMap.ker φ.toLinearMap := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hu₀, Submodule.span_le]
      rintro z ⟨u, hu, rfl⟩
      simp [LinearMap.mem_ker, map_sub, (mem_unitSlice_iff.mp hu).2, (mem_unitSlice_iff.mp hu₀).2]
    have hrange : LinearMap.range φ.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨r • u₀, ?_⟩
      simp [(mem_unitSlice_iff.mp hu₀).2]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
    rw [hrange, finrank_top, Module.finrank_self, (Fact.out : Module.finrank ℝ E = 2)] at hrk
    have hker : Module.finrank ℝ (LinearMap.ker φ.toLinearMap) = 1 := by omega
    have hle : Module.finrank ℝ (vectorSpan ℝ (unitSlice φ)) ≤ 1 :=
      (Submodule.finrank_mono hvec_le).trans_eq hker
    exact collinear_iff_finrank_le_one.mpr hle
  rcases eq_singleton_or_segment_of_nonempty_compact_convex_collinear hne hcpt hconv hcol with
    ⟨a, b, hab, hseg⟩ | ⟨u₀, hsing⟩
  · have ha : a ∈ unitSlice φ := hseg ▸ left_mem_segment ℝ a b
    have hb : b ∈ unitSlice φ := hseg ▸ right_mem_segment ℝ a b
    exact Or.inr ⟨a, b, hab, ha.1, hb.1, hseg⟩
  · have hu₀ : u₀ ∈ unitSlice φ := hsing ▸ Set.mem_singleton u₀
    exact Or.inl ⟨u₀, hu₀.1, hsing⟩

private theorem norm_eq_apply_iff_exists_smul_mem_unitSlice {φ : StrongDual ℝ E}
    (hφ : ‖φ‖ = 1) (a : E) :
    φ a = ‖a‖ ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ u ∈ unitSlice φ, a = t • u := by
  constructor
  · intro ha
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨u₀, hu₀⟩ := nonempty_unitSlice_of_norm_eq_one hφ
      exact ⟨0, le_rfl, u₀, hu₀, (zero_smul ℝ u₀).symm⟩
    · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      refine ⟨‖a‖, hpos.le, ‖a‖⁻¹ • a, ?_, (smul_inv_smul₀ hpos.ne' a).symm⟩
      rw [mem_unitSlice_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne', map_smul, smul_eq_mul, ha, inv_mul_cancel₀ hpos.ne']
      exact ⟨rfl, rfl⟩
  · rintro ⟨t, ht, u, hu, rfl⟩
    rw [mem_unitSlice_iff] at hu
    rw [map_smul, smul_eq_mul, hu.2, mul_one, norm_smul, Real.norm_of_nonneg ht, hu.1, mul_one]

omit [Fact (Module.finrank ℝ E = 2)] in
private theorem linearIndependent_of_ne_unitSlice {φ : StrongDual ℝ E} {u₁ u₂ : E}
    (hne : u₁ ≠ u₂) (hu₁ : u₁ ∈ unitSlice φ) (hu₂ : u₂ ∈ unitSlice φ) :
    LinearIndependent ℝ ![u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hsum : c 0 + c 1 = 0 := by
    have h0 : φ (c 0 • u₁ + c 1 • u₂) = 0 := by rw [hc, map_zero]
    rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (mem_unitSlice_iff.mp hu₁).2, (mem_unitSlice_iff.mp hu₂).2, mul_one, mul_one] at h0
  have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right hsum
  have hdiff : c 0 • (u₁ - u₂) = 0 := by
    calc
      c 0 • (u₁ - u₂) = c 0 • u₁ + (-c 0) • u₂ := by
        rw [smul_sub, neg_smul, sub_eq_add_neg]
      _ = c 0 • u₁ + c 1 • u₂ := by rw [hc1]
      _ = 0 := hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
  rw [hc0, neg_zero] at hc1
  exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩

private theorem isRayCone_ftCone_of_unitSlice_singleton (x : E) {φ : StrongDual ℝ E}
    (hφ : ‖φ‖ = 1) {u₀ : E} (hu₀_sph : u₀ ∈ Metric.sphere (0 : E) 1)
    (hsing : unitSlice φ = {u₀}) : IsRayCone (ftCone x φ) := by
  have hu₀_ne : u₀ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hu₀_sph
    intro h0
    rw [h0, norm_zero] at hu₀_sph
    norm_num at hu₀_sph
  refine ⟨x, u₀, hu₀_ne, ?_⟩
  rw [ftCone_eq_sub]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := (norm_eq_apply_iff_exists_smul_mem_unitSlice hφ a).mp ha
    rw [hsing, Set.mem_singleton_iff] at hu
    subst hu
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have hu₀ : u₀ ∈ unitSlice φ := hsing ▸ Set.mem_singleton u₀
    exact ⟨t • u₀, (norm_eq_apply_iff_exists_smul_mem_unitSlice hφ (t • u₀)).mpr
      ⟨t, ht, u₀, hu₀, rfl⟩, rfl⟩

private theorem isNondegenerateAngle_ftCone_of_unitSlice_segment (x : E) {φ : StrongDual ℝ E}
    (hφ : ‖φ‖ = 1) {u₁ u₂ : E} (hu₁₂ : u₁ ≠ u₂)
    (hseg : unitSlice φ = segment ℝ u₁ u₂) : IsNondegenerateAngle (ftCone x φ) := by
  have hu₁ : u₁ ∈ unitSlice φ := hseg ▸ left_mem_segment ℝ u₁ u₂
  have hu₂ : u₂ ∈ unitSlice φ := hseg ▸ right_mem_segment ℝ u₁ u₂
  refine ⟨x, u₁, u₂, linearIndependent_of_ne_unitSlice hu₁₂ hu₁ hu₂, ?_⟩
  rw [ftCone_eq_sub]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := (norm_eq_apply_iff_exists_smul_mem_unitSlice hφ a).mp ha
    rw [hseg] at hu
    obtain ⟨r₁, r₂, hr₁, hr₂, _, rfl⟩ := hu
    refine ⟨(t * r₁, t * r₂), ⟨mul_nonneg ht hr₁, mul_nonneg ht hr₂⟩, ?_⟩
    rw [smul_add, smul_smul, smul_smul]
  · rintro ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩
    refine ⟨t₁ • u₁ + t₂ • u₂, ?_, rfl⟩
    rw [norm_eq_apply_iff_exists_smul_mem_unitSlice hφ]
    by_cases hsum0 : t₁ + t₂ = 0
    · have ht₁0 : t₁ = 0 := by linarith
      have ht₂0 : t₂ = 0 := by linarith
      subst ht₁0 ht₂0
      exact ⟨0, le_rfl, u₁, hu₁, by simp⟩
    · have hsum_pos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm hsum0)
      let r₁ : ℝ := t₁ / (t₁ + t₂)
      let r₂ : ℝ := t₂ / (t₁ + t₂)
      have hr₁ : 0 ≤ r₁ := div_nonneg ht₁ hsum_pos.le
      have hr₂ : 0 ≤ r₂ := div_nonneg ht₂ hsum_pos.le
      have hr₁₂ : r₁ + r₂ = 1 := by
        dsimp [r₁, r₂]
        field_simp [hsum_pos.ne']
      have hu_mem : r₁ • u₁ + r₂ • u₂ ∈ unitSlice φ := by
        rw [hseg]
        exact ⟨r₁, r₂, hr₁, hr₂, hr₁₂, rfl⟩
      refine ⟨t₁ + t₂, hsum_pos.le, r₁ • u₁ + r₂ • u₂, hu_mem, ?_⟩
      have h_eq : (t₁ + t₂) • (r₁ • u₁ + r₂ • u₂) = t₁ • u₁ + t₂ • u₂ := by
        dsimp [r₁, r₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
          mul_div_cancel₀ _ hsum_pos.ne']
      exact h_eq.symm

/-- In a two-dimensional real normed space, every supporting cone `ftCone x φ` (with `‖φ‖ = 1`)
is either a ray cone or a nondegenerate angle. -/
theorem ftCone_dichotomy (x : E) {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    IsRayCone (ftCone x φ) ∨ IsNondegenerateAngle (ftCone x φ) := by
  rcases unitSlice_singleton_or_segment hφ with
    ⟨u₀, hu₀_sph, hsing⟩ | ⟨u₁, u₂, hu₁₂, _, _, hseg⟩
  · exact Or.inl (isRayCone_ftCone_of_unitSlice_singleton x hφ hu₀_sph hsing)
  · exact Or.inr (isNondegenerateAngle_ftCone_of_unitSlice_segment x hφ hu₁₂ hseg)

/-- A supporting cone `ftCone x φ` (with `‖φ‖ = 1`) is a nondegenerate angle if and only if its
interior is nonempty. -/
theorem isNondegenerateAngle_iff_nonempty_interior (x : E) {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    IsNondegenerateAngle (ftCone x φ) ↔ (interior (ftCone x φ)).Nonempty := by
  constructor
  · exact IsNondegenerateAngle.nonempty_interior
  · intro hint
    rcases ftCone_dichotomy x hφ with hR | hA
    · obtain ⟨y, hy⟩ := hint
      rw [hR.interior_eq_empty] at hy
      exact hy.elim
    · exact hA

/-- A supporting cone `ftCone x φ` (with `‖φ‖ = 1`) is a nondegenerate angle if and only if
`unitSlice φ` contains at least two distinct points. -/
theorem isNondegenerateAngle_iff_exists_ne_unitSlice (x : E) {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    IsNondegenerateAngle (ftCone x φ) ↔ ∃ a b : E, a ≠ b ∧ a ∈ unitSlice φ ∧ b ∈ unitSlice φ := by
  constructor
  · intro hA
    rcases unitSlice_singleton_or_segment hφ with
      ⟨u₀, hu₀_sph, hsing⟩ | ⟨a, b, hab, _, _, hseg⟩
    · exact False.elim (hA.not_isRayCone
        (isRayCone_ftCone_of_unitSlice_singleton x hφ hu₀_sph hsing))
    · exact ⟨a, b, hab, hseg ▸ left_mem_segment ℝ a b, hseg ▸ right_mem_segment ℝ a b⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases unitSlice_singleton_or_segment hφ with
      ⟨u₀, _, hsing⟩ | ⟨u₁, u₂, hu₁₂, _, _, hseg⟩
    · rw [hsing, Set.mem_singleton_iff] at ha hb
      exact False.elim (hab (ha.trans hb.symm))
    · exact isNondegenerateAngle_ftCone_of_unitSlice_segment x hφ hu₁₂ hseg

private theorem exists_linearIndependent_with {u : E} (hu : u ≠ 0) :
    ∃ w : E, LinearIndependent ℝ ![u, w] := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have hw_ex : ∃ w : E, w ∉ ℝ ∙ u := by
    by_contra! h_all
    have htop : (⊤ : Submodule ℝ E) ≤ ℝ ∙ u := fun w _ ↦ h_all w
    have hle : Module.finrank ℝ (⊤ : Submodule ℝ E) ≤ Module.finrank ℝ (ℝ ∙ u) :=
      Submodule.finrank_mono htop
    have hspan_le : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := finrank_span_singleton hu |>.le
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ E) = 2 := by
      rw [finrank_top]
      exact Fact.out
    omega
  obtain ⟨w, hw⟩ := hw_ex
  refine ⟨w, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra hc1'
    have hw_mem : w ∈ ℝ ∙ u := by
      rw [Submodule.mem_span_singleton]
      refine ⟨-c 0 / c 1, ?_⟩
      calc
        (-c 0 / c 1) • u = (c 1)⁻¹ • ((-c 0) • u) := by rw [smul_smul, div_eq_inv_mul]
        _ = (c 1)⁻¹ • (c 1 • w) := by
          congr 1
          calc
            (-c 0) • u = -(c 0 • u) := neg_smul _ _
            _ = c 1 • w := (eq_neg_of_add_eq_zero_right hc).symm
        _ = w := inv_smul_smul₀ hc1' w
    exact hw hw_mem
  rw [hc1, zero_smul, add_zero] at hc
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu
  exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩

/-- Every supporting cone `ftCone x φ` (with `‖φ‖ = 1`) in a two-dimensional real normed space is
an intersection of three closed half-spaces. -/
theorem ftCone_eq_iInter_three_halfSpaces (x : E) {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) :
    ∃ (ψ : Fin 3 → StrongDual ℝ E) (c : Fin 3 → ℝ),
      ftCone x φ = ⋂ k : Fin 3, {y | ψ k y ≤ c k} := by
  rcases ftCone_dichotomy x hφ with ⟨x₀, u, hu, hC⟩ | ⟨x₀, u₁, u₂, hli, hC⟩
  · obtain ⟨w, hli⟩ := exists_linearIndependent_with hu
    let e := pairEquivOfLinearIndependent hli
    let α₁ : StrongDual ℝ E := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.symm.toContinuousLinearMap
    let α₂ : StrongDual ℝ E := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.symm.toContinuousLinearMap
    have h_decomp : ∀ z : E, z = α₁ z • u + α₂ z • w := fun z ↦ (e.apply_symm_apply z).symm
    have h_fst : ∀ t s : ℝ, α₁ (t • u + s • w) = t := fun t s ↦ by
      change (e.symm (e (t, s))).1 = t
      rw [e.symm_apply_apply]
    have h_snd : ∀ t s : ℝ, α₂ (t • u + s • w) = s := fun t s ↦ by
      change (e.symm (e (t, s))).2 = s
      rw [e.symm_apply_apply]
    refine ⟨![α₁, α₂, -α₂], ![α₁ x₀, α₂ x₀, -α₂ x₀], ?_⟩
    rw [hC]
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩ k
      have hsub : x₀ - (x₀ - t • u) = t • u + (0 : ℝ) • w := by
        rw [zero_smul, add_zero]
        abel
      have h1 : α₁ (x₀ - t • u) ≤ α₁ x₀ := by
        rw [← sub_nonneg, ← map_sub, hsub, h_fst]
        exact ht
      have h2 : α₂ (x₀ - t • u) = α₂ x₀ := by
        rw [eq_comm, ← sub_eq_zero, ← map_sub, hsub, h_snd]
      fin_cases k
      · exact h1
      · exact h2.le
      · change (-α₂) (x₀ - t • u) ≤ -α₂ x₀
        rw [neg_apply]
        linarith
    · intro h
      have h1 : α₁ y ≤ α₁ x₀ := h 0
      have h2 : α₂ y ≤ α₂ x₀ := h 1
      have h3 : (-α₂) y ≤ -α₂ x₀ := h 2
      have h1' : 0 ≤ α₁ (x₀ - y) := by rw [map_sub]; linarith
      have h2' : α₂ (x₀ - y) = 0 := by
        rw [neg_apply] at h3
        rw [map_sub]
        linarith
      refine ⟨α₁ (x₀ - y), h1', ?_⟩
      have hz := h_decomp (x₀ - y)
      rw [h2', zero_smul, add_zero] at hz
      calc
        x₀ - α₁ (x₀ - y) • u = x₀ - (x₀ - y) := by rw [← hz]
        _ = y := sub_sub_cancel x₀ y
  · let e := pairEquivOfLinearIndependent hli
    let α₁ : StrongDual ℝ E := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.symm.toContinuousLinearMap
    let α₂ : StrongDual ℝ E := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.symm.toContinuousLinearMap
    have h_decomp : ∀ z : E, z = α₁ z • u₁ + α₂ z • u₂ := fun z ↦ (e.apply_symm_apply z).symm
    have h_fst : ∀ t s : ℝ, α₁ (t • u₁ + s • u₂) = t := fun t s ↦ by
      change (e.symm (e (t, s))).1 = t
      rw [e.symm_apply_apply]
    have h_snd : ∀ t s : ℝ, α₂ (t • u₁ + s • u₂) = s := fun t s ↦ by
      change (e.symm (e (t, s))).2 = s
      rw [e.symm_apply_apply]
    refine ⟨![α₁, α₂, 0], ![α₁ x₀, α₂ x₀, 0], ?_⟩
    rw [hC]
    ext y
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, rfl⟩ k
      have hsub : x₀ - (x₀ - (t₁ • u₁ + t₂ • u₂)) = t₁ • u₁ + t₂ • u₂ := by abel
      have h1 : α₁ (x₀ - (t₁ • u₁ + t₂ • u₂)) ≤ α₁ x₀ := by
        rw [← sub_nonneg, ← map_sub, hsub, h_fst]
        exact ht₁
      have h2 : α₂ (x₀ - (t₁ • u₁ + t₂ • u₂)) ≤ α₂ x₀ := by
        rw [← sub_nonneg, ← map_sub, hsub, h_snd]
        exact ht₂
      fin_cases k
      · exact h1
      · exact h2
      · exact le_rfl
    · intro h
      have h1 : α₁ y ≤ α₁ x₀ := h 0
      have h2 : α₂ y ≤ α₂ x₀ := h 1
      have h1' : 0 ≤ α₁ (x₀ - y) := by rw [map_sub]; linarith
      have h2' : 0 ≤ α₂ (x₀ - y) := by rw [map_sub]; linarith
      refine ⟨(α₁ (x₀ - y), α₂ (x₀ - y)), ⟨h1', h2'⟩, ?_⟩
      have hz := h_decomp (x₀ - y)
      calc
        x₀ - (α₁ (x₀ - y) • u₁ + α₂ (x₀ - y) • u₂) = x₀ - (x₀ - y) := by rw [← hz]
        _ = y := sub_sub_cancel x₀ y

end PlanarCones

section PlanarSolutionLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- If the Fermat--Torricelli solution set of a nonempty finite set `A` is not a subsingleton,
then it contains at least one point outside `A`. -/
theorem exists_mem_ftSet_sdiff {A : Finset E} (hA : A.Nonempty)
    (hnot : ¬ (ftSet A).Subsingleton) : ∃ p ∈ ftSet A, p ∉ A := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  obtain ⟨p₀, hp₀⟩ := nonempty_ftSet hA
  have hp₁_ex : ∃ p₁ ∈ ftSet A, p₁ ≠ p₀ := by
    by_contra! h_all
    exact hnot fun x hx y hy ↦ (h_all x hx).trans (h_all y hy).symm
  obtain ⟨p₁, hp₁, hp₁₀⟩ := hp₁_ex
  have hseg_sub : segment ℝ p₀ p₁ ⊆ ftSet A := convex_ftSet.segment_subset hp₀ hp₁
  have hseg_inf : (segment ℝ p₀ p₁).Infinite := by
    have hinj : Function.Injective (fun t : ℝ ↦ (1 - t) • p₀ + t • p₁) := by
      intro t₁ t₂ ht
      have hsub : (t₁ - t₂) • (p₁ - p₀) = 0 := by
        calc
          (t₁ - t₂) • (p₁ - p₀)
            = ((1 - t₁) • p₀ + t₁ • p₁) - ((1 - t₂) • p₀ + t₂ • p₁) := by
              simp only [sub_smul, smul_sub, one_smul]
              abel
          _ = 0 := sub_eq_zero.mpr ht
      rcases smul_eq_zero.mp hsub with h_eq | hvec
      · exact sub_eq_zero.mp h_eq
      · exact absurd (sub_eq_zero.mp hvec) hp₁₀
    have hIcc_inf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
    have himg_inf : ((fun t : ℝ ↦ (1 - t) • p₀ + t • p₁) '' Set.Icc (0 : ℝ) 1).Infinite :=
      hIcc_inf.image hinj.injOn
    have hseg_eq : segment ℝ p₀ p₁ =
        (fun t : ℝ ↦ (1 - t) • p₀ + t • p₁) '' Set.Icc (0 : ℝ) 1 := by
      rw [segment_eq_image_lineMap]
      ext z
      simp [AffineMap.lineMap_apply_module]
    rwa [hseg_eq]
  obtain ⟨p, hp_seg, hp_notA⟩ := (hseg_inf.sdiff A.finite_toSet).nonempty
  exact ⟨p, hseg_sub hp_seg, hp_notA⟩

/-- In a two-dimensional real normed space, the Fermat--Torricelli solution set of any nonempty
finite set is a convex polygon. -/
theorem isConvexPolygon_ftSet {A : Finset E} (hA : A.Nonempty) : IsConvexPolygon (ftSet A) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  have hne : (ftSet A).Nonempty := nonempty_ftSet hA
  by_cases hsub : (ftSet A).Subsingleton
  · obtain ⟨p, hp⟩ := hne
    rw [hsub.eq_singleton_of_mem hp]
    exact IsConvexPolygon.singleton p
  · obtain ⟨p, hp, hpA⟩ := exists_mem_ftSet_sdiff hA hsub
    obtain ⟨φ, hnorm, hsum⟩ := (mem_ftSet_iff_exists_normingFunctional hpA).mp hp
    have hlocus : ftSet A = ⋂ x : A, ftCone (x : E) (φ x) :=
      ftSet_eq_iInter_ftCone hp hnorm hsum
    have h_cones : ∀ x : A, ∃ (ψ : Fin 3 → StrongDual ℝ E) (c : Fin 3 → ℝ),
        ftCone (x : E) (φ x) = ⋂ k : Fin 3, {y | ψ k y ≤ c k} :=
      fun x ↦ ftCone_eq_iInter_three_halfSpaces (x : E) (isNormingFunctional_iff.mp (hnorm x)).1
    let ψ : A × Fin 3 → StrongDual ℝ E := fun i ↦ (h_cones i.1).choose i.2
    let c : A × Fin 3 → ℝ := fun i ↦ (h_cones i.1).choose_spec.choose i.2
    have h_inter : ftSet A = ⋂ i : A × Fin 3, {y | ψ i y ≤ c i} := by
      rw [hlocus]
      ext y
      simp only [Set.mem_iInter, Prod.forall, Set.mem_ofPred_eq]
      refine forall_congr' fun x ↦ ?_
      have hx_eq := (h_cones x).choose_spec.choose_spec
      change y ∈ ftCone (x : E) (φ x) ↔ ∀ k : Fin 3, ψ (x, k) y ≤ c (x, k)
      rw [hx_eq]
      simp [ψ, c]
    exact isConvexPolygon_of_isCompact_iInter_halfSpaces ψ c hne (isCompact_ftSet hA) h_inter

/-- In a two-dimensional real normed space, the Fermat--Torricelli solution set of any nonempty
finite set is a nondegenerate convex polygon, a nondegenerate segment, or a singleton. -/
theorem ftSet_trichotomy {A : Finset E} (hA : A.Nonempty) :
    IsNondegenerateConvexPolygon (ftSet A) ∨
      IsNondegenerateSegment (ftSet A) ∨ ∃ p : E, ftSet A = {p} :=
  convexPolygon_trichotomy (isConvexPolygon_ftSet hA)

end PlanarSolutionLocus

end Papers.arxiv_2210_04374
