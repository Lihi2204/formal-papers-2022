module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2202_03185.NormComparison

/-!
# Types of Planar $\ell_1$ Boundary Hypersurfaces

Formalization of the three geometric types of planar $\ell_1$ boundary hypersurfaces in Section 4.1
(, lines 383–464) of `arXiv:2202.03185v2` under standard Lean axioms:
* Exhaustive and mutually exclusive classification of distinct point pairs in `PlaneL1` into
  `IsType1Pair`, `IsType2Pair`, and `IsType3Pair`.
* Geometric decomposition of vertical and horizontal $\ell_1$ bisectors into two axis-parallel
  half-lines connected by a diagonal segment (`vertUpperRay`, `vertLowerRay`, `horizLeftRay`,
  `horizRightRay`), equal-radius sphere intersection on the bounding rectangle, strict strip
  confinement, and left/right dominance-zone separation (`vertBisectorX`).
* Geometric decomposition of Type 2 bisectors (`IsType2Pair`) into two opposite closed quadrants
  and the connecting square diagonal segment, and Type 3 bisectors (`IsType3Pair`) as axis-parallel
  straight lines coinciding coordinatewise with the $\ell_2$ bisector.

## Main declarations

- `Papers.arxiv_2202_03185.planeL1Swap`,
  `Papers.arxiv_2202_03185.isType1Pair_or_isType2Pair_or_isType3Pair`.
- `Papers.arxiv_2202_03185.vertBisectorX`,
  `Papers.arxiv_2202_03185.vertUpperCorner`, `Papers.arxiv_2202_03185.vertLowerCorner`,
  `Papers.arxiv_2202_03185.vertUpperRay`, `Papers.arxiv_2202_03185.vertLowerRay`,
  `Papers.arxiv_2202_03185.segment_vertCorner_eq_normSphere_inter`,
  `Papers.arxiv_2202_03185.bisector_eq_vertRays_union_segment`,
  `Papers.arxiv_2202_03185.dominanceZone_vert_left_iff`,
  `Papers.arxiv_2202_03185.dominanceZone_vert_right_iff`.
- `Papers.arxiv_2202_03185.horizLeftCorner`, `Papers.arxiv_2202_03185.horizRightCorner`,
  `Papers.arxiv_2202_03185.horizLeftRay`, `Papers.arxiv_2202_03185.horizRightRay`,
  `Papers.arxiv_2202_03185.segment_horizCorner_eq_normSphere_inter`,
  `Papers.arxiv_2202_03185.bisector_eq_horizRays_union_segment`.
- `Papers.arxiv_2202_03185.type2CornerA`, `Papers.arxiv_2202_03185.type2CornerB`,
  `Papers.arxiv_2202_03185.type2QuadA`, `Papers.arxiv_2202_03185.type2QuadB`,
  `Papers.arxiv_2202_03185.bisector_eq_type2Quads_union_segment`,
  `Papers.arxiv_2202_03185.bisector_of_isType3Pair_eq_zero`,
  `Papers.arxiv_2202_03185.bisector_of_isType3Pair_eq_one`.

## Source correspondence

- `main.tex` (, lines 383–464):
  - Lines 385–463: `isType1Pair_or_isType2Pair_or_isType3Pair`, `IsType1Pair.not_isType2Pair`,
    `IsType1Pair.not_isType3Pair`, `IsType2Pair.not_isType3Pair`.
  - Lines 388–425 and : `vertBisectorX`, `vertUpperCorner`,
    `vertLowerCorner`, `vertUpperRay`, `vertLowerRay`, `segment_vertCorner_eq_normSphere_inter`,
    `bisector_eq_vertRays_union_segment`, `dominanceZone_vert_left_iff`,
    `dominanceZone_vert_right_iff`, `horizLeftCorner`, `horizRightCorner`, `horizLeftRay`,
    `horizRightRay`, `segment_horizCorner_eq_normSphere_inter`,
    `bisector_eq_horizRays_union_segment`.
  - Lines 426–463 and : `type2CornerA`, `type2CornerB`,
    `type2QuadA`, `type2QuadB`, `bisector_eq_type2Quads_union_segment`,
    `bisector_of_isType3Pair_eq_zero`, `bisector_of_isType3Pair_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Coordinate Swap Isometry and Exhaustive Pair Trichotomy -/

/-- Coordinate-swapping linear isometric equivalence `(x, y) ↦ (y, x)` on `PlaneL1`. -/
noncomputable def planeL1Swap : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1 where
  toFun p := planeL1Pt (p 1) (p 0)
  invFun p := planeL1Pt (p 1) (p 0)
  left_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  right_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  map_add' p q := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  norm_map' p := by
    rw [norm_l1Space, norm_l1Space, Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_comm |planeL1Pt (p 1) (p 0) 0| |planeL1Pt (p 1) (p 0) 1|

/-- Definition unfolding for `planeL1Swap`. -/
theorem planeL1Swap_def (p : PlaneL1) : planeL1Swap p = planeL1Pt (p 1) (p 0) := by rfl

/-- First coordinate of `planeL1Swap p`. -/
@[simp] theorem planeL1Swap_zero (p : PlaneL1) : planeL1Swap p 0 = p 1 := by rfl

/-- Second coordinate of `planeL1Swap p`. -/
@[simp] theorem planeL1Swap_one (p : PlaneL1) : planeL1Swap p 1 = p 0 := by rfl

/-- `planeL1Swap` is self-inverse as a linear isometric equivalence. -/
@[simp] theorem planeL1Swap_symm : planeL1Swap.symm = planeL1Swap := by rfl

/-- Applying `planeL1Swap` twice is the identity. -/
@[simp] theorem planeL1Swap_planeL1Swap (p : PlaneL1) : planeL1Swap (planeL1Swap p) = p :=
  planeL1Swap.left_inv p

/-- Horizontal coordinate distance of swapped points equals vertical coordinate distance. -/
theorem deltaX_planeL1Swap (p q : PlaneL1) :
    deltaX (planeL1Swap p) (planeL1Swap q) = deltaY p q := by rfl

/-- Vertical coordinate distance of swapped points equals horizontal coordinate distance. -/
theorem deltaY_planeL1Swap (p q : PlaneL1) :
    deltaY (planeL1Swap p) (planeL1Swap q) = deltaX p q := by rfl

/-- Swapping coordinates exchanges vertical and horizontal pairs. -/
theorem isVerticalPair_planeL1Swap_iff (p q : PlaneL1) :
    IsVerticalPair (planeL1Swap p) (planeL1Swap q) ↔ IsHorizontalPair p q := Iff.rfl

/-- Swapping coordinates exchanges horizontal and vertical pairs. -/
theorem isHorizontalPair_planeL1Swap_iff (p q : PlaneL1) :
    IsHorizontalPair (planeL1Swap p) (planeL1Swap q) ↔ IsVerticalPair p q := Iff.rfl

/-- `planeL1Swap` maps `bisector p q` onto `bisector (planeL1Swap p) (planeL1Swap q)`. -/
theorem image_planeL1Swap_bisector (p q : PlaneL1) :
    planeL1Swap '' bisector p q = bisector (planeL1Swap p) (planeL1Swap q) := by
  ext z; simp only [Set.mem_image, mem_bisector_iff]; constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [← map_sub, planeL1Swap.norm_map] using hw
  · intro hz
    refine ⟨planeL1Swap z, ?_, planeL1Swap_planeL1Swap z⟩
    have h1 : ‖planeL1Swap (p - planeL1Swap z)‖ = ‖planeL1Swap (q - planeL1Swap z)‖ := by
      simpa only [map_sub, planeL1Swap_planeL1Swap] using hz
    simpa only [planeL1Swap.norm_map] using h1

/-- `planeL1Swap` maps `normSphere p δ` onto `normSphere (planeL1Swap p) δ`. -/
theorem image_planeL1Swap_normSphere (p : PlaneL1) (δ : ℝ) :
    planeL1Swap '' normSphere p δ = normSphere (planeL1Swap p) δ := by
  ext z; simp only [Set.mem_image, mem_normSphere_iff]; constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [← map_sub, planeL1Swap.norm_map] using hw
  · intro hz
    refine ⟨planeL1Swap z, ?_, planeL1Swap_planeL1Swap z⟩
    have h1 : ‖planeL1Swap (p - planeL1Swap z)‖ = δ := by
      simpa only [map_sub, planeL1Swap_planeL1Swap] using hz
    simpa only [planeL1Swap.norm_map] using h1

/-- Symmetry of `IsType2Pair`. -/
theorem IsType2Pair.symm {p q : PlaneL1} (h : IsType2Pair p q) : IsType2Pair q p := by
  rcases h with ⟨hx, heq⟩
  exact ⟨deltaX_comm p q ▸ hx, by rw [deltaX_comm q p, deltaY_comm q p, heq]⟩

/-- Symmetry of `IsType3Pair`. -/
theorem IsType3Pair.symm {p q : PlaneL1} (h : IsType3Pair p q) : IsType3Pair q p := by
  rcases h with ⟨hne, h0⟩
  refine ⟨hne.symm, ?_⟩
  rw [deltaX_comm q p, deltaY_comm q p]
  exact h0

/-- `IsType1Pair` and `IsType2Pair` are mutually exclusive. -/
theorem IsType1Pair.not_isType2Pair {p q : PlaneL1} (h : IsType1Pair p q) :
    ¬ IsType2Pair p q := fun h2 ↦ h.2.2 h2.2

/-- `IsType1Pair` and `IsType3Pair` are mutually exclusive. -/
theorem IsType1Pair.not_isType3Pair {p q : PlaneL1} (h : IsType1Pair p q) :
    ¬ IsType3Pair p q := by
  rintro ⟨_, h0 | h0⟩
  · exact h.1.ne' h0
  · exact h.2.1.ne' h0

/-- `IsType2Pair` and `IsType3Pair` are mutually exclusive. -/
theorem IsType2Pair.not_isType3Pair {p q : PlaneL1} (h : IsType2Pair p q) :
    ¬ IsType3Pair p q := by
  rintro ⟨_, h0 | h0⟩
  · exact h.1.ne' h0
  · exact h.1.ne' (h.2.trans h0)

/-- Any two distinct points in `PlaneL1` form a Type 1, Type 2, or Type 3 pair. -/
theorem isType1Pair_or_isType2Pair_or_isType3Pair {p q : PlaneL1} (hne : p ≠ q) :
    IsType1Pair p q ∨ IsType2Pair p q ∨ IsType3Pair p q := by
  by_cases hx0 : deltaX p q = 0
  · exact Or.inr (Or.inr ⟨hne, Or.inl hx0⟩)
  · by_cases hy0 : deltaY p q = 0
    · exact Or.inr (Or.inr ⟨hne, Or.inr hy0⟩)
    · have hx : 0 < deltaX p q := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
      have hy : 0 < deltaY p q := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hy0)
      by_cases hxy : deltaX p q = deltaY p q
      · exact Or.inr (Or.inl ⟨hx, hxy⟩)
      · exact Or.inl ⟨hx, hy, hxy⟩

/-! ### Vertical and Horizontal Type 1 Geometric Decompositions -/

/-- Horizontal bisector coordinate at height `y` for a vertical pair `(p, q)` in `PlaneL1`. -/
noncomputable def vertBisectorX (p q : PlaneL1) (y : ℝ) : ℝ :=
  if p 0 < q 0 then (p 0 + q 0 + |q 1 - y| - |p 1 - y|) / 2
  else if q 0 < p 0 then (p 0 + q 0 + |p 1 - y| - |q 1 - y|) / 2
  else (p 0 + q 0) / 2

/-- Definition unfolding for `vertBisectorX`. -/
theorem vertBisectorX_def (p q : PlaneL1) (y : ℝ) :
    vertBisectorX p q y =
      if p 0 < q 0 then (p 0 + q 0 + |q 1 - y| - |p 1 - y|) / 2
      else if q 0 < p 0 then (p 0 + q 0 + |p 1 - y| - |q 1 - y|) / 2
      else (p 0 + q 0) / 2 := by rfl

/-- Symmetry of `vertBisectorX` in `(p, q)`. -/
theorem vertBisectorX_comm (p q : PlaneL1) (y : ℝ) :
    vertBisectorX p q y = vertBisectorX q p y := by
  rw [vertBisectorX_def, vertBisectorX_def]
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · have hnot : ¬ q 0 < p 0 := not_lt.mpr hlt.le
    simp only [hlt, hnot, ↓reduceIte]; ring
  · simp only [heq, lt_irrefl, ↓reduceIte]
  · have hnot : ¬ p 0 < q 0 := not_lt.mpr hgt.le
    simp only [hgt, hnot, ↓reduceIte]; ring

/-- Formula for `vertBisectorX` when `p 0 < q 0`. -/
theorem vertBisectorX_of_lt {p q : PlaneL1} (h : p 0 < q 0) (y : ℝ) :
    vertBisectorX p q y = (p 0 + q 0 + |q 1 - y| - |p 1 - y|) / 2 := by
  rw [vertBisectorX_def]; simp only [h, ↓reduceIte]

/-- Upper corner point of the middle diagonal segment for a vertical pair `(p, q)`. -/
noncomputable def vertUpperCorner (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt
    (if p 0 < q 0 then (p 0 + q 0 + p 1 - q 1) / 2
     else if q 0 < p 0 then (p 0 + q 0 + q 1 - p 1) / 2
     else (p 0 + q 0) / 2)
    (max (p 1) (q 1))

/-- Lower corner point of the middle diagonal segment for a vertical pair `(p, q)`. -/
noncomputable def vertLowerCorner (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt
    (if p 0 < q 0 then (p 0 + q 0 - p 1 + q 1) / 2
     else if q 0 < p 0 then (p 0 + q 0 - q 1 + p 1) / 2
     else (p 0 + q 0) / 2)
    (min (p 1) (q 1))

/-- Definition unfolding for `vertUpperCorner`. -/
theorem vertUpperCorner_def (p q : PlaneL1) :
    vertUpperCorner p q = planeL1Pt
      (if p 0 < q 0 then (p 0 + q 0 + p 1 - q 1) / 2
       else if q 0 < p 0 then (p 0 + q 0 + q 1 - p 1) / 2
       else (p 0 + q 0) / 2)
      (max (p 1) (q 1)) := by rfl

/-- Definition unfolding for `vertLowerCorner`. -/
theorem vertLowerCorner_def (p q : PlaneL1) :
    vertLowerCorner p q = planeL1Pt
      (if p 0 < q 0 then (p 0 + q 0 - p 1 + q 1) / 2
       else if q 0 < p 0 then (p 0 + q 0 - q 1 + p 1) / 2
       else (p 0 + q 0) / 2)
      (min (p 1) (q 1)) := by rfl

/-- Second coordinate of `vertUpperCorner p q`. -/
@[simp] theorem vertUpperCorner_one (p q : PlaneL1) :
    vertUpperCorner p q 1 = max (p 1) (q 1) := by rfl

/-- Second coordinate of `vertLowerCorner p q`. -/
@[simp] theorem vertLowerCorner_one (p q : PlaneL1) :
    vertLowerCorner p q 1 = min (p 1) (q 1) := by rfl

/-- First coordinate of `vertUpperCorner` when `p 0 < q 0`. -/
theorem vertUpperCorner_zero_of_lt {p q : PlaneL1} (h : p 0 < q 0) :
    vertUpperCorner p q 0 = (p 0 + q 0 + p 1 - q 1) / 2 := by
  rw [vertUpperCorner_def, planeL1Pt_zero]; simp only [h, ↓reduceIte]

/-- First coordinate of `vertLowerCorner` when `p 0 < q 0`. -/
theorem vertLowerCorner_zero_of_lt {p q : PlaneL1} (h : p 0 < q 0) :
    vertLowerCorner p q 0 = (p 0 + q 0 - p 1 + q 1) / 2 := by
  rw [vertLowerCorner_def, planeL1Pt_zero]; simp only [h, ↓reduceIte]

/-- Symmetry of `vertUpperCorner` in `(p, q)`. -/
theorem vertUpperCorner_comm (p q : PlaneL1) :
    vertUpperCorner p q = vertUpperCorner q p := by
  rw [vertUpperCorner_def, vertUpperCorner_def]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, max_comm _ _⟩)
  simp only [planeL1Pt_zero]
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]; ring
  · simp only [heq, lt_irrefl, ↓reduceIte]
  · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]; ring

/-- Symmetry of `vertLowerCorner` in `(p, q)`. -/
theorem vertLowerCorner_comm (p q : PlaneL1) :
    vertLowerCorner p q = vertLowerCorner q p := by
  rw [vertLowerCorner_def, vertLowerCorner_def]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, min_comm _ _⟩)
  simp only [planeL1Pt_zero]
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]; ring
  · simp only [heq, lt_irrefl, ↓reduceIte]
  · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]; ring

/-- `vertUpperCorner p q` and `vertLowerCorner p q` are symmetric about the center of `(p, q)`. -/
theorem vertUpperCorner_add_vertLowerCorner (p q : PlaneL1) :
    vertUpperCorner p q + vertLowerCorner p q = p + q := by
  rw [vertUpperCorner_def, vertLowerCorner_def]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [PiLp.add_apply, planeL1Pt_zero]
    split_ifs <;> ring
  · simp only [PiLp.add_apply, planeL1Pt_one]
    exact max_add_min (p 1) (q 1)

private lemma vertBisectorX_eq_upper_of_ge (p q : PlaneL1) {y : ℝ}
    (hy : max (p 1) (q 1) ≤ y) : vertBisectorX p q y = vertUpperCorner p q 0 := by
  have hp : p 1 ≤ y := (le_max_left _ _).trans hy
  have hq : q 1 ≤ y := (le_max_right _ _).trans hy
  rw [vertBisectorX_def, vertUpperCorner_def, planeL1Pt_zero,
    abs_of_nonpos (sub_nonpos.mpr hq), abs_of_nonpos (sub_nonpos.mpr hp)]
  split_ifs <;> ring

private lemma vertBisectorX_eq_lower_of_le (p q : PlaneL1) {y : ℝ}
    (hy : y ≤ min (p 1) (q 1)) : vertBisectorX p q y = vertLowerCorner p q 0 := by
  have hp : y ≤ p 1 := hy.trans (min_le_left _ _)
  have hq : y ≤ q 1 := hy.trans (min_le_right _ _)
  rw [vertBisectorX_def, vertLowerCorner_def, planeL1Pt_zero,
    abs_of_nonneg (sub_nonneg.mpr hq), abs_of_nonneg (sub_nonneg.mpr hp)]
  split_ifs <;> ring

private lemma vertBisectorX_bounds_of_lt {p q : PlaneL1} (h : p 0 < q 0)
    (hv : IsVerticalPair p q) (y : ℝ) :
    p 0 < vertBisectorX p q y ∧ vertBisectorX p q y < q 0 := by
  rw [isVerticalPair_iff, abs_of_neg (sub_neg.mpr h), neg_sub] at hv
  have habs : |(|q 1 - y| - |p 1 - y|)| ≤ |p 1 - q 1| := by
    rw [abs_sub_comm (p 1) (q 1)]
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (q 1 - y) (p 1 - y)
  have hle := abs_le.mp habs
  rw [vertBisectorX_of_lt h]
  constructor <;> linarith

/-- Strict horizontal confinement of `vertBisectorX` for any vertical pair. -/
theorem min_lt_vertBisectorX_and_lt_max {p q : PlaneL1} (hv : IsVerticalPair p q) (y : ℝ) :
    min (p 0) (q 0) < vertBisectorX p q y ∧ vertBisectorX p q y < max (p 0) (q 0) := by
  have hne : p 0 ≠ q 0 := fun heq ↦ by
    rw [isVerticalPair_iff, heq, sub_self, abs_zero] at hv
    exact absurd hv (not_lt_of_ge (abs_nonneg _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact vertBisectorX_bounds_of_lt hlt hv y
  · rw [min_eq_right hgt.le, max_eq_left hgt.le, vertBisectorX_comm]
    exact vertBisectorX_bounds_of_lt hgt hv.symm y

private lemma norm_sub_cmp_vertBisectorX_of_lt {p q : PlaneL1} (h : p 0 < q 0)
    (hv : IsVerticalPair p q) (z : PlaneL1) :
    (‖p - z‖ < ‖q - z‖ ↔ z 0 < vertBisectorX p q (z 1)) ∧
      (‖p - z‖ = ‖q - z‖ ↔ z 0 = vertBisectorX p q (z 1)) ∧
      (‖q - z‖ < ‖p - z‖ ↔ vertBisectorX p q (z 1) < z 0) := by
  have ⟨hxL, hxR⟩ := vertBisectorX_bounds_of_lt h hv (z 1)
  rw [isVerticalPair_iff, abs_of_neg (sub_neg.mpr h), neg_sub] at hv
  have habs : |(|p 1 - z 1| - |q 1 - z 1|)| ≤ |p 1 - q 1| := by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (p 1 - z 1) (q 1 - z 1)
  have hle := abs_le.mp habs
  rw [norm_sub_planeL1, norm_sub_planeL1]
  rcases lt_trichotomy (z 0) (p 0) with hzL | hzEq | hzM
  · rw [abs_of_pos (sub_pos.mpr hzL), abs_of_pos (sub_pos.mpr (hzL.trans h))]
    have hlt_norm : p 0 - z 0 + |p 1 - z 1| < q 0 - z 0 + |q 1 - z 1| := by linarith
    have hlt_x : z 0 < vertBisectorX p q (z 1) := hzL.trans hxL
    exact ⟨⟨fun _ ↦ hlt_x, fun _ ↦ hlt_norm⟩,
      ⟨fun heq ↦ absurd heq hlt_norm.ne, fun heq ↦ absurd heq hlt_x.ne⟩,
      ⟨fun hgt ↦ absurd hgt (not_lt.mpr hlt_norm.le),
       fun hgt ↦ absurd hgt (not_lt.mpr hlt_x.le)⟩⟩
  · rw [hzEq, sub_self, abs_zero, zero_add, abs_of_pos (sub_pos.mpr h)]
    have hlt_norm : |p 1 - z 1| < q 0 - p 0 + |q 1 - z 1| := by linarith
    exact ⟨⟨fun _ ↦ hxL, fun _ ↦ hlt_norm⟩,
      ⟨fun heq ↦ absurd heq hlt_norm.ne, fun heq ↦ absurd heq hxL.ne⟩,
      ⟨fun hgt ↦ absurd hgt (not_lt.mpr hlt_norm.le),
       fun hgt ↦ absurd hgt (not_lt.mpr hxL.le)⟩⟩
  · rcases le_or_gt (z 0) (q 0) with hzR | hzR
    · rw [abs_of_neg (sub_neg.mpr hzM), neg_sub, abs_of_nonneg (sub_nonneg.mpr hzR),
        vertBisectorX_of_lt h]
      refine ⟨⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩,
        ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩,
        ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩⟩
    · rw [abs_of_neg (sub_neg.mpr hzM), neg_sub, abs_of_neg (sub_neg.mpr hzR), neg_sub]
      have hgt_norm' : z 0 - q 0 + |q 1 - z 1| < z 0 - p 0 + |p 1 - z 1| := by linarith
      have hgt_x : vertBisectorX p q (z 1) < z 0 := hxR.trans hzR
      exact ⟨⟨fun h1 ↦ absurd h1 (not_lt.mpr hgt_norm'.le),
        fun h1 ↦ absurd h1 (not_lt.mpr hgt_x.le)⟩,
        ⟨fun heq ↦ absurd heq.symm hgt_norm'.ne, fun heq ↦ absurd heq.symm hgt_x.ne⟩,
        ⟨fun _ ↦ hgt_x, fun _ ↦ hgt_norm'⟩⟩

/-- For any vertical pair `(p, q)`, a point `z` lies on `bisector p q` iff `z 0 = vertBisectorX`. -/
theorem mem_bisector_iff_vertBisectorX {p q : PlaneL1} (hv : IsVerticalPair p q) (z : PlaneL1) :
    z ∈ bisector p q ↔ z 0 = vertBisectorX p q (z 1) := by
  have hne : p 0 ≠ q 0 := fun heq ↦ by
    rw [isVerticalPair_iff, heq, sub_self, abs_zero] at hv
    exact absurd hv (not_lt_of_ge (abs_nonneg _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (norm_sub_cmp_vertBisectorX_of_lt hlt hv z).2.1
  · rw [bisector_comm, vertBisectorX_comm]
    exact (norm_sub_cmp_vertBisectorX_of_lt hgt hv.symm z).2.1

/-- Strict horizontal strip confinement of `bisector p q` for any vertical pair `(p, q)`. -/
theorem min_lt_zero_and_zero_lt_max_of_mem_bisector_vert {p q z : PlaneL1}
    (hv : IsVerticalPair p q) (hz : z ∈ bisector p q) :
    min (p 0) (q 0) < z 0 ∧ z 0 < max (p 0) (q 0) := by
  rw [(mem_bisector_iff_vertBisectorX hv z).mp hz]
  exact min_lt_vertBisectorX_and_lt_max hv (z 1)

/-- Dominance-zone separation on the left for a vertical pair with `p 0 < q 0`: points to the left
of the bisector are strictly closer to `p` than to `q`. -/
theorem dominanceZone_vert_left_iff {C : Type*} (f : C → PlaneL1) {c₁ c₂ : C}
    (hlt : f c₁ 0 < f c₂ 0) (hv : IsVerticalPair (f c₁) (f c₂)) (z : PlaneL1) :
    z ∈ dominanceZone f c₁ c₂ ↔ z 0 < vertBisectorX (f c₁) (f c₂) (z 1) :=
  (norm_sub_cmp_vertBisectorX_of_lt hlt hv z).1

/-- Dominance-zone separation on the right for a vertical pair with `p 0 < q 0`: points to the right
of the bisector are strictly closer to `q` than to `p`. -/
theorem dominanceZone_vert_right_iff {C : Type*} (f : C → PlaneL1) {c₁ c₂ : C}
    (hlt : f c₁ 0 < f c₂ 0) (hv : IsVerticalPair (f c₁) (f c₂)) (z : PlaneL1) :
    z ∈ dominanceZone f c₂ c₁ ↔ vertBisectorX (f c₁) (f c₂) (z 1) < z 0 :=
  (norm_sub_cmp_vertBisectorX_of_lt hlt hv z).2.2

/-- `vertUpperCorner p q` is at $\ell_1$-distance `(deltaX p q + deltaY p q) / 2` from `p`. -/
theorem norm_sub_vertUpperCorner_left {p q : PlaneL1} (hv : IsVerticalPair p q) :
    ‖p - vertUpperCorner p q‖ = (deltaX p q + deltaY p q) / 2 := by
  have hmem : vertUpperCorner p q ∈ bisector p q := by
    rw [mem_bisector_iff_vertBisectorX hv, vertUpperCorner_one,
      vertBisectorX_eq_upper_of_ge p q le_rfl]
  have ⟨hL, hR⟩ := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv hmem
  have hne : p 0 ≠ q 0 := fun heq ↦ by
    rw [isVerticalPair_iff, heq, sub_self, abs_zero] at hv
    exact absurd hv (not_lt_of_ge (abs_nonneg _))
  rw [norm_sub_planeL1, vertUpperCorner_one, deltaX_apply, deltaY_apply,
    abs_of_nonpos (sub_nonpos.mpr (le_max_left (p 1) (q 1))), neg_sub]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le] at hL
    rw [abs_of_neg (sub_neg.mpr hL), neg_sub, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      vertUpperCorner_zero_of_lt hlt]
    rcases le_total (p 1) (q 1) with hy | hy
    · rw [max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy)]; ring
    · rw [max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy)]; ring
  · rw [max_eq_left hgt.le] at hR
    rw [abs_of_pos (sub_pos.mpr hR), abs_of_pos (sub_pos.mpr hgt), vertUpperCorner_comm,
      vertUpperCorner_zero_of_lt hgt]
    rcases le_total (p 1) (q 1) with hy | hy
    · rw [max_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hy)]; ring
    · rw [max_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy)]; ring

/-- `vertUpperCorner p q` is at $\ell_1$-distance `(deltaX p q + deltaY p q) / 2` from `q`. -/
theorem norm_sub_vertUpperCorner_right {p q : PlaneL1} (hv : IsVerticalPair p q) :
    ‖q - vertUpperCorner p q‖ = (deltaX p q + deltaY p q) / 2 := by
  rw [vertUpperCorner_comm, deltaX_comm, deltaY_comm]
  exact norm_sub_vertUpperCorner_left hv.symm

/-- `vertLowerCorner p q` is at $\ell_1$-distance `(deltaX p q + deltaY p q) / 2` from `p`. -/
theorem norm_sub_vertLowerCorner_left {p q : PlaneL1} (hv : IsVerticalPair p q) :
    ‖p - vertLowerCorner p q‖ = (deltaX p q + deltaY p q) / 2 := by
  have hsub : p - vertLowerCorner p q = vertUpperCorner p q - q := by
    rw [eq_sub_of_add_eq (vertUpperCorner_add_vertLowerCorner p q)]; abel
  rw [hsub, norm_sub_rev, norm_sub_vertUpperCorner_right hv]

/-- `vertLowerCorner p q` is at $\ell_1$-distance `(deltaX p q + deltaY p q) / 2` from `q`. -/
theorem norm_sub_vertLowerCorner_right {p q : PlaneL1} (hv : IsVerticalPair p q) :
    ‖q - vertLowerCorner p q‖ = (deltaX p q + deltaY p q) / 2 := by
  rw [vertLowerCorner_comm, deltaX_comm, deltaY_comm]
  exact norm_sub_vertLowerCorner_left hv.symm

private lemma mem_segment_vertCorner_iff {p q : PlaneL1} (hv : IsVerticalPair p q)
    (z : PlaneL1) :
    z ∈ segment ℝ (vertUpperCorner p q) (vertLowerCorner p q) ↔
      z 0 = vertBisectorX p q (z 1) ∧
        min (p 1) (q 1) ≤ z 1 ∧ z 1 ≤ max (p 1) (q 1) := by
  have hne : p 0 ≠ q 0 := fun heq ↦ by
    rw [isVerticalPair_iff, heq, sub_self, abs_zero] at hv
    exact absurd hv (not_lt_of_ge (abs_nonneg _))
  constructor
  · rw [segment_eq_image]
    rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hy1 : ((1 - θ) • vertUpperCorner p q + θ • vertLowerCorner p q) 1 =
        (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertUpperCorner_one,
        vertLowerCorner_one]
    have hmin_le : min (p 1) (q 1) ≤ (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
      nlinarith [min_le_max (a := p 1) (b := q 1)]
    have hle_max : (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) ≤ max (p 1) (q 1) := by
      nlinarith [min_le_max (a := p 1) (b := q 1)]
    refine ⟨?_, hy1 ▸ hmin_le, hy1 ▸ hle_max⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [vertUpperCorner_zero_of_lt hlt, vertLowerCorner_zero_of_lt hlt, vertBisectorX_of_lt hlt]
      rcases le_total (p 1) (q 1) with hpq | hpq
      · have hyL : p 1 ≤ (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
          simpa only [min_eq_left hpq] using hmin_le
        have hyR : (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) ≤ q 1 := by
          simpa only [max_eq_right hpq] using hle_max
        rw [abs_of_nonneg (sub_nonneg.mpr hyR), abs_of_nonpos (sub_nonpos.mpr hyL),
          max_eq_right hpq, min_eq_left hpq]; ring
      · have hyL : q 1 ≤ (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
          simpa only [min_eq_right hpq] using hmin_le
        have hyR : (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) ≤ p 1 := by
          simpa only [max_eq_left hpq] using hle_max
        rw [abs_of_nonpos (sub_nonpos.mpr hyL), abs_of_nonneg (sub_nonneg.mpr hyR),
          max_eq_left hpq, min_eq_right hpq]; ring
    · rw [vertUpperCorner_comm, vertLowerCorner_comm, vertBisectorX_comm,
        vertUpperCorner_zero_of_lt hgt, vertLowerCorner_zero_of_lt hgt, vertBisectorX_of_lt hgt]
      rcases le_total (p 1) (q 1) with hpq | hpq
      · have hyL : p 1 ≤ (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
          simpa only [min_eq_left hpq] using hmin_le
        have hyR : (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) ≤ q 1 := by
          simpa only [max_eq_right hpq] using hle_max
        rw [abs_of_nonpos (sub_nonpos.mpr hyL), abs_of_nonneg (sub_nonneg.mpr hyR),
          max_eq_right hpq, min_eq_left hpq]; ring
      · have hyL : q 1 ≤ (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) := by
          simpa only [min_eq_right hpq] using hmin_le
        have hyR : (1 - θ) * max (p 1) (q 1) + θ * min (p 1) (q 1) ≤ p 1 := by
          simpa only [max_eq_left hpq] using hle_max
        rw [abs_of_nonneg (sub_nonneg.mpr hyR), abs_of_nonpos (sub_nonpos.mpr hyL),
          max_eq_left hpq, min_eq_right hpq]; ring
  · rintro ⟨hz0, hymin, hymax⟩
    rcases eq_or_lt_of_le (min_le_max (a := p 1) (b := q 1)) with hyeq | hylt
    · have hz1 : z 1 = max (p 1) (q 1) := le_antisymm hymax (hyeq ▸ hymin)
      have hzu : z = vertUpperCorner p q := PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by rw [hz0, hz1, vertBisectorX_eq_upper_of_ge p q le_rfl], hz1⟩)
      rw [hzu]; exact left_mem_segment ℝ _ _
    · rw [segment_eq_image]
      let θ : ℝ := (max (p 1) (q 1) - z 1) / (max (p 1) (q 1) - min (p 1) (q 1))
      have hden : 0 < max (p 1) (q 1) - min (p 1) (q 1) := sub_pos.mpr hylt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hymax) hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      refine ⟨θ, ⟨hθ0, hθ1⟩, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hz0]
        have hmul : θ * (max (p 1) (q 1) - min (p 1) (q 1)) = max (p 1) (q 1) - z 1 :=
          div_mul_cancel₀ _ hden.ne'
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [vertUpperCorner_zero_of_lt hlt, vertLowerCorner_zero_of_lt hlt,
            vertBisectorX_of_lt hlt]
          rcases le_total (p 1) (q 1) with hpq | hpq
          · rw [max_eq_right hpq] at hmul hymax; rw [min_eq_left hpq] at hmul hymin
            rw [abs_of_nonneg (sub_nonneg.mpr hymax), abs_of_nonpos (sub_nonpos.mpr hymin)]
            linarith
          · rw [max_eq_left hpq] at hmul hymax; rw [min_eq_right hpq] at hmul hymin
            rw [abs_of_nonpos (sub_nonpos.mpr hymin), abs_of_nonneg (sub_nonneg.mpr hymax)]
            linarith
        · rw [vertUpperCorner_comm, vertLowerCorner_comm, vertBisectorX_comm,
            vertUpperCorner_zero_of_lt hgt, vertLowerCorner_zero_of_lt hgt,
            vertBisectorX_of_lt hgt]
          rcases le_total (p 1) (q 1) with hpq | hpq
          · rw [max_eq_right hpq] at hmul hymax; rw [min_eq_left hpq] at hmul hymin
            rw [abs_of_nonpos (sub_nonpos.mpr hymin), abs_of_nonneg (sub_nonneg.mpr hymax)]
            linarith
          · rw [max_eq_left hpq] at hmul hymax; rw [min_eq_right hpq] at hmul hymin
            rw [abs_of_nonneg (sub_nonneg.mpr hymax), abs_of_nonpos (sub_nonpos.mpr hymin)]
            linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vertUpperCorner_one,
          vertLowerCorner_one]
        have hmul : θ * (max (p 1) (q 1) - min (p 1) (q 1)) = max (p 1) (q 1) - z 1 :=
          div_mul_cancel₀ _ hden.ne'
        linarith

/-- For a vertical pair `(p, q)`, the segment between `vertUpperCorner p q` and
`vertLowerCorner p q` equals the intersection of the $\ell_1$ spheres of radius
`(deltaX p q + deltaY p q) / 2` centered at `p` and `q`. -/
theorem segment_vertCorner_eq_normSphere_inter {p q : PlaneL1} (hv : IsVerticalPair p q) :
    segment ℝ (vertUpperCorner p q) (vertLowerCorner p q) =
      normSphere p ((deltaX p q + deltaY p q) / 2) ∩
        normSphere q ((deltaX p q + deltaY p q) / 2) := by
  ext z
  rw [mem_segment_vertCorner_iff hv, Set.mem_inter_iff, mem_normSphere_iff, mem_normSphere_iff]
  constructor
  · rintro ⟨hz0, hymin, hymax⟩
    have hbis : ‖p - z‖ = ‖q - z‖ := (mem_bisector_iff_vertBisectorX hv z).mpr hz0
    have ⟨hxL, hxR⟩ := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv hbis
    have hsum : ‖p - z‖ + ‖q - z‖ = deltaX p q + deltaY p q := by
      rw [norm_sub_planeL1, norm_sub_planeL1, deltaX_apply, deltaY_apply]
      have hx_sum : |p 0 - z 0| + |q 0 - z 0| = |p 0 - q 0| := by
        rcases le_total (p 0) (q 0) with hx | hx
        · rw [min_eq_left hx] at hxL; rw [max_eq_right hx] at hxR
          rw [abs_of_neg (sub_neg.mpr hxL), abs_of_pos (sub_pos.mpr hxR),
            abs_of_nonpos (sub_nonpos.mpr hx)]; ring
        · rw [min_eq_right hx] at hxL; rw [max_eq_left hx] at hxR
          rw [abs_of_pos (sub_pos.mpr hxR), abs_of_neg (sub_neg.mpr hxL),
            abs_of_nonneg (sub_nonneg.mpr hx)]; ring
      have hy_sum : |p 1 - z 1| + |q 1 - z 1| = |p 1 - q 1| := by
        rcases le_total (p 1) (q 1) with hy | hy
        · rw [min_eq_left hy] at hymin; rw [max_eq_right hy] at hymax
          rw [abs_of_nonpos (sub_nonpos.mpr hymin), abs_of_nonneg (sub_nonneg.mpr hymax),
            abs_of_nonpos (sub_nonpos.mpr hy)]; ring
        · rw [min_eq_right hy] at hymin; rw [max_eq_left hy] at hymax
          rw [abs_of_nonneg (sub_nonneg.mpr hymax), abs_of_nonpos (sub_nonpos.mpr hymin),
            abs_of_nonneg (sub_nonneg.mpr hy)]; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hp, hq⟩
    have hbis : z ∈ bisector p q := hp.trans hq.symm
    refine ⟨(mem_bisector_iff_vertBisectorX hv z).mp hbis, ?_⟩
    have hsum : (|p 0 - z 0| + |q 0 - z 0|) + (|p 1 - z 1| + |q 1 - z 1|) =
        |p 0 - q 0| + |p 1 - q 1| := by
      have h1 := hp; have h2 := hq
      rw [norm_sub_planeL1, deltaX_apply, deltaY_apply] at h1 h2; linarith
    have hx_tri : |p 0 - q 0| ≤ |p 0 - z 0| + |q 0 - z 0| := by
      rw [abs_sub_comm (q 0) (z 0)]; exact abs_sub_le (p 0) (z 0) (q 0)
    have hy_le : |p 1 - z 1| + |q 1 - z 1| ≤ |p 1 - q 1| := by linarith
    constructor
    · by_contra hlt; push Not at hlt
      have hp1 : z 1 < p 1 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hq1 : z 1 < q 1 := lt_of_lt_of_le hlt (min_le_right _ _)
      rw [abs_of_pos (sub_pos.mpr hp1), abs_of_pos (sub_pos.mpr hq1)] at hy_le
      rcases le_total (p 1) (q 1) with hy | hy
      · rw [min_eq_left hy] at hlt; rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hy_le; linarith
      · rw [min_eq_right hy] at hlt; rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hy_le; linarith
    · by_contra hgt; push Not at hgt
      have hp1 : p 1 < z 1 := (le_max_left _ _).trans_lt hgt
      have hq1 : q 1 < z 1 := (le_max_right _ _).trans_lt hgt
      rw [abs_of_neg (sub_neg.mpr hp1), abs_of_neg (sub_neg.mpr hq1)] at hy_le
      rcases le_total (p 1) (q 1) with hy | hy
      · rw [max_eq_right hy] at hgt; rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hy_le; linarith
      · rw [max_eq_left hy] at hgt; rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hy_le; linarith

/-- Upper vertical half-line of the bisector of a vertical pair `(p, q)`. -/
def vertUpperRay (p q : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | z 0 = vertUpperCorner p q 0 ∧ vertUpperCorner p q 1 ≤ z 1 }

/-- Lower vertical half-line of the bisector of a vertical pair `(p, q)`. -/
def vertLowerRay (p q : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | z 0 = vertLowerCorner p q 0 ∧ z 1 ≤ vertLowerCorner p q 1 }

/-- Definition unfolding for `vertUpperRay`. -/
theorem vertUpperRay_def (p q : PlaneL1) :
    vertUpperRay p q =
      { z : PlaneL1 | z 0 = vertUpperCorner p q 0 ∧ vertUpperCorner p q 1 ≤ z 1 } := by rfl

/-- Definition unfolding for `vertLowerRay`. -/
theorem vertLowerRay_def (p q : PlaneL1) :
    vertLowerRay p q =
      { z : PlaneL1 | z 0 = vertLowerCorner p q 0 ∧ z 1 ≤ vertLowerCorner p q 1 } := by rfl

/-- Membership characterization for `vertUpperRay p q`. -/
@[simp] theorem mem_vertUpperRay_iff (p q z : PlaneL1) :
    z ∈ vertUpperRay p q ↔ z 0 = vertUpperCorner p q 0 ∧ max (p 1) (q 1) ≤ z 1 := by rfl

/-- Membership characterization for `vertLowerRay p q`. -/
@[simp] theorem mem_vertLowerRay_iff (p q z : PlaneL1) :
    z ∈ vertLowerRay p q ↔ z 0 = vertLowerCorner p q 0 ∧ z 1 ≤ min (p 1) (q 1) := by rfl

/-- For any vertical pair `(p, q)`, `bisector p q` decomposes into the upper vertical half-line,
the middle diagonal segment, and the lower vertical half-line. -/
theorem bisector_eq_vertRays_union_segment {p q : PlaneL1} (hv : IsVerticalPair p q) :
    bisector p q =
      vertUpperRay p q ∪ segment ℝ (vertUpperCorner p q) (vertLowerCorner p q) ∪
        vertLowerRay p q := by
  ext z
  rw [mem_bisector_iff_vertBisectorX hv, Set.mem_union, Set.mem_union, mem_vertUpperRay_iff,
    mem_segment_vertCorner_iff hv, mem_vertLowerRay_iff]
  constructor
  · intro hz0
    rcases le_total (max (p 1) (q 1)) (z 1) with hup | hmid
    · exact Or.inl (Or.inl ⟨hz0.trans (vertBisectorX_eq_upper_of_ge p q hup), hup⟩)
    · rcases le_total (z 1) (min (p 1) (q 1)) with hlow | hmid'
      · exact Or.inr ⟨hz0.trans (vertBisectorX_eq_lower_of_le p q hlow), hlow⟩
      · exact Or.inl (Or.inr ⟨hz0, hmid', hmid⟩)
  · rintro ((⟨hz0, hup⟩ | ⟨hz0, _, _⟩) | ⟨hz0, hlow⟩)
    · exact hz0.trans (vertBisectorX_eq_upper_of_ge p q hup).symm
    · exact hz0
    · exact hz0.trans (vertBisectorX_eq_lower_of_le p q hlow).symm

/-- Left corner point of the middle diagonal segment for a horizontal pair `(p, q)`. -/
noncomputable def horizLeftCorner (p q : PlaneL1) : PlaneL1 :=
  planeL1Swap (vertLowerCorner (planeL1Swap p) (planeL1Swap q))

/-- Right corner point of the middle diagonal segment for a horizontal pair `(p, q)`. -/
noncomputable def horizRightCorner (p q : PlaneL1) : PlaneL1 :=
  planeL1Swap (vertUpperCorner (planeL1Swap p) (planeL1Swap q))

/-- Definition unfolding for `horizLeftCorner`. -/
theorem horizLeftCorner_def (p q : PlaneL1) :
    horizLeftCorner p q =
      planeL1Swap (vertLowerCorner (planeL1Swap p) (planeL1Swap q)) := by rfl

/-- Definition unfolding for `horizRightCorner`. -/
theorem horizRightCorner_def (p q : PlaneL1) :
    horizRightCorner p q =
      planeL1Swap (vertUpperCorner (planeL1Swap p) (planeL1Swap q)) := by rfl

/-- First coordinate of `horizLeftCorner p q`. -/
@[simp] theorem horizLeftCorner_zero (p q : PlaneL1) :
    horizLeftCorner p q 0 = min (p 0) (q 0) := by rfl

/-- First coordinate of `horizRightCorner p q`. -/
@[simp] theorem horizRightCorner_zero (p q : PlaneL1) :
    horizRightCorner p q 0 = max (p 0) (q 0) := by rfl

/-- Symmetry of `horizLeftCorner` in `(p, q)`. -/
theorem horizLeftCorner_comm (p q : PlaneL1) :
    horizLeftCorner p q = horizLeftCorner q p := by
  rw [horizLeftCorner_def, horizLeftCorner_def, vertLowerCorner_comm]

/-- Symmetry of `horizRightCorner` in `(p, q)`. -/
theorem horizRightCorner_comm (p q : PlaneL1) :
    horizRightCorner p q = horizRightCorner q p := by
  rw [horizRightCorner_def, horizRightCorner_def, vertUpperCorner_comm]

/-- `horizLeftCorner p q` and `horizRightCorner p q` are symmetric about the center of `(p, q)`. -/
theorem horizLeftCorner_add_horizRightCorner (p q : PlaneL1) :
    horizLeftCorner p q + horizRightCorner p q = p + q := by
  rw [horizLeftCorner_def, horizRightCorner_def, ← map_add, add_comm (vertLowerCorner _ _),
    vertUpperCorner_add_vertLowerCorner, map_add, planeL1Swap_planeL1Swap,
    planeL1Swap_planeL1Swap]

/-- Left horizontal half-line of the bisector of a horizontal pair `(p, q)`. -/
def horizLeftRay (p q : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | z 0 ≤ horizLeftCorner p q 0 ∧ z 1 = horizLeftCorner p q 1 }

/-- Right horizontal half-line of the bisector of a horizontal pair `(p, q)`. -/
def horizRightRay (p q : PlaneL1) : Set PlaneL1 :=
  { z : PlaneL1 | horizRightCorner p q 0 ≤ z 0 ∧ z 1 = horizRightCorner p q 1 }

/-- Definition unfolding for `horizLeftRay`. -/
theorem horizLeftRay_def (p q : PlaneL1) :
    horizLeftRay p q =
      { z : PlaneL1 | z 0 ≤ horizLeftCorner p q 0 ∧ z 1 = horizLeftCorner p q 1 } := by rfl

/-- Definition unfolding for `horizRightRay`. -/
theorem horizRightRay_def (p q : PlaneL1) :
    horizRightRay p q =
      { z : PlaneL1 | horizRightCorner p q 0 ≤ z 0 ∧ z 1 = horizRightCorner p q 1 } := by rfl

/-- Membership characterization for `horizLeftRay p q`. -/
@[simp] theorem mem_horizLeftRay_iff (p q z : PlaneL1) :
    z ∈ horizLeftRay p q ↔ z 0 ≤ min (p 0) (q 0) ∧ z 1 = horizLeftCorner p q 1 := by rfl

/-- Membership characterization for `horizRightRay p q`. -/
@[simp] theorem mem_horizRightRay_iff (p q z : PlaneL1) :
    z ∈ horizRightRay p q ↔ max (p 0) (q 0) ≤ z 0 ∧ z 1 = horizRightCorner p q 1 := by rfl

private lemma image_linearIsometryEquiv_segment (L : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1) (a b : PlaneL1) :
    L '' segment ℝ a b = segment ℝ (L a) (L b) := by
  rw [segment_eq_image, segment_eq_image, Set.image_image]
  refine Set.image_congr fun θ _ ↦ ?_
  simp only [map_add, map_smul]

/-- `planeL1Swap` maps the segment `[a, b]` onto `[planeL1Swap a, planeL1Swap b]`. -/
theorem image_planeL1Swap_segment (a b : PlaneL1) :
    planeL1Swap '' segment ℝ a b = segment ℝ (planeL1Swap a) (planeL1Swap b) :=
  image_linearIsometryEquiv_segment planeL1Swap a b

private lemma image_planeL1Swap_vertLowerRay (p q : PlaneL1) :
    planeL1Swap '' vertLowerRay (planeL1Swap p) (planeL1Swap q) = horizLeftRay p q := by
  ext z; simp only [Set.mem_image, mem_vertLowerRay_iff, mem_horizLeftRay_iff, planeL1Swap_one]
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨planeL1Swap z, ?_, planeL1Swap_planeL1Swap z⟩⟩
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    exact ⟨hw1, by rw [horizLeftCorner_def, planeL1Swap_one, planeL1Swap_one, hw0]⟩
  · refine ⟨?_, h0⟩
    rw [horizLeftCorner_def, planeL1Swap_one] at h1
    exact h1

private lemma image_planeL1Swap_vertUpperRay (p q : PlaneL1) :
    planeL1Swap '' vertUpperRay (planeL1Swap p) (planeL1Swap q) = horizRightRay p q := by
  ext z; simp only [Set.mem_image, mem_vertUpperRay_iff, mem_horizRightRay_iff, planeL1Swap_one]
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨planeL1Swap z, ?_, planeL1Swap_planeL1Swap z⟩⟩
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    exact ⟨hw1, by rw [horizRightCorner_def, planeL1Swap_one, planeL1Swap_one, hw0]⟩
  · refine ⟨?_, h0⟩
    rw [horizRightCorner_def, planeL1Swap_one] at h1
    exact h1

/-- For a horizontal pair `(p, q)`, the segment between `horizLeftCorner p q` and
`horizRightCorner p q` equals the intersection of the $\ell_1$ spheres of radius
`(deltaX p q + deltaY p q) / 2` centered at `p` and `q`. -/
theorem segment_horizCorner_eq_normSphere_inter {p q : PlaneL1} (hh : IsHorizontalPair p q) :
    segment ℝ (horizLeftCorner p q) (horizRightCorner p q) =
      normSphere p ((deltaX p q + deltaY p q) / 2) ∩
        normSphere q ((deltaX p q + deltaY p q) / 2) := by
  have hv : IsVerticalPair (planeL1Swap p) (planeL1Swap q) := hh
  have hseg := congrArg (fun s ↦ planeL1Swap '' s) (segment_vertCorner_eq_normSphere_inter hv)
  rw [segment_symm ℝ (vertUpperCorner _ _) (vertLowerCorner _ _),
    image_planeL1Swap_segment, ← horizLeftCorner_def, ← horizRightCorner_def] at hseg
  rw [Set.image_inter planeL1Swap.injective, image_planeL1Swap_normSphere,
    image_planeL1Swap_normSphere, planeL1Swap_planeL1Swap, planeL1Swap_planeL1Swap,
    deltaX_planeL1Swap, deltaY_planeL1Swap, add_comm (deltaY p q) (deltaX p q)] at hseg
  exact hseg

/-- For any horizontal pair `(p, q)`, `bisector p q` decomposes into the left horizontal half-line,
the middle diagonal segment, and the right horizontal half-line. -/
theorem bisector_eq_horizRays_union_segment {p q : PlaneL1} (hh : IsHorizontalPair p q) :
    bisector p q =
      horizLeftRay p q ∪ segment ℝ (horizLeftCorner p q) (horizRightCorner p q) ∪
        horizRightRay p q := by
  have hv : IsVerticalPair (planeL1Swap p) (planeL1Swap q) := hh
  have hbis := congrArg (fun s ↦ planeL1Swap '' s) (bisector_eq_vertRays_union_segment hv)
  rw [← image_planeL1Swap_bisector, Set.image_image] at hbis
  simp only [planeL1Swap_planeL1Swap, Set.image_id'] at hbis
  rw [Set.image_union, Set.image_union, image_planeL1Swap_vertUpperRay,
    image_planeL1Swap_vertLowerRay, segment_symm ℝ (vertUpperCorner _ _) (vertLowerCorner _ _),
    image_planeL1Swap_segment, ← horizLeftCorner_def, ← horizRightCorner_def] at hbis
  calc bisector p q
      = horizRightRay p q ∪ segment ℝ (horizLeftCorner p q) (horizRightCorner p q) ∪
          horizLeftRay p q := hbis
    _ = horizLeftRay p q ∪ segment ℝ (horizLeftCorner p q) (horizRightCorner p q) ∪
          horizRightRay p q := by
        ext z; simp only [Set.mem_union]; tauto

/-- Strict vertical strip confinement of `bisector p q` for any horizontal pair `(p, q)`. -/
theorem min_lt_one_and_one_lt_max_of_mem_bisector_horiz {p q z : PlaneL1}
    (hh : IsHorizontalPair p q) (hz : z ∈ bisector p q) :
    min (p 1) (q 1) < z 1 ∧ z 1 < max (p 1) (q 1) := by
  have hv : IsVerticalPair (planeL1Swap p) (planeL1Swap q) := hh
  have hmem : planeL1Swap z ∈ bisector (planeL1Swap p) (planeL1Swap q) := by
    rw [← image_planeL1Swap_bisector]; exact ⟨z, hz, rfl⟩
  simpa only [planeL1Swap_zero] using min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv hmem

/-! ### Type 2 and Type 3 Geometric Decompositions -/

/-- Left off-diagonal vertex of the bounding square of a Type 2 pair `(p, q)`. -/
noncomputable def type2CornerA (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt (min (p 0) (q 0))
    (if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then max (p 1) (q 1) else min (p 1) (q 1))

/-- Right off-diagonal vertex of the bounding square of a Type 2 pair `(p, q)`. -/
noncomputable def type2CornerB (p q : PlaneL1) : PlaneL1 :=
  planeL1Pt (max (p 0) (q 0))
    (if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then min (p 1) (q 1) else max (p 1) (q 1))

/-- Definition unfolding for `type2CornerA`. -/
theorem type2CornerA_def (p q : PlaneL1) :
    type2CornerA p q = planeL1Pt (min (p 0) (q 0))
      (if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then max (p 1) (q 1) else min (p 1) (q 1)) := by rfl

/-- Definition unfolding for `type2CornerB`. -/
theorem type2CornerB_def (p q : PlaneL1) :
    type2CornerB p q = planeL1Pt (max (p 0) (q 0))
      (if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then min (p 1) (q 1) else max (p 1) (q 1)) := by rfl

/-- First coordinate of `type2CornerA p q`. -/
@[simp] theorem type2CornerA_zero (p q : PlaneL1) :
    type2CornerA p q 0 = min (p 0) (q 0) := by rfl

/-- First coordinate of `type2CornerB p q`. -/
@[simp] theorem type2CornerB_zero (p q : PlaneL1) :
    type2CornerB p q 0 = max (p 0) (q 0) := by rfl

/-- Left closed quadrant attached to `type2CornerA p q` for a Type 2 pair `(p, q)`. -/
noncomputable def type2QuadA (p q : PlaneL1) : Set PlaneL1 :=
  if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then
    { z : PlaneL1 | z 0 ≤ type2CornerA p q 0 ∧ type2CornerA p q 1 ≤ z 1 }
  else
    { z : PlaneL1 | z 0 ≤ type2CornerA p q 0 ∧ z 1 ≤ type2CornerA p q 1 }

/-- Right closed quadrant attached to `type2CornerB p q` for a Type 2 pair `(p, q)`. -/
noncomputable def type2QuadB (p q : PlaneL1) : Set PlaneL1 :=
  if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then
    { z : PlaneL1 | type2CornerB p q 0 ≤ z 0 ∧ z 1 ≤ type2CornerB p q 1 }
  else
    { z : PlaneL1 | type2CornerB p q 0 ≤ z 0 ∧ type2CornerB p q 1 ≤ z 1 }

/-- Definition unfolding for `type2QuadA`. -/
theorem type2QuadA_def (p q : PlaneL1) :
    type2QuadA p q =
      if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then
        { z : PlaneL1 | z 0 ≤ type2CornerA p q 0 ∧ type2CornerA p q 1 ≤ z 1 }
      else
        { z : PlaneL1 | z 0 ≤ type2CornerA p q 0 ∧ z 1 ≤ type2CornerA p q 1 } := by rfl

/-- Definition unfolding for `type2QuadB`. -/
theorem type2QuadB_def (p q : PlaneL1) :
    type2QuadB p q =
      if 0 ≤ (p 0 - q 0) * (p 1 - q 1) then
        { z : PlaneL1 | type2CornerB p q 0 ≤ z 0 ∧ z 1 ≤ type2CornerB p q 1 }
      else
        { z : PlaneL1 | type2CornerB p q 0 ≤ z 0 ∧ type2CornerB p q 1 ≤ z 1 } := by rfl

/-- Symmetry of `type2CornerA`, `type2CornerB`, `type2QuadA`, and `type2QuadB`. -/
theorem type2_parts_comm (p q : PlaneL1) :
    type2CornerA p q = type2CornerA q p ∧ type2CornerB p q = type2CornerB q p ∧
      type2QuadA p q = type2QuadA q p ∧ type2QuadB p q = type2QuadB q p := by
  have hprod : (q 0 - p 0) * (q 1 - p 1) = (p 0 - q 0) * (p 1 - q 1) := by ring
  have hcA : type2CornerA p q = type2CornerA q p := by
    rw [type2CornerA_def, type2CornerA_def, hprod, min_comm (q 0) (p 0),
      max_comm (q 1) (p 1), min_comm (q 1) (p 1)]
  have hcB : type2CornerB p q = type2CornerB q p := by
    rw [type2CornerB_def, type2CornerB_def, hprod, max_comm (q 0) (p 0),
      min_comm (q 1) (p 1), max_comm (q 1) (p 1)]
  refine ⟨hcA, hcB, ?_, ?_⟩
  · rw [type2QuadA_def, type2QuadA_def, hprod, hcA]
  · rw [type2QuadB_def, type2QuadB_def, hprod, hcB]

private lemma type2_bisector_pos_slope {p q : PlaneL1} (hx : p 0 < q 0) (hy : p 1 < q 1)
    (heq : q 0 - p 0 = q 1 - p 1) :
    bisector p q =
      { z : PlaneL1 | z 0 ≤ p 0 ∧ q 1 ≤ z 1 } ∪
        segment ℝ (planeL1Pt (p 0) (q 1)) (planeL1Pt (q 0) (p 1)) ∪
        { z : PlaneL1 | q 0 ≤ z 0 ∧ z 1 ≤ p 1 } := by
  have hd : 0 < q 0 - p 0 := sub_pos.mpr hx
  have hseg_iff : ∀ z : PlaneL1,
      z ∈ segment ℝ (planeL1Pt (p 0) (q 1)) (planeL1Pt (q 0) (p 1)) ↔
        p 0 ≤ z 0 ∧ z 0 ≤ q 0 ∧ z 0 + z 1 = p 0 + q 1 := fun z ↦ by
    rw [segment_eq_image]; constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_zero, planeL1Pt_one]
      have hsum : (1 - θ) * p 0 + θ * q 0 + ((1 - θ) * q 1 + θ * p 1) =
          p 0 + q 1 + θ * ((q 0 - p 0) - (q 1 - p 1)) := by ring
      rw [heq, sub_self, mul_zero, add_zero] at hsum
      exact ⟨by nlinarith, by nlinarith, hsum⟩
    · rintro ⟨hzL, hzR, hsum⟩
      let θ : ℝ := (z 0 - p 0) / (q 0 - p 0)
      have hmul : θ * (q 0 - p 0) = z 0 - p 0 := div_mul_cancel₀ _ hd.ne'
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr hzL) hd.le, (div_le_one hd).mpr (by linarith)⟩,
        PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_zero]; linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_one]
        calc (1 - θ) * q 1 + θ * p 1
            = q 1 - θ * (q 1 - p 1) := by ring
          _ = q 1 - (z 0 - p 0) := by rw [← heq, hmul]
          _ = z 1 := by linarith
  ext z
  rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, Set.mem_union, Set.mem_union,
    hseg_iff]
  simp only [Set.mem_ofPred_eq]
  rcases le_total (z 0) (p 0) with hxL | hxM
  · rw [abs_of_nonneg (sub_nonneg.mpr hxL), abs_of_nonneg (sub_nonneg.mpr (hxL.trans hx.le))]
    rcases le_total (q 1) (z 1) with hyU | hyM
    · rw [abs_of_nonpos (sub_nonpos.mpr (hy.le.trans hyU)), abs_of_nonpos (sub_nonpos.mpr hyU)]
      exact ⟨fun _ ↦ Or.inl (Or.inl ⟨hxL, hyU⟩), fun _ ↦ by linarith⟩
    · rcases le_total (z 1) (p 1) with hyD | hyI
      · rw [abs_of_nonneg (sub_nonneg.mpr hyD), abs_of_nonneg (sub_nonneg.mpr (hyD.trans hy.le))]
        exact ⟨fun h ↦ absurd h (by linarith),
          by rintro ((⟨_, h1⟩ | ⟨h0, _, hsum⟩) | ⟨h0, _⟩) <;> linarith⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hyI), abs_of_nonneg (sub_nonneg.mpr hyM)]
        exact ⟨fun h ↦ Or.inl (Or.inl ⟨hxL, by linarith⟩),
          by rintro ((⟨_, h1⟩ | ⟨h0, _, hsum⟩) | ⟨h0, _⟩) <;> linarith⟩
  · rcases le_total (q 0) (z 0) with hxR | hxI
    · rw [abs_of_nonpos (sub_nonpos.mpr (hx.le.trans hxR)), abs_of_nonpos (sub_nonpos.mpr hxR)]
      rcases le_total (z 1) (p 1) with hyD | hyM
      · rw [abs_of_nonneg (sub_nonneg.mpr hyD), abs_of_nonneg (sub_nonneg.mpr (hyD.trans hy.le))]
        exact ⟨fun _ ↦ Or.inr ⟨hxR, hyD⟩, fun _ ↦ by linarith⟩
      · rcases le_total (q 1) (z 1) with hyU | hyI
        · rw [abs_of_nonpos (sub_nonpos.mpr (hy.le.trans hyU)),
            abs_of_nonpos (sub_nonpos.mpr hyU)]
          exact ⟨fun h ↦ absurd h (by linarith),
            by rintro ((⟨h0, _⟩ | ⟨_, h0, hsum⟩) | ⟨_, h1⟩) <;> linarith⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hyM), abs_of_nonneg (sub_nonneg.mpr hyI)]
          exact ⟨fun h ↦ Or.inr ⟨hxR, by linarith⟩,
            by rintro ((⟨h0, _⟩ | ⟨_, h0, hsum⟩) | ⟨_, h1⟩) <;> linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hxM), abs_of_nonneg (sub_nonneg.mpr hxI)]
      rcases le_total (q 1) (z 1) with hyU | hyM
      · rw [abs_of_nonpos (sub_nonpos.mpr (hy.le.trans hyU)), abs_of_nonpos (sub_nonpos.mpr hyU)]
        exact ⟨fun h ↦ Or.inl (Or.inl ⟨by linarith, hyU⟩),
          by rintro ((⟨h0, _⟩ | ⟨_, _, hsum⟩) | ⟨h0, h1⟩) <;> linarith⟩
      · rcases le_total (z 1) (p 1) with hyD | hyI
        · rw [abs_of_nonneg (sub_nonneg.mpr hyD),
            abs_of_nonneg (sub_nonneg.mpr (hyD.trans hy.le))]
          exact ⟨fun h ↦ Or.inr ⟨by linarith, hyD⟩,
            by rintro ((⟨_, h1⟩ | ⟨_, _, hsum⟩) | ⟨h0, _⟩) <;> linarith⟩
        · rw [abs_of_nonpos (sub_nonpos.mpr hyI), abs_of_nonneg (sub_nonneg.mpr hyM)]
          exact ⟨fun h ↦ Or.inl (Or.inr ⟨hxM, hxI, by linarith⟩),
            by rintro ((⟨h0, h1⟩ | ⟨_, _, hsum⟩) | ⟨h0, h1⟩) <;> linarith⟩

private noncomputable def planeL1FlipY : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1 where
  toFun p := planeL1Pt (p 0) (-p 1)
  invFun p := planeL1Pt (p 0) (-p 1)
  left_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  right_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  map_add' p q := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.add_apply]; ring⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩)
  norm_map' p := by
    rw [norm_l1Space, norm_l1Space, Fin.sum_univ_two, Fin.sum_univ_two]
    change |p 0| + |-p 1| = |p 0| + |p 1|
    rw [abs_neg]

@[simp] private lemma planeL1FlipY_planeL1FlipY (p : PlaneL1) :
    planeL1FlipY (planeL1FlipY p) = p :=
  planeL1FlipY.left_inv p

private lemma type2_bisector_neg_slope {p q : PlaneL1} (hx : p 0 < q 0) (hy : q 1 < p 1)
    (heq : q 0 - p 0 = p 1 - q 1) :
    bisector p q =
      { z : PlaneL1 | z 0 ≤ p 0 ∧ z 1 ≤ q 1 } ∪
        segment ℝ (planeL1Pt (p 0) (q 1)) (planeL1Pt (q 0) (p 1)) ∪
        { z : PlaneL1 | q 0 ≤ z 0 ∧ p 1 ≤ z 1 } := by
  have hp' : planeL1FlipY p 0 < planeL1FlipY q 0 := hx
  have hq' : planeL1FlipY p 1 < planeL1FlipY q 1 := neg_lt_neg hy
  have heq' : planeL1FlipY q 0 - planeL1FlipY p 0 = planeL1FlipY q 1 - planeL1FlipY p 1 := by
    change q 0 - p 0 = -q 1 - -p 1; linarith
  have hpos := type2_bisector_pos_slope hp' hq' heq'
  have himg := congrArg (fun s ↦ planeL1FlipY '' s) hpos
  have hbis : planeL1FlipY '' bisector (planeL1FlipY p) (planeL1FlipY q) = bisector p q := by
    ext z; simp only [Set.mem_image, mem_bisector_iff]; constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : ‖planeL1FlipY (planeL1FlipY p - w)‖ = ‖planeL1FlipY (planeL1FlipY q - w)‖ := by
        simpa only [planeL1FlipY.norm_map] using hw
      simpa only [map_sub, planeL1FlipY_planeL1FlipY] using h1
    · intro hz
      refine ⟨planeL1FlipY z, ?_, planeL1FlipY_planeL1FlipY z⟩
      simpa only [← map_sub, planeL1FlipY.norm_map] using hz
  rw [hbis, Set.image_union, Set.image_union, image_linearIsometryEquiv_segment] at himg
  have hc1 : planeL1FlipY (planeL1Pt (planeL1FlipY p 0) (planeL1FlipY q 1)) =
      planeL1Pt (p 0) (q 1) := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  have hc2 : planeL1FlipY (planeL1Pt (planeL1FlipY q 0) (planeL1FlipY p 1)) =
      planeL1Pt (q 0) (p 1) := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  have hq1 : planeL1FlipY '' { z : PlaneL1 | z 0 ≤ planeL1FlipY p 0 ∧ planeL1FlipY q 1 ≤ z 1 } =
      { z : PlaneL1 | z 0 ≤ p 0 ∧ z 1 ≤ q 1 } := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      exact ⟨hw0, by change -q 1 ≤ w 1 at hw1; change -w 1 ≤ q 1; linarith⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨planeL1FlipY z, ⟨hz0, ?_⟩, planeL1FlipY_planeL1FlipY z⟩
      change -q 1 ≤ -z 1; linarith
  have hq2 : planeL1FlipY '' { z : PlaneL1 | planeL1FlipY q 0 ≤ z 0 ∧ z 1 ≤ planeL1FlipY p 1 } =
      { z : PlaneL1 | q 0 ≤ z 0 ∧ p 1 ≤ z 1 } := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      exact ⟨hw0, by change w 1 ≤ -p 1 at hw1; change p 1 ≤ -w 1; linarith⟩
    · rintro ⟨hz0, hz1⟩
      refine ⟨planeL1FlipY z, ⟨hz0, ?_⟩, planeL1FlipY_planeL1FlipY z⟩
      change -z 1 ≤ -p 1; linarith
  rw [hc1, hc2, hq1, hq2] at himg
  exact himg

/-- For any Type 2 pair `(p, q)`, `bisector p q` decomposes into the two opposite closed quadrants
`type2QuadA p q` and `type2QuadB p q` together with the square diagonal segment between
`type2CornerA p q` and `type2CornerB p q`. -/
theorem bisector_eq_type2Quads_union_segment {p q : PlaneL1} (h2 : IsType2Pair p q) :
    bisector p q =
      type2QuadA p q ∪ segment ℝ (type2CornerA p q) (type2CornerB p q) ∪ type2QuadB p q := by
  rcases h2 with ⟨hx_pos, hxy_eq⟩
  rw [deltaX_apply] at hx_pos
  rw [deltaX_apply, deltaY_apply] at hxy_eq
  have hy_pos : 0 < |p 1 - q 1| := hxy_eq ▸ hx_pos
  have hne0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp hx_pos)
  have hne1 : p 1 ≠ q 1 := sub_ne_zero.mp (abs_pos.mp hy_pos)
  suffices hmain : ∀ {a b : PlaneL1}, a 0 < b 0 → a 1 ≠ b 1 →
      |a 0 - b 0| = |a 1 - b 1| → bisector a b =
        type2QuadA a b ∪ segment ℝ (type2CornerA a b) (type2CornerB a b) ∪ type2QuadB a b by
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact hmain hlt hne1 hxy_eq
    · obtain ⟨hcA, hcB, hqA, hqB⟩ := type2_parts_comm p q
      rw [bisector_comm, hcA, hcB, hqA, hqB]
      exact hmain hgt hne1.symm (by rw [abs_sub_comm (q 0), abs_sub_comm (q 1), hxy_eq])
  intro a b ha0 hab1 hab_eq
  rw [abs_of_neg (sub_neg.mpr ha0), neg_sub] at hab_eq
  rcases lt_or_gt_of_ne hab1 with ha1 | hb1
  · have hprod : 0 ≤ (a 0 - b 0) * (a 1 - b 1) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha0.le) (sub_nonpos.mpr ha1.le)
    rw [abs_of_neg (sub_neg.mpr ha1), neg_sub] at hab_eq
    have hcA : type2CornerA a b = planeL1Pt (a 0) (b 1) := by
      rw [type2CornerA_def]; simp only [hprod, ↓reduceIte, min_eq_left ha0.le, max_eq_right ha1.le]
    have hcB : type2CornerB a b = planeL1Pt (b 0) (a 1) := by
      rw [type2CornerB_def]; simp only [hprod, ↓reduceIte, max_eq_right ha0.le, min_eq_left ha1.le]
    have hqA : type2QuadA a b = { z : PlaneL1 | z 0 ≤ a 0 ∧ b 1 ≤ z 1 } := by
      rw [type2QuadA_def]; simp only [hprod, ↓reduceIte, hcA, planeL1Pt_zero, planeL1Pt_one]
    have hqB : type2QuadB a b = { z : PlaneL1 | b 0 ≤ z 0 ∧ z 1 ≤ a 1 } := by
      rw [type2QuadB_def]; simp only [hprod, ↓reduceIte, hcB, planeL1Pt_zero, planeL1Pt_one]
    rw [hcA, hcB, hqA, hqB]
    exact type2_bisector_pos_slope ha0 ha1 hab_eq
  · have hprod : ¬ 0 ≤ (a 0 - b 0) * (a 1 - b 1) := not_le.mpr
      (mul_neg_of_neg_of_pos (sub_neg.mpr ha0) (sub_pos.mpr hb1))
    rw [abs_of_pos (sub_pos.mpr hb1)] at hab_eq
    have hcA : type2CornerA a b = planeL1Pt (a 0) (b 1) := by
      rw [type2CornerA_def]; simp only [hprod, ↓reduceIte, min_eq_left ha0.le, min_eq_right hb1.le]
    have hcB : type2CornerB a b = planeL1Pt (b 0) (a 1) := by
      rw [type2CornerB_def]; simp only [hprod, ↓reduceIte, max_eq_right ha0.le, max_eq_left hb1.le]
    have hqA : type2QuadA a b = { z : PlaneL1 | z 0 ≤ a 0 ∧ z 1 ≤ b 1 } := by
      rw [type2QuadA_def]; simp only [hprod, ↓reduceIte, hcA, planeL1Pt_zero, planeL1Pt_one]
    have hqB : type2QuadB a b = { z : PlaneL1 | b 0 ≤ z 0 ∧ a 1 ≤ z 1 } := by
      rw [type2QuadB_def]; simp only [hprod, ↓reduceIte, hcB, planeL1Pt_zero, planeL1Pt_one]
    rw [hcA, hcB, hqA, hqB]
    exact type2_bisector_neg_slope ha0 hb1 hab_eq

/-- For a Type 3 pair `(p, q)` with `p 0 = q 0`, we have `p 1 ≠ q 1`, `bisector p q` is the
horizontal line `z 1 = (p 1 + q 1) / 2`, and it coincides coordinatewise with the $\ell_2$
bisector. -/
theorem bisector_of_isType3Pair_eq_zero {p q : PlaneL1} (h3 : IsType3Pair p q)
    (hx : p 0 = q 0) :
    p 1 ≠ q 1 ∧ bisector p q = { z : PlaneL1 | z 1 = (p 1 + q 1) / 2 } ∧
      ∀ x y : ℝ, planeL1Pt x y ∈ bisector p q ↔
        planeL2Pt x y ∈ bisector (planeL2Pt (p 0) (p 1)) (planeL2Pt (q 0) (q 1)) := by
  have hy_ne : p 1 ≠ q 1 := fun hy ↦ h3.1 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
  have hbis : bisector p q = { z : PlaneL1 | z 1 = (p 1 + q 1) / 2 } := by
    ext z
    rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, hx, Set.mem_ofPred_eq,
      add_left_cancel_iff, abs_eq_abs]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by linarith)⟩
    rcases h with h | h
    · exact absurd (by linarith : p 1 = q 1) hy_ne
    · linarith
  refine ⟨hy_ne, hbis, fun x y ↦ ?_⟩
  rw [hbis, Set.mem_ofPred_eq, planeL1Pt_one, mem_bisector_iff,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_planeL2, norm_sq_sub_planeL2]
  simp only [planeL2Pt_zero, planeL2Pt_one, hx, add_left_cancel_iff, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨fun hy_eq ↦ Or.inr (by linarith), fun h ↦ ?_⟩
  rcases h with h | h
  · exact absurd (by linarith : p 1 = q 1) hy_ne
  · linarith

/-- For a Type 3 pair `(p, q)` with `p 1 = q 1`, we have `p 0 ≠ q 0`, `bisector p q` is the
vertical line `z 0 = (p 0 + q 0) / 2`, and it coincides coordinatewise with the $\ell_2$
bisector. -/
theorem bisector_of_isType3Pair_eq_one {p q : PlaneL1} (h3 : IsType3Pair p q)
    (hy : p 1 = q 1) :
    p 0 ≠ q 0 ∧ bisector p q = { z : PlaneL1 | z 0 = (p 0 + q 0) / 2 } ∧
      ∀ x y : ℝ, planeL1Pt x y ∈ bisector p q ↔
        planeL2Pt x y ∈ bisector (planeL2Pt (p 0) (p 1)) (planeL2Pt (q 0) (q 1)) := by
  have hx_ne : p 0 ≠ q 0 := fun hx ↦ h3.1 (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩))
  have hbis : bisector p q = { z : PlaneL1 | z 0 = (p 0 + q 0) / 2 } := by
    ext z
    rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, hy, Set.mem_ofPred_eq,
      add_right_cancel_iff, abs_eq_abs]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by linarith)⟩
    rcases h with h | h
    · exact absurd (by linarith : p 0 = q 0) hx_ne
    · linarith
  refine ⟨hx_ne, hbis, fun x y ↦ ?_⟩
  rw [hbis, Set.mem_ofPred_eq, planeL1Pt_zero, mem_bisector_iff,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_planeL2, norm_sq_sub_planeL2]
  simp only [planeL2Pt_zero, planeL2Pt_one, hy, add_right_cancel_iff, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨fun hx_eq ↦ Or.inr (by linarith), fun h ↦ ?_⟩
  rcases h with h | h
  · exact absurd (by linarith : p 0 = q 0) hx_ne
  · linarith

end Papers.arxiv_2202_03185
