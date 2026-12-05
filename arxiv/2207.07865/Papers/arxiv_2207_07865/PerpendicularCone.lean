module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.SectionClassification
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Sections 6.1–6.2: Horizontal Defining Plane and Perpendicular Line and Plane

This module formalizes Sections 6.1 ("Horizontal defining plane") and 6.2 ("'Perpendicular' line
and plane") of *A new perspective on taxicab conic sections* (`arXiv:2207.07865`, Section
`\ref{specialcasessection}`).

All results are proved under standard Lean axioms.

## Main declarations

* `isNondegenerateCone_horizontalPlane`, `horizontalplanethm`: Theorem `\label{horizontalplanethm}`
  for horizontal defining plane `A = (0, 0, 1)`, showing that `C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` is
  always an ellipse and giving the exact vertex formulas `v^{i±} = a ± κ u_i`.
* `horizontalPlane_section_scaling`, `horizontalPlane_section_central_symmetry`,
  `horizontalPlane_section_eq_sphere_of_steep`,
  `horizontalPlane_parallelogram_of_shallow_or_transitional`,
  `horizontalPlane_rhombus_of_axis`, `horizontalPlane_hexagon_of_intermediate`:
  scaling around `a`, central symmetry, taxicab circle (steep), parallelogram/rhombus
  (shallow/transitional), and parallel-opposite-side hexagon (intermediate) properties.
* `mkEuc2`, `perpFourDisks`, `perpOriginDisk`, `perpOpenSquare`, `perpEllipseRegion`:
  the Euclidean parameter region `U_κ ⊆ EuclideanSpace ℝ (Fin 2)` and algebraic characterizations
  of `U_κ`, `closure U_κ`, and `frontier U_κ`.
* `not_perpOriginDisk_subset_perpFourDisks`, `not_perpOriginDisk_subset_perpFourDisks_quarter`,
  `perpOriginDisk_diff_zero_subset_perpFourDisks`, `frontier_perpEllipseRegion_eq_diff_zero`,
  `disjoint_frontier_perpOriginDisk_perpEllipseRegion`, `perpOpenSquare_subset_perpOriginDisk`,
  `perpEllipseRegion_eq_perpOpenSquare`: counterexample and sharp repair for the open-ball
  inclusion remark when `0 < κ < 1/2`, together with the complementary inclusion for `κ ≥ 2`.
* `perpCone_isEllipseSection_iff`, `perpCone_isParabolaSection_iff`,
  `perpCone_isHyperbolaSection_iff`, `perpCone_isEllipseSection_of_mem`,
  `perpCone_isParabolaSection_of_mem_frontier`,
  `perpCone_isHyperbolaSection_of_notMem_closure`: classification theorem for `C(ℓ_A, P_A, κ) ∩ S`
  when `A ∈ 𝒫'` with `δ = 1`.

## Source correspondence

* Section 6.1: `horizontalplanethm` and all `horizontalPlane_*`
  geometric characterizations.
* Section 6.2: `perpFourDisks`, `perpOriginDisk`,
  `perpOpenSquare`, `perpEllipseRegion`, boundary/closure characterizations, and
  `perpCone_is*Section_*`.

## Formalization notes

* Section 6.2 remarks that when `0 < κ < 1/2`, the open origin disk `B^E_{1/√κ}(0, 0)` is a subset
  of the union of the four off-center open disks `B^E_{1/(2κ)}(±1/(2κ), 0)` and
  `B^E_{1/(2κ)}(0, ±1/(2κ))`. Because `(0, 0)` lies on the boundary of all four off-center open
  disks, `(0, 0)` belongs to `perpOriginDisk κ` but not to `perpFourDisks κ`
  (`not_perpOriginDisk_subset_perpFourDisks`). The sharp repairs are
  `perpOriginDisk κ \ {(0, 0)} ⊆ perpFourDisks κ` and
  `frontier (perpEllipseRegion κ) = frontier (perpFourDisks κ) \ {(0, 0)}` for `0 < κ ≤ 1/2`, with
  `Disjoint (frontier (perpOriginDisk κ)) (frontier (perpEllipseRegion κ))` for `0 < κ < 1/2`.
-/

public section

namespace Papers.arxiv_2207_07865

open Metric Set

section HorizontalDefiningPlane

/-- The horizontal defining plane normal `(0, 0, 1)` is nonzero. -/
theorem horizontalPlane_ne_zero : mkVec3 0 0 1 ≠ 0 := fun h ↦ by
  have := congrArg (· 2) h; norm_num at this

/-- The plane normal `(0, 0, 1)` defines a horizontal plane. -/
theorem isHorizontalPlane_unitZ : IsHorizontalPlane (mkVec3 0 0 1) :=
  ⟨horizontalPlane_ne_zero, rfl, rfl⟩

/-- `planeMaxNorm (0, 0, 1) = 1`. -/
theorem planeMaxNorm_unitZ : planeMaxNorm (mkVec3 0 0 1) = 1 := by
  rw [planeMaxNorm_def]; simp

/-- Every non-horizontal defining line (`a 2 = 1`) forms a nondegenerate cone with the horizontal
defining plane `P_{(0,0,1)}`. -/
theorem isNondegenerateCone_horizontalPlane {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) :
    IsNondegenerateCone (mkVec3 0 0 1) a := by
  rw [isNondegenerateCone_def]; simp [ha2]

/-- The slice line `P^S` of the horizontal defining plane `P_{(0,0,1)}` is empty. -/
theorem planeSliceLine_horizontalPlane : planeSliceLine (mkVec3 0 0 1) = ∅ := by
  ext x
  simp only [mem_planeSliceLine_iff, mkVec3_zero, mkVec3_one, mkVec3_two, zero_mul, add_zero,
    one_mul, mem_empty_iff_false, iff_false]
  rintro ⟨h0, h1⟩; linarith

/-- Distance to the horizontal defining plane `P_{(0,0,1)}` equals `|x 2|`. -/
theorem infDist_taxicabPlane_unitZ (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist x (taxicabPlane (mkVec3 0 0 1)) = |x 2| := by
  rw [infDist_taxicabPlane_eq horizontalPlane_ne_zero, planeMaxNorm_unitZ, div_one]; simp

/-- On the slicing plane `S`, membership in `C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` reduces to
`infDist x (taxicabLine a) = κ`. -/
theorem mem_horizontalPlane_section_iff (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    x ∈ taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane ↔
      Metric.infDist x (taxicabLine a) = κ ∧ x 2 = 1 := by
  simp only [mem_inter_iff, mem_taxicabCone_iff, mem_slicingPlane_iff, infDist_taxicabPlane_unitZ]
  exact ⟨fun ⟨hc, hx2⟩ ↦ ⟨by rwa [hx2, abs_one, mul_one] at hc, hx2⟩,
    fun ⟨hd, hx2⟩ ↦ ⟨by rw [hx2, abs_one, mul_one]; exact hd, hx2⟩⟩

private lemma coneLinearVal_unitZ_refDirection (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    coneLinearVal (mkVec3 0 0 1) (refDirection a i) = 0 := by
  rw [coneLinearVal_refDirection]; fin_cases i <;> simp

/-- For the horizontal defining plane `P_{(0,0,1)}` and `κ > 0`, every vertex `v^{i±}` is finite. -/
theorem horizontalPlane_isFiniteVertex (a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (i : Fin 3) (s : Bool) : IsFiniteVertex a (mkVec3 0 0 1) κ i s := by
  rw [isFiniteVertex_def, vertexDenom_def, planeMaxNorm_unitZ, coneLinearVal_unitZ_refDirection,
    sub_zero]
  exact mul_ne_zero (signReal_ne_zero s) (one_div_ne_zero hκ.ne')

/-- Explicit formula `v^{i s} = a + (signReal s * κ) • refDirection a i` for every vertex of a
cone with horizontal defining plane `P_{(0,0,1)}`. -/
theorem horizontalPlane_nonhorizontalVertex {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i : Fin 3) (s : Bool) :
    nonhorizontalVertex a (mkVec3 0 0 1) κ i s = a + (signReal s * κ) • refDirection a i := by
  have hL : coneLinearVal (mkVec3 0 0 1) a = 1 := by simp [coneLinearVal_def, ha2]
  rw [nonhorizontalVertex_def, vertexDenom_def, planeMaxNorm_unitZ,
    coneLinearVal_unitZ_refDirection, hL, sub_zero]
  congr 1; cases s <;> simp

/-- Horizontal defining plane theorem: for `a` with `a 2 = 1`, `A = (0, 0, 1)`, and `κ > 0`, the
conic section `C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` is an ellipse, and the vertices on active reference
lines are `a ± κ(1, 0, 0)`, `a ± κ(0, 1, 0)`, and `a ± κ(a 0, a 1, 0)`. -/
theorem horizontalplanethm {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) {κ : ℝ} (hκ : 0 < κ) :
    IsEllipseSection (taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane) ∧
    (IsActiveRefLine a 0 → ∀ s : Bool,
      IsFiniteVertex a (mkVec3 0 0 1) κ 0 s ∧
      nonhorizontalVertex a (mkVec3 0 0 1) κ 0 s = a + (signReal s * κ) • mkVec3 1 0 0) ∧
    (IsActiveRefLine a 1 → ∀ s : Bool,
      IsFiniteVertex a (mkVec3 0 0 1) κ 1 s ∧
      nonhorizontalVertex a (mkVec3 0 0 1) κ 1 s = a + (signReal s * κ) • mkVec3 0 1 0) ∧
    (IsActiveRefLine a 2 → ∀ s : Bool,
      IsFiniteVertex a (mkVec3 0 0 1) κ 2 s ∧
      nonhorizontalVertex a (mkVec3 0 0 1) κ 2 s =
        a + (signReal s * κ) • mkVec3 (a 0) (a 1) 0) := by
  have hQ : characterizingStrip (mkVec3 0 0 1) κ = slicingPlane :=
    characterizingStrip_of_isHorizontalPlane isHorizontalPlane_unitZ hκ
  refine ⟨isEllipseSection_of_subset_characterizingStrip horizontalPlane_ne_zero hκ
      (isNondegenerateCone_horizontalPlane ha2)
      (by rw [hQ]; exact fun _ hx ↦ (mem_unitSphereSlice_iff.mp hx).2) (by rw [hQ]; exact ha2),
    fun _ s ↦ ⟨horizontalPlane_isFiniteVertex a hκ 0 s,
      by simpa [refDirection_zero] using horizontalPlane_nonhorizontalVertex ha2 κ 0 s⟩,
    fun _ s ↦ ⟨horizontalPlane_isFiniteVertex a hκ 1 s,
      by simpa [refDirection_one] using horizontalPlane_nonhorizontalVertex ha2 κ 1 s⟩,
    fun _ s ↦ ⟨horizontalPlane_isFiniteVertex a hκ 2 s,
      by simpa [refDirection_two] using horizontalPlane_nonhorizontalVertex ha2 κ 2 s⟩⟩

private lemma infEDist_taxicabLine_affine_scale_le {r : ℝ} (hr : r ≠ 0)
    (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infEDist (a + r • (x - a)) (taxicabLine a) ≤
      ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hr0 : ENNReal.ofReal |r| ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hrT : ENNReal.ofReal |r| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a) ≤
      Metric.infEDist x (taxicabLine a) := by
    rw [Metric.le_infEDist]
    rintro y ⟨t, rfl⟩
    have hle := Metric.infEDist_le_edist_of_mem (x := a + r • (x - a))
      (linePoint_mem_taxicabLine a (1 + r * (t - 1)))
    have hdiff : (a + r • (x - a)) - linePoint a (1 + r * (t - 1)) =
        r • (x - linePoint a t) := by simp only [linePoint_def]; module
    have hed : edist (a + r • (x - a)) (linePoint a (1 + r * (t - 1))) =
        ENNReal.ofReal |r| * edist x (linePoint a t) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        ENNReal.ofReal_mul (abs_nonneg r)]
    rw [hed] at hle
    calc (ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)
      _ ≤ (ENNReal.ofReal |r|)⁻¹ * (ENNReal.ofReal |r| * edist x (linePoint a t)) :=
          mul_le_mul_right hle _
      _ = edist x (linePoint a t) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrT, one_mul]
  calc Metric.infEDist (a + r • (x - a)) (taxicabLine a)
    _ = ENNReal.ofReal |r| *
          ((ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrT, one_mul]
    _ ≤ ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := mul_le_mul_right hinv _

private lemma infDist_taxicabLine_affine_scale {r : ℝ} (hr : r ≠ 0)
    (a x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    Metric.infDist (a + r • (x - a)) (taxicabLine a) = |r| * Metric.infDist x (taxicabLine a) := by
  have hr_pos : 0 < |r| := abs_pos.mpr hr
  have hr0 : ENNReal.ofReal |r| ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hrT : ENNReal.ofReal |r| ≠ ⊤ := ENNReal.ofReal_ne_top
  have hed : Metric.infEDist (a + r • (x - a)) (taxicabLine a) =
      ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a) := by
    refine le_antisymm (infEDist_taxicabLine_affine_scale_le hr a x) ?_
    have hback := infEDist_taxicabLine_affine_scale_le (inv_ne_zero hr) a (a + r • (x - a))
    have hpt : a + r⁻¹ • (a + r • (x - a) - a) = x := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul, add_sub_cancel]
    rw [hpt, abs_inv, ENNReal.ofReal_inv_of_pos hr_pos] at hback
    calc ENNReal.ofReal |r| * Metric.infEDist x (taxicabLine a)
      _ ≤ ENNReal.ofReal |r| *
            ((ENNReal.ofReal |r|)⁻¹ * Metric.infEDist (a + r • (x - a)) (taxicabLine a)) :=
          mul_le_mul_right hback _
      _ = Metric.infEDist (a + r • (x - a)) (taxicabLine a) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrT, one_mul]
  rw [Metric.infDist, Metric.infDist, hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg r)]

/-- Rescaling by `κ > 0` around `a` maps `C(ℓ_a, P_{(0,0,1)}, 1) ∩ S` onto
`C(ℓ_a, P_{(0,0,1)}, κ) ∩ S`, so `κ` scales the section around `a` without changing shape. -/
theorem horizontalPlane_section_scaling {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ slicingPlane) :
    a + κ • (x - a) ∈ taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane ↔
      x ∈ taxicabCone a (mkVec3 0 0 1) 1 ∩ slicingPlane := by
  have hx2 : x 2 = 1 := mem_slicingPlane_iff.mp hx
  have h2 : (a + κ • (x - a)) 2 = 1 := by simp [ha2, hx2]
  rw [mem_horizontalPlane_section_iff, mem_horizontalPlane_section_iff,
    infDist_taxicabLine_affine_scale hκ.ne' a x, abs_of_pos hκ]
  simp only [h2, hx2, and_true]
  exact ⟨fun h ↦ mul_left_cancel₀ hκ.ne' (by linarith), fun h ↦ by rw [h, mul_one]⟩

/-- Every conic section with horizontal defining plane is centrally symmetric about `a`. -/
theorem horizontalPlane_section_central_symmetry {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hx : x ∈ slicingPlane) :
    (2 : ℝ) • a - x ∈ taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane ↔
      x ∈ taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane := by
  have hx2 : x 2 = 1 := mem_slicingPlane_iff.mp hx
  have hpt : (2 : ℝ) • a - x = a + (-1 : ℝ) • (x - a) := by module
  have h2 : ((2 : ℝ) • a - x) 2 = 1 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha2, hx2]; ring
  rw [mem_horizontalPlane_section_iff, mem_horizontalPlane_section_iff, h2, hx2, hpt,
    infDist_taxicabLine_affine_scale (by norm_num : (-1 : ℝ) ≠ 0) a x]
  simp

/-- Opposite vertices `v^{i+}` and `v^{i-}` for a horizontal defining plane have midpoint `a`. -/
theorem horizontalPlane_vertex_midpoint {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i : Fin 3) :
    nonhorizontalVertex a (mkVec3 0 0 1) κ i true +
        nonhorizontalVertex a (mkVec3 0 0 1) κ i false = (2 : ℝ) • a := by
  rw [horizontalPlane_nonhorizontalVertex ha2 κ, horizontalPlane_nonhorizontalVertex ha2 κ]
  simp only [signReal_true, signReal_false, one_mul, neg_one_mul]; module

/-- Opposite edge vectors between vertices on reference lines `ρ^i` and `ρ^j` are equal (hence
parallel) for a horizontal defining plane. -/
theorem horizontalPlane_opposite_edges_parallel {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i j : Fin 3) (s₁ s₂ : Bool) :
    nonhorizontalVertex a (mkVec3 0 0 1) κ i s₁ - nonhorizontalVertex a (mkVec3 0 0 1) κ j s₂ =
      nonhorizontalVertex a (mkVec3 0 0 1) κ j (!s₂) -
        nonhorizontalVertex a (mkVec3 0 0 1) κ i (!s₁) := by
  simp only [horizontalPlane_nonhorizontalVertex ha2 κ, signReal_not, neg_mul]; module

/-- When `|a 0| + |a 1| ≤ 1` (covering steep and transitionally steep lines), the horizontal-plane
conic section is the taxicab circle `sphere a κ ∩ S` of radius `κ` centered at `a`. -/
theorem horizontalPlane_section_eq_sphere_of_abs_sum_le_one {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hle : |a 0| + |a 1| ≤ 1) (κ : ℝ) :
    taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane = sphere a κ ∩ slicingPlane := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hdom : Dominates a 2 ∨ TransitionallyDominates a 2 := by
    have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext m; fin_cases m <;> simp
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (by
        rw [dominates_def, hf2, Finset.sum_pair (by decide), ha2, abs_one]; exact hlt)
    · exact Or.inr (by
        rw [transitionallyDominates_def, hf2, Finset.sum_pair (by decide), ha2, abs_one, heq])
  ext x
  rw [mem_horizontalPlane_section_iff, mem_inter_iff, mem_sphere, mem_slicingPlane_iff]
  have hd := (infDist_taxicabLine_of_dominates_or_transitionallyDominates ha_ne
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
    hdom x).2.2.1
  constructor <;> rintro ⟨h1, hx2⟩ <;> refine ⟨?_, hx2⟩
  · rw [dist_taxicab_fin3, hx2, ha2, sub_self, abs_zero, add_zero]
    simpa [ha2, hx2] using hd.symm.trans h1
  · rw [hd]; rw [dist_taxicab_fin3, hx2, ha2, sub_self, abs_zero, add_zero] at h1
    simpa [ha2, hx2] using h1

/-- If `ℓ_a` is steep, the horizontal-plane conic section is the taxicab circle `sphere a κ ∩ S`.
-/
theorem horizontalPlane_section_eq_sphere_of_steep {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hs : IsSteepLine a) (κ : ℝ) :
    taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane = sphere a κ ∩ slicingPlane :=
  horizontalPlane_section_eq_sphere_of_abs_sum_le_one ha2
    ((isSteepLine_iff_of_z_eq_one ha2).mp hs).le κ

private lemma horizontalPlane_coneLinearVal_vertex {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (κ : ℝ) (i : Fin 3) (s : Bool) :
    coneLinearVal (mkVec3 0 0 1) (nonhorizontalVertex a (mkVec3 0 0 1) κ i s) = 1 := by
  have h2 := mem_slicingPlane_iff.mp
    (nonhorizontalVertex_mem_slicingPlane (A := mkVec3 0 0 1) ha2 κ i s)
  simp [coneLinearVal_def, h2]

private lemma horizontalPlane_mem_activeRay_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) {i : Fin 3} (hact : IsActiveRefLine a i) (s d : Bool) :
    nonhorizontalVertex a (mkVec3 0 0 1) κ i s ∈ activeRay a i d ↔ d = s := by
  rw [horizontalPlane_nonhorizontalVertex ha2 κ i s,
    mem_activeRay_iff_param_pos ha2 hact d (mul_ne_zero (signReal_ne_zero s) hκ.ne')]
  cases s <;> cases d <;> simp [hκ, hκ.le]

private lemma horizontalPlane_areAdjacentVertices_iff {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {κ : ℝ} (hκ : 0 < κ) (i₁ i₂ : Fin 3) (s₁ s₂ : Bool) :
    AreAdjacentVertices a (mkVec3 0 0 1) κ i₁ s₁ i₂ s₂ ↔ AreAdjacentRays a i₁ s₁ i₂ s₂ := by
  rw [areAdjacentVertices_def]
  refine ⟨fun ⟨_, _, _, d₁, d₂, hadj, hv1, hv2⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hd1 : d₁ = s₁ := (horizontalPlane_mem_activeRay_iff ha2 hκ hadj.1 s₁ d₁).mp hv1
    have hd2 : d₂ = s₂ := (horizontalPlane_mem_activeRay_iff ha2 hκ hadj.2.1 s₂ d₂).mp hv2
    rwa [← hd1, ← hd2]
  · refine ⟨horizontalPlane_isFiniteVertex a hκ i₁ s₁, horizontalPlane_isFiniteVertex a hκ i₂ s₂,
      ?_, s₁, s₂, hadj, (horizontalPlane_mem_activeRay_iff ha2 hκ hadj.1 s₁ s₁).mpr rfl,
      (horizontalPlane_mem_activeRay_iff ha2 hκ hadj.2.1 s₂ s₂).mpr rfl⟩
    rw [sameSideOfSlicePlane_def, horizontalPlane_coneLinearVal_vertex ha2 κ,
      horizontalPlane_coneLinearVal_vertex ha2 κ]; norm_num

private lemma horizontalPlane_section_eq_iUnion_segments {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {κ : ℝ} (hκ : 0 < κ)
    (hcov : ∀ (i : Fin 3) (s : Bool), IsActiveRefLine a i →
      ∃ (j : Fin 3) (t : Bool), AreAdjacentRays a i s j t) :
    taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane =
      ⋃ (p : (Fin 3 × Bool) × (Fin 3 × Bool)) (_ : AreAdjacentRays a p.1.1 p.1.2 p.2.1 p.2.2),
        segment ℝ (nonhorizontalVertex a (mkVec3 0 0 1) κ p.1.1 p.1.2)
          (nonhorizontalVertex a (mkVec3 0 0 1) κ p.2.1 p.2.2) := by
  rw [taxicabCone_inter_slicingPlane_eq ha2 horizontalPlane_ne_zero hκ
    (isNondegenerateCone_horizontalPlane ha2)]
  ext x; simp only [mem_union, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro (((⟨i, s, hact, _, rfl⟩ | ⟨p, hadj, hx⟩) | ⟨p, hanti, _⟩) | ⟨q, hinf, _⟩)
    · obtain ⟨j, t, hadj⟩ := hcov i s hact
      exact ⟨((i, s), (j, t)), hadj, left_mem_segment ℝ _ _⟩
    · exact ⟨p, (horizontalPlane_areAdjacentVertices_iff ha2 hκ _ _ _ _).mp hadj, hx⟩
    · have hopp := hanti.2.2.1
      rw [oppositeSidesOfSlicePlane_def, horizontalPlane_coneLinearVal_vertex ha2 κ,
        horizontalPlane_coneLinearVal_vertex ha2 κ] at hopp; norm_num at hopp
    · obtain ⟨s₂, hs₂⟩ := hinf.2.1
      exact absurd hs₂ (horizontalPlane_isFiniteVertex a hκ q.2.1 s₂)
  · rintro ⟨p, hadj, hx⟩
    exact Or.inl (Or.inl (Or.inr
      ⟨p, (horizontalPlane_areAdjacentVertices_iff ha2 hκ _ _ _ _).mpr hadj, hx⟩))

private lemma horizontalPlane_section_eq_quad_of_two_active {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) {κ : ℝ} (hκ : 0 < κ) {i j : Fin 3} (hij : i ≠ j)
    (hact : ∀ m : Fin 3, IsActiveRefLine a m ↔ m = i ∨ m = j) :
    let v := nonhorizontalVertex a (mkVec3 0 0 1) κ
    taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane =
      segment ℝ (v i true) (v j true) ∪ segment ℝ (v j true) (v i false) ∪
      segment ℝ (v i false) (v j false) ∪ segment ℝ (v j false) (v i true) := by
  intro v
  have hadj_iff : ∀ (p₁ p₂ : Fin 3) (d₁ d₂ : Bool),
      AreAdjacentRays a p₁ d₁ p₂ d₂ ↔ (p₁ = i ∧ p₂ = j) ∨ (p₁ = j ∧ p₂ = i) := by
    intro p₁ p₂ d₁ d₂; rw [areAdjacentRays_def]
    refine ⟨fun ⟨h1, h2, hne, _⟩ ↦ ?_, ?_⟩
    · rcases (hact p₁).mp h1 with h1' | h1' <;> rcases (hact p₂).mp h2 with h2' | h2'
      · exact absurd (h1'.trans h2'.symm) hne
      · exact Or.inl ⟨h1', h2'⟩
      · exact Or.inr ⟨h1', h2'⟩
      · exact absurd (h1'.trans h2'.symm) hne
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2]
      · exact ⟨(hact i).mpr (Or.inl rfl), (hact j).mpr (Or.inr rfl), hij,
          fun m hm _ _ ↦ by rcases (hact m).mp hm with rfl | rfl <;> contradiction⟩
      · exact ⟨(hact j).mpr (Or.inr rfl), (hact i).mpr (Or.inl rfl), hij.symm,
          fun m hm _ _ ↦ by rcases (hact m).mp hm with rfl | rfl <;> contradiction⟩
  have hcov : ∀ (m : Fin 3) (s : Bool), IsActiveRefLine a m →
      ∃ (n : Fin 3) (t : Bool), AreAdjacentRays a m s n t := fun m s hm ↦ by
    rcases (hact m).mp hm with hm' | hm' <;> rw [hm']
    · exact ⟨j, true, (hadj_iff i j s true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨i, true, (hadj_iff j i s true).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [horizontalPlane_section_eq_iUnion_segments ha2 hκ hcov]
  ext x; simp only [mem_iUnion, mem_union, Prod.exists]
  constructor
  · rintro ⟨p₁, d₁, p₂, d₂, hadj, hx⟩
    rcases (hadj_iff p₁ p₂ d₁ d₂).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases d₁ <;> cases d₂ <;> first | exact Or.inl (Or.inr hx) | exact Or.inr hx |
        exact Or.inl (Or.inl (Or.inr hx)) | exact Or.inl (Or.inl (Or.inl hx)) |
        (rw [segment_symm] at hx; first | exact Or.inl (Or.inr hx) | exact Or.inr hx |
          exact Or.inl (Or.inl (Or.inr hx)) | exact Or.inl (Or.inl (Or.inl hx)))
  · rintro (((hx | hx) | hx) | hx)
    · exact ⟨i, true, j, true, (hadj_iff i j true true).mpr (Or.inl ⟨rfl, rfl⟩), hx⟩
    · exact ⟨j, true, i, false, (hadj_iff j i true false).mpr (Or.inr ⟨rfl, rfl⟩), hx⟩
    · exact ⟨i, false, j, false, (hadj_iff i j false false).mpr (Or.inl ⟨rfl, rfl⟩), hx⟩
    · exact ⟨j, false, i, true, (hadj_iff j i false true).mpr (Or.inr ⟨rfl, rfl⟩), hx⟩

private lemma signReal_mul_pos_iff_eq {x : ℝ} {s : Bool} (hs : 0 < signReal s * x) (d : Bool) :
    0 < signReal d * x ↔ d = s := by
  cases s <;> cases d <;> simp at hs ⊢ <;> linarith

private lemma signReal_mul_neg_iff_eq_not {x : ℝ} {s : Bool} (hs : 0 < signReal s * x) (d : Bool) :
    signReal d * x < 0 ↔ d = !s := by
  cases s <;> cases d <;> simp at hs ⊢ <;> linarith

/-- If `ℓ_a` is shallow or transitional (`a 2 = 1`, `κ > 0`), exactly two reference lines are
active, and `C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` equals the union of the four segments forming the
parallelogram with equal opposite edge vectors between `v^{i±}` and `v^{j±}`. -/
theorem horizontalPlane_parallelogram_of_shallow_or_transitional {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hst : IsShallowLine a ∨ IsTransitionalLine a) {κ : ℝ} (hκ : 0 < κ) :
    let v := nonhorizontalVertex a (mkVec3 0 0 1) κ
    ∃ i j : Fin 3, i ≠ j ∧
      (∀ m : Fin 3, IsActiveRefLine a m ↔ m = i ∨ m = j) ∧
      v i true - v j true = v j false - v i false ∧
      v j true - v i false = v i true - v j false ∧
      taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane =
        segment ℝ (v i true) (v j true) ∪ segment ℝ (v j true) (v i false) ∪
        segment ℝ (v i false) (v j false) ∪ segment ℝ (v j false) (v i true) := by
  have ha_ne : a ≠ 0 := fun hz ↦ by simp [hz] at ha2
  have hex : ∃ k : Fin 3, HasActiveDistCoord a k := by
    by_contra hno; push Not at hno
    have hi := (not_hasActiveDistCoord_iff ha_ne).mp hno
    rcases hst with (h0 | h1) | ⟨_, k, htd⟩
    · exact hi.2.1 0 h0
    · exact hi.2.1 1 h1
    · exact hi.2.2 k htd
  obtain ⟨k, hk⟩ := hex
  have hact : ∀ m : Fin 3,
      IsActiveRefLine a m ↔ m = (otherCoords k).1 ∨ m = (otherCoords k).2 := fun m ↦ by
    rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk m]; fin_cases k <;> fin_cases m <;> decide
  exact ⟨(otherCoords k).1, (otherCoords k).2, (otherCoords_ne k).2.2, hact,
    horizontalPlane_opposite_edges_parallel ha2 κ _ _ true true,
    horizontalPlane_opposite_edges_parallel ha2 κ _ _ true false,
    horizontalPlane_section_eq_quad_of_two_active ha2 hκ (otherCoords_ne k).2.2 hact⟩

/-- When `a` lies on a coordinate axis in `S` (`a 0 = 0` or `a 1 = 0`) with `a 2 = 1` and `κ > 0`,
exactly two reference lines are active and `C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` is a taxicab rhombus whose
four edges all have equal taxicab length `sideLen > 0`
(`2 * κ` when `|a 0| + |a 1| ≤ 1`, and `κ * (|a 0| + |a 1| + 1)` when `|a 0| + |a 1| > 1`). -/
theorem horizontalPlane_rhombus_of_axis {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (haxis : a 0 = 0 ∨ a 1 = 0) {κ : ℝ} (hκ : 0 < κ) :
    let sideLen := if |a 0| + |a 1| ≤ 1 then 2 * κ else κ * (|a 0| + |a 1| + 1)
    let v := nonhorizontalVertex a (mkVec3 0 0 1) κ
    0 < sideLen ∧
    ∃ i j : Fin 3, i ≠ j ∧
      (∀ m : Fin 3, IsActiveRefLine a m ↔ m = i ∨ m = j) ∧
      (∀ s₁ s₂ : Bool, dist (v i s₁) (v j s₂) = sideLen) ∧
      taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane =
        segment ℝ (v i true) (v j true) ∪ segment ℝ (v j true) (v i false) ∪
        segment ℝ (v i false) (v j false) ∪ segment ℝ (v j false) (v i true) := by
  intro sideLen v
  have hside_pos : 0 < sideLen := by
    dsimp only [sideLen]; split_ifs
    · linarith
    · exact mul_pos hκ (by linarith [abs_nonneg (a 0), abs_nonneg (a 1)])
  refine ⟨hside_pos, ?_⟩
  by_cases hle : |a 0| + |a 1| ≤ 1
  · have hside : sideLen = 2 * κ := ite_eq_left_iff.mpr fun h ↦ absurd hle h
    have hk2 : HasActiveDistCoord a 2 := by
      have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext m; fin_cases m <;> simp
      rw [hasActiveDistCoord_def]; dsimp only
      rw [dominates_def, transitionallyDominates_def, hf2, Finset.sum_pair (by decide),
        ha2, abs_one]
      exact (lt_or_eq_of_le hle).imp id Eq.symm
    have hact : ∀ m : Fin 3, IsActiveRefLine a m ↔ m = 0 ∨ m = 1 := fun m ↦ by
      rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk2 m]; fin_cases m <;> decide
    refine ⟨0, 1, by decide, hact, fun s₁ s₂ ↦ ?_,
      horizontalPlane_section_eq_quad_of_two_active ha2 hκ (by decide) hact⟩
    rw [hside, show v 0 s₁ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 0 s₁,
      show v 1 s₂ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 1 s₂, dist_taxicab_fin3]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_one,
      mkVec3_zero, mkVec3_one, mkVec3_two, mul_one, mul_zero, add_zero, sub_self, abs_zero,
      add_sub_cancel_left]
    rw [show a 1 - (a 1 + signReal s₂ * κ) = -(signReal s₂ * κ) by ring, abs_neg, abs_mul,
      abs_mul, abs_signReal, abs_signReal, abs_of_pos hκ]; ring
  · have hgt : 1 < |a 0| + |a 1| := lt_of_not_ge hle
    have hside : sideLen = κ * (|a 0| + |a 1| + 1) := ite_eq_right_iff.mpr fun h ↦ absurd h hle
    have h2not : ¬ (Dominates a 2 ∨ TransitionallyDominates a 2) := by
      have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext m; fin_cases m <;> simp
      rw [dominates_def, transitionallyDominates_def, hf2, Finset.sum_pair (by decide),
        ha2, abs_one]; rintro (h | h) <;> linarith
    rcases haxis with ha0 | ha1
    · have ha1_gt : 1 < |a 1| := by simpa [ha0] using hgt
      have h0not : ¬ (Dominates a 0 ∨ TransitionallyDominates a 0) := by
        have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
        rw [dominates_def, transitionallyDominates_def, hf0, Finset.sum_pair (by decide), ha0,
          ha2, abs_zero, abs_one]; rintro (h | h) <;> linarith
      have hk1 : HasActiveDistCoord a 1 := by
        have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext m; fin_cases m <;> simp
        exact ⟨h2not, h0not, Or.inl (by
          rw [dominates_def, hf1, Finset.sum_pair (by decide), ha0, ha2, abs_zero, abs_one,
            zero_add]; exact ha1_gt)⟩
      have hact : ∀ m : Fin 3, IsActiveRefLine a m ↔ m = 0 ∨ m = 2 := fun m ↦ by
        rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk1 m]; fin_cases m <;> decide
      refine ⟨0, 2, by decide, hact, fun s₁ s₂ ↦ ?_,
        horizontalPlane_section_eq_quad_of_two_active ha2 hκ (by decide) hact⟩
      rw [hside, show v 0 s₁ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 0 s₁,
        show v 2 s₂ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 2 s₂, dist_taxicab_fin3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_zero, refDirection_two,
        mkVec3_zero, mkVec3_one, mkVec3_two, ha0, mul_one, mul_zero, add_zero, sub_self,
        abs_zero, add_sub_cancel_left, abs_mul, abs_signReal, one_mul, abs_of_pos hκ]
      rw [show a 1 - (a 1 + signReal s₂ * κ * a 1) = -(signReal s₂ * κ * a 1) by ring,
        abs_neg, abs_mul, abs_mul, abs_signReal, abs_of_pos hκ, one_mul]; ring
    · have ha0_gt : 1 < |a 0| := by simpa [ha1] using hgt
      have hk0 : HasActiveDistCoord a 0 := by
        have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
        exact ⟨h2not, Or.inl (by
          rw [dominates_def, hf0, Finset.sum_pair (by decide), ha1, ha2, abs_zero, abs_one,
            zero_add]; exact ha0_gt)⟩
      have hact : ∀ m : Fin 3, IsActiveRefLine a m ↔ m = 1 ∨ m = 2 := fun m ↦ by
        rw [isActiveRefLine_of_hasActiveDistCoord ha2 hk0 m]; fin_cases m <;> decide
      refine ⟨1, 2, by decide, hact, fun s₁ s₂ ↦ ?_,
        horizontalPlane_section_eq_quad_of_two_active ha2 hκ (by decide) hact⟩
      rw [hside, show v 1 s₁ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 1 s₁,
        show v 2 s₂ = _ from horizontalPlane_nonhorizontalVertex ha2 κ 2 s₂, dist_taxicab_fin3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, refDirection_one, refDirection_two,
        mkVec3_zero, mkVec3_one, mkVec3_two, ha1, mul_one, mul_zero, add_zero, sub_self,
        abs_zero, add_sub_cancel_left, abs_mul, abs_signReal, one_mul, abs_of_pos hκ]
      rw [show a 0 - (a 0 + signReal s₂ * κ * a 0) = -(signReal s₂ * κ * a 0) by ring,
        abs_neg, abs_mul, abs_mul, abs_signReal, abs_of_pos hκ, one_mul]; ring

/-- When `ℓ_a` is intermediate (`a 2 = 1`, `κ > 0`), all three reference lines are active, the six
vertices `v^{i±}` are pairwise distinct, opposite edges are parallel, and
`C(ℓ_a, P_{(0,0,1)}, κ) ∩ S` equals the union of the six adjacent-vertex segments forming the
hexagon. -/
theorem horizontalPlane_hexagon_of_intermediate {a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hi : IsIntermediateLine a) {κ : ℝ} (hκ : 0 < κ) :
    let v := nonhorizontalVertex a (mkVec3 0 0 1) κ
    (∀ i : Fin 3, IsActiveRefLine a i) ∧
    (∀ (i j : Fin 3) (s t : Bool), v i s = v j t → i = j ∧ s = t) ∧
    (∀ (i j : Fin 3) (d₁ d₂ : Bool), AreAdjacentRays a i d₁ j d₂ →
      AreAdjacentRays a i (!d₁) j (!d₂) ∧ v i d₁ - v j d₂ = v j (!d₂) - v i (!d₁)) ∧
    ∃ s₀ s₁ : Bool,
      taxicabCone a (mkVec3 0 0 1) κ ∩ slicingPlane =
        segment ℝ (v 0 s₀) (v 2 true) ∪ segment ℝ (v 2 true) (v 1 s₁) ∪
        segment ℝ (v 1 s₁) (v 0 (!s₀)) ∪ segment ℝ (v 0 (!s₀)) (v 2 false) ∪
        segment ℝ (v 2 false) (v 1 (!s₁)) ∪ segment ℝ (v 1 (!s₁)) (v 0 s₀) := by
  have ha_ne := all_ne_zero_of_no_dom_fin3 hi.2.1 hi.2.2
  refine ⟨fun i ↦ isActiveRefLine_of_intermediate (by simp [ha2]) hi i, ?_,
    fun i j d₁ d₂ hadj ↦
      ⟨areAdjacentRays_neg ha2 hadj, horizontalPlane_opposite_edges_parallel ha2 κ i j d₁ d₂⟩, ?_⟩
  · intro i j s t heq
    rw [horizontalPlane_nonhorizontalVertex ha2 κ, horizontalPlane_nonhorizontalVertex ha2 κ] at heq
    have hdiff := add_left_cancel heq
    have h0 := congrArg (· 0) hdiff; have h1 := congrArg (· 1) hdiff
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 ⊢ <;>
      simp only [refDirection_zero, refDirection_one, refDirection_two, mkVec3_smul, mkVec3_zero,
        mkVec3_one, signReal_true, signReal_false, one_mul, neg_one_mul, mul_one, mul_zero] at h0 h1
    all_goals first
      | exact ⟨rfl, rfl⟩
      | linarith
      | exact absurd ((mul_eq_zero.mp (by linarith : κ * a 0 = 0)).resolve_left hκ.ne') (ha_ne 0)
      | exact absurd ((mul_eq_zero.mp (by linarith : κ * a 1 = 0)).resolve_left hκ.ne') (ha_ne 1)
  · obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Bool, 0 < signReal s₀ * a 0 :=
      (lt_or_gt_of_ne (ha_ne 0)).elim (fun h ↦ ⟨false, by simp; linarith⟩)
        (fun h ↦ ⟨true, by simp; linarith⟩)
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Bool, 0 < signReal s₁ * a 1 :=
      (lt_or_gt_of_ne (ha_ne 1)).elim (fun h ↦ ⟨false, by simp; linarith⟩)
        (fun h ↦ ⟨true, by simp; linarith⟩)
    have h02 : ∀ d₀ d₂ : Bool,
        AreAdjacentRays a 0 d₀ 2 d₂ ↔ (d₀ = s₀ ∧ d₂ = true) ∨ (d₀ = !s₀ ∧ d₂ = false) :=
      fun d₀ d₂ ↦ by
        rw [areAdjacentRays_intermediate_zero_two ha2 hi, mul_pos_iff,
          signReal_mul_pos_iff_eq hs₀, signReal_mul_neg_iff_eq_not hs₀]; cases d₂ <;> simp
    have h12 : ∀ d₁ d₂ : Bool,
        AreAdjacentRays a 1 d₁ 2 d₂ ↔ (d₁ = s₁ ∧ d₂ = true) ∨ (d₁ = !s₁ ∧ d₂ = false) :=
      fun d₁ d₂ ↦ by
        rw [areAdjacentRays_intermediate_one_two ha2 hi, mul_pos_iff,
          signReal_mul_pos_iff_eq hs₁, signReal_mul_neg_iff_eq_not hs₁]; cases d₂ <;> simp
    have h01 : ∀ d₀ d₁ : Bool,
        AreAdjacentRays a 0 d₀ 1 d₁ ↔ (d₀ = s₀ ∧ d₁ = !s₁) ∨ (d₀ = !s₀ ∧ d₁ = s₁) :=
      fun d₀ d₁ ↦ by
        rw [areAdjacentRays_intermediate_zero_one ha2 hi, mul_neg_iff,
          signReal_mul_pos_iff_eq hs₀, signReal_mul_neg_iff_eq_not hs₀,
          signReal_mul_pos_iff_eq hs₁, signReal_mul_neg_iff_eq_not hs₁]
    have hcov : ∀ (m : Fin 3) (s : Bool), IsActiveRefLine a m →
        ∃ (n : Fin 3) (t : Bool), AreAdjacentRays a m s n t := fun m s _ ↦ by
      fin_cases m
      · cases s <;> cases s₀ <;> first
          | exact ⟨2, true, (h02 _ true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          | exact ⟨2, false, (h02 _ false).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      · cases s <;> cases s₁ <;> first
          | exact ⟨2, true, (h12 _ true).mpr (Or.inl ⟨rfl, rfl⟩)⟩
          | exact ⟨2, false, (h12 _ false).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      · cases s
        · exact ⟨0, !s₀, areAdjacentRays_symm ((h02 (!s₀) false).mpr (Or.inr ⟨rfl, rfl⟩))⟩
        · exact ⟨0, s₀, areAdjacentRays_symm ((h02 s₀ true).mpr (Or.inl ⟨rfl, rfl⟩))⟩
    refine ⟨s₀, s₁, ?_⟩
    rw [horizontalPlane_section_eq_iUnion_segments ha2 hκ hcov]
    ext x; simp only [mem_iUnion, mem_union, Prod.exists]
    constructor
    · rintro ⟨p₁, d₁, p₂, d₂, hadj, hx⟩
      fin_cases p₁ <;> fin_cases p₂
      · exact absurd rfl hadj.2.2.1
      · rcases (h01 d₁ d₂).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [segment_symm] at hx
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · rcases (h02 d₁ d₂).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
        · exact Or.inl (Or.inl (Or.inr hx))
      · rcases (h01 d₂ d₁).mp (areAdjacentRays_symm hadj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr hx
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact absurd rfl hadj.2.2.1
      · rcases (h12 d₁ d₂).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [segment_symm] at hx
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
        · exact Or.inl (Or.inr hx)
      · rcases (h02 d₂ d₁).mp (areAdjacentRays_symm hadj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rw [segment_symm] at hx
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
        · exact Or.inl (Or.inl (Or.inr hx))
      · rcases (h12 d₂ d₁).mp (areAdjacentRays_symm hadj) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
        · exact Or.inl (Or.inr hx)
      · exact absurd rfl hadj.2.2.1
    · rintro (((((hx | hx) | hx) | hx) | hx) | hx)
      · exact ⟨0, s₀, 2, true, (h02 s₀ true).mpr (Or.inl ⟨rfl, rfl⟩), hx⟩
      · exact ⟨2, true, 1, s₁, areAdjacentRays_symm ((h12 s₁ true).mpr (Or.inl ⟨rfl, rfl⟩)), hx⟩
      · exact ⟨1, s₁, 0, !s₀, areAdjacentRays_symm ((h01 (!s₀) s₁).mpr (Or.inr ⟨rfl, rfl⟩)), hx⟩
      · exact ⟨0, !s₀, 2, false, (h02 (!s₀) false).mpr (Or.inr ⟨rfl, rfl⟩), hx⟩
      · exact ⟨2, false, 1, !s₁,
          areAdjacentRays_symm ((h12 (!s₁) false).mpr (Or.inr ⟨rfl, rfl⟩)), hx⟩
      · exact ⟨1, !s₁, 0, s₀, areAdjacentRays_symm ((h01 s₀ (!s₁)).mpr (Or.inl ⟨rfl, rfl⟩)), hx⟩

end HorizontalDefiningPlane

section PerpendicularRegion

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def mkEuc2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem mkEuc2_def (x y : ℝ) : mkEuc2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
theorem mkEuc2_zero (x y : ℝ) : mkEuc2 x y 0 = x := by rfl

@[simp]
theorem mkEuc2_one (x y : ℝ) : mkEuc2 x y 1 = y := by rfl

@[simp]
theorem mkEuc2_eq_iff (x y u v : ℝ) : mkEuc2 x y = mkEuc2 u v ↔ x = u ∧ y = v :=
  ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_euc2_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Coordinate characterization of open Euclidean balls in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_ball_euc2_iff {p c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ ball c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 < r ^ 2 := by
  rw [mem_ball, ← dist_euc2_sq]
  refine ⟨fun h ↦ by nlinarith [dist_nonneg (x := p) (y := c)], fun h ↦ ?_⟩
  by_contra hge; push Not at hge; nlinarith [dist_nonneg (x := p) (y := c)]

/-- The union of the four off-center open Euclidean disks of radius `1 / (2κ)` centered at
`(±1/(2κ), 0)` and `(0, ±1/(2κ))` in `ℝ²`. -/
noncomputable def perpFourDisks (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (mkEuc2 (1 / (2 * κ)) 0) (1 / (2 * κ)) ∪
  ball (mkEuc2 0 (1 / (2 * κ))) (1 / (2 * κ)) ∪
  ball (mkEuc2 (-(1 / (2 * κ))) 0) (1 / (2 * κ)) ∪
  ball (mkEuc2 0 (-(1 / (2 * κ)))) (1 / (2 * κ))

theorem perpFourDisks_def (κ : ℝ) :
    perpFourDisks κ =
      ball (mkEuc2 (1 / (2 * κ)) 0) (1 / (2 * κ)) ∪
      ball (mkEuc2 0 (1 / (2 * κ))) (1 / (2 * κ)) ∪
      ball (mkEuc2 (-(1 / (2 * κ))) 0) (1 / (2 * κ)) ∪
      ball (mkEuc2 0 (-(1 / (2 * κ)))) (1 / (2 * κ)) := by rfl

/-- The open Euclidean disk `B^E_{1/√κ}(0, 0)` centered at the origin in `ℝ²`. -/
noncomputable def perpOriginDisk (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball (mkEuc2 0 0) (1 / Real.sqrt κ)

theorem perpOriginDisk_def (κ : ℝ) :
    perpOriginDisk κ = ball (mkEuc2 0 0) (1 / Real.sqrt κ) := by rfl

/-- The open square `(-1/κ, 1/κ) × (-1/κ, 1/κ)` in `ℝ²`. -/
def perpOpenSquare (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| < 1 / κ ∧ |p 1| < 1 / κ}

theorem perpOpenSquare_def (κ : ℝ) :
    perpOpenSquare κ = {p | |p 0| < 1 / κ ∧ |p 1| < 1 / κ} := by rfl

@[simp]
theorem mem_perpOpenSquare_iff {κ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ perpOpenSquare κ ↔ |p 0| < 1 / κ ∧ |p 1| < 1 / κ := by rfl

/-- The parameter region `U_κ ⊆ ℝ²` characterizing elliptic sections when `A = a` and `A 2 = 1`. -/
noncomputable def perpEllipseRegion (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if κ < 1 then perpFourDisks κ ∪ perpOriginDisk κ else perpOpenSquare κ ∩ perpOriginDisk κ

theorem perpEllipseRegion_def (κ : ℝ) :
    perpEllipseRegion κ =
      if κ < 1 then perpFourDisks κ ∪ perpOriginDisk κ
      else perpOpenSquare κ ∩ perpOriginDisk κ := by
  rfl

theorem isOpen_perpFourDisks (κ : ℝ) : IsOpen (perpFourDisks κ) := by
  rw [perpFourDisks_def]
  exact ((isOpen_ball.union isOpen_ball).union isOpen_ball).union isOpen_ball

theorem isOpen_perpOriginDisk (κ : ℝ) : IsOpen (perpOriginDisk κ) := by
  rw [perpOriginDisk_def]; exact isOpen_ball

theorem isOpen_perpOpenSquare (κ : ℝ) : IsOpen (perpOpenSquare κ) := by
  rw [perpOpenSquare_def]
  exact (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs continuous_const)

theorem isOpen_perpEllipseRegion (κ : ℝ) : IsOpen (perpEllipseRegion κ) := by
  rw [perpEllipseRegion_def]
  split_ifs
  · exact (isOpen_perpFourDisks κ).union (isOpen_perpOriginDisk κ)
  · exact (isOpen_perpOpenSquare κ).inter (isOpen_perpOriginDisk κ)

/-- Algebraic characterization of `perpFourDisks κ` for `κ > 0`. -/
theorem mem_perpFourDisks_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ perpFourDisks κ ↔ p 0 ^ 2 + p 1 ^ 2 < max (|p 0|) (|p 1|) / κ := by
  have hr : 0 ≤ 1 / (2 * κ) := by positivity
  rw [perpFourDisks_def]
  simp only [mem_union, mem_ball_euc2_iff hr, mkEuc2_zero, mkEuc2_one, sub_zero, sub_neg_eq_add]
  have h1 : ∀ u v : ℝ, (u - 1 / (2 * κ)) ^ 2 + v ^ 2 < (1 / (2 * κ)) ^ 2 ↔
      u ^ 2 + v ^ 2 < u / κ := fun u v ↦ by
    have hmul : 2 * (1 / (2 * κ)) * u = u / κ := by field_simp [hκ.ne']
    constructor <;> intro h <;> linarith [sq_sub_sq u (1 / (2 * κ))]
  have h2 : ∀ u v : ℝ, (u + 1 / (2 * κ)) ^ 2 + v ^ 2 < (1 / (2 * κ)) ^ 2 ↔
      u ^ 2 + v ^ 2 < (-u) / κ := fun u v ↦ by
    have hmul : 2 * (1 / (2 * κ)) * u = u / κ := by field_simp [hκ.ne']
    have hneg : (-u) / κ = -(u / κ) := neg_div κ u
    constructor <;> intro h <;> linarith
  rw [h1 (p 0) (p 1), show (p 0) ^ 2 + (p 1 - 1 / (2 * κ)) ^ 2 =
      (p 1 - 1 / (2 * κ)) ^ 2 + (p 0) ^ 2 by ring, h1 (p 1) (p 0),
    h2 (p 0) (p 1), show (p 0) ^ 2 + (p 1 + 1 / (2 * κ)) ^ 2 =
      (p 1 + 1 / (2 * κ)) ^ 2 + (p 0) ^ 2 by ring, h2 (p 1) (p 0),
    add_comm (p 1 ^ 2) (p 0 ^ 2)]
  simp only [lt_div_iff₀ hκ, lt_max_iff, lt_abs]
  tauto

/-- Algebraic characterization of `perpOriginDisk κ` for `κ > 0`. -/
theorem mem_perpOriginDisk_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ perpOriginDisk κ ↔ p 0 ^ 2 + p 1 ^ 2 < 1 / κ := by
  have hr : 0 ≤ 1 / Real.sqrt κ := by positivity
  rw [perpOriginDisk_def, mem_ball_euc2_iff hr, mkEuc2_zero, mkEuc2_one, sub_zero, sub_zero,
    div_pow, one_pow, Real.sq_sqrt hκ.le]

/-- Algebraic characterization of `perpEllipseRegion κ` when `0 < κ < 1`. -/
theorem mem_perpEllipseRegion_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ perpEllipseRegion κ ↔ p 0 ^ 2 + p 1 ^ 2 < max (max (|p 0|) (|p 1|)) 1 / κ := by
  rw [perpEllipseRegion_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ1 h, mem_union,
    mem_perpFourDisks_iff hκ, mem_perpOriginDisk_iff hκ]
  simp only [lt_div_iff₀ hκ, lt_max_iff]

/-- Algebraic characterization of `perpEllipseRegion κ` when `1 ≤ κ`. -/
theorem mem_perpEllipseRegion_of_one_le {κ : ℝ} (hκ : 1 ≤ κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ perpEllipseRegion κ ↔ max (|p 0|) (|p 1|) < 1 / κ ∧ p 0 ^ 2 + p 1 ^ 2 < 1 / κ := by
  have hpos : 0 < κ := by linarith
  rw [perpEllipseRegion_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ),
    mem_inter_iff, mem_perpOpenSquare_iff, mem_perpOriginDisk_iff hpos, max_lt_iff]

private lemma sq_sum_le_two_mul_max_sq (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 ^ 2 + p 1 ^ 2 ≤ 2 * max (|p 0|) (|p 1|) ^ 2 := by
  have h0 : p 0 ^ 2 ≤ max (|p 0|) (|p 1|) ^ 2 := by
    rw [← sq_abs (p 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (p 0), le_max_left (|p 0|) (|p 1|)]) (le_max_left _ _)
  have h1 : p 1 ^ 2 ≤ max (|p 0|) (|p 1|) ^ 2 := by
    rw [← sq_abs (p 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (p 1), le_max_right (|p 0|) (|p 1|)])
      (le_max_right _ _)
  linarith

private lemma euc2_max_pos_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ mkEuc2 0 0) :
    0 < max (|p 0|) (|p 1|) := by
  by_contra hle; push Not at hle
  apply hp; ext i; fin_cases i
  · exact abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
  · exact abs_nonpos_iff.mp ((le_max_right _ _).trans hle)

private lemma radial_shrink_dist (p : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    let θ := min (1 / 2 : ℝ) (ε / (2 * (‖p‖ + 1)))
    0 < θ ∧ θ < 1 ∧ dist p ((1 - θ) • p) < ε := by
  intro θ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨hθ0, hθ1, ?_⟩
  rw [dist_eq_norm, show p - (1 - θ) • p = θ • p by module, norm_smul, Real.norm_eq_abs,
    abs_of_pos hθ0]
  have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (ε / (2 * (‖p‖ + 1))))
    (norm_nonneg p)
  have h2 : (ε / (2 * (‖p‖ + 1))) * ‖p‖ < ε / 2 := by
    calc (ε / (2 * (‖p‖ + 1))) * ‖p‖ = (ε / 2) * (‖p‖ / (‖p‖ + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by positivity)).mpr (by linarith [norm_nonneg p])) (by positivity)
      _ = ε / 2 := mul_one _
  linarith

/-- Closure of `perpEllipseRegion κ` when `0 < κ < 1`. -/
theorem mem_closure_perpEllipseRegion_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closure (perpEllipseRegion κ) ↔
      p 0 ^ 2 + p 1 ^ 2 ≤ max (max (|p 0|) (|p 1|)) 1 / κ := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ^ 2 + q 1 ^ 2 ≤ max (max (|q 0|) (|q 1|)) 1 / κ}
  have hK_closed : IsClosed K :=
    isClosed_le (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2)
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦
        max (max (|q 0|) (|q 1|)) 1 / κ)
  change p ∈ closure (perpEllipseRegion κ) ↔ p ∈ K
  constructor
  · exact fun hp ↦ closure_minimal (fun q hq ↦
      ((mem_perpEllipseRegion_of_lt_one hκ hκ1).mp hq).le) hK_closed hp
  · intro hp; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨hθ0, hθ1, hdist⟩ := radial_shrink_dist p hε
    set θ := min (1 / 2 : ℝ) (ε / (2 * (‖p‖ + 1)))
    refine ⟨(1 - θ) • p, ?_, hdist⟩
    rw [mem_perpEllipseRegion_of_lt_one hκ hκ1]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ1)]
    have hsq : ((1 - θ) * p 0) ^ 2 + ((1 - θ) * p 1) ^ 2 =
        (1 - θ) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have hM_pos : 0 < max (max (|p 0|) (|p 1|)) 1 / κ :=
      div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hκ
    have hmax_le : (1 - θ) * max (max (|p 0|) (|p 1|)) 1 ≤
        max (max ((1 - θ) * |p 0|) ((1 - θ) * |p 1|)) 1 := by
      rw [← mul_max_of_nonneg _ _ (sub_nonneg.mpr hθ1.le),
        mul_max_of_nonneg _ _ (sub_nonneg.mpr hθ1.le)]
      exact max_le_iff.mpr ⟨le_max_left _ _,
        le_trans (by linarith : (1 - θ) * 1 ≤ 1) (le_max_right _ _)⟩
    have h1 := mul_le_mul_of_nonneg_left hp (sq_nonneg (1 - θ))
    have h2 : (1 - θ) ^ 2 * (max (max (|p 0|) (|p 1|)) 1 / κ) <
        (1 - θ) * (max (max (|p 0|) (|p 1|)) 1 / κ) :=
      mul_lt_mul_of_pos_right (by nlinarith) hM_pos
    have h3 : (1 - θ) * (max (max (|p 0|) (|p 1|)) 1 / κ) ≤
        max (max ((1 - θ) * |p 0|) ((1 - θ) * |p 1|)) 1 / κ := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hmax_le hκ.le
    linarith

/-- Frontier `∂ U_κ` when `0 < κ < 1`. -/
theorem mem_frontier_perpEllipseRegion_of_lt_one {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (perpEllipseRegion κ) ↔
      p 0 ^ 2 + p 1 ^ 2 = max (max (|p 0|) (|p 1|)) 1 / κ := by
  rw [(isOpen_perpEllipseRegion κ).frontier_eq, mem_sdiff,
    mem_closure_perpEllipseRegion_of_lt_one hκ hκ1, mem_perpEllipseRegion_of_lt_one hκ hκ1, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Closure of `perpEllipseRegion κ` when `1 ≤ κ`. -/
theorem mem_closure_perpEllipseRegion_of_one_le {κ : ℝ} (hκ : 1 ≤ κ)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closure (perpEllipseRegion κ) ↔
      max (|p 0|) (|p 1|) ≤ 1 / κ ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 1 / κ := by
  have hq : 0 < 1 / κ := one_div_pos.mpr (by linarith)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | max (|q 0|) (|q 1|) ≤ 1 / κ ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1 / κ}
  have hK_closed : IsClosed K :=
    (isClosed_le (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ max (|q 0|) (|q 1|))
      continuous_const).inter
    (isClosed_le (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2)
      continuous_const)
  change p ∈ closure (perpEllipseRegion κ) ↔ p ∈ K
  constructor
  · exact fun hp ↦ closure_minimal (fun q hq ↦ by
      have h := (mem_perpEllipseRegion_of_one_le hκ).mp hq; exact ⟨h.1.le, h.2.le⟩) hK_closed hp
  · rintro ⟨hm, hs⟩; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨hθ0, hθ1, hdist⟩ := radial_shrink_dist p hε
    set θ := min (1 / 2 : ℝ) (ε / (2 * (‖p‖ + 1)))
    refine ⟨(1 - θ) • p, ?_, hdist⟩
    rw [mem_perpEllipseRegion_of_one_le hκ]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ1),
      ← mul_max_of_nonneg _ _ (sub_nonneg.mpr hθ1.le)]
    refine ⟨by nlinarith, ?_⟩
    have hsq : ((1 - θ) * p 0) ^ 2 + ((1 - θ) * p 1) ^ 2 =
        (1 - θ) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have hsq_lt : (1 - θ) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (1 - θ)]

/-- Frontier `∂ U_κ` when `1 ≤ κ`. -/
theorem mem_frontier_perpEllipseRegion_of_one_le {κ : ℝ} (hκ : 1 ≤ κ)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (perpEllipseRegion κ) ↔
      (max (|p 0|) (|p 1|) ≤ 1 / κ ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 1 / κ) ∧
      (max (|p 0|) (|p 1|) = 1 / κ ∨ p 0 ^ 2 + p 1 ^ 2 = 1 / κ) := by
  rw [(isOpen_perpEllipseRegion κ).frontier_eq, mem_sdiff,
    mem_closure_perpEllipseRegion_of_one_le hκ, mem_perpEllipseRegion_of_one_le hκ]
  constructor
  · rintro ⟨⟨hm, hs⟩, hnot⟩
    refine ⟨⟨hm, hs⟩, ?_⟩
    by_contra hor; push Not at hor
    exact hnot ⟨lt_of_le_of_ne hm hor.1, lt_of_le_of_ne hs hor.2⟩
  · rintro ⟨⟨hm, hs⟩, heq | heq⟩
    · exact ⟨⟨hm, hs⟩, fun h ↦ by linarith [h.1]⟩
    · exact ⟨⟨hm, hs⟩, fun h ↦ by linarith [h.2]⟩

/-- Closure of `perpFourDisks κ` for `κ > 0`. -/
theorem mem_closure_perpFourDisks_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closure (perpFourDisks κ) ↔ p 0 ^ 2 + p 1 ^ 2 ≤ max (|p 0|) (|p 1|) / κ := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ^ 2 + q 1 ^ 2 ≤ max (|q 0|) (|q 1|) / κ}
  have hK_closed : IsClosed K :=
    isClosed_le (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2)
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ max (|q 0|) (|q 1|) / κ)
  change p ∈ closure (perpFourDisks κ) ↔ p ∈ K
  constructor
  · exact fun hp ↦ closure_minimal (fun q hq ↦ ((mem_perpFourDisks_iff hκ).mp hq).le) hK_closed hp
  · intro hp; rw [Metric.mem_closure_iff]; intro ε hε
    by_cases hp0 : p = mkEuc2 0 0
    · let δ := min (ε / 2) (1 / (2 * κ))
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨mkEuc2 δ 0, ?_, ?_⟩
      · rw [mem_perpFourDisks_iff hκ, mkEuc2_zero, mkEuc2_one, abs_zero, abs_of_pos hδ0,
          max_eq_left hδ0.le]
        have hlt : δ < 1 / κ := lt_of_le_of_lt (min_le_right _ _)
          (by rw [div_lt_div_iff₀ (by positivity) hκ]; linarith)
        have hsq : δ ^ 2 < δ / κ := by
          rw [sq, show δ / κ = δ * (1 / κ) by ring]; exact mul_lt_mul_of_pos_left hlt hδ0
        linarith
      · rw [hp0]
        have hd2 : dist (mkEuc2 0 0) (mkEuc2 δ 0) ^ 2 = δ ^ 2 := by rw [dist_euc2_sq]; simp
        have hd : dist (mkEuc2 0 0) (mkEuc2 δ 0) = δ := by
          nlinarith [dist_nonneg (x := mkEuc2 0 0) (y := mkEuc2 δ 0)]
        rw [hd]; exact (min_le_left _ _).trans_lt (by linarith)
    · have hm_pos : 0 < max (|p 0|) (|p 1|) := euc2_max_pos_of_ne_zero hp0
      obtain ⟨hθ0, hθ1, hdist⟩ := radial_shrink_dist p hε
      set θ := min (1 / 2 : ℝ) (ε / (2 * (‖p‖ + 1)))
      refine ⟨(1 - θ) • p, ?_, hdist⟩
      rw [mem_perpFourDisks_iff hκ]
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ1),
        ← mul_max_of_nonneg _ _ (sub_nonneg.mpr hθ1.le)]
      have hsq : ((1 - θ) * p 0) ^ 2 + ((1 - θ) * p 1) ^ 2 =
          (1 - θ) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by ring
      have hmul_div : (1 - θ) * max (|p 0|) (|p 1|) / κ =
          (1 - θ) * (max (|p 0|) (|p 1|) / κ) := mul_div_assoc _ _ _
      nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (1 - θ)),
        mul_lt_mul_of_pos_right (by nlinarith : (1 - θ) ^ 2 < 1 - θ) (div_pos hm_pos hκ)]

/-- Frontier of `perpFourDisks κ` for `κ > 0`. -/
theorem mem_frontier_perpFourDisks_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (perpFourDisks κ) ↔ p 0 ^ 2 + p 1 ^ 2 = max (|p 0|) (|p 1|) / κ := by
  rw [(isOpen_perpFourDisks κ).frontier_eq, mem_sdiff, mem_closure_perpFourDisks_iff hκ,
    mem_perpFourDisks_iff hκ, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Closure of `perpOriginDisk κ` for `κ > 0`. -/
theorem mem_closure_perpOriginDisk_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closure (perpOriginDisk κ) ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 / κ := by
  have hr : 0 < 1 / Real.sqrt κ := by positivity
  rw [perpOriginDisk_def, closure_ball _ hr.ne', mem_closedBall]
  have hsq : dist p (mkEuc2 0 0) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [dist_euc2_sq]; simp
  have hr2 : (1 / Real.sqrt κ) ^ 2 = 1 / κ := by rw [div_pow, one_pow, Real.sq_sqrt hκ.le]
  rw [← hsq, ← hr2]
  refine ⟨fun h ↦ by nlinarith [dist_nonneg (x := p) (y := mkEuc2 0 0)], fun h ↦ ?_⟩
  by_contra hgt; push Not at hgt; nlinarith [dist_nonneg (x := p) (y := mkEuc2 0 0)]

/-- Frontier of `perpOriginDisk κ` for `κ > 0`. -/
theorem mem_frontier_perpOriginDisk_iff {κ : ℝ} (hκ : 0 < κ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (perpOriginDisk κ) ↔ p 0 ^ 2 + p 1 ^ 2 = 1 / κ := by
  rw [(isOpen_perpOriginDisk κ).frontier_eq, mem_sdiff, mem_closure_perpOriginDisk_iff hκ,
    mem_perpOriginDisk_iff hκ, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Counterexample to the literal origin-disk inclusion remark for `0 < κ < 1/2`: the origin
`(0, 0)` lies in `perpOriginDisk κ` but not in `perpFourDisks κ`, so
`perpOriginDisk κ ⊆ perpFourDisks κ` fails, `perpFourDisks κ ∪ perpOriginDisk κ ≠ perpFourDisks κ`,
and `(0, 0) ∈ frontier (perpFourDisks κ) \ frontier (perpEllipseRegion κ)`. -/
theorem not_perpOriginDisk_subset_perpFourDisks {κ : ℝ} (hκ : 0 < κ) (hκhalf : κ < 1 / 2) :
    mkEuc2 0 0 ∈ perpOriginDisk κ ∧
    mkEuc2 0 0 ∉ perpFourDisks κ ∧
    ¬ (perpOriginDisk κ ⊆ perpFourDisks κ) ∧
    perpFourDisks κ ∪ perpOriginDisk κ ≠ perpFourDisks κ ∧
    mkEuc2 0 0 ∈ frontier (perpFourDisks κ) ∧
    mkEuc2 0 0 ∉ frontier (perpEllipseRegion κ) := by
  have hκ1 : κ < 1 := by linarith
  have h0_orig : mkEuc2 0 0 ∈ perpOriginDisk κ := by rw [mem_perpOriginDisk_iff hκ]; simp [hκ]
  have h0_four : mkEuc2 0 0 ∉ perpFourDisks κ := by rw [mem_perpFourDisks_iff hκ]; simp
  have hnot_sub : ¬ (perpOriginDisk κ ⊆ perpFourDisks κ) := fun h ↦ h0_four (h h0_orig)
  have hunion_ne : perpFourDisks κ ∪ perpOriginDisk κ ≠ perpFourDisks κ := fun h ↦
    hnot_sub (by rw [← h]; exact subset_union_right)
  have h0_fr_four : mkEuc2 0 0 ∈ frontier (perpFourDisks κ) := by
    rw [mem_frontier_perpFourDisks_iff hκ]; simp
  have h0_fr_U : mkEuc2 0 0 ∉ frontier (perpEllipseRegion κ) := by
    rw [mem_frontier_perpEllipseRegion_of_lt_one hκ hκ1]; simp [hκ.ne]
  exact ⟨h0_orig, h0_four, hnot_sub, hunion_ne, h0_fr_four, h0_fr_U⟩

/-- Concrete counterexample witness at `κ = 1 / 4` (`0 < 1 / 4 < 1 / 2`) for the origin-disk
inclusion remark. -/
theorem not_perpOriginDisk_subset_perpFourDisks_quarter :
    ¬ (perpOriginDisk (1 / 4) ⊆ perpFourDisks (1 / 4)) ∧
    perpFourDisks (1 / 4) ∪ perpOriginDisk (1 / 4) ≠ perpFourDisks (1 / 4) := by
  have h := not_perpOriginDisk_subset_perpFourDisks (κ := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- Sharp repair for `0 < κ ≤ 1/2`: the punctured origin disk `perpOriginDisk κ \ {(0, 0)}` is
contained in `perpFourDisks κ`. -/
theorem perpOriginDisk_diff_zero_subset_perpFourDisks {κ : ℝ} (hκ : 0 < κ) (hκhalf : κ ≤ 1 / 2) :
    perpOriginDisk κ \ {mkEuc2 0 0} ⊆ perpFourDisks κ := by
  intro p ⟨hp_orig, hp_ne⟩
  rw [mem_perpOriginDisk_iff hκ] at hp_orig
  rw [mem_perpFourDisks_iff hκ]
  have hp_ne' : p ≠ mkEuc2 0 0 := fun h ↦ hp_ne (mem_singleton_iff.mpr h)
  have hm_pos : 0 < max (|p 0|) (|p 1|) := euc2_max_pos_of_ne_zero hp_ne'
  have hp_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    simp [h0, h1] at hm_pos
  set m := max (|p 0|) (|p 1|)
  have hsum_le := sq_sum_le_two_mul_max_sq p
  have hsq_lt : (p 0 ^ 2 + p 1 ^ 2) ^ 2 < (m / κ) ^ 2 := by
    have h1 : (p 0 ^ 2 + p 1 ^ 2) ^ 2 < (1 / κ) * (2 * m ^ 2) :=
      calc (p 0 ^ 2 + p 1 ^ 2) ^ 2
        _ = (p 0 ^ 2 + p 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := sq _
        _ < (1 / κ) * (p 0 ^ 2 + p 1 ^ 2) := mul_lt_mul_of_pos_right hp_orig hp_pos
        _ ≤ (1 / κ) * (2 * m ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2 : (1 / κ) * (2 * m ^ 2) ≤ (m / κ) ^ 2 := by
      rw [div_pow, show (1 / κ) * (2 * m ^ 2) = (2 * κ * m ^ 2) / κ ^ 2 by field_simp [hκ.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg m]) (sq_nonneg κ)
    exact lt_of_lt_of_le h1 h2
  have hmq_pos : 0 < m / κ := div_pos hm_pos hκ
  by_contra hge; push Not at hge; nlinarith

/-- For `0 < κ ≤ 1/2`, `perpEllipseRegion κ` is `perpFourDisks κ` with `(0, 0)` inserted. -/
theorem perpEllipseRegion_eq_insert_zero_perpFourDisks {κ : ℝ} (hκ : 0 < κ) (hκhalf : κ ≤ 1 / 2) :
    perpEllipseRegion κ = insert (mkEuc2 0 0) (perpFourDisks κ) := by
  have hκ1 : κ < 1 := by linarith
  rw [perpEllipseRegion_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ1 h]
  ext p
  simp only [mem_union, mem_insert_iff]
  constructor
  · rintro (h4 | horig)
    · exact Or.inr h4
    · by_cases hp0 : p = mkEuc2 0 0
      · exact Or.inl hp0
      · exact Or.inr (perpOriginDisk_diff_zero_subset_perpFourDisks hκ hκhalf ⟨horig, hp0⟩)
  · rintro (rfl | h4)
    · exact Or.inr (by rw [mem_perpOriginDisk_iff hκ]; simp [hκ])
    · exact Or.inl h4

/-- Sharp boundary repair for `0 < κ ≤ 1/2`: `∂ U_κ` equals `∂(perpFourDisks κ) \ {(0, 0)}`. -/
theorem frontier_perpEllipseRegion_eq_diff_zero {κ : ℝ} (hκ : 0 < κ) (hκhalf : κ ≤ 1 / 2) :
    frontier (perpEllipseRegion κ) = frontier (perpFourDisks κ) \ {mkEuc2 0 0} := by
  have hκ1 : κ < 1 := by linarith
  ext p
  rw [mem_sdiff, mem_singleton_iff, mem_frontier_perpEllipseRegion_of_lt_one hκ hκ1,
    mem_frontier_perpFourDisks_iff hκ]
  set m := max (|p 0|) (|p 1|)
  have hsum_le := sq_sum_le_two_mul_max_sq p
  have hinv_ge : 2 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
  constructor
  · intro heq
    have hm1 : 1 ≤ m := by
      by_contra hlt; push Not at hlt
      rw [max_eq_right hlt.le] at heq
      nlinarith [sq_nonneg m, le_trans (abs_nonneg (p 0)) (le_max_left (|p 0|) (|p 1|))]
    have hp_ne : p ≠ mkEuc2 0 0 := fun h0 ↦ by simp [h0, m] at hm1; linarith
    exact ⟨by rwa [max_eq_left hm1] at heq, hp_ne⟩
  · rintro ⟨heq, hp_ne⟩
    have hm_pos : 0 < m := euc2_max_pos_of_ne_zero hp_ne
    have hmul : m * (1 / κ) ≤ m * (2 * m) := by
      have : m / κ ≤ 2 * m ^ 2 := heq ▸ hsum_le
      linarith [show m * (1 / κ) = m / κ by ring]
    have h2m : 1 / κ ≤ 2 * m := le_of_mul_le_mul_left hmul hm_pos
    rwa [max_eq_left (by linarith : 1 ≤ m)]

/-- For `0 < κ < 1/2`, the boundary circle `∂(perpOriginDisk κ)` is disjoint from `∂ U_κ`. -/
theorem disjoint_frontier_perpOriginDisk_perpEllipseRegion {κ : ℝ} (hκ : 0 < κ)
    (hκhalf : κ < 1 / 2) :
    Disjoint (frontier (perpOriginDisk κ)) (frontier (perpEllipseRegion κ)) := by
  have hκ1 : κ < 1 := by linarith
  rw [disjoint_left]
  intro p hp_orig hp_U
  rw [mem_frontier_perpOriginDisk_iff hκ] at hp_orig
  rw [mem_frontier_perpEllipseRegion_of_lt_one hκ hκ1] at hp_U
  set m := max (|p 0|) (|p 1|)
  have hsum_le := sq_sum_le_two_mul_max_sq p
  have hm_nonneg : 0 ≤ m := le_trans (abs_nonneg (p 0)) (le_max_left _ _)
  have hinv_gt : 2 < 1 / κ := by rw [lt_div_iff₀ hκ]; linarith
  have hm_gt : 1 < m := by nlinarith
  have hlt : 1 / κ < max m 1 / κ :=
    div_lt_div_of_pos_right (lt_of_lt_of_le hm_gt (le_max_left _ _)) hκ
  linarith

/-- Complementary inclusion for `κ ≥ 2` (in particular `κ > 2`): the open square
`perpOpenSquare κ` is contained in the origin disk `perpOriginDisk κ`. -/
theorem perpOpenSquare_subset_perpOriginDisk {κ : ℝ} (hκ : 2 ≤ κ) :
    perpOpenSquare κ ⊆ perpOriginDisk κ := by
  have hpos : 0 < κ := by linarith
  intro p ⟨h0, h1⟩
  rw [mem_perpOriginDisk_iff hpos]
  have h0sq : p 0 ^ 2 < (1 / κ) ^ 2 := by
    rw [← sq_abs (p 0)]; exact sq_lt_sq' (by linarith [abs_nonneg (p 0)]) h0
  have h1sq : p 1 ^ 2 < (1 / κ) ^ 2 := by
    rw [← sq_abs (p 1)]; exact sq_lt_sq' (by linarith [abs_nonneg (p 1)]) h1
  have h2le : 2 * (1 / κ) ^ 2 ≤ 1 / κ := by
    rw [div_pow, one_pow, show 2 * (1 / κ ^ 2) = 2 / κ ^ 2 by ring,
      show 1 / κ = κ / κ ^ 2 by field_simp [hpos.ne']]
    exact div_le_div_of_nonneg_right hκ (sq_nonneg κ)
  linarith

/-- For `κ ≥ 2`, `perpEllipseRegion κ` reduces to `perpOpenSquare κ`. -/
theorem perpEllipseRegion_eq_perpOpenSquare {κ : ℝ} (hκ : 2 ≤ κ) :
    perpEllipseRegion κ = perpOpenSquare κ := by
  rw [perpEllipseRegion_def, ite_eq_right_iff.mpr fun h ↦ by linarith]
  exact inter_eq_left.mpr (perpOpenSquare_subset_perpOriginDisk hκ)

/-- For `κ ≥ 2`, `∂ U_κ = ∂(perpOpenSquare κ)`. -/
theorem frontier_perpEllipseRegion_eq_frontier_perpOpenSquare {κ : ℝ} (hκ : 2 ≤ κ) :
    frontier (perpEllipseRegion κ) = frontier (perpOpenSquare κ) := by
  rw [perpEllipseRegion_eq_perpOpenSquare hκ]

/-- For `κ > 2`, the boundary circle `∂(perpOriginDisk κ)` is disjoint from `∂ U_κ`. -/
theorem disjoint_frontier_perpOriginDisk_perpEllipseRegion_of_two_lt {κ : ℝ} (hκ : 2 < κ) :
    Disjoint (frontier (perpOriginDisk κ)) (frontier (perpEllipseRegion κ)) := by
  have hpos : 0 < κ := by linarith
  have h1k : 0 < 1 / κ := div_pos one_pos hpos
  rw [disjoint_left]
  intro p hp_orig hp_U
  rw [mem_frontier_perpOriginDisk_iff hpos] at hp_orig
  have hm := ((mem_frontier_perpEllipseRegion_of_one_le (by linarith)).mp hp_U).1.1
  have h0sq : p 0 ^ 2 ≤ (1 / κ) ^ 2 := by
    rw [← sq_abs (p 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) ((le_max_left _ _).trans hm)
  have h1sq : p 1 ^ 2 ≤ (1 / κ) ^ 2 := by
    rw [← sq_abs (p 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) ((le_max_right _ _).trans hm)
  have h2lt : 2 * (1 / κ) ^ 2 < 1 / κ := by
    rw [div_pow, one_pow, show 2 * (1 / κ ^ 2) = 2 / κ ^ 2 by ring,
      show 1 / κ = κ / κ ^ 2 by field_simp [hpos.ne']]
    exact div_lt_div_of_pos_right hκ (sq_pos_of_pos hpos)
  linarith

end PerpendicularRegion

section PerpendicularConeTheorem

/-- The parameter condition `A ∈ 𝒫'` with `δ = 1` is equivalent to `A 2 = 1`. -/
theorem mem_planeAltParamSpace_and_delta_one_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    A ∈ planeAltParamSpace ∧ planeDelta A = 1 ↔ A 2 = 1 :=
  ⟨fun ⟨hA, hδ⟩ ↦ by rw [← planeDelta_eq_of_mem_altParamSpace hA, hδ],
   fun hA2 ↦ ⟨Or.inl hA2, by rw [planeDelta_def, hA2]; simp⟩⟩

/-- Every perpendicular cone `C(ℓ_A, P_A, κ)` with `A 2 = 1` is nondegenerate (`A · A ≥ 1 > 0`). -/
theorem isNondegenerateCone_self_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    IsNondegenerateCone A A := by
  rw [isNondegenerateCone_def, hA2]; nlinarith [sq_nonneg (A 0), sq_nonneg (A 1)]

private lemma planeMaxNorm_of_z_eq_one {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    planeMaxNorm A = max (max (|A 0|) (|A 1|)) 1 := by
  rw [planeMaxNorm_def, hA2, abs_one, max_assoc]

private lemma abs_coneLinearVal_self_refDirection (A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    |coneLinearVal A (refDirection A i)| =
      match i with | 0 => |A 0| | 1 => |A 1| | 2 => A 0 ^ 2 + A 1 ^ 2 := by
  rw [coneLinearVal_refDirection]
  fin_cases i
  · rfl
  · rfl
  · dsimp only [Fin.reduceFinMk]
    rw [show A 0 * A 0 + A 1 * A 1 = A 0 ^ 2 + A 1 ^ 2 by ring, abs_of_nonneg (by positivity)]

private lemma perp_max_active_refDirection {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1) :
    (∀ i : Fin 3, |coneLinearVal A (refDirection A i)| ≤
      max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2)) ∧
    ∃ i : Fin 3, IsActiveRefLine A i ∧
      |coneLinearVal A (refDirection A i)| =
        max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) := by
  have hle : ∀ i : Fin 3, |coneLinearVal A (refDirection A i)| ≤
      max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) := fun i ↦ by
    rw [abs_coneLinearVal_self_refDirection]
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  refine ⟨hle, ?_⟩
  have hA_ne : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord A k
  · obtain ⟨k, hk⟩ := hex
    have hdom := dominates_or_transitionallyDominates_of_hasActiveDistCoord hk
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk hdom
    · have hf0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext m; fin_cases m <;> simp
      have h0ge : |A 1| + 1 ≤ |A 0| := hdom.elim
        (fun hd ↦ by
          rw [dominates_def, hf0, Finset.sum_pair (by decide), hA2, abs_one] at hd; linarith)
        (fun htd ↦ by
          rw [transitionallyDominates_def, hf0, Finset.sum_pair (by decide), hA2,
            abs_one] at htd; linarith)
      have hm_le : max (|A 0|) (|A 1|) ≤ A 0 ^ 2 + A 1 ^ 2 := by
        have h1 : |A 0| ≤ A 0 ^ 2 := by rw [← sq_abs (A 0)]; nlinarith [abs_nonneg (A 1)]
        exact max_le (by linarith [sq_nonneg (A 1)]) (by linarith [sq_nonneg (A 1)])
      refine ⟨2, (isActiveRefLine_of_hasActiveDistCoord hA2 hk 2).mpr (by decide), ?_⟩
      rw [abs_coneLinearVal_self_refDirection, max_eq_right hm_le]
    · have hf1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext m; fin_cases m <;> simp
      have h1ge : |A 0| + 1 ≤ |A 1| := hdom.elim
        (fun hd ↦ by
          rw [dominates_def, hf1, Finset.sum_pair (by decide), hA2, abs_one] at hd; linarith)
        (fun htd ↦ by
          rw [transitionallyDominates_def, hf1, Finset.sum_pair (by decide), hA2,
            abs_one] at htd; linarith)
      have hm_le : max (|A 0|) (|A 1|) ≤ A 0 ^ 2 + A 1 ^ 2 := by
        have h1 : |A 1| ≤ A 1 ^ 2 := by rw [← sq_abs (A 1)]; nlinarith [abs_nonneg (A 0)]
        exact max_le (by linarith [sq_nonneg (A 0)]) (by linarith [sq_nonneg (A 0)])
      refine ⟨2, (isActiveRefLine_of_hasActiveDistCoord hA2 hk 2).mpr (by decide), ?_⟩
      rw [abs_coneLinearVal_self_refDirection, max_eq_right hm_le]
    · have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext m; fin_cases m <;> simp
      have hsum : |A 0| + |A 1| ≤ 1 := hdom.elim
        (fun hd ↦ by
          rw [dominates_def, hf2, Finset.sum_pair (by decide), hA2, abs_one] at hd; linarith)
        (fun htd ↦ by
          rw [transitionallyDominates_def, hf2, Finset.sum_pair (by decide), hA2,
            abs_one] at htd; linarith)
      have hs_le : A 0 ^ 2 + A 1 ^ 2 ≤ max (|A 0|) (|A 1|) :=
        calc A 0 ^ 2 + A 1 ^ 2
          _ = |A 0| * |A 0| + |A 1| * |A 1| := by rw [← sq_abs (A 0), ← sq_abs (A 1), sq, sq]
          _ ≤ |A 0| * max (|A 0|) (|A 1|) + |A 1| * max (|A 0|) (|A 1|) := by
              nlinarith [abs_nonneg (A 0), abs_nonneg (A 1),
                le_max_left (|A 0|) (|A 1|), le_max_right (|A 0|) (|A 1|)]
          _ = (|A 0| + |A 1|) * max (|A 0|) (|A 1|) := by ring
          _ ≤ max (|A 0|) (|A 1|) := by
              nlinarith [le_trans (abs_nonneg (A 0)) (le_max_left (|A 0|) (|A 1|))]
      rw [max_eq_left hs_le]
      rcases max_choice (|A 0|) (|A 1|) with h0 | h1
      · exact ⟨0, (isActiveRefLine_of_hasActiveDistCoord hA2 hk 0).mpr (by decide),
          by rw [abs_coneLinearVal_self_refDirection]; exact h0.symm⟩
      · exact ⟨1, (isActiveRefLine_of_hasActiveDistCoord hA2 hk 1).mpr (by decide),
          by rw [abs_coneLinearVal_self_refDirection]; exact h1.symm⟩
  · push Not at hex
    have hact := isActiveRefLine_of_intermediate (by simp [hA2])
      ((not_hasActiveDistCoord_iff hA_ne).mp hex)
    rcases max_choice (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) with hm | hs
    · rcases max_choice (|A 0|) (|A 1|) with h0 | h1
      · exact ⟨0, hact 0, by rw [abs_coneLinearVal_self_refDirection, hm, h0]⟩
      · exact ⟨1, hact 1, by rw [abs_coneLinearVal_self_refDirection, hm, h1]⟩
    · exact ⟨2, hact 2, by rw [abs_coneLinearVal_self_refDirection, hs]⟩

private lemma perp_max_lt_iff_mem {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) < planeMaxNorm A / κ ↔
      mkEuc2 (A 0) (A 1) ∈ perpEllipseRegion κ := by
  rw [planeMaxNorm_of_z_eq_one hA2]
  set m := max (|A 0|) (|A 1|)
  by_cases hκ1 : κ < 1
  · rw [mem_perpEllipseRegion_of_lt_one hκ hκ1, mkEuc2_zero, mkEuc2_one, max_lt_iff]
    have hm_lt : m < max m 1 / κ := by
      rw [lt_div_iff₀ hκ]
      nlinarith [le_max_left m 1, le_max_right m 1,
        le_trans (abs_nonneg (A 0)) (le_max_left (|A 0|) (|A 1|))]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm_lt, h⟩⟩
  · have hge1 : 1 ≤ κ := not_lt.mp hκ1
    rw [mem_perpEllipseRegion_of_one_le hge1, mkEuc2_zero, mkEuc2_one, max_lt_iff]
    constructor
    · rintro ⟨hm_lt, hs_lt⟩
      have hm_lt1 : m < 1 := by
        by_contra h1m; push Not at h1m
        rw [max_eq_left h1m, lt_div_iff₀ hκ] at hm_lt; nlinarith
      rw [max_eq_right hm_lt1.le] at hm_lt hs_lt; exact ⟨hm_lt, hs_lt⟩
    · rintro ⟨hm_lt, hs_lt⟩
      have hinv_le : 1 / κ ≤ 1 := by rw [div_le_one hκ]; exact hge1
      rw [max_eq_right (hm_lt.trans_le hinv_le).le]; exact ⟨hm_lt, hs_lt⟩

private lemma perp_max_le_iff_mem_closure {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) ≤ planeMaxNorm A / κ ↔
      mkEuc2 (A 0) (A 1) ∈ closure (perpEllipseRegion κ) := by
  rw [planeMaxNorm_of_z_eq_one hA2]
  set m := max (|A 0|) (|A 1|)
  set s := A 0 ^ 2 + A 1 ^ 2
  by_cases hκ1 : κ < 1
  · rw [mem_closure_perpEllipseRegion_of_lt_one hκ hκ1, mkEuc2_zero, mkEuc2_one, max_le_iff]
    have hm_le : m ≤ max m 1 / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith [le_max_left m 1, le_max_right m 1,
        le_trans (abs_nonneg (A 0)) (le_max_left (|A 0|) (|A 1|))]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm_le, h⟩⟩
  · have hge1 : 1 ≤ κ := not_lt.mp hκ1
    rw [mem_closure_perpEllipseRegion_of_one_le hge1, mkEuc2_zero, mkEuc2_one, max_le_iff]
    constructor
    · rintro ⟨hm_le, hs_le⟩
      have hm_le1 : m ≤ 1 := by
        by_contra h1m; push Not at h1m
        rw [max_eq_left h1m.le, le_div_iff₀ hκ] at hs_le
        have hm2_le : m ^ 2 ≤ s := by
          rcases max_choice (|A 0|) (|A 1|) with h0 | h1
          · rw [show m = |A 0| from h0, sq_abs]; linarith [sq_nonneg (A 1)]
          · rw [show m = |A 1| from h1, sq_abs]; linarith [sq_nonneg (A 0)]
        nlinarith
      rw [max_eq_right hm_le1] at hm_le hs_le; exact ⟨hm_le, hs_le⟩
    · rintro ⟨hm_le, hs_le⟩
      have hinv_le : 1 / κ ≤ 1 := by rw [div_le_one hκ]; exact hge1
      rw [max_eq_right (hm_le.trans hinv_le)]; exact ⟨hm_le, hs_le⟩

private lemma perp_max_eq_iff_mem_frontier {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) = planeMaxNorm A / κ ↔
      mkEuc2 (A 0) (A 1) ∈ frontier (perpEllipseRegion κ) := by
  rw [(isOpen_perpEllipseRegion κ).frontier_eq, mem_sdiff,
    ← perp_max_le_iff_mem_closure hA2 hκ, ← perp_max_lt_iff_mem hA2 hκ, not_lt]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

/-- Perpendicular cone ellipse characterization: for `A` with `A 2 = 1` and `κ > 0`,
`C(ℓ_A, P_A, κ) ∩ S` is an ellipse if and only if `(A 0, A 1) ∈ U_κ`. -/
theorem perpCone_isEllipseSection_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    IsEllipseSection (taxicabCone A A κ ∩ slicingPlane) ↔
      mkEuc2 (A 0) (A 1) ∈ perpEllipseRegion κ := by
  have hA : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  have hdeg := isNondegenerateCone_self_of_z_eq_one hA2
  obtain ⟨hle, i₀, hact0, hi0⟩ := perp_max_active_refDirection hA2
  rw [isEllipseSection_iff_all_finite_sameSide hA2 hA hκ hdeg, ← perp_max_lt_iff_mem hA2 hκ]
  constructor
  · intro hall
    obtain ⟨hT, hF, hsame⟩ := hall i₀ hact0
    rw [← hi0]; exact (sameSideOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hsame
  · intro hlt i _
    have hi_lt : |coneLinearVal A (refDirection A i)| < planeMaxNorm A / κ := (hle i).trans_lt hlt
    obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i).mpr hi_lt.ne
    exact ⟨hT, hF, (sameSideOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hi_lt⟩

/-- Perpendicular cone hyperbola characterization: for `A` with `A 2 = 1` and `κ > 0`,
`C(ℓ_A, P_A, κ) ∩ S` is a hyperbola if and only if `(A 0, A 1) ∉ closure U_κ`. -/
theorem perpCone_isHyperbolaSection_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    IsHyperbolaSection (taxicabCone A A κ ∩ slicingPlane) ↔
      mkEuc2 (A 0) (A 1) ∉ closure (perpEllipseRegion κ) := by
  have hA : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  have hdeg := isNondegenerateCone_self_of_z_eq_one hA2
  obtain ⟨hle, i₀, hact0, hi0⟩ := perp_max_active_refDirection hA2
  rw [isHyperbolaSection_iff_exists_oppositeSides hA2 hA hκ hdeg,
    ← perp_max_le_iff_mem_closure hA2 hκ, not_le]
  constructor
  · rintro ⟨i, _, hT, hF, hopp⟩
    exact ((oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp).trans_le (hle i)
  · intro hgt
    have hi_gt : planeMaxNorm A / κ < |coneLinearVal A (refDirection A i₀)| := hi0.symm ▸ hgt
    obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i₀).mpr hi_gt.ne'
    exact ⟨i₀, hact0, hT, hF, (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hi_gt⟩

/-- Perpendicular cone parabola characterization: for `A` with `A 2 = 1` and `κ > 0`,
`C(ℓ_A, P_A, κ) ∩ S` is a parabola if and only if `(A 0, A 1) ∈ ∂ U_κ`. -/
theorem perpCone_isParabolaSection_iff {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) :
    IsParabolaSection (taxicabCone A A κ ∩ slicingPlane) ↔
      mkEuc2 (A 0) (A 1) ∈ frontier (perpEllipseRegion κ) := by
  have hA : A ≠ 0 := fun hz ↦ by simp [hz] at hA2
  have hdeg := isNondegenerateCone_self_of_z_eq_one hA2
  obtain ⟨hle, i₀, hact0, hi0⟩ := perp_max_active_refDirection hA2
  rw [isParabolaSection_iff hA2 hA hκ hdeg, ← perp_max_eq_iff_mem_frontier hA2 hκ]
  constructor
  · rintro ⟨hno, i, _, hinf⟩
    have hge : planeMaxNorm A / κ ≤ max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) :=
      ((exists_isInfiniteVertex_iff hA hκ i).mp hinf) ▸ hle i
    have hle' : max (max (|A 0|) (|A 1|)) (A 0 ^ 2 + A 1 ^ 2) ≤ planeMaxNorm A / κ := by
      by_contra hgt; push Not at hgt
      have hi0_gt : planeMaxNorm A / κ < |coneLinearVal A (refDirection A i₀)| := hi0.symm ▸ hgt
      obtain ⟨hT, hF⟩ := (isFiniteVertex_both_iff hA hκ i₀).mpr hi0_gt.ne'
      exact hno i₀ hact0 ⟨hT, hF,
        (oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mpr hi0_gt⟩
    exact le_antisymm hle' hge
  · intro heq
    refine ⟨fun i _ ⟨hT, hF, hopp⟩ ↦ ?_,
      ⟨i₀, hact0, (exists_isInfiniteVertex_iff hA hκ i₀).mpr (hi0.trans heq)⟩⟩
    linarith [(oppositeSidesOfSlicePlane_vertices_iff hA hκ hdeg hT hF).mp hopp, hle i]

/-- If `(A 0, A 1) ∈ U_κ` (`A 2 = 1`, `κ > 0`), then `C(ℓ_A, P_A, κ) ∩ S` is an ellipse. -/
theorem perpCone_isEllipseSection_of_mem {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) (hp : mkEuc2 (A 0) (A 1) ∈ perpEllipseRegion κ) :
    IsEllipseSection (taxicabCone A A κ ∩ slicingPlane) :=
  (perpCone_isEllipseSection_iff hA2 hκ).mpr hp

/-- If `(A 0, A 1) ∈ ∂ U_κ` (`A 2 = 1`, `κ > 0`), then `C(ℓ_A, P_A, κ) ∩ S` is a parabola. -/
theorem perpCone_isParabolaSection_of_mem_frontier {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hA2 : A 2 = 1)
    {κ : ℝ} (hκ : 0 < κ) (hp : mkEuc2 (A 0) (A 1) ∈ frontier (perpEllipseRegion κ)) :
    IsParabolaSection (taxicabCone A A κ ∩ slicingPlane) :=
  (perpCone_isParabolaSection_iff hA2 hκ).mpr hp

/-- If `(A 0, A 1) ∉ closure U_κ` (`A 2 = 1`, `κ > 0`), then `C(ℓ_A, P_A, κ) ∩ S` is a hyperbola.
-/
theorem perpCone_isHyperbolaSection_of_notMem_closure {A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hA2 : A 2 = 1) {κ : ℝ} (hκ : 0 < κ)
    (hp : mkEuc2 (A 0) (A 1) ∉ closure (perpEllipseRegion κ)) :
    IsHyperbolaSection (taxicabCone A A κ ∩ slicingPlane) :=
  (perpCone_isHyperbolaSection_iff hA2 hκ).mpr hp

/-- Non-degenerate joint-hypothesis witnesses for the horizontal-plane shape classifications
(steep taxicab circle, shallow parallelogram, axis rhombi in both `≤ 1` and `> 1` regimes, and
intermediate hexagon, with `κ = 1`). -/
theorem horizontalPlane_section_witnesses :
    let aS := mkVec3 (3 / 5) (3 / 10) 1
    let aP := mkVec3 (7 / 4) (1 / 2) 1
    let aR₁ := mkVec3 (1 / 2) 0 1
    let aR₂ := mkVec3 (7 / 4) 0 1
    let aH := mkVec3 1 (7 / 4) 1
    (IsSteepLine aS ∧
      taxicabCone aS (mkVec3 0 0 1) 1 ∩ slicingPlane = sphere aS 1 ∩ slicingPlane) ∧
    (IsShallowLine aP ∧ IsEllipseSection (taxicabCone aP (mkVec3 0 0 1) 1 ∩ slicingPlane)) ∧
    ((aR₁ 0 = 0 ∨ aR₁ 1 = 0) ∧ (aR₂ 0 = 0 ∨ aR₂ 1 = 0) ∧
      IsEllipseSection (taxicabCone aR₁ (mkVec3 0 0 1) 1 ∩ slicingPlane) ∧
      IsEllipseSection (taxicabCone aR₂ (mkVec3 0 0 1) 1 ∩ slicingPlane)) ∧
    (IsIntermediateLine aH ∧
      IsEllipseSection (taxicabCone aH (mkVec3 0 0 1) 1 ∩ slicingPlane)) := by
  have hS : IsSteepLine (mkVec3 (3 / 5) (3 / 10) 1) :=
    (isSteepLine_iff_of_z_eq_one (mkVec3_two _ _ _)).mpr (by simp; norm_num)
  have hP : IsShallowLine (mkVec3 (7 / 4) (1 / 2) 1) :=
    (isShallowLine_iff_of_z_eq_one (mkVec3_two _ _ _)).mpr (Or.inl (by simp; norm_num))
  have hH : IsIntermediateLine (mkVec3 1 (7 / 4) 1) :=
    (isIntermediateLine_iff_of_z_eq_one (mkVec3_two _ _ _)).mpr (by simp; norm_num)
  exact ⟨⟨hS, horizontalPlane_section_eq_sphere_of_steep (mkVec3_two _ _ _) hS 1⟩,
    ⟨hP, (horizontalplanethm (mkVec3_two _ _ _) zero_lt_one).1⟩,
    ⟨Or.inr (mkVec3_one _ _ _), Or.inr (mkVec3_one _ _ _),
      (horizontalplanethm (mkVec3_two _ _ _) zero_lt_one).1,
      (horizontalplanethm (mkVec3_two _ _ _) zero_lt_one).1⟩,
    ⟨hH, (horizontalplanethm (mkVec3_two _ _ _) zero_lt_one).1⟩⟩

/-- Non-degenerate joint-hypothesis witnesses for the perpendicular-cone classification across
ellipse, parabola, and hyperbola regimes for both `κ < 1` (`κ = 1 / 2`) and `κ ≥ 1` (`κ = 2`). -/
theorem perpCone_classification_witnesses :
    (mkEuc2 1 0 ∈ perpEllipseRegion (1 / 2) ∧
      IsEllipseSection (taxicabCone (mkVec3 1 0 1) (mkVec3 1 0 1) (1 / 2) ∩ slicingPlane)) ∧
    (mkEuc2 2 0 ∈ frontier (perpEllipseRegion (1 / 2)) ∧
      IsParabolaSection (taxicabCone (mkVec3 2 0 1) (mkVec3 2 0 1) (1 / 2) ∩ slicingPlane)) ∧
    (mkEuc2 3 0 ∉ closure (perpEllipseRegion (1 / 2)) ∧
      IsHyperbolaSection (taxicabCone (mkVec3 3 0 1) (mkVec3 3 0 1) (1 / 2) ∩ slicingPlane)) ∧
    (mkEuc2 (1 / 4) 0 ∈ perpEllipseRegion 2 ∧
      IsEllipseSection (taxicabCone (mkVec3 (1 / 4) 0 1) (mkVec3 (1 / 4) 0 1) 2 ∩ slicingPlane)) ∧
    (mkEuc2 (1 / 2) 0 ∈ frontier (perpEllipseRegion 2) ∧
      IsParabolaSection (taxicabCone (mkVec3 (1 / 2) 0 1) (mkVec3 (1 / 2) 0 1) 2 ∩ slicingPlane)) ∧
    (mkEuc2 1 0 ∉ closure (perpEllipseRegion 2) ∧
      IsHyperbolaSection (taxicabCone (mkVec3 1 0 1) (mkVec3 1 0 1) 2 ∩ slicingPlane)) := by
  have h1 : mkEuc2 1 0 ∈ perpEllipseRegion (1 / 2) :=
    (mem_perpEllipseRegion_of_lt_one (by norm_num) (by norm_num)).mpr
      (by norm_num [mkEuc2_zero, mkEuc2_one])
  have h2 : mkEuc2 2 0 ∈ frontier (perpEllipseRegion (1 / 2)) := by
    simpa using (perp_max_eq_iff_mem_frontier (A := mkVec3 2 0 1)
      (mkVec3_two _ _ _) (by norm_num)).mp (by simp [planeMaxNorm_def]; norm_num)
  have h3 : mkEuc2 3 0 ∉ closure (perpEllipseRegion (1 / 2)) := fun h ↦ by
    have h' := (mem_closure_perpEllipseRegion_of_lt_one (by norm_num) (by norm_num)).mp h
    norm_num [mkEuc2_zero, mkEuc2_one] at h'
  have h4 : mkEuc2 (1 / 4) 0 ∈ perpEllipseRegion 2 :=
    (mem_perpEllipseRegion_of_one_le (by norm_num)).mpr (by norm_num [mkEuc2_zero, mkEuc2_one])
  have h5 : mkEuc2 (1 / 2) 0 ∈ frontier (perpEllipseRegion 2) := by
    simpa using (perp_max_eq_iff_mem_frontier (A := mkVec3 (1 / 2) 0 1)
      (mkVec3_two _ _ _) (by norm_num)).mp (by simp [planeMaxNorm_def]; norm_num)
  have h6 : mkEuc2 1 0 ∉ closure (perpEllipseRegion 2) := fun h ↦ by
    have h' := (mem_closure_perpEllipseRegion_of_one_le (by norm_num)).mp h
    norm_num [mkEuc2_zero, mkEuc2_one] at h'
  exact ⟨⟨h1, perpCone_isEllipseSection_of_mem (mkVec3_two _ _ _) (by norm_num)
    (by simpa using h1)⟩,
    ⟨h2, perpCone_isParabolaSection_of_mem_frontier
      (mkVec3_two _ _ _) (by norm_num) (by simpa using h2)⟩,
    ⟨h3, perpCone_isHyperbolaSection_of_notMem_closure
      (mkVec3_two _ _ _) (by norm_num) (by simpa using h3)⟩,
    ⟨h4, perpCone_isEllipseSection_of_mem (mkVec3_two _ _ _) (by norm_num) (by simpa using h4)⟩,
    ⟨h5, perpCone_isParabolaSection_of_mem_frontier
      (mkVec3_two _ _ _) (by norm_num) (by simpa using h5)⟩,
    ⟨h6, perpCone_isHyperbolaSection_of_notMem_closure
      (mkVec3_two _ _ _) (by norm_num) (by simpa using h6)⟩⟩

end PerpendicularConeTheorem

end Papers.arxiv_2207_07865
