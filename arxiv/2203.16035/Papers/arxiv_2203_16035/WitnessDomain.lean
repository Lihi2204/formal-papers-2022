module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Witness Domain, Coarse Partition, and Local Spectral Eigenfunctions

This module constructs the concrete two-dimensional square domain `Ω = (0, 1)²`, its `2 × 2`
coarse partition into square blocks `K_i` of mesh size `H = 1 / 2`, the divergence-free unit
drift `β = e₀`, the local mixed Dirichlet–Neumann eigenfunction `φ(x₀, x₁) = sin(π x₀) sin(π x₁)`
in `H¹₀(Ω)`, and the local spectral gap (`Λ = 1`) Poincaré inequality on each coarse block.

## Main declarations

* `Papers.arxiv_2203_16035.unitSquare`, `Papers.arxiv_2203_16035.coarseCell`:
  open unit square `(0, 1)²` and its four `1/2 × 1/2` coarse sub-squares.
* `Papers.arxiv_2203_16035.unitE0_div_free`, `Papers.arxiv_2203_16035.unitSquare_poincare`:
  weak incompressibility of `β = e₀` and global Poincaré bound (`C_P = 1`) on `(0, 1)²`.
* `Papers.arxiv_2203_16035.examplePhi`, `Papers.arxiv_2203_16035.h10_eigen_eq`,
  `Papers.arxiv_2203_16035.h10_cell_poincare`:
  local eigenfunction `sin(π x₀) sin(π x₁)`, weak spectral identity with `λ = π² / 2`, and
  coarse-cell Poincaré bound `4 ∫_{K_i} v² ≤ ∫_{K_i} |∇v|²`.

## Source correspondence

* `paper2.tex`:
  * Section 1, Section 2, Section 3:
    concrete 2D domain, coarse partition, and spectral verification infrastructure for
    `nonvacuous_convectionDiffusion_system`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

section CoordinateTools

/-- First standard coordinate vector `e₀ ∈ ℝ²`. -/
def unitE0 : Domain2D := PiLp.single 2 (0 : Fin 2) (1 : ℝ)

/-- Second standard coordinate vector `e₁ ∈ ℝ²`. -/
def unitE1 : Domain2D := PiLp.single 2 (1 : Fin 2) (1 : ℝ)

theorem norm_unitE0 : ‖unitE0‖ = 1 := by
  simp [unitE0, PiLp.norm_single]

/-- Measurable isomorphism `(ℝ × ℝ) ≃ᵐ ℝ²`. -/
def pairEquiv2D : (ℝ × ℝ) ≃ᵐ Domain2D :=
  (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem pairEquiv2D_apply_zero (p : ℝ × ℝ) : pairEquiv2D p 0 = p.1 := by
  simp [pairEquiv2D]

theorem pairEquiv2D_apply_one (p : ℝ × ℝ) : pairEquiv2D p 1 = p.2 := by
  simp [pairEquiv2D]

private theorem pairEquiv2D_eq_add_e1 (y : ℝ) :
    (fun s : ℝ ↦ pairEquiv2D (s, y)) = fun s ↦ y • unitE1 + s • unitE0 := by
  funext s
  ext i
  fin_cases i <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one, unitE0, unitE1]

private theorem pairEquiv2D_eq_add_e2 (x : ℝ) :
    (fun t : ℝ ↦ pairEquiv2D (x, t)) = fun t ↦ x • unitE0 + t • unitE1 := by
  funext t
  ext i
  fin_cases i <;> simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one, unitE0, unitE1]

/-- Continuity of horizontal coordinate slices `(s ↦ (s, y))` in `ℝ²`. -/
theorem continuous_pair_coord0 (y : ℝ) : Continuous (fun s : ℝ ↦ pairEquiv2D (s, y)) := by
  rw [pairEquiv2D_eq_add_e1 y]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Continuity of vertical coordinate slices `(t ↦ (x, t))` in `ℝ²`. -/
theorem continuous_pair_coord1 (x : ℝ) : Continuous (fun t : ℝ ↦ pairEquiv2D (x, t)) := by
  rw [pairEquiv2D_eq_add_e2 x]
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem measurePreserving_pairEquiv2D :
    MeasurePreserving pairEquiv2D (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

theorem volume_coord0_eq_zero (c : ℝ) :
    volume {x : Domain2D | x 0 = c} = 0 := by
  have hmeas : NullMeasurableSet ((fun f : Domain2D ↦ f 0) ⁻¹' {c}) volume :=
    ((measurableSet_singleton c).preimage
      (PiLp.continuous_apply 2 _ 0).measurable).nullMeasurableSet
  have hpre : pairEquiv2D ⁻¹' ((fun f : Domain2D ↦ f 0) ⁻¹' {c}) =
      ({c} : Set ℝ) ×ˢ Set.univ := by
    ext p
    simp [pairEquiv2D_apply_zero]
  change volume ((fun f : Domain2D ↦ f 0) ⁻¹' {c}) = 0
  rw [← measurePreserving_pairEquiv2D.measure_preimage hmeas, hpre, Measure.prod_prod,
    Real.volume_singleton, zero_mul]

theorem volume_coord1_eq_zero (c : ℝ) :
    volume {x : Domain2D | x 1 = c} = 0 := by
  have hmeas : NullMeasurableSet ((fun f : Domain2D ↦ f 1) ⁻¹' {c}) volume :=
    ((measurableSet_singleton c).preimage
      (PiLp.continuous_apply 2 _ 1).measurable).nullMeasurableSet
  have hpre : pairEquiv2D ⁻¹' ((fun f : Domain2D ↦ f 1) ⁻¹' {c}) =
      Set.univ ×ˢ ({c} : Set ℝ) := by
    ext p
    simp [pairEquiv2D_apply_one]
  change volume ((fun f : Domain2D ↦ f 1) ⁻¹' {c}) = 0
  rw [← measurePreserving_pairEquiv2D.measure_preimage hmeas, hpre, Measure.prod_prod,
    Real.volume_singleton, mul_zero]

/-- Fubini theorem on coordinate rectangles `s ×ˢ t` in `ℝ²` (`x` outer, `y` inner). -/
theorem setIntegral_rect_eq_iterated (s t : Set ℝ) {f : Domain2D → ℝ}
    (hf : IntegrableOn f {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t} volume) :
    (∫ x in {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t}, f x) =
      ∫ x in s, ∫ y in t, f (pairEquiv2D (x, y)) := by
  have hpre : pairEquiv2D ⁻¹' {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t} = s ×ˢ t := by
    ext p
    simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hf' : IntegrableOn (fun p : ℝ × ℝ ↦ f (pairEquiv2D p)) (s ×ˢ t)
      (volume.prod volume) := by
    rw [← hpre]
    exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
      pairEquiv2D.measurableEmbedding).mpr hf
  have hint := measurePreserving_pairEquiv2D.setIntegral_preimage_emb
    pairEquiv2D.measurableEmbedding f {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t}
  rw [hpre] at hint
  rw [← hint]
  exact setIntegral_prod (fun p : ℝ × ℝ ↦ f (pairEquiv2D p)) hf'

/-- Swapped Fubini theorem on coordinate rectangles `s ×ˢ t` in `ℝ²` (`y` outer, `x` inner). -/
theorem setIntegral_rect_eq_iterated_symm (s t : Set ℝ) {f : Domain2D → ℝ}
    (hf : IntegrableOn f {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t} volume) :
    (∫ x in {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t}, f x) =
      ∫ y in t, ∫ x in s, f (pairEquiv2D (x, y)) := by
  have hpre : pairEquiv2D ⁻¹' {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t} = s ×ˢ t := by
    ext p
    simp [pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hf' : IntegrableOn (fun p : ℝ × ℝ ↦ f (pairEquiv2D p)) (s ×ˢ t)
      (volume.prod volume) := by
    rw [← hpre]
    exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
      pairEquiv2D.measurableEmbedding).mpr hf
  have hint := measurePreserving_pairEquiv2D.setIntegral_preimage_emb
    pairEquiv2D.measurableEmbedding f {x : Domain2D | x 0 ∈ s ∧ x 1 ∈ t}
  rw [hpre] at hint
  rw [← hint]
  simp only [IntegrableOn, ← Measure.prod_restrict s t] at hf' ⊢
  exact integral_prod_symm (fun p : ℝ × ℝ ↦ f (pairEquiv2D p)) hf'

end CoordinateTools

section SquareAndCells

/-- Open unit square `Ω = (0, 1)² ⊂ ℝ²`. -/
def unitSquare : Opens Domain2D where
  carrier := {x : Domain2D | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  is_open' := by
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

/-- Membership characterization for `unitSquare` as a set. -/
theorem mem_unitSquare_iff (x : Domain2D) :
    x ∈ (unitSquare : Set Domain2D) ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 :=
  Iff.rfl

/-- Membership characterization for `unitSquare` as an open set. -/
theorem mem_unitSquare (x : Domain2D) :
    x ∈ unitSquare ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 :=
  Iff.rfl

/-- Closed unit square `[0, 1]² ⊂ ℝ²`. -/
def unitSquareClosure : Set Domain2D :=
  {x : Domain2D | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

/-- Membership characterization for `unitSquareClosure`. -/
theorem mem_unitSquareClosure_iff (x : Domain2D) :
    x ∈ unitSquareClosure ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 :=
  Iff.rfl

private theorem isClosed_unitSquareClosure : IsClosed unitSquareClosure := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

theorem unitSquare_subset_unitSquareClosure :
    (unitSquare : Set Domain2D) ⊆ unitSquareClosure :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩

private theorem closure_unitSquare_subset :
    closure (unitSquare : Set Domain2D) ⊆ unitSquareClosure :=
  closure_minimal unitSquare_subset_unitSquareClosure isClosed_unitSquareClosure

theorem unitSquareClosure_subset_closedBall :
    unitSquareClosure ⊆ Metric.closedBall (0 : Domain2D) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.2.1, hx.2.2.2]
    norm_num [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg x]

theorem isCompact_unitSquareClosure : IsCompact unitSquareClosure :=
  (isCompact_closedBall (0 : Domain2D) 2).of_isClosed_subset isClosed_unitSquareClosure
    unitSquareClosure_subset_closedBall

private theorem isBounded_unitSquare : Bornology.IsBounded (unitSquare : Set Domain2D) :=
  (isCompact_closedBall (0 : Domain2D) 2).isBounded.subset
    (unitSquare_subset_unitSquareClosure.trans unitSquareClosure_subset_closedBall)

private theorem inner_unitE0_gradient (φ : Domain2D → ℝ) (x : Domain2D) :
    ⟪unitE0, _root_.gradient φ x⟫_ℝ = fderiv ℝ φ x unitE0 := by
  rw [_root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]

private theorem inner_unitE1_gradient (φ : Domain2D → ℝ) (x : Domain2D) :
    ⟪unitE1, _root_.gradient φ x⟫_ℝ = fderiv ℝ φ x unitE1 := by
  rw [_root_.gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]

theorem unitE0_div_free (φ : 𝓓(unitSquare, ℝ)) :
    ∫ x in (unitSquare : Set Domain2D),
      ⟪unitE0, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ = 0 := by
  have h1 : (∫ x in (unitSquare : Set Domain2D),
      ⟪unitE0, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ) =
      ∫ x : Domain2D, fderiv ℝ (φ : Domain2D → ℝ) x unitE0 := by
    have hsupp : Function.support (fun x ↦ fderiv ℝ (φ : Domain2D → ℝ) x unitE0) ⊆
        (unitSquare : Set Domain2D) := by
      intro x hx
      by_contra hnot
      have hzero : fderiv ℝ (φ : Domain2D → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun hxt ↦ hnot (φ.tsupport_subset (tsupport_fderiv_subset ℝ hxt)))
      exact hx (by simp [hzero])
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
      by_contra fun hne ↦ hx (hsupp (Function.mem_support.mpr hne)))]
    exact setIntegral_congr_fun unitSquare.isOpen.measurableSet fun x _ ↦
      inner_unitE0_gradient (φ : Domain2D → ℝ) x
  rw [h1]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport unitE0

theorem unitSquare_poincare (v : H10 unitSquare) :
    ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquare 2)‖ ≤
      1 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquare 2)‖ := by
  have hslab : ∀ x ∈ (unitSquare : Set Domain2D), x (0 : Fin 2) ∈ Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.1.le, hx.2.1.le⟩
  simpa only [sub_zero, one_mul] using
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab v.2

/-- Left x-coordinate of coarse cell `i` in the `2 × 2` partition of `(0, 1)²`. -/
def cellLeftX : Fin 4 → ℝ
  | 0 => 0 | 1 => 1 / 2 | 2 => 0 | 3 => 1 / 2

/-- Right x-coordinate of coarse cell `i` in the `2 × 2` partition of `(0, 1)²`. -/
def cellRightX : Fin 4 → ℝ
  | 0 => 1 / 2 | 1 => 1 | 2 => 1 / 2 | 3 => 1

/-- Left y-coordinate of coarse cell `i` in the `2 × 2` partition of `(0, 1)²`. -/
def cellLeftY : Fin 4 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 1 / 2 | 3 => 1 / 2

/-- Right y-coordinate of coarse cell `i` in the `2 × 2` partition of `(0, 1)²`. -/
def cellRightY : Fin 4 → ℝ
  | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 1 | 3 => 1

/-- Open x-interval `(cellLeftX i, cellRightX i)` of coarse cell `i`. -/
def cellXInterval (i : Fin 4) : Set ℝ := Ioo (cellLeftX i) (cellRightX i)

/-- Open y-interval `(cellLeftY i, cellRightY i)` of coarse cell `i`. -/
def cellYInterval (i : Fin 4) : Set ℝ := Ioo (cellLeftY i) (cellRightY i)

theorem cellLeftX_eq_zero_or_half (i : Fin 4) :
    cellLeftX i = 0 ∨ cellLeftX i = 1 / 2 := by
  fin_cases i <;> simp [cellLeftX]

theorem cellLeftY_eq_zero_or_half (i : Fin 4) :
    cellLeftY i = 0 ∨ cellLeftY i = 1 / 2 := by
  fin_cases i <;> simp [cellLeftY]

theorem cellXInterval_eq (i : Fin 4) :
    cellXInterval i = Ioo (cellLeftX i) (cellRightX i) := by rfl

theorem cellYInterval_eq (i : Fin 4) :
    cellYInterval i = Ioo (cellLeftY i) (cellRightY i) := by rfl

theorem mem_cellXInterval_iff (i : Fin 4) (t : ℝ) :
    t ∈ cellXInterval i ↔ cellLeftX i < t ∧ t < cellRightX i := by rfl

theorem mem_cellYInterval_iff (i : Fin 4) (t : ℝ) :
    t ∈ cellYInterval i ↔ cellLeftY i < t ∧ t < cellRightY i := by rfl

theorem cellLeftX_lt_right (i : Fin 4) : cellLeftX i < cellRightX i := by
  fin_cases i <;> norm_num [cellLeftX, cellRightX]

theorem cellLeftY_lt_right (i : Fin 4) : cellLeftY i < cellRightY i := by
  fin_cases i <;> norm_num [cellLeftY, cellRightY]

theorem cellWidthX (i : Fin 4) : cellRightX i - cellLeftX i = 1 / 2 := by
  fin_cases i <;> norm_num [cellLeftX, cellRightX]

theorem cellWidthY (i : Fin 4) : cellRightY i - cellLeftY i = 1 / 2 := by
  fin_cases i <;> norm_num [cellLeftY, cellRightY]

/-- Open coarse square cell `K_i ⊂ (0, 1)²` of side length `1 / 2` (`i ∈ Fin 4`). -/
def coarseCell (i : Fin 4) : Opens Domain2D where
  carrier := {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i}
  is_open' :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

theorem coarseCell_mem_iff (i : Fin 4) (x : Domain2D) :
    x ∈ (coarseCell i : Set Domain2D) ↔ x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i :=
  Iff.rfl

theorem pairEquiv2D_mem_coarseCell (i : Fin 4) (p : ℝ × ℝ) :
    pairEquiv2D p ∈ (coarseCell i : Set Domain2D) ↔
      p.1 ∈ cellXInterval i ∧ p.2 ∈ cellYInterval i := by
  rw [coarseCell_mem_iff, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]

theorem coarseCell_le_unitSquare (i : Fin 4) : coarseCell i ≤ unitSquare := by
  intro x hx
  fin_cases i <;>
    simp only [coarseCell, Opens.mem_mk, Set.mem_ofPred_eq, cellXInterval, cellYInterval,
      cellLeftX, cellRightX, cellLeftY, cellRightY, mem_Ioo] at hx <;>
    exact ⟨by linarith [hx.1.1, hx.1.2], by linarith [hx.1.1, hx.1.2],
      by linarith [hx.2.1, hx.2.2], by linarith [hx.2.1, hx.2.2]⟩

theorem coarseCell_disjoint :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (coarseCell i : Set Domain2D) (coarseCell j : Set Domain2D) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j <;>
    first | exact hij rfl |
      (simp only [coarseCell, SetLike.mem_coe, Opens.mem_mk, Set.mem_ofPred_eq,
        cellXInterval, cellYInterval, cellLeftX, cellRightX, cellLeftY, cellRightY,
        mem_Ioo] at hxi hxj
       linarith)

theorem coarseCell_cover :
    volume ((unitSquare : Set Domain2D) \ ⋃ i : Fin 4, (coarseCell i : Set Domain2D)) = 0 := by
  have hsub :
      (unitSquare : Set Domain2D) \ ⋃ i : Fin 4, (coarseCell i : Set Domain2D) ⊆
        {x : Domain2D | x 0 = 1 / 2} ∪ {x : Domain2D | x 1 = 1 / 2} := by
    intro x ⟨hxO, hxU⟩
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or] at hnot
    rcases lt_or_gt_of_ne hnot.1 with hx0l | hx0r <;>
      rcases lt_or_gt_of_ne hnot.2 with hx1l | hx1r
    · exact hxU (mem_iUnion.mpr ⟨0, ⟨⟨hxO.1, hx0l⟩, ⟨hxO.2.2.1, hx1l⟩⟩⟩)
    · exact hxU (mem_iUnion.mpr ⟨2, ⟨⟨hxO.1, hx0l⟩, ⟨hx1r, hxO.2.2.2⟩⟩⟩)
    · exact hxU (mem_iUnion.mpr ⟨1, ⟨⟨hx0r, hxO.2.1⟩, ⟨hxO.2.2.1, hx1l⟩⟩⟩)
    · exact hxU (mem_iUnion.mpr ⟨3, ⟨⟨hx0r, hxO.2.1⟩, ⟨hx1r, hxO.2.2.2⟩⟩⟩)
  refine measure_mono_null hsub ?_
  exact measure_union_null (volume_coord0_eq_zero (1 / 2)) (volume_coord1_eq_zero (1 / 2))

end SquareAndCells

section EigenfunctionAndSpectral

/-- Smooth eigenfunction profile `φ(x₀, x₁) = sin(π x₀) sin(π x₁)`. -/
def examplePhiFun (x : Domain2D) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

theorem examplePhiFun_apply (x : Domain2D) :
    examplePhiFun x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

private def examplePhiGrad (x : Domain2D) : Domain2D :=
  WithLp.toLp 2
    ![Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1),
      Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)]

private theorem examplePhiGrad_apply_zero (x : Domain2D) :
    examplePhiGrad x 0 = Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

private theorem examplePhiGrad_apply_one (x : Domain2D) :
    examplePhiGrad x 1 = Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := rfl

theorem contDiff_examplePhiFun : ContDiff ℝ 1 examplePhiFun := by
  have h0 : ContDiff ℝ 1 (fun x : Domain2D ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le le_top
  have h1 : ContDiff ℝ 1 (fun x : Domain2D ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.of_le le_top
  exact ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul h0)).mul
    ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul h1))

private theorem gradient_examplePhiFun (x : Domain2D) :
    _root_.gradient examplePhiFun x = examplePhiGrad x := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun z : Domain2D ↦ Real.sin (Real.pi * z 0))
      ((Real.cos (Real.pi * x 0) * Real.pi) • p0) x := by
    have hl : HasFDerivAt (fun z : Domain2D ↦ Real.pi * z 0) (Real.pi • p0) x :=
      p0.hasFDerivAt.const_mul Real.pi
    simpa [Function.comp_def, smul_smul, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi * x 0)).comp_hasFDerivAt x hl
  have hd1 : HasFDerivAt (fun z : Domain2D ↦ Real.sin (Real.pi * z 1))
      ((Real.cos (Real.pi * x 1) * Real.pi) • p1) x := by
    have hl : HasFDerivAt (fun z : Domain2D ↦ Real.pi * z 1) (Real.pi • p1) x :=
      p1.hasFDerivAt.const_mul Real.pi
    simpa [Function.comp_def, smul_smul, mul_comm] using
      (Real.hasDerivAt_sin (Real.pi * x 1)).comp_hasFDerivAt x hl
  have hfd : HasFDerivAt examplePhiFun
      (Real.sin (Real.pi * x 0) • ((Real.cos (Real.pi * x 1) * Real.pi) • p1) +
        Real.sin (Real.pi * x 1) • ((Real.cos (Real.pi * x 0) * Real.pi) • p0)) x :=
    hd0.mul hd1
  rw [_root_.gradient, hfd.fderiv]
  apply ext_inner_right ℝ
  intro y
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.coe_proj,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    examplePhiGrad_apply_zero, examplePhiGrad_apply_one]
  ring

private theorem examplePhiRaw_exists :
    ∃ u : TauCeti.W1p volume unitSquare 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict unitSquare] examplePhiFun ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict unitSquare] examplePhiGrad := by
  obtain ⟨u, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitSquare) (p := 2)
      isOpen_univ contDiff_examplePhiFun.contDiffOn isCompact_unitSquareClosure
      unitSquare_subset_unitSquareClosure (Set.subset_univ _)
  refine ⟨u, hval, ?_⟩
  filter_upwards [hgrad] with x hx
  rw [hx, gradient_examplePhiFun]

private def examplePhiRaw : TauCeti.W1p volume unitSquare 2 :=
  examplePhiRaw_exists.choose

private theorem value_examplePhiRaw_ae :
    TauCeti.W1p.value examplePhiRaw =ᵐ[volume.restrict unitSquare] examplePhiFun :=
  examplePhiRaw_exists.choose_spec.1

private theorem gradient_examplePhiRaw_ae :
    TauCeti.W1p.gradient examplePhiRaw =ᵐ[volume.restrict unitSquare] examplePhiGrad :=
  examplePhiRaw_exists.choose_spec.2

private theorem examplePhiFun_eq_zero_of_frontier {x : Domain2D}
    (hx : x ∈ frontier (unitSquare : Set Domain2D)) : examplePhiFun x = 0 := by
  have hcl : x ∈ unitSquareClosure := closure_unitSquare_subset hx.1
  have hno : x ∉ (unitSquare : Set Domain2D) :=
    fun h ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (unitSquare.isOpen.mem_nhds h))
  have hcase : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    by_contra hnot
    push Not at hnot
    exact hno ⟨lt_of_le_of_ne hcl.1 (Ne.symm hnot.1), lt_of_le_of_ne hcl.2.1 hnot.2.1,
      lt_of_le_of_ne hcl.2.2.1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hcl.2.2.2 hnot.2.2.2⟩
  rcases hcase with h | h | h | h <;>
    simp [examplePhiFun, h, Real.sin_zero, Real.sin_pi]

/-- Witness eigenfunction `φ ∈ H¹₀((0, 1)²)` representing `sin(π x₀) sin(π x₁)`. -/
def examplePhi : H10 unitSquare :=
  ⟨examplePhiRaw, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    isBounded_unitSquare contDiff_examplePhiFun.continuous.continuousOn
    (fun _ hx ↦ examplePhiFun_eq_zero_of_frontier hx) value_examplePhiRaw_ae⟩

theorem value_examplePhi_restrict_ae (i : Fin 4) :
    TauCeti.W1p.value (TauCeti.W1p.restrictL (mu := volume) (p := 2)
      (coarseCell_le_unitSquare i) (examplePhi : TauCeti.W1p volume unitSquare 2)) =ᵐ[
        volume.restrict (coarseCell i)] examplePhiFun :=
  (TauCeti.W1p.value_restrictL_ae (coarseCell_le_unitSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i) value_examplePhiRaw_ae)

private theorem gradient_examplePhi_restrict_ae (i : Fin 4) :
    TauCeti.W1p.gradient (TauCeti.W1p.restrictL (mu := volume) (p := 2)
      (coarseCell_le_unitSquare i) (examplePhi : TauCeti.W1p volume unitSquare 2)) =ᵐ[
        volume.restrict (coarseCell i)] examplePhiGrad :=
  (TauCeti.W1p.gradient_restrictL_ae (coarseCell_le_unitSquare i) _).trans
    (ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i) gradient_examplePhiRaw_ae)

/-- Continuity of the gradient of a smooth test function on `U`. -/
theorem continuous_gradient_testFunction {U : Opens Domain2D} (ψ : 𝓓(U, ℝ)) :
    Continuous (_root_.gradient (ψ : Domain2D → ℝ)) :=
  (InnerProductSpace.toDual ℝ Domain2D).symm.continuous.comp
    ((ψ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero)

/-- Directional derivative along the first coordinate axis for a `C¹` function on `ℝ²`. -/
theorem hasDerivAt_coord0 {f : Domain2D → ℝ} (hf : ContDiff ℝ 1 f) (y s : ℝ) :
    HasDerivAt (fun t ↦ f (pairEquiv2D (t, y)))
      (_root_.gradient f (pairEquiv2D (s, y)) 0) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ pairEquiv2D (t, y)) unitE0 s := by
    rw [pairEquiv2D_eq_add_e1 y]
    simpa using ((hasDerivAt_id s).smul_const unitE0).const_add (y • unitE1)
  have hfd : HasFDerivAt f (fderiv ℝ f (pairEquiv2D (s, y))) (pairEquiv2D (s, y)) :=
    (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hderiv : fderiv ℝ f (pairEquiv2D (s, y)) unitE0 =
      _root_.gradient f (pairEquiv2D (s, y)) 0 := by
    rw [← inner_unitE0_gradient, PiLp.inner_apply, Fin.sum_univ_two]
    simp [unitE0]
  simpa only [Function.comp_def, hderiv] using hfd.comp_hasDerivAt s hline

/-- Directional derivative along the second coordinate axis for a `C¹` function on `ℝ²`. -/
theorem hasDerivAt_coord1 {f : Domain2D → ℝ} (hf : ContDiff ℝ 1 f) (x s : ℝ) :
    HasDerivAt (fun t ↦ f (pairEquiv2D (x, t)))
      (_root_.gradient f (pairEquiv2D (x, s)) 1) s := by
  have hline : HasDerivAt (fun t : ℝ ↦ pairEquiv2D (x, t)) unitE1 s := by
    rw [pairEquiv2D_eq_add_e2 x]
    simpa using ((hasDerivAt_id s).smul_const unitE1).const_add (x • unitE0)
  have hfd : HasFDerivAt f (fderiv ℝ f (pairEquiv2D (x, s))) (pairEquiv2D (x, s)) :=
    (hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hderiv : fderiv ℝ f (pairEquiv2D (x, s)) unitE1 =
      _root_.gradient f (pairEquiv2D (x, s)) 1 := by
    rw [← inner_unitE1_gradient, PiLp.inner_apply, Fin.sum_univ_two]
    simp [unitE1]
  simpa only [Function.comp_def, hderiv] using hfd.comp_hasDerivAt s hline

/-- Vanishing of a test function in `𝓓(U, ℝ)` outside `U`. -/
theorem testFunction_eq_zero_of_notMem {U : Opens Domain2D} (ψ : 𝓓(U, ℝ)) {x : Domain2D}
    (hx : x ∉ (U : Set Domain2D)) : (ψ : Domain2D → ℝ) x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (ψ.tsupport_subset hxt))

private theorem cos_pi_half_eq_zero : Real.cos (Real.pi * (1 / 2)) = 0 := by
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]

private theorem pairEquiv2D_notMem_left0 (y : ℝ) :
    pairEquiv2D (0, y) ∉ (unitSquare : Set Domain2D) := fun h ↦ by
  have h0 : (0 : ℝ) < pairEquiv2D (0, y) 0 := h.1
  rw [pairEquiv2D_apply_zero] at h0
  exact lt_irrefl _ h0

private theorem pairEquiv2D_notMem_right1 (y : ℝ) :
    pairEquiv2D (1, y) ∉ (unitSquare : Set Domain2D) := fun h ↦ by
  have h0 : pairEquiv2D (1, y) 0 < 1 := h.2.1
  rw [pairEquiv2D_apply_zero] at h0
  exact lt_irrefl _ h0

private theorem pairEquiv2D_notMem_bot0 (x : ℝ) :
    pairEquiv2D (x, 0) ∉ (unitSquare : Set Domain2D) := fun h ↦ by
  have h1 : (0 : ℝ) < pairEquiv2D (x, 0) 1 := h.2.2.1
  rw [pairEquiv2D_apply_one] at h1
  exact lt_irrefl _ h1

private theorem pairEquiv2D_notMem_top1 (x : ℝ) :
    pairEquiv2D (x, 1) ∉ (unitSquare : Set Domain2D) := fun h ↦ by
  have h1 : pairEquiv2D (x, 1) 1 < 1 := h.2.2.2
  rw [pairEquiv2D_apply_one] at h1
  exact lt_irrefl _ h1

private theorem testFunction_leftX_cos_mul_eq_zero (i : Fin 4) (y : ℝ)
    (ψ : 𝓓(unitSquare, ℝ)) :
    Real.pi * Real.cos (Real.pi * cellLeftX i) * Real.sin (Real.pi * y) *
      (ψ : Domain2D → ℝ) (pairEquiv2D (cellLeftX i, y)) = 0 := by
  fin_cases i <;> dsimp [cellLeftX] <;>
    first
    | (rw [cos_pi_half_eq_zero]; ring)
    | rw [testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_left0 y), mul_zero]

private theorem testFunction_rightX_cos_mul_eq_zero (i : Fin 4) (y : ℝ)
    (ψ : 𝓓(unitSquare, ℝ)) :
    Real.pi * Real.cos (Real.pi * cellRightX i) * Real.sin (Real.pi * y) *
      (ψ : Domain2D → ℝ) (pairEquiv2D (cellRightX i, y)) = 0 := by
  fin_cases i <;> dsimp [cellRightX] <;>
    first
    | (rw [cos_pi_half_eq_zero]; ring)
    | rw [testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_right1 y), mul_zero]

private theorem testFunction_leftY_cos_mul_eq_zero (i : Fin 4) (x : ℝ)
    (ψ : 𝓓(unitSquare, ℝ)) :
    Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * cellLeftY i) *
      (ψ : Domain2D → ℝ) (pairEquiv2D (x, cellLeftY i)) = 0 := by
  fin_cases i <;> dsimp [cellLeftY] <;>
    first
    | (rw [cos_pi_half_eq_zero]; ring)
    | rw [testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_bot0 x), mul_zero]

private theorem testFunction_rightY_cos_mul_eq_zero (i : Fin 4) (x : ℝ)
    (ψ : 𝓓(unitSquare, ℝ)) :
    Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * cellRightY i) *
      (ψ : Domain2D → ℝ) (pairEquiv2D (x, cellRightY i)) = 0 := by
  fin_cases i <;> dsimp [cellRightY] <;>
    first
    | (rw [cos_pi_half_eq_zero]; ring)
    | rw [testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_top1 x), mul_zero]

private theorem testFunction_ibp_coord0 (i : Fin 4) (y : ℝ) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ x in cellXInterval i,
      examplePhiGrad (pairEquiv2D (x, y)) 0 *
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0) =
    Real.pi ^ 2 * ∫ x in cellXInterval i,
      examplePhiFun (pairEquiv2D (x, y)) * (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) := by
  have hle := (cellLeftX_lt_right i).le
  simp_rw [cellXInterval, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hle]
  let u : ℝ → ℝ := fun x ↦ Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y)
  let u' : ℝ → ℝ := fun x ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y))
  let v : ℝ → ℝ := fun x ↦ (ψ : Domain2D → ℝ) (pairEquiv2D (x, y))
  let v' : ℝ → ℝ := fun x ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0
  have hu_deriv : ∀ x, HasDerivAt u (u' x) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi
    exact (h1.mul_const (Real.sin (Real.pi * y))).congr_deriv (by dsimp only [u']; ring)
  have hv_deriv : ∀ x, HasDerivAt v (v' x) x := fun x ↦
    hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y x
  have hu_cont : Continuous u := by fun_prop
  have hu'_cont : Continuous u' := by fun_prop
  have hv_cont : Continuous v := ψ.contDiff.continuous.comp (continuous_pair_coord0 y)
  have hv'_cont : Continuous v' :=
    (PiLp.continuous_apply 2 _ 0).comp
      ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := cellLeftX i) (b := cellRightX i)
    hu_cont.continuousOn hv_cont.continuousOn (fun x _ ↦ hu_deriv x) (fun x _ ↦ hv_deriv x)
    (hu'_cont.intervalIntegrable (cellLeftX i) (cellRightX i))
    (hv'_cont.intervalIntegrable (cellLeftX i) (cellRightX i))
  have hlhs_eq :
      (∫ x in cellLeftX i..cellRightX i,
        examplePhiGrad (pairEquiv2D (x, y)) 0 *
          _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0) =
      ∫ x in cellLeftX i..cellRightX i, u x * v' x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [u, v', examplePhiGrad_apply_zero, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hrhs_eq :
      (∫ x in cellLeftX i..cellRightX i, u' x * v x) =
      -(Real.pi ^ 2 * ∫ x in cellLeftX i..cellRightX i,
        examplePhiFun (pairEquiv2D (x, y)) * (ψ : Domain2D → ℝ) (pairEquiv2D (x, y))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [u', v, examplePhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
    ring
  rw [hlhs_eq, hibp, hrhs_eq, testFunction_rightX_cos_mul_eq_zero,
    testFunction_leftX_cos_mul_eq_zero, sub_self, zero_sub, neg_neg]

private theorem testFunction_ibp_coord1 (i : Fin 4) (x : ℝ) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ y in cellYInterval i,
      examplePhiGrad (pairEquiv2D (x, y)) 1 *
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 1) =
    Real.pi ^ 2 * ∫ y in cellYInterval i,
      examplePhiFun (pairEquiv2D (x, y)) * (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) := by
  have hle := (cellLeftY_lt_right i).le
  simp_rw [cellYInterval, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hle]
  let u : ℝ → ℝ := fun y ↦ Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y)
  let u' : ℝ → ℝ := fun y ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * x) * Real.sin (Real.pi * y))
  let v : ℝ → ℝ := fun y ↦ (ψ : Domain2D → ℝ) (pairEquiv2D (x, y))
  let v' : ℝ → ℝ := fun y ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 1
  have hu_deriv : ∀ y, HasDerivAt u (u' y) y := fun y ↦ by
    have h1 := ((Real.hasDerivAt_cos (Real.pi * y)).comp y
      ((hasDerivAt_id y).const_mul Real.pi)).const_mul (Real.pi * Real.sin (Real.pi * x))
    exact (h1.congr_deriv (by dsimp only [u']; ring))
  have hv_deriv : ∀ y, HasDerivAt v (v' y) y := fun y ↦
    hasDerivAt_coord1 (ψ.contDiff.of_le (by simp)) x y
  have hu_cont : Continuous u := by fun_prop
  have hu'_cont : Continuous u' := by fun_prop
  have hv_cont : Continuous v := ψ.contDiff.continuous.comp (continuous_pair_coord1 x)
  have hv'_cont : Continuous v' :=
    (PiLp.continuous_apply 2 _ 1).comp
      ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord1 x))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := cellLeftY i) (b := cellRightY i)
    hu_cont.continuousOn hv_cont.continuousOn (fun y _ ↦ hu_deriv y) (fun y _ ↦ hv_deriv y)
    (hu'_cont.intervalIntegrable (cellLeftY i) (cellRightY i))
    (hv'_cont.intervalIntegrable (cellLeftY i) (cellRightY i))
  have hlhs_eq :
      (∫ y in cellLeftY i..cellRightY i,
        examplePhiGrad (pairEquiv2D (x, y)) 1 *
          _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 1) =
      ∫ y in cellLeftY i..cellRightY i, u y * v' y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [u, v', examplePhiGrad_apply_one, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
  have hrhs_eq :
      (∫ y in cellLeftY i..cellRightY i, u' y * v y) =
      -(Real.pi ^ 2 * ∫ y in cellLeftY i..cellRightY i,
        examplePhiFun (pairEquiv2D (x, y)) * (ψ : Domain2D → ℝ) (pairEquiv2D (x, y))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [u', v, examplePhiFun, pairEquiv2D_apply_zero, pairEquiv2D_apply_one]
    ring
  rw [hlhs_eq, hibp, hrhs_eq, testFunction_rightY_cos_mul_eq_zero,
    testFunction_leftY_cos_mul_eq_zero, sub_self, zero_sub, neg_neg]

theorem integrableOn_coarseCell_continuous (i : Fin 4) {g : Domain2D → ℝ}
    (hg : Continuous g) :
    IntegrableOn g (coarseCell i : Set Domain2D) volume :=
  (hg.continuousOn.integrableOn_compact isCompact_unitSquareClosure).mono_set
    (Set.Subset.trans (coarseCell_le_unitSquare i) unitSquare_subset_unitSquareClosure)

private theorem testFunction_eigen_eq (i : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ x in coarseCell i, ⟪examplePhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
      (Real.pi ^ 2 / 2) *
        (∫ x in coarseCell i, 4 * examplePhiFun x * (ψ : Domain2D → ℝ) x) := by
  have hcont_g0 : Continuous
      (fun x ↦ examplePhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) := by
    have hgφ : Continuous (fun x ↦ examplePhiGrad x 0) := by
      simp only [examplePhiGrad_apply_zero]
      have h0 : Continuous (fun x : Domain2D ↦ x 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun x : Domain2D ↦ x 1) := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact hgφ.mul ((PiLp.continuous_apply 2 _ 0).comp (continuous_gradient_testFunction ψ))
  have hcont_g1 : Continuous
      (fun x ↦ examplePhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) := by
    have hgφ : Continuous (fun x ↦ examplePhiGrad x 1) := by
      simp only [examplePhiGrad_apply_one]
      have h0 : Continuous (fun x : Domain2D ↦ x 0) := PiLp.continuous_apply 2 _ 0
      have h1 : Continuous (fun x : Domain2D ↦ x 1) := PiLp.continuous_apply 2 _ 1
      fun_prop
    exact hgφ.mul ((PiLp.continuous_apply 2 _ 1).comp (continuous_gradient_testFunction ψ))
  have hcont_p : Continuous (fun x ↦ examplePhiFun x * (ψ : Domain2D → ℝ) x) :=
    contDiff_examplePhiFun.continuous.mul ψ.contDiff.continuous
  have hi0 := integrableOn_coarseCell_continuous i hcont_g0
  have hi1 := integrableOn_coarseCell_continuous i hcont_g1
  have hip := integrableOn_coarseCell_continuous i hcont_p
  have hsplit : (∫ x in coarseCell i, ⟪examplePhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
      (∫ x in coarseCell i, examplePhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) +
      (∫ x in coarseCell i, examplePhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) := by
    rw [← integral_add hi0 hi1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    ring
  have h0_eq :
      (∫ x in coarseCell i, examplePhiGrad x 0 * _root_.gradient (ψ : Domain2D → ℝ) x 0) =
      Real.pi ^ 2 * ∫ x in coarseCell i, examplePhiFun x * (ψ : Domain2D → ℝ) x := by
    rw [show (coarseCell i : Set Domain2D) =
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} from rfl,
      setIntegral_rect_eq_iterated_symm (cellXInterval i) (cellYInterval i) hi0,
      setIntegral_rect_eq_iterated_symm (cellXInterval i) (cellYInterval i) hip,
      ← integral_const_mul]
    exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun y _ ↦ testFunction_ibp_coord0 i y ψ
  have h1_eq :
      (∫ x in coarseCell i, examplePhiGrad x 1 * _root_.gradient (ψ : Domain2D → ℝ) x 1) =
      Real.pi ^ 2 * ∫ x in coarseCell i, examplePhiFun x * (ψ : Domain2D → ℝ) x := by
    rw [show (coarseCell i : Set Domain2D) =
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} from rfl,
      setIntegral_rect_eq_iterated (cellXInterval i) (cellYInterval i) hi1,
      setIntegral_rect_eq_iterated (cellXInterval i) (cellYInterval i) hip,
      ← integral_const_mul]
    exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ ↦ testFunction_ibp_coord1 i x ψ
  have hmul : (∫ x in (coarseCell i : Set Domain2D), 4 * examplePhiFun x * (ψ : Domain2D → ℝ) x) =
      4 * ∫ x in (coarseCell i : Set Domain2D), examplePhiFun x * (ψ : Domain2D → ℝ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  calc
    (∫ x in (coarseCell i : Set Domain2D),
        ⟪examplePhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ)
      = (Real.pi ^ 2 * ∫ x in (coarseCell i : Set Domain2D),
          examplePhiFun x * (ψ : Domain2D → ℝ) x) +
        (Real.pi ^ 2 * ∫ x in (coarseCell i : Set Domain2D),
          examplePhiFun x * (ψ : Domain2D → ℝ) x) := by rw [hsplit, h0_eq, h1_eq]
    _ = (Real.pi ^ 2 / 2) * ∫ x in (coarseCell i : Set Domain2D),
          4 * examplePhiFun x * (ψ : Domain2D → ℝ) x := by rw [hmul]; ring

private theorem testFunction_h10_eigen_eq (i : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    (∫ x in coarseCell i,
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (examplePhi : TauCeti.W1p volume unitSquare 2)) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) =
    (Real.pi ^ 2 / 2) *
      (∫ x in coarseCell i, 4 *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) := by
  have hφ_val := value_examplePhi_restrict_ae i
  have hφ_grad := gradient_examplePhi_restrict_ae i
  have hψ_val :
      TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) =ᵐ[
          volume.restrict (coarseCell i)] (ψ : Domain2D → ℝ) :=
    (TauCeti.W1p.value_restrictL_ae (coarseCell_le_unitSquare i) _).trans
      (ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i)
        (TauCeti.W1p.value_ofTestFunctionₗ_ae ψ))
  have hψ_grad :
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) =ᵐ[
          volume.restrict (coarseCell i)] _root_.gradient (ψ : Domain2D → ℝ) := by
    refine (TauCeti.W1p.gradient_restrictL_ae (coarseCell_le_unitSquare i) _).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i) ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
  have hl : (∫ x in coarseCell i,
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (examplePhi : TauCeti.W1p volume unitSquare 2)) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) =
      ∫ x in coarseCell i, ⟪examplePhiGrad x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_grad, hψ_grad] with x hx1 hx2
    rw [hx1, hx2]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have hr : (∫ x in coarseCell i, 4 *
      TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (examplePhi : TauCeti.W1p volume unitSquare 2)) x *
      TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)) x) =
      ∫ x in coarseCell i, 4 * examplePhiFun x * (ψ : Domain2D → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_val, hψ_val] with x hx1 hx2
    rw [hx1, hx2]
  rw [hl, hr]
  exact testFunction_eigen_eq i ψ

theorem h10_eigen_eq (i : Fin 4) (w : H10 unitSquare) :
    (∫ x in coarseCell i,
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (examplePhi : TauCeti.W1p volume unitSquare 2)) x ⬝ᵥ
        TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (w : TauCeti.W1p volume unitSquare 2)) x) =
    (Real.pi ^ 2 / 2) *
      (∫ x in coarseCell i, 4 *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (examplePhi : TauCeti.W1p volume unitSquare 2)) x *
        TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
          (w : TauCeti.W1p volume unitSquare 2)) x) := by
  let resL := TauCeti.W1p.restrictL (mu := volume) (p := 2) (coarseCell_le_unitSquare i)
  let φres := resL (examplePhi : TauCeti.W1p volume unitSquare 2)
  let lhs (u : TauCeti.W1p volume unitSquare 2) : ℝ :=
    ⟪TauCeti.W1p.gradient φres, TauCeti.W1p.gradient (resL u)⟫_ℝ
  let rhs (u : TauCeti.W1p volume unitSquare 2) : ℝ :=
    (Real.pi ^ 2 / 2) * 4 * ⟪TauCeti.W1p.value φres, TauCeti.W1p.value (resL u)⟫_ℝ
  have hgrad_cont : Continuous (fun u ↦ TauCeti.W1p.gradient (resL u)) := by
    have h : Continuous (fun u ↦ TauCeti.W1p.gradientL (resL u)) :=
      TauCeti.W1p.gradientL.continuous.comp resL.continuous
    simpa only [TauCeti.W1p.gradientL_apply] using h
  have hval_cont : Continuous (fun u ↦ TauCeti.W1p.value (resL u)) := by
    have h : Continuous (fun u ↦ TauCeti.W1p.valueL (resL u)) :=
      TauCeti.W1p.valueL.continuous.comp resL.continuous
    simpa only [TauCeti.W1p.valueL_apply] using h
  have h_closed : IsClosed {u : TauCeti.W1p volume unitSquare 2 | lhs u = rhs u} :=
    isClosed_eq (continuous_const.inner hgrad_cont)
      (continuous_const.mul (continuous_const.inner hval_cont))
  have h_lhs_eq : ∀ u : TauCeti.W1p volume unitSquare 2,
      lhs u = ∫ x in coarseCell i,
        TauCeti.W1p.gradient φres x ⬝ᵥ TauCeti.W1p.gradient (resL u) x := by
    intro u
    dsimp only [lhs]
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have h_rhs_eq : ∀ u : TauCeti.W1p volume unitSquare 2,
      rhs u = (Real.pi ^ 2 / 2) * ∫ x in coarseCell i,
        4 * TauCeti.W1p.value φres x * TauCeti.W1p.value (resL u) x := by
    intro u
    dsimp only [rhs]
    rw [L2.inner_def, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h_test : ∀ ψ : 𝓓(unitSquare, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ ∈
        {u : TauCeti.W1p volume unitSquare 2 | lhs u = rhs u} := by
    intro ψ
    rw [Set.mem_ofPred_eq, h_lhs_eq, h_rhs_eq]
    exact testFunction_h10_eigen_eq i ψ
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed h_closed h_test w.2
  rw [Set.mem_ofPred_eq, h_lhs_eq, h_rhs_eq] at hmem
  exact hmem

private theorem sq_intervalIntegral_le {u v : ℝ} (huv : u ≤ v) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in u..v, f t) ^ 2 ≤ (v - u) * ∫ t in u..v, f t ^ 2 := by
  have hquad : ∀ c : ℝ,
      0 ≤ (∫ t in u..v, f t ^ 2) - 2 * c * (∫ t in u..v, f t) + c ^ 2 * (v - u) := by
    intro c
    have hint : (∫ t in u..v, (f t - c) ^ 2) =
        (∫ t in u..v, f t ^ 2) - 2 * c * (∫ t in u..v, f t) + c ^ 2 * (v - u) := by
      have hi1 : IntervalIntegrable (fun t ↦ f t ^ 2) volume u v :=
        (hf.pow 2).intervalIntegrable u v
      have hi2 : IntervalIntegrable (fun t ↦ 2 * c * f t) volume u v :=
        (continuous_const.mul hf).intervalIntegrable u v
      have hi3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume u v :=
        continuous_const.intervalIntegrable u v
      calc
        (∫ t in u..v, (f t - c) ^ 2) = ∫ t in u..v, (f t ^ 2 - 2 * c * f t) + c ^ 2 :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        _ = (∫ t in u..v, f t ^ 2 - 2 * c * f t) + ∫ _ in u..v, c ^ 2 :=
          intervalIntegral.integral_add (hi1.sub hi2) hi3
        _ = (∫ t in u..v, f t ^ 2) - 2 * c * (∫ t in u..v, f t) + c ^ 2 * (v - u) := by
          rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm (v - u) (c ^ 2)]
    rw [← hint]
    exact intervalIntegral.integral_nonneg huv fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hpos : 0 < v - u := sub_pos.mpr hlt
    have hmin := hquad ((∫ t in u..v, f t) / (v - u))
    have halg : (v - u) * ((∫ t in u..v, f t ^ 2) -
        2 * ((∫ t in u..v, f t) / (v - u)) * (∫ t in u..v, f t) +
        ((∫ t in u..v, f t) / (v - u)) ^ 2 * (v - u)) =
        (v - u) * (∫ t in u..v, f t ^ 2) - (∫ t in u..v, f t) ^ 2 := by
      field_simp [hpos.ne']
      ring
    nlinarith

/-- 1D Poincaré inequality on `(a, b)` for `C¹` functions vanishing at one endpoint. -/
theorem poincare1d_interval {a b : ℝ} (hab : a < b)
    {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hzero : g a = 0 ∨ g b = 0) :
    (∫ t in Ioo a b, g t ^ 2) ≤ (b - a) ^ 2 * ∫ t in Ioo a b, g' t ^ 2 := by
  have hle : a ≤ b := hab.le
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hle
  have hpt : ∀ t ∈ Ioo a b, g t ^ 2 ≤ (b - a) * ∫ s in a..b, g' s ^ 2 := by
    intro t ht
    rcases hzero with ha | hb
    · have hftc : ∫ s in a..t, g' s = g t - g a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
          (hg'.intervalIntegrable a t)
      rw [ha, sub_zero] at hftc
      have hcs := sq_intervalIntegral_le ht.1.le hg'
      rw [hftc] at hcs
      have hint_le : (∫ s in a..t, g' s ^ 2) ≤ ∫ s in a..b, g' s ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le hle]
        exact setIntegral_mono_set ((hg'.pow 2).integrableOn_Ioc)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2.le))
      have hn1 : 0 ≤ ∫ s in a..t, g' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul (by linarith [ht.2]) hint_le hn1 hlen)
    · have hftc : ∫ s in t..b, g' s = g b - g t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg x)
          (hg'.intervalIntegrable t b)
      rw [hb, zero_sub] at hftc
      have hcs := sq_intervalIntegral_le ht.2.le hg'
      rw [hftc, neg_sq] at hcs
      have hint_le : (∫ s in t..b, g' s ^ 2) ≤ ∫ s in a..b, g' s ^ 2 := by
        rw [intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_of_le hle]
        exact setIntegral_mono_set ((hg'.pow 2).integrableOn_Ioc)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (Ioc_subset_Ioc_left ht.1.le))
      have hn1 : 0 ≤ ∫ s in t..b, g' s ^ 2 :=
        intervalIntegral.integral_nonneg ht.2.le fun _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul (by linarith [ht.1]) hint_le hn1 hlen)
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hig : IntegrableOn (fun t ↦ g t ^ 2) (Ioo a b) volume :=
    ((hg_cont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hic : IntegrableOn (fun _ : ℝ ↦ (b - a) * ∫ s in a..b, g' s ^ 2) (Ioo a b) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmono : (∫ t in Ioo a b, g t ^ 2) ≤
      ∫ _ in Ioo a b, (b - a) * ∫ s in a..b, g' s ^ 2 :=
    setIntegral_mono_on hig hic measurableSet_Ioo fun t ht ↦ hpt t ht
  have hconst : (∫ _ in Ioo a b, (b - a) * ∫ s in a..b, g' s ^ 2) =
      (b - a) ^ 2 * ∫ s in Ioo a b, g' s ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hlen,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
    ring
  exact hmono.trans_eq hconst

private theorem poincare1d_half_interval {a b : ℝ} (hab : b - a = 1 / 2)
    {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hzero : g a = 0 ∨ g b = 0) :
    (∫ t in Ioo a b, g t ^ 2) ≤ (1 / 4 : ℝ) * ∫ t in Ioo a b, g' t ^ 2 := by
  have h := poincare1d_interval (by linarith) hg hg' hzero
  rw [hab] at h
  norm_num at h
  exact h

private theorem testFunction_cell_poincare (i : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    4 * (∫ x in coarseCell i, (ψ : Domain2D → ℝ) x ^ 2) ≤
      ∫ x in coarseCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
  have hiv : IntegrableOn (fun x : Domain2D ↦ (ψ : Domain2D → ℝ) x ^ 2)
      (coarseCell i : Set Domain2D) volume :=
    integrableOn_coarseCell_continuous i (ψ.contDiff.continuous.pow 2)
  have hig0 : IntegrableOn
      (fun x : Domain2D ↦ _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2)
      (coarseCell i : Set Domain2D) volume :=
    integrableOn_coarseCell_continuous i
      (((PiLp.continuous_apply 2 _ 0).comp (continuous_gradient_testFunction ψ)).pow 2)
  have hign := integrableOn_coarseCell_continuous i
    ((continuous_gradient_testFunction ψ).norm.pow 2)
  have hline_bound : ∀ y : ℝ,
      4 * (∫ x in cellXInterval i, (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) ^ 2) ≤
        ∫ x in cellXInterval i,
          _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0 ^ 2 := by
    intro y
    have hzero : (ψ : Domain2D → ℝ) (pairEquiv2D (cellLeftX i, y)) = 0 ∨
        (ψ : Domain2D → ℝ) (pairEquiv2D (cellRightX i, y)) = 0 := by
      fin_cases i
      · exact Or.inl (testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_left0 y))
      · exact Or.inr (testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_right1 y))
      · exact Or.inl (testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_left0 y))
      · exact Or.inr (testFunction_eq_zero_of_notMem ψ (pairEquiv2D_notMem_right1 y))
    have hg' : Continuous (fun t ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (t, y)) 0) :=
      (PiLp.continuous_apply 2 _ 0).comp
        ((continuous_gradient_testFunction ψ).comp (continuous_pair_coord0 y))
    have h1d := poincare1d_half_interval (cellWidthX i)
      (fun t ↦ hasDerivAt_coord0 (ψ.contDiff.of_le (by simp)) y t) hg' hzero
    dsimp only [cellXInterval]
    linarith
  have h4_eq :
      4 * (∫ x in coarseCell i, (ψ : Domain2D → ℝ) x ^ 2) =
      ∫ y in cellYInterval i,
        (4 * ∫ x in cellXInterval i, (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) ^ 2) := by
    rw [show (coarseCell i : Set Domain2D) =
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} from rfl,
      setIntegral_rect_eq_iterated_symm (cellXInterval i) (cellYInterval i) hiv,
      integral_const_mul]
  have hg0_eq :
      (∫ x in coarseCell i, _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2) =
      ∫ y in cellYInterval i,
        ∫ x in cellXInterval i,
          _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0 ^ 2 := by
    rw [show (coarseCell i : Set Domain2D) =
        {x : Domain2D | x 0 ∈ cellXInterval i ∧ x 1 ∈ cellYInterval i} from rfl]
    exact setIntegral_rect_eq_iterated_symm (cellXInterval i) (cellYInterval i) hig0
  have hpre_cell : pairEquiv2D ⁻¹' (coarseCell i : Set Domain2D) =
      cellXInterval i ×ˢ cellYInterval i := by
    ext p
    exact pairEquiv2D_mem_coarseCell i p
  have hiv_y : IntegrableOn
      (fun y ↦ 4 * ∫ x in cellXInterval i, (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) ^ 2)
      (cellYInterval i) volume := by
    have hiv' : IntegrableOn (fun p : ℝ × ℝ ↦ (ψ : Domain2D → ℝ) (pairEquiv2D p) ^ 2)
        (cellXInterval i ×ˢ cellYInterval i) (volume.prod volume) := by
      rw [← hpre_cell]
      exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
        pairEquiv2D.measurableEmbedding).mpr hiv
    simp only [IntegrableOn, ← Measure.prod_restrict] at hiv'
    exact (hiv'.swap.integral_prod_left).const_mul 4
  have hig_y : IntegrableOn
      (fun y ↦ ∫ x in cellXInterval i,
        _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D (x, y)) 0 ^ 2)
      (cellYInterval i) volume := by
    have hig' : IntegrableOn
        (fun p : ℝ × ℝ ↦ _root_.gradient (ψ : Domain2D → ℝ) (pairEquiv2D p) 0 ^ 2)
        (cellXInterval i ×ˢ cellYInterval i) (volume.prod volume) := by
      rw [← hpre_cell]
      exact (measurePreserving_pairEquiv2D.integrableOn_comp_preimage
        pairEquiv2D.measurableEmbedding).mpr hig0
    simp only [IntegrableOn, ← Measure.prod_restrict] at hig'
    exact hig'.swap.integral_prod_left
  have hle_g0 :
      4 * (∫ x in coarseCell i, (ψ : Domain2D → ℝ) x ^ 2) ≤
      ∫ x in coarseCell i, _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2 := by
    rw [h4_eq, hg0_eq]
    exact setIntegral_mono_on hiv_y hig_y isOpen_Ioo.measurableSet fun y _ ↦ hline_bound y
  have hg0_le_gn :
      (∫ x in coarseCell i, _root_.gradient (ψ : Domain2D → ℝ) x 0 ^ 2) ≤
      ∫ x in coarseCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
    refine setIntegral_mono_on hig0 hign (coarseCell i).isOpen.measurableSet fun x _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖_root_.gradient (ψ : Domain2D → ℝ) x 1‖]
  exact hle_g0.trans hg0_le_gn

private theorem testFunction_h10_cell_poincare (i : Fin 4) (ψ : 𝓓(unitSquare, ℝ)) :
    2 * ‖TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ))‖ ≤
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ))‖ := by
  let res := TauCeti.W1p.restrictL (mu := volume) (p := 2) (coarseCell_le_unitSquare i)
    (TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ)
  have hψ_val : TauCeti.W1p.value res =ᵐ[volume.restrict (coarseCell i)] (ψ : Domain2D → ℝ) :=
    (TauCeti.W1p.value_restrictL_ae (coarseCell_le_unitSquare i) _).trans
      (ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i)
        (TauCeti.W1p.value_ofTestFunctionₗ_ae ψ))
  have hψ_grad : TauCeti.W1p.gradient res =ᵐ[volume.restrict (coarseCell i)]
      _root_.gradient (ψ : Domain2D → ℝ) := by
    refine (TauCeti.W1p.gradient_restrictL_ae (coarseCell_le_unitSquare i) _).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (coarseCell_le_unitSquare i) ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 ψ
  have hv_sq : ‖TauCeti.W1p.value res‖ ^ 2 = ∫ x in coarseCell i, (ψ : Domain2D → ℝ) x ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [hψ_val] with x hx
    rw [hx]
  have hg_sq : ‖TauCeti.W1p.gradient res‖ ^ 2 =
      ∫ x in coarseCell i, ‖_root_.gradient (ψ : Domain2D → ℝ) x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [hψ_grad] with x hx
    rw [hx]
  have hsq : (2 * ‖TauCeti.W1p.value res‖) ^ 2 ≤ ‖TauCeti.W1p.gradient res‖ ^ 2 := by
    rw [mul_pow, hv_sq, hg_sq]
    linarith [testFunction_cell_poincare i ψ]
  nlinarith [norm_nonneg (TauCeti.W1p.value res), norm_nonneg (TauCeti.W1p.gradient res)]

theorem h10_cell_poincare (i : Fin 4) (w : H10 unitSquare) :
    4 * (∫ x in coarseCell i,
      TauCeti.W1p.value (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (w : TauCeti.W1p volume unitSquare 2)) x ^ 2) ≤
    ∫ x in coarseCell i,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (coarseCell_le_unitSquare i)
        (w : TauCeti.W1p volume unitSquare 2)) x‖ ^ 2 := by
  let resL := TauCeti.W1p.restrictL (mu := volume) (p := 2) (coarseCell_le_unitSquare i)
  let lhs (u : TauCeti.W1p volume unitSquare 2) : ℝ := 2 * ‖TauCeti.W1p.value (resL u)‖
  let rhs (u : TauCeti.W1p volume unitSquare 2) : ℝ := ‖TauCeti.W1p.gradient (resL u)‖
  have hlhs_cont : Continuous lhs := by
    have h : Continuous (fun u ↦ (2 : ℝ) • ‖TauCeti.W1p.valueL (resL u)‖) :=
      (TauCeti.W1p.valueL.continuous.comp resL.continuous).norm.const_smul (2 : ℝ)
    simpa only [lhs, smul_eq_mul, TauCeti.W1p.valueL_apply] using h
  have hrhs_cont : Continuous rhs := by
    have h : Continuous (fun u ↦ ‖TauCeti.W1p.gradientL (resL u)‖) :=
      (TauCeti.W1p.gradientL.continuous.comp resL.continuous).norm
    simpa only [rhs, TauCeti.W1p.gradientL_apply] using h
  have hclosed : IsClosed {u : TauCeti.W1p volume unitSquare 2 | lhs u ≤ rhs u} :=
    isClosed_le hlhs_cont hrhs_cont
  have htest : ∀ ψ : 𝓓(unitSquare, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume unitSquare 2 ψ ∈
        {u : TauCeti.W1p volume unitSquare 2 | lhs u ≤ rhs u} := fun ψ ↦
    testFunction_h10_cell_poincare i ψ
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest w.2
  rw [Set.mem_ofPred_eq] at hmem
  let wr := resL (w : TauCeti.W1p volume unitSquare 2)
  rw [TauCeti.W1p.integral_value_sq_eq_norm_value_sq wr,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq wr]
  change 2 * ‖TauCeti.W1p.value wr‖ ≤ ‖TauCeti.W1p.gradient wr‖ at hmem
  nlinarith [norm_nonneg (TauCeti.W1p.value wr), norm_nonneg (TauCeti.W1p.gradient wr)]

end EigenfunctionAndSpectral

end Papers.arxiv_2203_16035
