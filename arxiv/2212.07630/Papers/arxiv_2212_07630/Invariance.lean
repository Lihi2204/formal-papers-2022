module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud Soufbaf, Gholam Reza Rokni Lamouki,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630v4,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_07630.Model

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Region Invariance for the Competitive LV-RM System

This module formalizes Section 2 (Theorem `th:cns`) of `arXiv:2212.07630v4`, establishing the
boundary geometry, outward normal conditions, Bouligand tangent-cone viability conditions, exact
integrating-factor invariance, and maximal open-interval well-posedness on the nonnegative orthant
$\Omega = \{ (X, Y, Z) \in \mathbb{R}^3 \mid X \ge 0,\, Y \ge 0,\, Z \ge 0 \}$.

## Main declarations

* `Papers.arxiv_2212_07630.positiveRegion`,
  `Papers.arxiv_2212_07630.strictPositiveRegion`,
  `Papers.arxiv_2212_07630.boundaryFaceX`,
  `Papers.arxiv_2212_07630.boundaryFaceY`,
  `Papers.arxiv_2212_07630.boundaryFaceZ`: the nonnegative orthant $\Omega$, its interior, and
  the three coordinate boundary faces $S_X$, $S_Y$, $S_Z$, together with
  `frontier_positiveRegion_eq`.
* `Papers.arxiv_2212_07630.positiveRegionEuclidean`,
  `Papers.arxiv_2212_07630.outwardNormalX`,
  `Papers.arxiv_2212_07630.outwardNormalY`,
  `Papers.arxiv_2212_07630.outwardNormalZ`: Euclidean realizations and outward unit normals
  $n_X = -e_1$, $n_Y = -e_2$, $n_Z = -e_3$, together with exact vanishing and nonpositivity of
  the normal inner products along `lvrmFieldEuclidean`.
* `Papers.arxiv_2212_07630.lvrmField_mem_tangentConeAt_positiveRegion`,
  `Papers.arxiv_2212_07630.lvrmField_mem_tangentConeAt_boundaryFaceX`,
  `Papers.arxiv_2212_07630.lvrmField_mem_tangentConeAt_boundaryFaceY`,
  `Papers.arxiv_2212_07630.lvrmField_mem_tangentConeAt_boundaryFaceZ`: Bouligand tangent-cone
  membership on $\Omega$ and each boundary face.
* `Papers.arxiv_2212_07630.eq_mul_exp_integral_of_hasDerivWithinAt`,
  `Papers.arxiv_2212_07630.nonneg_of_hasDerivWithinAt_mul`,
  `Papers.arxiv_2212_07630.pos_of_hasDerivWithinAt_mul`,
  `Papers.arxiv_2212_07630.eq_zero_of_hasDerivWithinAt_mul`: scalar integrating-factor
  representation $u(t) = u(t_0) \exp(\int_{t_0}^t g(s)\,ds)$ and sign/zero invariance.
* `Papers.arxiv_2212_07630.positiveRegion_invariant_of_mem_positiveDenominatorSet`,
  `Papers.arxiv_2212_07630.positiveRegion_invariant`: Theorem `th:cns`, proving invariance of
  $\Omega$, its interior, and $S_X, S_Y, S_Z$ along integral curves, removing any a priori
  denominator assumption when `0 ≤ φ.a ∧ 0 ≤ φ.b`.
* `Papers.arxiv_2212_07630.exists_maximalIntegralCurve_positiveRegion`,
  `Papers.arxiv_2212_07630.eqOn_Ici_positiveRegion`: maximal open-interval existence,
  uniqueness, and positive invariance via `ODE.exists_maximalSolutionOn_open`.

## Source correspondence

- `RO_LV-RM.tex` (`arXiv:2212.07630v4`, Section 2, L228–251):
  - Eq. (L231–234): `positiveRegion`, `frontier_positiveRegion_eq`, `boundaryFaceX`,
    `boundaryFaceY`, `boundaryFaceZ`.
  - Theorem `th:cns` & Proof (L238–251): `outwardNormalX`, `outwardNormalY`, `outwardNormalZ`,
    `inner_outwardNormalX_lvrmField_eq_zero`, `inner_outwardNormalY_lvrmField_eq_zero`,
    `inner_outwardNormalZ_lvrmField_eq_zero`, `lvrmField_mem_tangentConeAt_positiveRegion`,
    `positiveRegion_invariant`, `exists_maximalIntegralCurve_positiveRegion`.

## Formalization Notes

None in this module; the paper's normal-vector invariance sketch is complemented by explicit
nonnegative-saturation hypotheses (`0 ≤ a ∧ 0 ≤ b`) and an integrating-factor proof establishing
exact invariance of $\Omega$, its interior, and each boundary face $S_X, S_Y, S_Z$.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Positive Region, Boundary Faces, Frontier, and Outward Unit Normals -/

/-- The nonnegative orthant `Ω = {(X, Y, Z) | 0 ≤ X, 0 ≤ Y, 0 ≤ Z}` in `Fin 3 → ℝ`. -/
@[expose] def positiveRegion : Set (Fin 3 → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional formula for `positiveRegion`. -/
lemma positiveRegion_def : positiveRegion = {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `positiveRegion`. -/
@[simp, grind =]
lemma mem_positiveRegion_iff {x : Fin 3 → ℝ} : x ∈ positiveRegion ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Explicit three-coordinate membership characterization for `positiveRegion`. -/
lemma mem_positiveRegion_fin3_iff {x : Fin 3 → ℝ} :
    x ∈ positiveRegion ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [mem_positiveRegion_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- `positiveRegion` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_positiveRegion : IsClosed positiveRegion := by
  rw [show positiveRegion = ⋂ i : Fin 3, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' Ici 0 by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- `positiveRegion` is convex. -/
theorem convex_positiveRegion : Convex ℝ positiveRegion := by
  intro x hx y hy a b ha hb _ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Under nonnegative saturation (`0 ≤ φ.a ∧ 0 ≤ φ.b`), every state in `positiveRegion` has
nonzero Holling type II denominators (`positiveRegion ⊆ positiveDenominatorSet φ`). -/
theorem positiveRegion_subset_positiveDenominatorSet {φ : LVRMCoefficients}
    (hφ : φ.IsNonnegSaturation) : positiveRegion ⊆ positiveDenominatorSet φ := by
  intro x hx
  rw [mem_positiveDenominatorSet_iff]
  have hx0 : 0 ≤ x 0 := hx 0
  exact ⟨by linarith [mul_nonneg hφ.1 hx0], by linarith [mul_nonneg hφ.2 hx0]⟩

/-- The strictly positive orthant `{(X, Y, Z) | 0 < X, 0 < Y, 0 < Z}` in `Fin 3 → ℝ`. -/
@[expose] def strictPositiveRegion : Set (Fin 3 → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Definitional formula for `strictPositiveRegion`. -/
lemma strictPositiveRegion_def : strictPositiveRegion = {x : Fin 3 → ℝ | ∀ i, 0 < x i} :=
  rfl

/-- Membership characterization for `strictPositiveRegion`. -/
@[simp, grind =]
lemma mem_strictPositiveRegion_iff {x : Fin 3 → ℝ} :
    x ∈ strictPositiveRegion ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- Explicit three-coordinate membership characterization for `strictPositiveRegion`. -/
lemma mem_strictPositiveRegion_fin3_iff {x : Fin 3 → ℝ} :
    x ∈ strictPositiveRegion ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  rw [mem_strictPositiveRegion_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- `strictPositiveRegion` is contained in `positiveRegion`. -/
theorem strictPositiveRegion_subset_positiveRegion : strictPositiveRegion ⊆ positiveRegion :=
  fun _ hx i ↦ (hx i).le

/-- `strictPositiveRegion` is open in `Fin 3 → ℝ`. -/
theorem isOpen_strictPositiveRegion : IsOpen strictPositiveRegion := by
  rw [show strictPositiveRegion = ⋂ i : Fin 3, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' Ioi 0 by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The topological interior of `positiveRegion` is `strictPositiveRegion`. -/
theorem interior_positiveRegion_eq : interior positiveRegion = strictPositiveRegion := by
  refine subset_antisymm ?_
    (interior_maximal strictPositiveRegion_subset_positiveRegion isOpen_strictPositiveRegion)
  intro x hx i
  have hmem : positiveRegion ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hx_pos : x ∈ positiveRegion := interior_subset hx
  rcases eq_or_lt_of_le (hx_pos i) with h0 | hpos
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    let y : Fin 3 → ℝ := Function.update x i (-(ε / 2))
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [y, Function.update_self, Real.dist_eq, ← h0, sub_zero, abs_neg]
        rw [abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · simp only [y, Function.update_of_ne hj, dist_self]
        exact hε
    have hy_nonneg : 0 ≤ y i := (hball hy_ball) i
    simp only [y, Function.update_self] at hy_nonneg
    linarith
  · exact hpos

/-- The boundary face `S_X = {(0, Y, Z) | 0 ≤ Y, 0 ≤ Z}` of `positiveRegion`. -/
@[expose] def boundaryFaceX : Set (Fin 3 → ℝ) :=
  {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}

/-- Definitional formula for `boundaryFaceX`. -/
lemma boundaryFaceX_def : boundaryFaceX = {x : Fin 3 → ℝ | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2} :=
  rfl

/-- Membership characterization for `boundaryFaceX`. -/
@[simp, grind =]
lemma mem_boundaryFaceX_iff {x : Fin 3 → ℝ} :
    x ∈ boundaryFaceX ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 :=
  Iff.rfl

/-- `boundaryFaceX` is contained in `positiveRegion`. -/
theorem boundaryFaceX_subset_positiveRegion : boundaryFaceX ⊆ positiveRegion := fun _ hx ↦
  mem_positiveRegion_fin3_iff.mpr ⟨hx.1.ge, hx.2.1, hx.2.2⟩

/-- `boundaryFaceX` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_boundaryFaceX : IsClosed boundaryFaceX :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le continuous_const (continuous_apply 2)))

/-- The boundary face `S_Y = {(X, 0, Z) | 0 ≤ X, 0 ≤ Z}` of `positiveRegion`. -/
@[expose] def boundaryFaceY : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2}

/-- Definitional formula for `boundaryFaceY`. -/
lemma boundaryFaceY_def : boundaryFaceY = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2} := rfl

/-- Membership characterization for `boundaryFaceY`. -/
@[simp, grind =]
lemma mem_boundaryFaceY_iff {x : Fin 3 → ℝ} :
    x ∈ boundaryFaceY ↔ 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 := Iff.rfl

/-- `boundaryFaceY` is contained in `positiveRegion`. -/
theorem boundaryFaceY_subset_positiveRegion : boundaryFaceY ⊆ positiveRegion := fun _ hx ↦
  mem_positiveRegion_fin3_iff.mpr ⟨hx.1, hx.2.1.ge, hx.2.2⟩

/-- `boundaryFaceY` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_boundaryFaceY : IsClosed boundaryFaceY :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 2)))

/-- The boundary face `S_Z = {(X, Y, 0) | 0 ≤ X, 0 ≤ Y}` of `positiveRegion`. -/
@[expose] def boundaryFaceZ : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0}

/-- Definitional formula for `boundaryFaceZ`. -/
lemma boundaryFaceZ_def : boundaryFaceZ = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0} := rfl

/-- Membership characterization for `boundaryFaceZ`. -/
@[simp, grind =]
lemma mem_boundaryFaceZ_iff {x : Fin 3 → ℝ} :
    x ∈ boundaryFaceZ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 := Iff.rfl

/-- `boundaryFaceZ` is contained in `positiveRegion`. -/
theorem boundaryFaceZ_subset_positiveRegion : boundaryFaceZ ⊆ positiveRegion := fun _ hx ↦
  mem_positiveRegion_fin3_iff.mpr ⟨hx.1, hx.2.1, hx.2.2.ge⟩

/-- `boundaryFaceZ` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_boundaryFaceZ : IsClosed boundaryFaceZ :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_eq (continuous_apply 2) continuous_const))

/-- Boundary decomposition `∂Ω = S_X ∪ S_Y ∪ S_Z`. -/
theorem frontier_positiveRegion_eq :
    frontier positiveRegion = boundaryFaceX ∪ boundaryFaceY ∪ boundaryFaceZ := by
  rw [frontier, isClosed_positiveRegion.closure_eq, interior_positiveRegion_eq]
  ext x
  simp_rw [Set.mem_sdiff, mem_union, mem_positiveRegion_fin3_iff,
    mem_strictPositiveRegion_fin3_iff, mem_boundaryFaceX_iff, mem_boundaryFaceY_iff,
    mem_boundaryFaceZ_iff]
  constructor
  · rintro ⟨⟨hx0, hx1, hx2⟩, hnot⟩
    by_cases h0 : x 0 = 0
    · exact Or.inl (Or.inl ⟨h0, hx1, hx2⟩)
    · by_cases h1 : x 1 = 0
      · exact Or.inl (Or.inr ⟨hx0, h1, hx2⟩)
      · by_cases h2 : x 2 = 0
        · exact Or.inr ⟨hx0, hx1, h2⟩
        · exact absurd ⟨lt_of_le_of_ne hx0 (Ne.symm h0),
            lt_of_le_of_ne hx1 (Ne.symm h1), lt_of_le_of_ne hx2 (Ne.symm h2)⟩ hnot
  · rintro ((⟨h0, hx1, hx2⟩ | ⟨hx0, h1, hx2⟩) | ⟨hx0, hx1, h2⟩)
    · exact ⟨⟨h0.ge, hx1, hx2⟩, fun h ↦ by linarith [h.1]⟩
    · exact ⟨⟨hx0, h1.ge, hx2⟩, fun h ↦ by linarith [h.2.1]⟩
    · exact ⟨⟨hx0, hx1, h2.ge⟩, fun h ↦ by linarith [h.2.2]⟩

/-- The nonnegative orthant `Ω` viewed in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def positiveRegionEuclidean : Set (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.equiv 2 (Fin 3 → ℝ) ⁻¹' positiveRegion

/-- Definitional formula for `positiveRegionEuclidean`. -/
lemma positiveRegionEuclidean_def :
    positiveRegionEuclidean = WithLp.equiv 2 (Fin 3 → ℝ) ⁻¹' positiveRegion := rfl

/-- Membership characterization for `positiveRegionEuclidean`. -/
@[simp, grind =]
lemma mem_positiveRegionEuclidean_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ positiveRegionEuclidean ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Outward unit normal `n_X = -e_1 = (-1, 0, 0)` to `S_X` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def outwardNormalX : EuclideanSpace ℝ (Fin 3) := -(EuclideanSpace.single 0 (1 : ℝ))

/-- Definitional formula for `outwardNormalX`. -/
lemma outwardNormalX_def : outwardNormalX = -(EuclideanSpace.single 0 (1 : ℝ)) := rfl

/-- Coordinate evaluation of `outwardNormalX`. -/
@[simp, grind =]
lemma outwardNormalX_apply (i : Fin 3) : outwardNormalX i = if i = 0 then -1 else 0 := by
  simp only [outwardNormalX_def, PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> norm_num

/-- Outward unit normal `n_Y = -e_2 = (0, -1, 0)` to `S_Y` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def outwardNormalY : EuclideanSpace ℝ (Fin 3) := -(EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional formula for `outwardNormalY`. -/
lemma outwardNormalY_def : outwardNormalY = -(EuclideanSpace.single 1 (1 : ℝ)) := rfl

/-- Coordinate evaluation of `outwardNormalY`. -/
@[simp, grind =]
lemma outwardNormalY_apply (i : Fin 3) : outwardNormalY i = if i = 1 then -1 else 0 := by
  simp only [outwardNormalY_def, PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> norm_num

/-- Outward unit normal `n_Z = -e_3 = (0, 0, -1)` to `S_Z` on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def outwardNormalZ : EuclideanSpace ℝ (Fin 3) := -(EuclideanSpace.single 2 (1 : ℝ))

/-- Definitional formula for `outwardNormalZ`. -/
lemma outwardNormalZ_def : outwardNormalZ = -(EuclideanSpace.single 2 (1 : ℝ)) := rfl

/-- Coordinate evaluation of `outwardNormalZ`. -/
@[simp, grind =]
lemma outwardNormalZ_apply (i : Fin 3) : outwardNormalZ i = if i = 2 then -1 else 0 := by
  simp only [outwardNormalZ_def, PiLp.neg_apply, PiLp.single_apply]; split_ifs <;> norm_num

/-- `outwardNormalX` has unit Euclidean norm. -/
theorem norm_outwardNormalX : ‖outwardNormalX‖ = 1 := by
  rw [outwardNormalX_def, norm_neg, PiLp.norm_single, norm_one]

/-- `outwardNormalY` has unit Euclidean norm. -/
theorem norm_outwardNormalY : ‖outwardNormalY‖ = 1 := by
  rw [outwardNormalY_def, norm_neg, PiLp.norm_single, norm_one]

/-- `outwardNormalZ` has unit Euclidean norm. -/
theorem norm_outwardNormalZ : ‖outwardNormalZ‖ = 1 := by
  rw [outwardNormalZ_def, norm_neg, PiLp.norm_single, norm_one]

/-- Exact formula for the inner product against `outwardNormalX`. -/
@[simp, grind =]
lemma inner_outwardNormalX_eq (v : EuclideanSpace ℝ (Fin 3)) : ⟪outwardNormalX, v⟫_ℝ = -v 0 := by
  rw [outwardNormalX_def, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Exact formula for the inner product against `outwardNormalY`. -/
@[simp, grind =]
lemma inner_outwardNormalY_eq (v : EuclideanSpace ℝ (Fin 3)) : ⟪outwardNormalY, v⟫_ℝ = -v 1 := by
  rw [outwardNormalY_def, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Exact formula for the inner product against `outwardNormalZ`. -/
@[simp, grind =]
lemma inner_outwardNormalZ_eq (v : EuclideanSpace ℝ (Fin 3)) : ⟪outwardNormalZ, v⟫_ℝ = -v 2 := by
  rw [outwardNormalZ_def, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]

/-! ### 2. Normal Inequalities and Bouligand Tangent Cone Viability Conditions -/

/-- Whenever coordinate `i` of `x` vanishes, the `i`-th component of `lvrmField φ x` vanishes. -/
theorem lvrmField_eq_zero_of_coord_eq_zero (φ : LVRMCoefficients) {x : Fin 3 → ℝ} {i : Fin 3}
    (hi : x i = 0) : lvrmField φ x i = 0 := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp [hi]

/-- Outward normal inner product vanishes on `S_X`: `⟪n_X, f(x)⟫ = 0`. -/
theorem inner_outwardNormalX_lvrmField_eq_zero (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceX) :
    ⟪outwardNormalX, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ = 0 := by
  rw [inner_outwardNormalX_eq, lvrmFieldEuclidean_apply,
    show (fun j ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x) j) = x from rfl,
    lvrmField_eq_zero_of_coord_eq_zero φ hx.1, neg_zero]

/-- Outward normal inequality on `S_X`: `⟪n_X, f(x)⟫ ≤ 0`. -/
theorem inner_outwardNormalX_lvrmField_nonpos (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceX) :
    ⟪outwardNormalX, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ ≤ 0 :=
  (inner_outwardNormalX_lvrmField_eq_zero φ x hx).le

/-- Outward normal inner product vanishes on `S_Y`: `⟪n_Y, f(x)⟫ = 0`. -/
theorem inner_outwardNormalY_lvrmField_eq_zero (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceY) :
    ⟪outwardNormalY, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ = 0 := by
  rw [inner_outwardNormalY_eq, lvrmFieldEuclidean_apply,
    show (fun j ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x) j) = x from rfl,
    lvrmField_eq_zero_of_coord_eq_zero φ hx.2.1, neg_zero]

/-- Outward normal inequality on `S_Y`: `⟪n_Y, f(x)⟫ ≤ 0`. -/
theorem inner_outwardNormalY_lvrmField_nonpos (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceY) :
    ⟪outwardNormalY, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ ≤ 0 :=
  (inner_outwardNormalY_lvrmField_eq_zero φ x hx).le

/-- Outward normal inner product vanishes on `S_Z`: `⟪n_Z, f(x)⟫ = 0`. -/
theorem inner_outwardNormalZ_lvrmField_eq_zero (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceZ) :
    ⟪outwardNormalZ, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ = 0 := by
  rw [inner_outwardNormalZ_eq, lvrmFieldEuclidean_apply,
    show (fun j ↦ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x) j) = x from rfl,
    lvrmField_eq_zero_of_coord_eq_zero φ hx.2.2, neg_zero]

/-- Outward normal inequality on `S_Z`: `⟪n_Z, f(x)⟫ ≤ 0`. -/
theorem inner_outwardNormalZ_lvrmField_nonpos (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceZ) :
    ⟪outwardNormalZ, lvrmFieldEuclidean φ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm x)⟫_ℝ ≤ 0 :=
  (inner_outwardNormalZ_lvrmField_eq_zero φ x hx).le

private lemma exists_pos_forall_coord_nonneg (φ : LVRMCoefficients) {x : Fin 3 → ℝ}
    (hx : x ∈ positiveRegion) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioo 0 δ, ∀ i : Fin 3, 0 ≤ x i + h * lvrmField φ x i := by
  let gap : Fin 3 → ℝ := fun i ↦ if 0 < x i then x i / (|lvrmField φ x i| + 1) else 1
  have hgap_pos : ∀ i : Fin 3, 0 < gap i := fun i ↦ by
    dsimp only [gap]
    split_ifs with hxi
    · exact div_pos hxi (by positivity)
    · exact zero_lt_one
  let δ : ℝ := min (gap 0) (min (gap 1) (gap 2))
  refine ⟨δ, lt_min (hgap_pos 0) (lt_min (hgap_pos 1) (hgap_pos 2)), fun h hh i ↦ ?_⟩
  rcases eq_or_lt_of_le (hx i) with h0 | hpos
  · rw [← h0, lvrmField_eq_zero_of_coord_eq_zero φ h0.symm, mul_zero, add_zero]
  · have h_lt_gap : h < gap i := hh.2.trans_le (by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _))
    have hgap_eq : gap i = x i / (|lvrmField φ x i| + 1) := by simp [gap, hpos]
    rw [hgap_eq] at h_lt_gap
    have hden : 0 < |lvrmField φ x i| + 1 := by positivity
    have hmul : h * (|lvrmField φ x i| + 1) < x i := (lt_div_iff₀ hden).mp h_lt_gap
    have hneg : -lvrmField φ x i ≤ |lvrmField φ x i| := neg_le_abs _
    nlinarith [hh.1]

private lemma mem_tangentConeAt_of_small_ray {S : Set (Fin 3 → ℝ)} {x v : Fin 3 → ℝ}
    (hray : ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioo 0 δ, x + h • v ∈ S) :
    v ∈ tangentConeAt ℝ≥0 S x := by
  rcases hray with ⟨δ, hδ, hmem⟩
  rw [ODE.mem_tangentConeAt_nnreal_iff_seq]
  let h : ℕ → ℝ := fun k ↦ δ / (k + 2 : ℝ)
  refine ⟨h, fun k ↦ x + h k • v, fun _ ↦ by positivity, ?_, fun k ↦ hmem (h k) ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ δ * ((1 : ℝ) / (k + 2 : ℝ))) atTop (𝓝 (δ * 0)) :=
      tendsto_const_nhds.mul (h1.congr fun k ↦ by push_cast; ring_nf)
    simpa only [h, mul_zero, mul_one_div] using h2
  · refine ⟨by positivity, div_lt_self hδ ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hconst : (fun k : ℕ ↦ (h k)⁻¹ • ((x + h k • v) - x)) = fun _ ↦ v := by
      ext k i
      have hk : h k ≠ 0 := by dsimp [h]; positivity
      simp [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hk]
    rw [hconst]
    exact tendsto_const_nhds

/-- On `positiveRegion`, the vector field `lvrmField φ` lies in the Bouligand tangent cone at
every point `x ∈ positiveRegion`. -/
theorem lvrmField_mem_tangentConeAt_positiveRegion (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ positiveRegion) : lvrmField φ x ∈ tangentConeAt ℝ≥0 positiveRegion x := by
  refine mem_tangentConeAt_of_small_ray ?_
  obtain ⟨δ, hδ, hnonneg⟩ := exists_pos_forall_coord_nonneg φ hx
  exact ⟨δ, hδ, fun h hh i ↦ hnonneg h hh i⟩

/-- On `boundaryFaceX`, `lvrmField φ x` lies in `tangentConeAt ℝ≥0 boundaryFaceX x`. -/
theorem lvrmField_mem_tangentConeAt_boundaryFaceX (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceX) : lvrmField φ x ∈ tangentConeAt ℝ≥0 boundaryFaceX x := by
  refine mem_tangentConeAt_of_small_ray ?_
  obtain ⟨δ, hδ, hnonneg⟩ :=
    exists_pos_forall_coord_nonneg φ (boundaryFaceX_subset_positiveRegion hx)
  refine ⟨δ, hδ, fun h hh ↦ ⟨?_, hnonneg h hh 1, hnonneg h hh 2⟩⟩
  simp [hx.1, lvrmField_eq_zero_of_coord_eq_zero φ hx.1]

/-- On `boundaryFaceY`, `lvrmField φ x` lies in `tangentConeAt ℝ≥0 boundaryFaceY x`. -/
theorem lvrmField_mem_tangentConeAt_boundaryFaceY (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceY) : lvrmField φ x ∈ tangentConeAt ℝ≥0 boundaryFaceY x := by
  refine mem_tangentConeAt_of_small_ray ?_
  obtain ⟨δ, hδ, hnonneg⟩ :=
    exists_pos_forall_coord_nonneg φ (boundaryFaceY_subset_positiveRegion hx)
  refine ⟨δ, hδ, fun h hh ↦ ⟨hnonneg h hh 0, ?_, hnonneg h hh 2⟩⟩
  simp [hx.2.1, lvrmField_eq_zero_of_coord_eq_zero φ hx.2.1]

/-- On `boundaryFaceZ`, `lvrmField φ x` lies in `tangentConeAt ℝ≥0 boundaryFaceZ x`. -/
theorem lvrmField_mem_tangentConeAt_boundaryFaceZ (φ : LVRMCoefficients) (x : Fin 3 → ℝ)
    (hx : x ∈ boundaryFaceZ) : lvrmField φ x ∈ tangentConeAt ℝ≥0 boundaryFaceZ x := by
  refine mem_tangentConeAt_of_small_ray ?_
  obtain ⟨δ, hδ, hnonneg⟩ :=
    exists_pos_forall_coord_nonneg φ (boundaryFaceZ_subset_positiveRegion hx)
  refine ⟨δ, hδ, fun h hh ↦ ⟨hnonneg h hh 0, hnonneg h hh 1, ?_⟩⟩
  simp [hx.2.2, lvrmField_eq_zero_of_coord_eq_zero φ hx.2.2]

/-! ### 3. Scalar Integrating-Factor Representation and Sign Invariance -/

private lemma eq_mul_exp_integral_of_le {u g : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hu : ∀ r ∈ Icc a b, HasDerivWithinAt u (u r * g r) s r)
    (hg : ContinuousOn g (Icc a b)) :
    u b = u a * Real.exp (∫ r in a..b, g r) := by
  have hsub : Icc a b ⊆ s := hs.out ha hb
  let G : ℝ → ℝ := fun r ↦ ∫ τ in a..r, g τ
  let w : ℝ → ℝ := fun r ↦ u r * Real.exp (-G r)
  have hG_cont : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval'
        (hg.intervalIntegrable_of_Icc hab.le) left_mem_uIcc
  have hu_cont : ContinuousOn u (Icc a b) :=
    fun r hr ↦ (hu r hr).continuousWithinAt.mono hsub
  have hw_cont : ContinuousOn w (Icc a b) :=
    hu_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg)
  have hw_deriv : ∀ r ∈ Ioo a b, HasDerivAt w 0 r := fun r hr ↦ by
    have hr_Icc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hu_at : HasDerivAt u (u r * g r) r :=
      (hu r hr_Icc).hasDerivAt (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub,
        isOpen_Ioo, hr⟩)
    have hIcc_nhds : Icc a b ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hg_at : ContinuousAt g r := (hg r hr_Icc).continuousAt hIcc_nhds
    have hg_int : IntervalIntegrable g volume a r :=
      (hg.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hG_at : HasDerivAt G (g r) r :=
      intervalIntegral.integral_hasDerivAt_right hg_int
        ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr) hg_at
    have hexp_at : HasDerivAt (fun τ ↦ Real.exp (-G τ)) (Real.exp (-G r) * (-g r)) r :=
      hG_at.fun_neg.exp
    exact (hu_at.mul hexp_at).congr_deriv (by ring)
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hab hw_cont
    (fun r hr ↦ hw_deriv r hr)
  have hwa : w a = u a := by simp [w, G]
  have hwb : w a = w b := by
    have hzero : (w b - w a) / (b - a) = 0 := hc.symm
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    linarith [div_eq_zero_iff.mp hzero |>.resolve_right hba]
  have hwb_eq : w b = u a := hwb.symm.trans hwa
  dsimp only [w] at hwb_eq
  calc u b = (u b * Real.exp (-G b)) * Real.exp (G b) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = u a * Real.exp (G b) := by rw [hwb_eq]

/-- **Scalar integrating-factor identity**: on any interval `s : Set ℝ` (`s.OrdConnected`), if
`u` satisfies `HasDerivWithinAt u (u r * g r) s r` and `g` is continuous on `uIcc t₀ t`, then
`u t = u t₀ * Real.exp (∫ r in t₀..t, g r)`. -/
theorem eq_mul_exp_integral_of_hasDerivWithinAt {u g : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hu : ∀ r ∈ uIcc t₀ t, HasDerivWithinAt u (u r * g r) s r)
    (hg : ContinuousOn g (uIcc t₀ t)) :
    u t = u t₀ * Real.exp (∫ r in t₀..t, g r) := by
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · rw [uIcc_of_le hlt.le] at hu hg
    exact eq_mul_exp_integral_of_le hs ht₀ ht hlt hu hg
  · simp
  · rw [uIcc_of_ge hgt.le] at hu hg
    have hba := eq_mul_exp_integral_of_le hs ht ht₀ hgt hu hg
    rw [intervalIntegral.integral_symm t₀ t, Real.exp_neg] at hba
    have hexp : Real.exp (∫ r in t₀..t, g r) ≠ 0 := (Real.exp_pos _).ne'
    rw [hba, mul_assoc, inv_mul_cancel₀ hexp, mul_one]

/-- Nonnegativity invariance from scalar integrating-factor identity. -/
theorem nonneg_of_hasDerivWithinAt_mul {u g : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hu : ∀ r ∈ uIcc t₀ t, HasDerivWithinAt u (u r * g r) s r)
    (hg : ContinuousOn g (uIcc t₀ t)) (hu₀ : 0 ≤ u t₀) : 0 ≤ u t := by
  rw [eq_mul_exp_integral_of_hasDerivWithinAt hs ht₀ ht hu hg]
  exact mul_nonneg hu₀ (Real.exp_pos _).le

/-- Strict positivity invariance from scalar integrating-factor identity. -/
theorem pos_of_hasDerivWithinAt_mul {u g : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hu : ∀ r ∈ uIcc t₀ t, HasDerivWithinAt u (u r * g r) s r)
    (hg : ContinuousOn g (uIcc t₀ t)) (hu₀ : 0 < u t₀) : 0 < u t := by
  rw [eq_mul_exp_integral_of_hasDerivWithinAt hs ht₀ ht hu hg]
  exact mul_pos hu₀ (Real.exp_pos _)

/-- Zero-coordinate invariance from scalar integrating-factor identity. -/
theorem eq_zero_of_hasDerivWithinAt_mul {u g : ℝ → ℝ} {s : Set ℝ}
    (hs : s.OrdConnected) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hu : ∀ r ∈ uIcc t₀ t, HasDerivWithinAt u (u r * g r) s r)
    (hg : ContinuousOn g (uIcc t₀ t)) (hu₀ : u t₀ = 0) : u t = 0 := by
  rw [eq_mul_exp_integral_of_hasDerivWithinAt hs ht₀ ht hu hg, hu₀, zero_mul]

/-! ### 4. Theorem `th:cns`: Trajectory Invariance and Maximal Solutions -/

private def coordMultiplier (φ : LVRMCoefficients) (γ : ℝ → Fin 3 → ℝ) :
    Fin 3 → ℝ → ℝ
  | 0 => fun r ↦ 1 - γ r 0 - γ r 1 / (1 + φ.a * γ r 0) - γ r 2 / (1 + φ.b * γ r 0)
  | 1 => fun r ↦ φ.c * γ r 0 / (1 + φ.a * γ r 0) - φ.mu - φ.alpha * γ r 2
  | 2 => fun r ↦ φ.d * γ r 0 / (1 + φ.b * γ r 0) - φ.nu - φ.beta * γ r 1

private lemma lvrmField_coord_eq_mul (φ : LVRMCoefficients) (γ : ℝ → Fin 3 → ℝ)
    (i : Fin 3) (r : ℝ) :
    lvrmField φ (γ r) i = γ r i * coordMultiplier φ γ i r := by
  fin_cases i
  · simp [lvrmField_zero, coordMultiplier, mul_sub, mul_div_assoc]
  · simp [lvrmField_one, coordMultiplier]
    ring
  · simp [lvrmField_two, coordMultiplier]
    ring

private lemma continuousOn_coordMultiplier {φ : LVRMCoefficients} {s : Set ℝ}
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (i : Fin 3) :
    ContinuousOn (coordMultiplier φ γ i) s := by
  have hcont_γ : ContinuousOn γ s := fun t ht ↦ (hγ t ht).continuousWithinAt
  have h0 : ContinuousOn (fun r ↦ γ r 0) s := (continuous_apply 0).comp_continuousOn hcont_γ
  have h1 : ContinuousOn (fun r ↦ γ r 1) s := (continuous_apply 1).comp_continuousOn hcont_γ
  have h2 : ContinuousOn (fun r ↦ γ r 2) s := (continuous_apply 2).comp_continuousOn hcont_γ
  have hda : ContinuousOn (fun r ↦ 1 + φ.a * γ r 0) s :=
    continuousOn_const.add (continuousOn_const.mul h0)
  have hdb : ContinuousOn (fun r ↦ 1 + φ.b * γ r 0) s :=
    continuousOn_const.add (continuousOn_const.mul h0)
  fin_cases i
  · exact ((continuousOn_const.sub h0).sub (h1.div hda fun r hr ↦ (hdom r hr).1)).sub
      (h2.div hdb fun r hr ↦ (hdom r hr).2)
  · exact (((continuousOn_const.mul h0).div hda fun r hr ↦ (hdom r hr).1).sub
      continuousOn_const).sub (continuousOn_const.mul h2)
  · exact (((continuousOn_const.mul h0).div hdb fun r hr ↦ (hdom r hr).2).sub
      continuousOn_const).sub (continuousOn_const.mul h1)

/-- Along any integral curve staying in `positiveDenominatorSet φ` on an interval `s`, each
coordinate preserves `0 ≤`, `0 <`, and `= 0` across all `t ∈ s`. -/
theorem lvrm_coord_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (i : Fin 3) :
    ∀ t ∈ s,
      (0 ≤ γ t₀ i → 0 ≤ γ t i) ∧
      (0 < γ t₀ i → 0 < γ t i) ∧
      (γ t₀ i = 0 → γ t i = 0) := by
  intro t ht
  have hu : ∀ r ∈ uIcc t₀ t,
      HasDerivWithinAt (fun τ ↦ γ τ i) (γ r i * coordMultiplier φ γ i r) s r := by
    intro r hr
    have hrs : r ∈ s := hs.uIcc_subset ht₀ ht hr
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt r (hγ r hrs)
    rw [← lvrmField_coord_eq_mul φ γ i r]
    exact hd
  have hg : ContinuousOn (coordMultiplier φ γ i) (uIcc t₀ t) :=
    (continuousOn_coordMultiplier hγ hdom i).mono (hs.uIcc_subset ht₀ ht)
  exact ⟨fun h0 ↦ nonneg_of_hasDerivWithinAt_mul hs ht₀ ht hu hg h0,
    fun h0 ↦ pos_of_hasDerivWithinAt_mul hs ht₀ ht hu hg h0,
    fun h0 ↦ eq_zero_of_hasDerivWithinAt_mul hs ht₀ ht hu hg h0⟩

/-- **Theorem `th:cns` (conditional on `positiveDenominatorSet`)**: `positiveRegion` is invariant
under LV-RM integral curves on any interval `s` staying in `positiveDenominatorSet φ`. -/
theorem positiveRegion_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (hγ₀ : γ t₀ ∈ positiveRegion) :
    ∀ t ∈ s, γ t ∈ positiveRegion := fun t ht i ↦
  (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom i t ht).1 (hγ₀ i)

/-- **Strict interior invariance (conditional on `positiveDenominatorSet`)**:
`strictPositiveRegion` is invariant under LV-RM integral curves on any interval `s` staying in
`positiveDenominatorSet φ`. -/
theorem strictPositiveRegion_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (hγ₀ : γ t₀ ∈ strictPositiveRegion) :
    ∀ t ∈ s, γ t ∈ strictPositiveRegion := fun t ht i ↦
  (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom i t ht).2.1 (hγ₀ i)

/-- **Boundary face `S_X` invariance (conditional on `positiveDenominatorSet`)**. -/
theorem boundaryFaceX_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (hγ₀ : γ t₀ ∈ boundaryFaceX) :
    ∀ t ∈ s, γ t ∈ boundaryFaceX := fun t ht ↦
  ⟨(lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 0 t ht).2.2 hγ₀.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 1 t ht).1 hγ₀.2.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 2 t ht).1 hγ₀.2.2⟩

/-- **Boundary face `S_Y` invariance (conditional on `positiveDenominatorSet`)**. -/
theorem boundaryFaceY_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (hγ₀ : γ t₀ ∈ boundaryFaceY) :
    ∀ t ∈ s, γ t ∈ boundaryFaceY := fun t ht ↦
  ⟨(lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 0 t ht).1 hγ₀.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 1 t ht).2.2 hγ₀.2.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 2 t ht).1 hγ₀.2.2⟩

/-- **Boundary face `S_Z` invariance (conditional on `positiveDenominatorSet`)**. -/
theorem boundaryFaceZ_invariant_of_mem_positiveDenominatorSet {φ : LVRMCoefficients}
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hdom : ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ) (hγ₀ : γ t₀ ∈ boundaryFaceZ) :
    ∀ t ∈ s, γ t ∈ boundaryFaceZ := fun t ht ↦
  ⟨(lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 0 t ht).1 hγ₀.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 1 t ht).1 hγ₀.2.1,
   (lvrm_coord_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom 2 t ht).2.2 hγ₀.2.2⟩

private lemma mem_positiveDenominatorSet_on_of_isNonnegSaturation {φ : LVRMCoefficients}
    (hφ : φ.IsNonnegSaturation) {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s)
    (hγ₀ : γ t₀ ∈ positiveRegion) :
    ∀ t ∈ s, γ t ∈ positiveDenominatorSet φ := by
  intro t ht
  let I : Set ℝ := uIcc t₀ t
  have hI_sub : I ⊆ s := hs.uIcc_subset ht₀ ht
  have hγ_I : Continuous (I.domRestrict γ) :=
    ContinuousOn.domRestrict fun r hr ↦ (hγ r (hI_sub hr)).continuousWithinAt.mono hI_sub
  let m : ℝ → ℝ := fun r ↦ min (1 + φ.a * γ r 0) (1 + φ.b * γ r 0)
  have hm_I : Continuous (I.domRestrict m) :=
    (continuous_const.add (continuous_const.mul ((continuous_apply 0).comp hγ_I))).min
      (continuous_const.add (continuous_const.mul ((continuous_apply 0).comp hγ_I)))
  let A : Set I := {u | ∀ r ∈ uIcc t₀ (u : ℝ), (1 / 2 : ℝ) ≤ m r}
  have hA_ne : A.Nonempty := by
    refine ⟨⟨t₀, left_mem_uIcc⟩, fun r hr ↦ ?_⟩
    rw [uIcc_self, mem_singleton_iff] at hr; rw [hr]
    exact le_min (by linarith [mul_nonneg hφ.1 (hγ₀ 0)]) (by linarith [mul_nonneg hφ.2 (hγ₀ 0)])
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro u hu
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hu
    rcases hu with ⟨r, hr_uIcc, hlt⟩
    rcases eq_or_ne r (u : ℝ) with rfl | hne
    · obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp hm_I.continuousAt (1 / 2 - m u) (by linarith)
      refine ⟨δ, hδ, fun v hv hvA ↦ ?_⟩
      have hdist : |m v - m u| < 1 / 2 - m u := hball hv
      linarith [abs_lt.mp hdist, hvA v.1 right_mem_uIcc]
    · refine ⟨dist r (u : ℝ), dist_pos.mpr hne, fun v hv hvA ↦ ?_⟩
      have hrv : r ∈ uIcc t₀ (v : ℝ) := by
        have hdv : |((v : ℝ) - (u : ℝ))| < |r - (u : ℝ)| := hv
        rw [mem_uIcc] at hr_uIcc ⊢
        rcases hr_uIcc with ⟨htr, hru⟩ | ⟨hur, hrt⟩
        · have h1 := abs_lt.mp (by rwa [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hru hne))] at hdv)
          exact Or.inl ⟨htr, by linarith⟩
        · have h1 := abs_lt.mp
            (by rwa [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hur hne.symm))] at hdv)
          exact Or.inr ⟨by linarith, hrt⟩
      exact absurd (hvA r hrv) (not_le_of_gt hlt)
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro u hu
    let J : Set ℝ := uIcc t₀ (u : ℝ)
    have hJ_sub : J ⊆ I := ordConnected_uIcc.uIcc_subset left_mem_uIcc u.2
    have hJ_dom : ∀ r ∈ J, γ r ∈ positiveDenominatorSet φ := fun r hr ↦ by
      have hm := hu r hr
      exact ⟨by linarith [min_le_left (1 + φ.a * γ r 0) (1 + φ.b * γ r 0)],
        by linarith [min_le_right (1 + φ.a * γ r 0) (1 + φ.b * γ r 0)]⟩
    have hγu_pos : γ (u : ℝ) ∈ positiveRegion :=
      positiveRegion_invariant_of_mem_positiveDenominatorSet ordConnected_uIcc left_mem_uIcc
        (hγ.mono (hJ_sub.trans hI_sub)) hJ_dom hγ₀ u.1 right_mem_uIcc
    have hmu_ge : 1 ≤ m u :=
      le_min (by linarith [mul_nonneg hφ.1 (hγu_pos 0)])
        (by linarith [mul_nonneg hφ.2 (hγu_pos 0)])
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hm_I.continuousAt (1 / 2) (by positivity)
    refine ⟨δ, hδ, fun v hv r hr ↦ ?_⟩
    have huIcc_split : uIcc t₀ (v : ℝ) ⊆ uIcc t₀ (u : ℝ) ∪ uIcc (u : ℝ) (v : ℝ) := by
      intro w hw; rw [mem_uIcc] at hw; rw [mem_union, mem_uIcc, mem_uIcc]
      rcases hw with ⟨htw, hwv⟩ | ⟨hvw, hwt⟩
      · rcases le_total w (u : ℝ) with hwu | huw <;>
          [exact Or.inl (Or.inl ⟨htw, hwu⟩); exact Or.inr (Or.inl ⟨huw, hwv⟩)]
      · rcases le_total (u : ℝ) w with huw | hwu <;>
          [exact Or.inl (Or.inr ⟨huw, hwt⟩); exact Or.inr (Or.inr ⟨hvw, hwu⟩)]
    rcases huIcc_split hr with hru | hruv
    · exact hu r hru
    · have hrI : r ∈ I := ordConnected_uIcc.uIcc_subset u.2 v.2 hruv
      have hdr : dist (⟨r, hrI⟩ : I) u < δ := by
        change |r - (u : ℝ)| < δ
        have hv_lt : |(v : ℝ) - (u : ℝ)| < δ := hv
        rw [mem_uIcc] at hruv
        rcases hruv with ⟨hur, _⟩ | ⟨_, hru⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hur)]
          exact lt_of_le_of_lt (by linarith) ((le_abs_self _).trans_lt hv_lt)
        · rw [abs_of_nonpos (sub_nonpos.mpr hru)]
          exact lt_of_le_of_lt (by linarith) ((neg_le_abs _).trans_lt hv_lt)
      have hm_r : |m r - m u| < 1 / 2 := hball hdr
      linarith [abs_lt.mp hm_r]
  have : ConnectedSpace I :=
    isConnected_iff_connectedSpace.mp ⟨nonempty_uIcc, isPreconnected_uIcc⟩
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
  have hm_t := (hA_univ.symm ▸ mem_univ (⟨t, right_mem_uIcc⟩ : I)) t right_mem_uIcc
  exact ⟨by linarith [min_le_left (1 + φ.a * γ t 0) (1 + φ.b * γ t 0)],
    by linarith [min_le_right (1 + φ.a * γ t 0) (1 + φ.b * γ t 0)]⟩

/-- **Theorem `th:cns` (unconditional under nonnegative saturation)**: when `0 ≤ φ.a ∧ 0 ≤ φ.b`,
any LV-RM integral curve `γ` on an interval `s` starting at `γ t₀ ∈ positiveRegion` automatically
remains in both `positiveRegion` and `positiveDenominatorSet φ` for all `t ∈ s`. -/
theorem positiveRegion_invariant {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s) (hγ₀ : γ t₀ ∈ positiveRegion) :
    ∀ t ∈ s, γ t ∈ positiveRegion ∧ γ t ∈ positiveDenominatorSet φ :=
  have hdom := mem_positiveDenominatorSet_on_of_isNonnegSaturation hφ hs ht₀ hγ hγ₀
  fun t ht ↦ ⟨positiveRegion_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ hdom hγ₀ t ht,
    hdom t ht⟩

/-- **Strict interior invariance under nonnegative saturation**: whenever `0 ≤ φ.a ∧ 0 ≤ φ.b`,
any LV-RM integral curve starting in `strictPositiveRegion` remains in `strictPositiveRegion`. -/
theorem strictPositiveRegion_invariant {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s) (hγ₀ : γ t₀ ∈ strictPositiveRegion) :
    ∀ t ∈ s, γ t ∈ strictPositiveRegion :=
  strictPositiveRegion_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ
    (mem_positiveDenominatorSet_on_of_isNonnegSaturation hφ hs ht₀ hγ
      (strictPositiveRegion_subset_positiveRegion hγ₀)) hγ₀

/-- **Boundary face `S_X` invariance under nonnegative saturation**. -/
theorem boundaryFaceX_invariant {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s) (hγ₀ : γ t₀ ∈ boundaryFaceX) :
    ∀ t ∈ s, γ t ∈ boundaryFaceX :=
  boundaryFaceX_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ
    (mem_positiveDenominatorSet_on_of_isNonnegSaturation hφ hs ht₀ hγ
      (boundaryFaceX_subset_positiveRegion hγ₀)) hγ₀

/-- **Boundary face `S_Y` invariance under nonnegative saturation**. -/
theorem boundaryFaceY_invariant {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s) (hγ₀ : γ t₀ ∈ boundaryFaceY) :
    ∀ t ∈ s, γ t ∈ boundaryFaceY :=
  boundaryFaceY_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ
    (mem_positiveDenominatorSet_on_of_isNonnegSaturation hφ hs ht₀ hγ
      (boundaryFaceY_subset_positiveRegion hγ₀)) hγ₀

/-- **Boundary face `S_Z` invariance under nonnegative saturation**. -/
theorem boundaryFaceZ_invariant {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {s : Set ℝ} (hs : s.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) s) (hγ₀ : γ t₀ ∈ boundaryFaceZ) :
    ∀ t ∈ s, γ t ∈ boundaryFaceZ :=
  boundaryFaceZ_invariant_of_mem_positiveDenominatorSet hs ht₀ hγ
    (mem_positiveDenominatorSet_on_of_isNonnegSaturation hφ hs ht₀ hγ
      (boundaryFaceZ_subset_positiveRegion hγ₀)) hγ₀

/-- **Maximal open-interval existence, uniqueness, and invariance on `positiveRegion`**: when
`φ.IsNonnegSaturation` (`0 ≤ φ.a ∧ 0 ≤ φ.b`) and `x₀ ∈ positiveRegion`, there exist a maximal open
interval `J ∋ 0` and a unique solution `γ` with `γ 0 = x₀` staying in `positiveRegion` and
`positiveDenominatorSet φ` on all of `J`. Any competing integral curve on an open interval `I ∋ 0`
or forward interval `[0, T)` automatically stays in `positiveDenominatorSet φ` and agrees with
`γ`. -/
theorem exists_maximalIntegralCurve_positiveRegion {φ : LVRMCoefficients}
    (hφ : φ.IsNonnegSaturation) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ positiveRegion) :
    ∃ (J : Set ℝ) (γ : ℝ → Fin 3 → ℝ),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, γ t ∈ positiveRegion ∧ γ t ∈ positiveDenominatorSet φ ∧
        HasDerivAt γ (lvrmField φ (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → Fin 3 → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = x₀ → IsIntegralCurveOn δ (fun _ ↦ lvrmField φ) I → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → Fin 3 → ℝ), 0 < T → δ 0 = x₀ →
        IsIntegralCurveOn δ (fun _ ↦ lvrmField φ) (Ico 0 T) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) := by
  have hx₀_dom : x₀ ∈ positiveDenominatorSet φ :=
    positiveRegion_subset_positiveDenominatorSet hφ hx₀
  have hv_c1 : ContDiffOn ℝ 1 (lvrmField φ) (positiveDenominatorSet φ) :=
    (contDiffOn_lvrmField φ).of_le le_top
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_positiveDenominatorSet φ) hv_c1 hx₀_dom
  have hγ_ic : IsIntegralCurveOn γ (fun _ ↦ lvrmField φ) J :=
    fun t ht ↦ (hγ_sol t ht).2.hasDerivWithinAt
  have hγ_inv := positiveRegion_invariant hφ hJ_ord h0J hγ_ic (hγ0.symm ▸ hx₀)
  refine ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, fun t ht ↦
    ⟨(hγ_inv t ht).1, (hγ_sol t ht).1, (hγ_sol t ht).2⟩, ?_, ?_⟩
  · intro I δ hI_open hI_ord h0I hδ0 hδ_ic
    have hδ_inv := positiveRegion_invariant hφ hI_ord h0I hδ_ic (hδ0.symm ▸ hx₀)
    exact huniq_open I δ hI_open hI_ord h0I hδ0 fun t ht ↦
      ⟨(hδ_inv t ht).2, (hδ_ic t ht).hasDerivAt (hI_open.mem_nhds ht)⟩
  · intro T δ hT hδ0 hδ_ic
    have hδ_inv := positiveRegion_invariant hφ ordConnected_Ico ⟨le_rfl, hT⟩ hδ_ic
      (hδ0.symm ▸ hx₀)
    exact huniq_Ico T δ hT hδ0 fun t ht ↦ by
      refine ⟨(hδ_inv t ht).2, ?_⟩
      have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))
          fun r hr ↦ ⟨hr.1, hr.2⟩
      exact (hδ_ic t ht).mono_of_mem_nhdsWithin hnhds

/-- **Forward uniqueness on `[0, ∞)` for solutions starting in `positiveRegion`**: under
nonnegative saturation, any two LV-RM integral curves on `[0, ∞)` sharing an initial state in
`positiveRegion` coincide on `[0, ∞)`. -/
theorem eqOn_Ici_positiveRegion {φ : LVRMCoefficients} (hφ : φ.IsNonnegSaturation)
    {γ₁ γ₂ : ℝ → Fin 3 → ℝ}
    (hγ₁ : IsIntegralCurveOn γ₁ (fun _ ↦ lvrmField φ) (Ici 0))
    (hγ₂ : IsIntegralCurveOn γ₂ (fun _ ↦ lvrmField φ) (Ici 0))
    (h0 : γ₁ 0 = γ₂ 0) (hx₀ : γ₁ 0 ∈ positiveRegion) :
    EqOn γ₁ γ₂ (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (lvrmField φ) (positiveDenominatorSet φ) :=
    (contDiffOn_lvrmField φ).of_le le_top
  have h1 := positiveRegion_invariant hφ ordConnected_Ici le_rfl hγ₁ hx₀
  have h2 := positiveRegion_invariant hφ ordConnected_Ici le_rfl hγ₂ (h0 ▸ hx₀)
  exact ODE.eqOn_Ici_of_contDiffOn_open (isOpen_positiveDenominatorSet φ) hv_c1
    (fun t ht ↦ ⟨(h1 t ht).2, hγ₁ t ht⟩)
    (fun t ht ↦ ⟨(h2 t ht).2, hγ₂ t ht⟩) h0

end Papers.arxiv_2212_07630
