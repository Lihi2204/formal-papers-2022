module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talant Talipov, "Gromov-Hausdorff distance
   between vertex sets of regular polygons inscribed in a given circle", arXiv:2210.09971 (v1),
   https://arxiv.org/abs/2210.09971, DOI: https://doi.org/10.3103/S0027132223030075. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import PaperLib.Topology.Instances.AddCircle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Topology.Circle.AddCircle

/-!
# Intrinsic Unit Circle, Inscribed Regular Polygons, and Cyclic Arc Geometry

This module develops the intrinsic metric geometry of the unit circle $S^1$ and the vertex sets
$P_n$ of inscribed regular $n$-gons endowed with the restricted round (geodesic central-angle)
metric, together with the cyclic distance, diameter, partition-diameter, arc-cardinality, and
piecewise-linear Lipschitz estimates underlying `arXiv:2210.09971v1`.

1. **Intrinsic round circle (`RoundCircle`)**: wraps `Circle` with distance given by the central
   angle `InnerProductGeometry.angle (z.val : ℂ) (w.val : ℂ)`, proved isometric to
   `AddCircle (2 * Real.pi)` via `addCircleIsometryEquivRoundCircle`, with diameter $\pi$ and
   chord-to-arc relation $\|z - w\| = 2 \sin(d(z, w) / 2)$.
2. **Inscribed regular polygons (`RegularPolygon n`) and `polygonGHDist`**: defines
   `regularPolygonSet n = {u : RoundCircle | u.val ^ n = 1}`, proves compactness and nonemptiness
   unconditionally for all `n : ℕ`, proves rotational invariance via
   `inscribedRegularPolygonIsometryEquiv`, and defines
   `polygonGHDist m n = GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon n)`.
3. **Cyclic vertex parameterizations, diameters, and combinatorial arc bounds**: identifies
   `RegularPolygon n` (`[NeZero n]`) isometrically with `AddCircle.torsionAddSubgroup (2 * π) n`
   and equips it with `ZMod n`, `Fin n`, and periodic `ℤ` vertex maps, exact geodesic distance
   formulas, covering radius $\pi / m$ in $S^1$, parity-dependent diameters, the odd-polygon
   $2$-partition diameter lower bound `le_max_diam_of_cover_regularPolygon_odd`, and the
   small-diameter subset cardinality bound `ncard_le_succ_of_diam_le_regularPolygon`.
4. **Piecewise-linear cyclic distance perturbation bound**: proves the Lipschitz estimate
   `abs_min_sub_min_add_le` and its rational-shift specializations `abs_min_sub_min_div_le` and
   `abs_min_sub_min_div_le_Icc`.

## Main declarations

* `Papers.arxiv_2210_09971.RoundCircle`,
  `Papers.arxiv_2210_09971.angle_toCircle_eq_dist`,
  `Papers.arxiv_2210_09971.addCircleIsometryEquivRoundCircle`,
  `Papers.arxiv_2210_09971.diam_univ_roundCircle`,
  `Papers.arxiv_2210_09971.dist_coe_circle_eq_two_mul_sin_half`
* `Papers.arxiv_2210_09971.regularPolygonSet`,
  `Papers.arxiv_2210_09971.RegularPolygon`,
  `Papers.arxiv_2210_09971.inscribedRegularPolygonSet`,
  `Papers.arxiv_2210_09971.inscribedRegularPolygonIsometryEquiv`,
  `Papers.arxiv_2210_09971.polygonGHDist`
* `Papers.arxiv_2210_09971.torsionIsometryEquivRegularPolygon`,
  `Papers.arxiv_2210_09971.polygonVertexZMod`,
  `Papers.arxiv_2210_09971.polygonVertexFin`,
  `Papers.arxiv_2210_09971.polygonVertexInt`,
  `Papers.arxiv_2210_09971.dist_polygonVertexFin`,
  `Papers.arxiv_2210_09971.dist_polygonVertexInt_add_nat`,
  `Papers.arxiv_2210_09971.abs_dist_polygonVertexInt_sub_le`
* `Papers.arxiv_2210_09971.diam_regularPolygon_even`,
  `Papers.arxiv_2210_09971.diam_regularPolygon_odd`,
  `Papers.arxiv_2210_09971.le_max_diam_of_cover_regularPolygon_odd`,
  `Papers.arxiv_2210_09971.ncard_le_succ_of_diam_le_regularPolygon`
* `Papers.arxiv_2210_09971.abs_min_sub_min_add_le`,
  `Papers.arxiv_2210_09971.abs_min_sub_min_div_le`,
  `Papers.arxiv_2210_09971.abs_min_sub_min_div_le_Icc`

## Source correspondence

* Section 3 setup (`main.tex`, line 110): `RoundCircle`,
  `RegularPolygon`, `inscribedRegularPolygonIsometryEquiv`, `polygonGHDist`,
  `regularPolygonSet_two_eq`, `dist_ne_regularPolygon_two`.
* Lemma 3.1 (`main.tex`, lines 122–165): `abs_min_sub_min_add_le`,
  `abs_min_sub_min_div_le`, `abs_min_sub_min_div_le_Icc`.
* Section 3 polygon diameters and partition/arc geometry (`main.tex`, lines 179–286):
  `two_pi_div_le_dist_of_ne`, `dist_polygonVertexInt_succ`, `diam_regularPolygon_even`,
  `diam_regularPolygon_odd`, `diam_regularPolygon_three_eq`,
  `diam_regularPolygon_three_ne_pi_sub_pi_div_six`,
  `le_max_diam_of_cover_regularPolygon_odd`, `ncard_le_succ_of_diam_le_regularPolygon`.
-/

public noncomputable section

open Complex Real Set Metric
open scoped ComplexConjugate RealInnerProductSpace

namespace Papers.arxiv_2210_09971

/-! ### 1. Unit circle $S^1$ with intrinsic round (geodesic) metric -/

/-- A point on the unit circle $S^1 = \{z \in \mathbb{C} : \|z\| = 1\}$ equipped with the
intrinsic geodesic (central-angle) metric rather than the ambient Euclidean chordal metric. -/
@[ext]
structure RoundCircle where
  /-- Underlying point on the complex unit circle `Circle`. -/
  val : Circle

/-- Wraps a point of `Circle` as a point of `RoundCircle`. -/
def RoundCircle.ofCircle (z : Circle) : RoundCircle := ⟨z⟩

@[simp, grind =]
theorem RoundCircle.val_ofCircle (z : Circle) : (RoundCircle.ofCircle z).val = z := by rfl

@[simp, grind =]
theorem RoundCircle.ofCircle_val (u : RoundCircle) : RoundCircle.ofCircle u.val = u := by rfl

/-- Canonical equivalence between `RoundCircle` and `Circle`. -/
def RoundCircle.equivCircle : RoundCircle ≃ Circle where
  toFun := RoundCircle.val
  invFun := RoundCircle.ofCircle
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem RoundCircle.equivCircle_apply (u : RoundCircle) : RoundCircle.equivCircle u = u.val := by
  rfl

@[simp, grind =]
theorem RoundCircle.equivCircle_symm_apply (z : Circle) :
    RoundCircle.equivCircle.symm z = RoundCircle.ofCircle z := by rfl

/-- The unoriented Euclidean central angle between `AddCircle.toCircle θ₁` and
`AddCircle.toCircle θ₂` in `ℂ` equals the quotient distance `dist θ₁ θ₂` on
`AddCircle (2 * Real.pi)`. -/
theorem angle_toCircle_eq_dist (θ₁ θ₂ : AddCircle (2 * Real.pi)) :
    InnerProductGeometry.angle (AddCircle.toCircle θ₁ : ℂ) (AddCircle.toCircle θ₂ : ℂ) =
      dist θ₁ θ₂ := by
  let t : ℝ := Real.Angle.toReal (θ₁ - θ₂)
  have ht_coe : (t : AddCircle (2 * Real.pi)) = θ₁ - θ₂ :=
    Real.Angle.coe_toReal (θ₁ - θ₂)
  have ht_abs : |t| ≤ Real.pi :=
    Real.Angle.abs_toReal_le_pi (θ₁ - θ₂)
  have htoCircle_sub :
      (AddCircle.toCircle (θ₁ - θ₂) : ℂ) =
        (AddCircle.toCircle θ₁ : ℂ) * conj (AddCircle.toCircle θ₂ : ℂ) := by
    rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
  have hcos_angle :
      Real.cos
          (InnerProductGeometry.angle (AddCircle.toCircle θ₁ : ℂ) (AddCircle.toCircle θ₂ : ℂ)) =
        Real.cos |t| := by
    rw [InnerProductGeometry.cos_angle, Circle.norm_coe, Circle.norm_coe, mul_one, div_one,
      real_inner_comm, Complex.inner, ← htoCircle_sub, ← ht_coe, AddCircle.re_toCircle_coe,
      div_self Real.two_pi_pos.ne', one_mul, Real.cos_abs]
  have hangle :
      InnerProductGeometry.angle (AddCircle.toCircle θ₁ : ℂ) (AddCircle.toCircle θ₂ : ℂ) = |t| := by
    rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _),
      hcos_angle, Real.arccos_cos (abs_nonneg _) ht_abs]
  have hdist : dist θ₁ θ₂ = |t| := by
    rw [dist_eq_norm, ← ht_coe]
    refine (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr ?_
    rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
    exact ht_abs
  exact hangle.trans hdist.symm

private lemma angle_val_eq_dist_symm (z w : RoundCircle) :
    InnerProductGeometry.angle (z.val : ℂ) (w.val : ℂ) =
      dist ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z.val)
        ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm w.val) := by
  let θ₁ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z.val
  let θ₂ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm w.val
  have hz : AddCircle.toCircle θ₁ = z.val := by
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]
  have hw : AddCircle.toCircle θ₂ = w.val := by
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]
  conv_lhs => rw [← hz, ← hw]
  exact angle_toCircle_eq_dist θ₁ θ₂

/-- Intrinsic round (geodesic central-angle) metric space structure on `RoundCircle`. -/
instance instMetricSpaceRoundCircle : MetricSpace RoundCircle where
  dist z w := InnerProductGeometry.angle (z.val : ℂ) (w.val : ℂ)
  dist_self z := InnerProductGeometry.angle_self z.val.coe_ne_zero
  dist_comm z w := InnerProductGeometry.angle_comm (z.val : ℂ) (w.val : ℂ)
  dist_triangle x y z := by
    rw [angle_val_eq_dist_symm x z, angle_val_eq_dist_symm x y, angle_val_eq_dist_symm y z]
    exact dist_triangle _ _ _
  eq_of_dist_eq_zero {x y} h := by
    rw [angle_val_eq_dist_symm x y, dist_eq_zero, EmbeddingLike.apply_eq_iff_eq] at h
    exact RoundCircle.ext h

/-- The geodesic distance on `RoundCircle` is the central angle in `ℂ`. -/
theorem RoundCircle.dist_def (z w : RoundCircle) :
    dist z w = InnerProductGeometry.angle (z.val : ℂ) (w.val : ℂ) := by rfl

/-- Explicit isometric equivalence `AddCircle (2 * π) ≃ᵢ RoundCircle` sending `θ` to
`⟨AddCircle.toCircle θ⟩`. -/
def addCircleIsometryEquivRoundCircle : AddCircle (2 * Real.pi) ≃ᵢ RoundCircle where
  toFun θ := ⟨AddCircle.toCircle θ⟩
  invFun z := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z.val
  left_inv θ := by
    dsimp only
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.symm_apply_apply]
  right_inv z := by
    ext1
    dsimp only
    exact (AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne' _).symm.trans
      ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').apply_symm_apply z.val)
  isometry_toFun := Isometry.of_dist_eq angle_toCircle_eq_dist

@[simp, grind =]
theorem addCircleIsometryEquivRoundCircle_apply (θ : AddCircle (2 * Real.pi)) :
    addCircleIsometryEquivRoundCircle θ = ⟨AddCircle.toCircle θ⟩ := by rfl

/-- Underlying `Circle` value of `addCircleIsometryEquivRoundCircle θ`. -/
@[grind =]
theorem val_addCircleIsometryEquivRoundCircle (θ : AddCircle (2 * Real.pi)) :
    (addCircleIsometryEquivRoundCircle θ).val = AddCircle.toCircle θ := by rfl

@[simp, grind =]
theorem addCircleIsometryEquivRoundCircle_symm_apply (z : RoundCircle) :
    addCircleIsometryEquivRoundCircle.symm z =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z.val := by rfl

/-- Homeomorphism between `RoundCircle` (with its geodesic metric topology) and `Circle` (with its
subspace topology in `ℂ`), confirming both topologies coincide. -/
def roundCircleHomeomorphCircle : RoundCircle ≃ₜ Circle :=
  addCircleIsometryEquivRoundCircle.toHomeomorph.symm.trans
    (AddCircle.homeomorphCircle Real.two_pi_pos.ne')

@[simp, grind =]
theorem roundCircleHomeomorphCircle_apply (z : RoundCircle) :
    roundCircleHomeomorphCircle z = z.val := by
  change AddCircle.homeomorphCircle Real.two_pi_pos.ne'
    ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z.val) = z.val
  exact (AddCircle.homeomorphCircle Real.two_pi_pos.ne').apply_symm_apply z.val

@[simp, grind =]
theorem roundCircleHomeomorphCircle_symm_apply (z : Circle) :
    roundCircleHomeomorphCircle.symm z = RoundCircle.ofCircle z := by
  apply roundCircleHomeomorphCircle.injective
  rw [Homeomorph.apply_symm_apply, roundCircleHomeomorphCircle_apply, RoundCircle.val_ofCircle]

/-- The projection `RoundCircle.val : RoundCircle → Circle` is continuous. -/
@[continuity, fun_prop]
theorem RoundCircle.continuous_val : Continuous RoundCircle.val := by
  have heq : RoundCircle.val = ⇑roundCircleHomeomorphCircle :=
    funext fun z ↦ (roundCircleHomeomorphCircle_apply z).symm
  rw [heq]
  exact roundCircleHomeomorphCircle.continuous

/-- Wrapping `RoundCircle.ofCircle : Circle → RoundCircle` is continuous. -/
@[continuity, fun_prop]
theorem RoundCircle.continuous_ofCircle : Continuous RoundCircle.ofCircle := by
  have heq : RoundCircle.ofCircle = ⇑roundCircleHomeomorphCircle.symm :=
    funext fun z ↦ (roundCircleHomeomorphCircle_symm_apply z).symm
  rw [heq]
  exact roundCircleHomeomorphCircle.symm.continuous

/-- The intrinsic unit circle `RoundCircle` is compact. -/
instance instCompactSpaceRoundCircle : CompactSpace RoundCircle :=
  roundCircleHomeomorphCircle.symm.compactSpace

/-- The intrinsic unit circle `RoundCircle` is nonempty, witnessed by `1 ∈ S¹`. -/
instance instNonemptyRoundCircle : Nonempty RoundCircle := ⟨⟨1⟩⟩

/-- Every closed geodesic ball in `RoundCircle` is compact. -/
instance instProperSpaceRoundCircle : ProperSpace RoundCircle := proper_of_compact

/-- Every pair of points on `RoundCircle` has geodesic distance at most $\pi$. -/
theorem dist_le_pi_roundCircle (z w : RoundCircle) : dist z w ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi (z.val : ℂ) (w.val : ℂ)

/-- The geodesic diameter of the unit circle `RoundCircle` is $\pi$. -/
theorem diam_univ_roundCircle : Metric.diam (Set.univ : Set RoundCircle) = Real.pi := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le Real.pi_pos.le fun z _ w _ ↦ dist_le_pi_roundCircle z w) ?_
  have h1 : dist (⟨1⟩ : RoundCircle) ⟨-1⟩ = Real.pi := by
    rw [RoundCircle.dist_def, Circle.coe_one, Circle.coe_neg, Circle.coe_one]
    exact InnerProductGeometry.angle_self_neg_of_ne_zero one_ne_zero
  rw [← h1]
  exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)

/-- Exact chord-to-arc formula on the unit circle: the Euclidean chord length `dist z.val w.val`
equals $2 \sin(d_{S^1}(z, w) / 2)$, confirming `dist z w` is the unit-circle arc length. -/
theorem dist_coe_circle_eq_two_mul_sin_half (z w : RoundCircle) :
    dist z.val w.val = 2 * Real.sin (dist z w / 2) := by
  have hsin_nonneg : 0 ≤ 2 * Real.sin (dist z w / 2) := by
    refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    linarith [dist_le_pi_roundCircle z w, Real.pi_pos]
  rw [← sq_eq_sq₀ dist_nonneg hsin_nonneg]
  have hdist_coe : dist z.val w.val = ‖(z.val : ℂ) - w.val‖ :=
    (Subtype.dist_eq z.val w.val).trans (dist_eq_norm _ _)
  have hinner : ⟪(z.val : ℂ), (w.val : ℂ)⟫ = Real.cos (dist z w) := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (z.val : ℂ) (w.val : ℂ)
    rw [Circle.norm_coe, Circle.norm_coe, mul_one, mul_one] at h
    exact h.symm
  have hcos : Real.cos (dist z w) = 1 - 2 * Real.sin (dist z w / 2) ^ 2 := by
    have h2 : dist z w = 2 * (dist z w / 2) := by ring
    nth_rw 1 [h2]
    rw [Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hdist_coe, norm_sub_sq_real, Circle.norm_coe, Circle.norm_coe, hinner, hcos]
  ring

/-- Ambient rotation of `RoundCircle` by a unit complex number `z₀ : Circle` is an isometry. -/
def rotateRoundCircle (z₀ : Circle) : RoundCircle ≃ᵢ RoundCircle where
  toFun u := ⟨z₀ * u.val⟩
  invFun u := ⟨z₀⁻¹ * u.val⟩
  left_inv u := RoundCircle.ext (inv_mul_cancel_left z₀ u.val)
  right_inv u := RoundCircle.ext (mul_inv_cancel_left z₀ u.val)
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    let θ₀ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z₀
    let θ₁ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm u.val
    let θ₂ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm v.val
    have hz₀ : AddCircle.toCircle θ₀ = z₀ := by
      rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]
    have h₁ : AddCircle.toCircle θ₁ = u.val := by
      rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]
    have h₂ : AddCircle.toCircle θ₂ = v.val := by
      rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]
    change InnerProductGeometry.angle ((z₀ * u.val : Circle) : ℂ) ((z₀ * v.val : Circle) : ℂ) =
      InnerProductGeometry.angle (u.val : ℂ) (v.val : ℂ)
    rw [← hz₀, ← h₁, ← h₂, ← AddCircle.toCircle_add, ← AddCircle.toCircle_add,
      angle_toCircle_eq_dist, angle_toCircle_eq_dist, dist_add_left]

@[simp, grind =]
theorem val_rotateRoundCircle (z₀ : Circle) (u : RoundCircle) :
    (rotateRoundCircle z₀ u).val = z₀ * u.val := by rfl

@[simp, grind =]
theorem val_rotateRoundCircle_symm (z₀ : Circle) (u : RoundCircle) :
    ((rotateRoundCircle z₀).symm u).val = z₀⁻¹ * u.val := by rfl

/-! ### 2. Vertex sets of inscribed regular $n$-gons and `polygonGHDist` -/

/-- Canonical vertex set $\{u \in S^1 : u^n = 1\}$ of a regular $n$-gon inscribed in the unit
circle `RoundCircle`. -/
def regularPolygonSet (n : ℕ) : Set RoundCircle :=
  {u : RoundCircle | u.val ^ n = 1}

/-- Definitional unfolding of `regularPolygonSet`. -/
theorem regularPolygonSet_def (n : ℕ) :
    regularPolygonSet n = {u : RoundCircle | u.val ^ n = 1} := by rfl

@[simp, grind =]
theorem mem_regularPolygonSet {n : ℕ} {u : RoundCircle} :
    u ∈ regularPolygonSet n ↔ u.val ^ n = 1 := by rfl

/-- Type of vertices of the canonical regular $n$-gon inscribed in `RoundCircle`, endowed with the
restricted intrinsic geodesic metric of $S^1$. -/
abbrev RegularPolygon (n : ℕ) : Type := ↥(regularPolygonSet n)

/-- For every `n : ℕ`, `regularPolygonSet n` is closed in `RoundCircle`. -/
theorem isClosed_regularPolygonSet (n : ℕ) : IsClosed (regularPolygonSet n) :=
  isClosed_eq ((continuous_pow n).comp RoundCircle.continuous_val) continuous_const

/-- For every `n : ℕ`, `regularPolygonSet n` is compact in `RoundCircle`. -/
theorem isCompact_regularPolygonSet (n : ℕ) : IsCompact (regularPolygonSet n) :=
  (isClosed_regularPolygonSet n).isCompact

/-- For every `n : ℕ`, `RegularPolygon n` is a compact metric space. -/
instance instCompactSpaceRegularPolygon (n : ℕ) : CompactSpace (RegularPolygon n) :=
  isCompact_iff_compactSpace.mp (isCompact_regularPolygonSet n)

/-- For every `n : ℕ`, `RegularPolygon n` is nonempty, witnessed by `1 ∈ S¹`. -/
instance instNonemptyRegularPolygon (n : ℕ) : Nonempty (RegularPolygon n) :=
  ⟨⟨⟨1⟩, one_pow n⟩⟩

/-- Vertex set $\{z_0 w \in S^1 : w^n = 1\}$ of a general regular $n$-gon inscribed in $S^1$ with
base vertex $z_0 \in S^1$. -/
def inscribedRegularPolygonSet (z₀ : Circle) (n : ℕ) : Set RoundCircle :=
  {u : RoundCircle | ∃ w : Circle, w ^ n = 1 ∧ u.val = z₀ * w}

/-- Definitional unfolding of `inscribedRegularPolygonSet`. -/
theorem inscribedRegularPolygonSet_def (z₀ : Circle) (n : ℕ) :
    inscribedRegularPolygonSet z₀ n =
      {u : RoundCircle | ∃ w : Circle, w ^ n = 1 ∧ u.val = z₀ * w} := by rfl

@[simp, grind =]
theorem mem_inscribedRegularPolygonSet {z₀ : Circle} {n : ℕ} {u : RoundCircle} :
    u ∈ inscribedRegularPolygonSet z₀ n ↔ ∃ w : Circle, w ^ n = 1 ∧ u.val = z₀ * w := by rfl

@[simp]
theorem inscribedRegularPolygonSet_one (n : ℕ) :
    inscribedRegularPolygonSet 1 n = regularPolygonSet n := by
  ext u
  simp

/-- Any regular $n$-gon inscribed in $S^1$ (rotated by $z_0 \in S^1$) is isometric to the canonical
$n$-th roots-of-unity model `RegularPolygon n`. -/
def inscribedRegularPolygonIsometryEquiv (z₀ : Circle) (n : ℕ) :
    RegularPolygon n ≃ᵢ ↥(inscribedRegularPolygonSet z₀ n) where
  toFun u := ⟨rotateRoundCircle z₀ u.1, u.1.val, u.2, rfl⟩
  invFun v := ⟨(rotateRoundCircle z₀).symm v.1, by
    obtain ⟨w, hw, hv⟩ := v.2
    change (z₀⁻¹ * v.1.val) ^ n = 1
    rw [hv, inv_mul_cancel_left, hw]⟩
  left_inv u := Subtype.ext ((rotateRoundCircle z₀).left_inv u.1)
  right_inv v := Subtype.ext ((rotateRoundCircle z₀).right_inv v.1)
  isometry_toFun := fun u₁ u₂ ↦ (rotateRoundCircle z₀).isometry u₁.1 u₂.1

@[simp, grind =]
theorem coe_inscribedRegularPolygonIsometryEquiv_apply (z₀ : Circle) (n : ℕ)
    (u : RegularPolygon n) :
    (inscribedRegularPolygonIsometryEquiv z₀ n u : RoundCircle) = rotateRoundCircle z₀ u.1 := by
  rfl

@[simp, grind =]
theorem coe_inscribedRegularPolygonIsometryEquiv_symm_apply (z₀ : Circle) (n : ℕ)
    (v : ↥(inscribedRegularPolygonSet z₀ n)) :
    ((inscribedRegularPolygonIsometryEquiv z₀ n).symm v : RoundCircle) =
      (rotateRoundCircle z₀).symm v.1 := by rfl

/-- Gromov–Hausdorff distance $p_{m, n} = d_{\mathrm{GH}}(P_m, P_n)$ between vertex sets of
regular $m$- and $n$-gons inscribed in the unit circle with its geodesic metric. -/
def polygonGHDist (m n : ℕ) : ℝ :=
  GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon n)

/-- Definitional unfolding of `polygonGHDist`. -/
theorem polygonGHDist_def (m n : ℕ) :
    polygonGHDist m n = GromovHausdorff.ghDist (RegularPolygon m) (RegularPolygon n) := by rfl

@[simp]
theorem polygonGHDist_self (n : ℕ) : polygonGHDist n n = 0 := by
  rw [polygonGHDist, GromovHausdorff.ghDist, dist_self]

/-- Symmetry of the Gromov–Hausdorff distance between regular polygons: $p_{m, n} = p_{n, m}$. -/
theorem polygonGHDist_comm (m n : ℕ) : polygonGHDist m n = polygonGHDist n m := by
  rw [polygonGHDist, polygonGHDist, GromovHausdorff.ghDist, GromovHausdorff.ghDist, dist_comm]

/-- Nonnegativity of `polygonGHDist`. -/
theorem polygonGHDist_nonneg (m n : ℕ) : 0 ≤ polygonGHDist m n := by
  rw [polygonGHDist, GromovHausdorff.ghDist]
  exact dist_nonneg

/-! ### 3. Cyclic vertex parameterizations, geodesic distances, diameters, and arc bounds -/

private lemma toCircle_mem_regularPolygonSet_iff (n : ℕ) (θ : AddCircle (2 * Real.pi)) :
    addCircleIsometryEquivRoundCircle θ ∈ regularPolygonSet n ↔
      θ ∈ AddCircle.torsionAddSubgroup (2 * Real.pi) n := by
  rw [mem_regularPolygonSet, val_addCircleIsometryEquivRoundCircle, ← AddCircle.toCircle_nsmul,
    ← AddCircle.toCircle_zero (T := 2 * Real.pi),
    (AddCircle.injective_toCircle Real.two_pi_pos.ne').eq_iff,
    AddCircle.mem_torsionAddSubgroup_iff]

/-- `addCircleIsometryEquivRoundCircle` restricts to an isometric equivalence between the
$n$-torsion subgroup `AddCircle.torsionAddSubgroup (2 * π) n` and `RegularPolygon n`. -/
def torsionIsometryEquivRegularPolygon (n : ℕ) :
    AddCircle.torsionAddSubgroup (2 * Real.pi) n ≃ᵢ RegularPolygon n where
  toFun x := ⟨addCircleIsometryEquivRoundCircle x.1,
    (toCircle_mem_regularPolygonSet_iff n x.1).mpr x.2⟩
  invFun u := ⟨addCircleIsometryEquivRoundCircle.symm u.1, by
    have hu := u.2
    rw [← addCircleIsometryEquivRoundCircle.apply_symm_apply u.1] at hu
    exact (toCircle_mem_regularPolygonSet_iff n _).mp hu⟩
  left_inv x := Subtype.ext (addCircleIsometryEquivRoundCircle.left_inv x.1)
  right_inv u := Subtype.ext (addCircleIsometryEquivRoundCircle.right_inv u.1)
  isometry_toFun := fun x y ↦ addCircleIsometryEquivRoundCircle.isometry x.1 y.1

@[simp, grind =]
theorem coe_torsionIsometryEquivRegularPolygon_apply (n : ℕ)
    (x : AddCircle.torsionAddSubgroup (2 * Real.pi) n) :
    (torsionIsometryEquivRegularPolygon n x : RoundCircle) =
      addCircleIsometryEquivRoundCircle x.1 := by rfl

@[simp, grind =]
theorem coe_torsionIsometryEquivRegularPolygon_symm_apply (n : ℕ) (u : RegularPolygon n) :
    ((torsionIsometryEquivRegularPolygon n).symm u : AddCircle (2 * Real.pi)) =
      addCircleIsometryEquivRoundCircle.symm u.1 := by rfl

/-- Cyclic equivalence `ZMod n ≃ RegularPolygon n` for nonzero `n`. -/
def polygonVertexEquivZMod (n : ℕ) [NeZero n] : ZMod n ≃ RegularPolygon n :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  (AddCircle.zmodAddEquivTorsion (2 * Real.pi) n).toEquiv.trans
    (torsionIsometryEquivRegularPolygon n).toEquiv

/-- Cyclic parameterization `ZMod n → RegularPolygon n` sending `u` to the vertex at angle
$2\pi u / n$. -/
def polygonVertexZMod (n : ℕ) [NeZero n] (u : ZMod n) : RegularPolygon n :=
  polygonVertexEquivZMod n u

/-- Definitional unfolding of `polygonVertexZMod`. -/
theorem polygonVertexZMod_def (n : ℕ) [NeZero n] (u : ZMod n) :
    polygonVertexZMod n u = polygonVertexEquivZMod n u := by rfl

@[simp]
theorem polygonVertexEquivZMod_apply (n : ℕ) [NeZero n] (u : ZMod n) :
    polygonVertexEquivZMod n u = polygonVertexZMod n u := by rfl

@[simp, grind =]
theorem coe_polygonVertexZMod (n : ℕ) [NeZero n] (u : ZMod n) :
    (polygonVertexZMod n u : RoundCircle) =
      addCircleIsometryEquivRoundCircle (AddCircle.zmodAddMonoidHom (2 * Real.pi) n u) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  simp [polygonVertexZMod, polygonVertexEquivZMod]

/-- For nonzero `n`, `polygonVertexZMod n` is injective. -/
theorem polygonVertexZMod_injective (n : ℕ) [NeZero n] :
    Function.Injective (polygonVertexZMod n) :=
  (polygonVertexEquivZMod n).injective

/-- For nonzero `n`, `polygonVertexZMod n` is surjective. -/
theorem polygonVertexZMod_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (polygonVertexZMod n) :=
  (polygonVertexEquivZMod n).surjective

/-- For nonzero `n`, `RegularPolygon n` is finite with `n` vertices. -/
instance instFintypeRegularPolygon (n : ℕ) [NeZero n] : Fintype (RegularPolygon n) :=
  Fintype.ofEquiv (ZMod n) (polygonVertexEquivZMod n)

/-- `Fintype.card` of `RegularPolygon n` equals `n` for nonzero `n`. -/
theorem fintypeCard_regularPolygon (n : ℕ) [NeZero n] : Fintype.card (RegularPolygon n) = n := by
  rw [Fintype.card_congr (polygonVertexEquivZMod n).symm, ZMod.card]

/-- `Nat.card` of `RegularPolygon n` equals `n` for nonzero `n`. -/
theorem natCard_regularPolygon (n : ℕ) [NeZero n] : Nat.card (RegularPolygon n) = n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_regularPolygon]

/-- Set cardinality `ncard` of `regularPolygonSet n` equals `n` for nonzero `n`. -/
@[simp]
theorem ncard_regularPolygonSet (n : ℕ) [NeZero n] : (regularPolygonSet n).ncard = n := by
  rw [← Nat.card_coe_set_eq, natCard_regularPolygon]

/-- Equivalence `Fin n ≃ RegularPolygon n` indexing the `n` vertices in counter-clockwise order. -/
def polygonVertexEquivFin (n : ℕ) [NeZero n] : Fin n ≃ RegularPolygon n :=
  (Equiv.mk (fun k : Fin n ↦ (k.val : ZMod n)) (fun u : ZMod n ↦ ⟨u.val, u.val_lt⟩)
    (fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)) ZMod.natCast_zmod_val).trans
    (polygonVertexEquivZMod n)

/-- Vertex of `RegularPolygon n` indexed by `k : Fin n`. -/
def polygonVertexFin (n : ℕ) [NeZero n] (k : Fin n) : RegularPolygon n :=
  polygonVertexEquivFin n k

/-- Definitional unfolding of `polygonVertexFin`. -/
theorem polygonVertexFin_def (n : ℕ) [NeZero n] (k : Fin n) :
    polygonVertexFin n k = polygonVertexZMod n (k.val : ZMod n) := by rfl

@[simp]
theorem polygonVertexEquivFin_apply (n : ℕ) [NeZero n] (k : Fin n) :
    polygonVertexEquivFin n k = polygonVertexFin n k := by rfl

/-- `polygonVertexFin n` is injective. -/
theorem polygonVertexFin_injective (n : ℕ) [NeZero n] :
    Function.Injective (polygonVertexFin n) :=
  (polygonVertexEquivFin n).injective

/-- `polygonVertexFin n` is surjective. -/
theorem polygonVertexFin_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (polygonVertexFin n) :=
  (polygonVertexEquivFin n).surjective

/-- Periodic integer-indexed vertex map `ℤ → RegularPolygon n` factoring through `ZMod n`. -/
def polygonVertexInt (n : ℕ) [NeZero n] (k : ℤ) : RegularPolygon n :=
  polygonVertexZMod n (k : ZMod n)

/-- Definitional unfolding of `polygonVertexInt`. -/
theorem polygonVertexInt_def (n : ℕ) [NeZero n] (k : ℤ) :
    polygonVertexInt n k = polygonVertexZMod n (k : ZMod n) := by rfl

@[simp]
theorem polygonVertexInt_add_natCast (n : ℕ) [NeZero n] (k : ℤ) :
    polygonVertexInt n (k + n) = polygonVertexInt n k := by
  simp [polygonVertexInt]

@[simp]
theorem polygonVertexInt_sub_natCast (n : ℕ) [NeZero n] (k : ℤ) :
    polygonVertexInt n (k - n) = polygonVertexInt n k := by
  simp [polygonVertexInt]

/-- Compatibility between `polygonVertexFin` and `polygonVertexInt`. -/
theorem polygonVertexFin_eq_polygonVertexInt (n : ℕ) [NeZero n] (k : Fin n) :
    polygonVertexFin n k = polygonVertexInt n k.val := by
  simp [polygonVertexFin_def, polygonVertexInt]

/-- `polygonVertexInt n` is surjective for nonzero `n`. -/
theorem polygonVertexInt_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (polygonVertexInt n) :=
  (polygonVertexZMod_surjective n).comp ZMod.intCast_surjective

private lemma dist_polygonVertexInt_eq_norm {n : ℕ} [NeZero n] (a b : ℤ) :
    dist (polygonVertexInt n a) (polygonVertexInt n b) =
      ‖((((a : ℝ) - b) * (2 * Real.pi) / n : ℝ) : AddCircle (2 * Real.pi))‖ := by
  change dist (polygonVertexInt n a : RoundCircle) (polygonVertexInt n b : RoundCircle) = _
  rw [polygonVertexInt_def, polygonVertexInt_def, coe_polygonVertexZMod, coe_polygonVertexZMod,
    addCircleIsometryEquivRoundCircle.isometry.dist_eq, dist_eq_norm, ← map_sub, ← Int.cast_sub,
    AddCircle.zmodAddMonoidHom_intCast, Int.cast_sub]

/-- Upper bound on the geodesic distance between integer-indexed vertices of `RegularPolygon n` by
chord/arc unwrapping on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem dist_polygonVertexInt_le {n : ℕ} [NeZero n] (a b : ℤ) :
    dist (polygonVertexInt n a) (polygonVertexInt n b) ≤ (2 * Real.pi / n) * |(a : ℝ) - b| := by
  rw [dist_polygonVertexInt_eq_norm]
  calc
    ‖((((a : ℝ) - b) * (2 * Real.pi) / n : ℝ) : AddCircle (2 * Real.pi))‖ ≤
        ‖(((a : ℝ) - b) * (2 * Real.pi) / n : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
    _ = (2 * Real.pi / n) * |(a : ℝ) - b| := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, Nat.abs_cast]
      ring

/-- Exact geodesic distance between `polygonVertexInt n a` and `polygonVertexInt n (a + d)` for
`0 ≤ d ≤ n`. -/
theorem dist_polygonVertexInt_add_nat {n : ℕ} [NeZero n] (a : ℤ) {d : ℕ} (hd : d ≤ n) :
    dist (polygonVertexInt n a) (polygonVertexInt n (a + d)) =
      (2 * Real.pi / n) * min (d : ℝ) ((n : ℝ) - d) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [dist_comm, dist_polygonVertexInt_eq_norm]
  have hsub : ((a + d : ℤ) : ℝ) - a = (d : ℝ) := by push_cast; ring
  rw [hsub]
  rcases hd.eq_or_lt with rfl | hlt
  · rw [mul_div_cancel_left₀ _ hn_ne, AddCircle.coe_period, norm_zero, sub_self,
      min_eq_right (Nat.cast_nonneg d), mul_zero]
  · have harg : ((d : ℝ) * (2 * Real.pi) / n : ℝ) = (d : ℝ) / n * (2 * Real.pi) := by ring
    rw [harg, AddCircle.norm_div_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_min, Nat.cast_sub hd]
    ring

/-- Exact geodesic distance between `Fin n`-indexed vertices of `RegularPolygon n`. -/
theorem dist_polygonVertexFin {n : ℕ} [NeZero n] (i j : Fin n) :
    dist (polygonVertexFin n i) (polygonVertexFin n j) =
      (2 * Real.pi / n) * min |(i : ℝ) - j| ((n : ℝ) - |(i : ℝ) - j|) := by
  rw [polygonVertexFin_eq_polygonVertexInt, polygonVertexFin_eq_polygonVertexInt]
  rcases le_total j.val i.val with hji | hij
  · let d := i.val - j.val
    have hi : (i.val : ℤ) = (j.val : ℤ) + d := by omega
    have hd_le : d ≤ n := by omega
    have habs : |(i.val : ℝ) - j.val| = (d : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji)), Nat.cast_sub hji]
    rw [hi, dist_comm, dist_polygonVertexInt_add_nat _ hd_le, habs]
  · let d := j.val - i.val
    have hj : (j.val : ℤ) = (i.val : ℤ) + d := by omega
    have hd_le : d ≤ n := by omega
    have habs : |(i.val : ℝ) - j.val| = (d : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)), Nat.cast_sub hij]
    rw [hj, dist_polygonVertexInt_add_nat _ hd_le, habs]

/-- Adjacent vertices of `RegularPolygon m` (`2 ≤ m`) lie at geodesic distance $2\pi / m$. -/
theorem dist_polygonVertexInt_succ {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : ℤ) :
    dist (polygonVertexInt m k) (polygonVertexInt m (k + 1)) = 2 * Real.pi / m := by
  have h := dist_polygonVertexInt_add_nat (n := m) k (d := 1) (by omega)
  rw [Nat.cast_one] at h
  have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hmin : min (1 : ℝ) ((m : ℝ) - 1) = 1 := min_eq_left (by linarith)
  rw [h, Nat.cast_one, hmin, mul_one]

/-- Lipschitz bound comparing geodesic vertex distances on `RegularPolygon n` and
`RegularPolygon m` via quotient norms on `AddCircle (2 * π)`. -/
theorem abs_dist_polygonVertexInt_sub_le {n m : ℕ} [NeZero n] [NeZero m] (i j a b : ℤ) :
    |dist (polygonVertexInt n i) (polygonVertexInt n j) -
        dist (polygonVertexInt m a) (polygonVertexInt m b)| ≤
      2 * Real.pi * |((i : ℝ) - j) / n - ((a : ℝ) - b) / m| := by
  rw [dist_polygonVertexInt_eq_norm, dist_polygonVertexInt_eq_norm]
  let t₁ : ℝ := ((i : ℝ) - j) * (2 * Real.pi) / n
  let t₂ : ℝ := ((a : ℝ) - b) * (2 * Real.pi) / m
  calc
    |‖(t₁ : AddCircle (2 * Real.pi))‖ - ‖(t₂ : AddCircle (2 * Real.pi))‖| ≤
        ‖(t₁ : AddCircle (2 * Real.pi)) - (t₂ : AddCircle (2 * Real.pi))‖ :=
      abs_norm_sub_norm_le _ _
    _ = ‖((t₁ - t₂ : ℝ) : AddCircle (2 * Real.pi))‖ := by rw [AddCircle.coe_sub]
    _ ≤ ‖t₁ - t₂‖ := QuotientAddGroup.norm_mk_le_norm
    _ = 2 * Real.pi * |((i : ℝ) - j) / n - ((a : ℝ) - b) / m| := by
      have ht : t₁ - t₂ = (2 * Real.pi) * (((i : ℝ) - j) / n - ((a : ℝ) - b) / m) := by
        dsimp [t₁, t₂]
        ring
      rw [Real.norm_eq_abs, ht, abs_mul, abs_of_pos Real.two_pi_pos]

/-- Every point on `RoundCircle` lies within geodesic distance $\pi / m$ of some vertex of
`RegularPolygon m` (`[NeZero m]`). -/
theorem exists_polygonVertex_dist_le {m : ℕ} [NeZero m] (z : RoundCircle) :
    ∃ u : RegularPolygon m, dist z u.1 ≤ Real.pi / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (addCircleIsometryEquivRoundCircle.symm z)
  let k : ℤ := round (t * m / (2 * Real.pi))
  refine ⟨polygonVertexInt m k, ?_⟩
  have hz : z = addCircleIsometryEquivRoundCircle (t : AddCircle (2 * Real.pi)) := by
    rw [ht, addCircleIsometryEquivRoundCircle.apply_symm_apply]
  rw [hz, polygonVertexInt_def, coe_polygonVertexZMod,
    addCircleIsometryEquivRoundCircle.isometry.dist_eq, AddCircle.zmodAddMonoidHom_intCast,
    dist_eq_norm, ← AddCircle.coe_sub]
  calc
    ‖((t - k * (2 * Real.pi) / m : ℝ) : AddCircle (2 * Real.pi))‖ ≤
        ‖t - k * (2 * Real.pi) / m‖ := QuotientAddGroup.norm_mk_le_norm
    _ = (2 * Real.pi / m) * |t * m / (2 * Real.pi) - k| := by
      have hfactor :
          t - k * (2 * Real.pi) / m = (2 * Real.pi / m) * (t * m / (2 * Real.pi) - k) := by
        field_simp [Real.two_pi_pos.ne', hm_pos.ne']
      rw [Real.norm_eq_abs, hfactor, abs_mul, abs_of_pos (div_pos Real.two_pi_pos hm_pos)]
    _ ≤ (2 * Real.pi / m) * (1 / 2) := by
      gcongr
      exact abs_sub_round (t * m / (2 * Real.pi))
    _ = Real.pi / m := by ring

/-- Midpoint witness on `RoundCircle` whose geodesic distance to every vertex of `RegularPolygon m`
(`1 ≤ m`) is at least $\pi / m$. -/
theorem exists_roundCircle_forall_le_dist_polygonVertex {m : ℕ} [NeZero m] :
    ∃ z : RoundCircle, ∀ u : RegularPolygon m, Real.pi / m ≤ dist z u.1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let θ₀ : AddCircle (2 * Real.pi) := ((Real.pi / m : ℝ) : AddCircle (2 * Real.pi))
  refine ⟨addCircleIsometryEquivRoundCircle θ₀, fun u ↦ ?_⟩
  obtain ⟨k, rfl⟩ := polygonVertexInt_surjective m u
  rw [polygonVertexInt_def, coe_polygonVertexZMod,
    addCircleIsometryEquivRoundCircle.isometry.dist_eq, dist_eq_norm]
  let θ_u : AddCircle (2 * Real.pi) := AddCircle.zmodAddMonoidHom (2 * Real.pi) m k
  have hmul_u : m • θ_u = 0 := by
    have hmem : θ_u ∈ AddCircle.torsionAddSubgroup (2 * Real.pi) m := by
      rw [← AddCircle.range_zmodAddMonoidHom (2 * Real.pi) m]
      exact ⟨k, rfl⟩
    exact AddCircle.mem_torsionAddSubgroup_iff.mp hmem
  have hmul_z : m • θ₀ = ((2 * Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by
    dsimp [θ₀]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    field_simp [hm_pos.ne']
  have hnorm_pi : ‖m • (θ₀ - θ_u)‖ = Real.pi := by
    rw [smul_sub, hmul_u, sub_zero, hmul_z, AddCircle.norm_half_period_eq,
      abs_of_pos Real.two_pi_pos]
    ring
  have hle : Real.pi ≤ m * ‖θ₀ - θ_u‖ :=
    calc
      Real.pi = ‖m • (θ₀ - θ_u)‖ := hnorm_pi.symm
      _ ≤ m * ‖θ₀ - θ_u‖ := norm_nsmul_le
  exact (div_le_iff₀' hm_pos).mpr hle

/-- Shorter-arc representation of any pair of vertices of `RegularPolygon m` (`[NeZero m]`): there
exist `a : ℤ` and `0 ≤ s ≤ m / 2` (`2 * s ≤ m`) representing `{u, v}` as `a` and `a + s` with
geodesic distance `s * (2 * π / m)`. -/
theorem exists_polygonVertexInt_arc {m : ℕ} [NeZero m] (u v : RegularPolygon m) :
    ∃ a : ℤ, ∃ s : ℕ, 2 * s ≤ m ∧
      ((u = polygonVertexInt m a ∧ v = polygonVertexInt m (a + s)) ∨
        (v = polygonVertexInt m a ∧ u = polygonVertexInt m (a + s))) ∧
      dist u v = (s : ℝ) * (2 * Real.pi / m) := by
  let z : ZMod m := (polygonVertexEquivZMod m).symm v - (polygonVertexEquivZMod m).symm u
  let a₀ : ℤ := ((polygonVertexEquivZMod m).symm u).val
  let t : ℕ := z.val
  have hu : u = polygonVertexInt m a₀ := by
    rw [polygonVertexInt_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact ((polygonVertexEquivZMod m).apply_symm_apply u).symm
  have hv : v = polygonVertexInt m (a₀ + t) := by
    rw [polygonVertexInt_def, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    dsimp [z]
    rw [add_sub_cancel]
    exact ((polygonVertexEquivZMod m).apply_symm_apply v).symm
  have ht_lt : t < m := z.val_lt
  by_cases ht : 2 * t ≤ m
  · refine ⟨a₀, t, ht, Or.inl ⟨hu, hv⟩, ?_⟩
    rw [hu, hv, dist_polygonVertexInt_add_nat a₀ ht_lt.le]
    have hmin : min (t : ℝ) ((m : ℝ) - t) = t := by
      refine min_eq_left ?_
      have : (2 : ℝ) * t ≤ m := by exact_mod_cast ht
      linarith
    rw [hmin]
    ring
  · push Not at ht
    let s : ℕ := m - t
    have hs2 : 2 * s ≤ m := by omega
    have has : polygonVertexInt m ((a₀ + t : ℤ) + s) = u := by
      have hsum : (a₀ + t : ℤ) + s = a₀ + m := by omega
      rw [hsum, polygonVertexInt_add_natCast, ← hu]
    refine ⟨a₀ + t, s, hs2, Or.inr ⟨hv, has.symm⟩, ?_⟩
    rw [dist_comm, hv, ← has, dist_polygonVertexInt_add_nat (a₀ + t) (by omega)]
    have hmin : min (s : ℝ) ((m : ℝ) - s) = s := by
      refine min_eq_left ?_
      have : (2 : ℝ) * s ≤ m := by exact_mod_cast hs2
      linarith
    rw [hmin]
    ring

/-- The inscribed regular $2$-gon `regularPolygonSet 2` consists of the diametrically opposed
points `1` and `-1` on `RoundCircle`. -/
theorem regularPolygonSet_two_eq : regularPolygonSet 2 = {⟨1⟩, ⟨-1⟩} := by
  ext u
  simp only [mem_regularPolygonSet, mem_insert_iff, mem_singleton_iff, RoundCircle.ext_iff,
    ← Circle.coe_inj, Circle.coe_pow, Circle.coe_one, Circle.coe_neg, sq_eq_one_iff]

/-- Any two distinct vertices of `RegularPolygon 2` lie at geodesic distance $\pi$. -/
theorem dist_ne_regularPolygon_two {x y : RegularPolygon 2} (h : x ≠ y) :
    dist x y = Real.pi := by
  obtain ⟨_, s, hs, _, hdist⟩ := exists_polygonVertexInt_arc x y
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [dist_eq_zero, h] at hdist
  have hs1 : s = 1 := by omega
  rw [hdist, hs1]
  ring

/-- Any two distinct vertices of `RegularPolygon 3` lie at geodesic distance $2\pi / 3$. -/
theorem dist_ne_regularPolygon_three {x y : RegularPolygon 3} (h : x ≠ y) :
    dist x y = 2 * Real.pi / 3 := by
  obtain ⟨_, s, hs, _, hdist⟩ := exists_polygonVertexInt_arc x y
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [dist_eq_zero, h] at hdist
  have hs1 : s = 1 := by omega
  rw [hdist, hs1]
  ring

/-- Minimum pairwise geodesic distance between distinct vertices of `RegularPolygon m` (`2 ≤ m`) is
$2\pi / m$. -/
theorem two_pi_div_le_dist_of_ne {m : ℕ} (hm : 2 ≤ m) {x y : RegularPolygon m} (hxy : x ≠ y) :
    2 * Real.pi / m ≤ dist x y := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith
  obtain ⟨_, s, _, _, hdist⟩ := exists_polygonVertexInt_arc x y
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [dist_eq_zero, hxy] at hdist
  have hs1 : (1 : ℝ) ≤ s := by
    have : 1 ≤ s := by omega
    exact_mod_cast this
  rw [hdist]
  nlinarith [div_pos Real.two_pi_pos hm_pos]

/-- For every `m : ℕ`, the geodesic diameter of `RegularPolygon m` is at most $\pi$. -/
theorem diam_regularPolygon_le_pi (m : ℕ) :
    Metric.diam (Set.univ : Set (RegularPolygon m)) ≤ Real.pi :=
  Metric.diam_le_of_forall_dist_le Real.pi_pos.le fun x _ y _ ↦ dist_le_pi_roundCircle x.1 y.1

/-- For even `m ≥ 2`, `RegularPolygon m` contains antipodal vertices and has geodesic diameter
$\pi$. -/
theorem diam_regularPolygon_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Metric.diam (Set.univ : Set (RegularPolygon m)) = Real.pi := by
  let _ : NeZero m := ⟨by omega⟩
  refine le_antisymm (diam_regularPolygon_le_pi m) ?_
  obtain ⟨k, hk⟩ := heven
  have hm_eq : m = 2 * k := by omega
  have hk_pos : (0 : ℝ) < k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hdist : dist (polygonVertexInt m 0) (polygonVertexInt m k) = Real.pi := by
    have h := dist_polygonVertexInt_add_nat (n := m) 0 (d := k) (by omega)
    rw [zero_add] at h
    have hsub : (m : ℝ) - k = k := by
      rw [hm_eq]
      push_cast
      ring
    rw [h, hsub, min_self, hm_eq]
    push_cast
    field_simp [hk_pos.ne']
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)

/-- For odd `m ≥ 3`, the geodesic diameter of `RegularPolygon m` is $\pi - \pi / m$. -/
theorem diam_regularPolygon_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Metric.diam (Set.univ : Set (RegularPolygon m)) = Real.pi - Real.pi / m := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by
    have hm_real : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith
  obtain ⟨k, hm_eq⟩ := hodd
  have htarget : (k : ℝ) * (2 * Real.pi / m) = Real.pi - Real.pi / m := by
    have hm_cast : (m : ℝ) = 2 * (k : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
    field_simp [hm_pos.ne']
    linarith [hm_cast, Real.pi_pos]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le ?_ fun x _ y _ ↦ ?_
    · rw [← htarget]
      exact mul_nonneg (Nat.cast_nonneg k) (div_pos Real.two_pi_pos hm_pos).le
    · obtain ⟨_, s, hs, _, hdist⟩ := exists_polygonVertexInt_arc x y
      have hsk : (s : ℝ) ≤ k := by
        have : s ≤ k := by omega
        exact_mod_cast this
      rw [hdist, ← htarget]
      exact mul_le_mul_of_nonneg_right hsk (div_pos Real.two_pi_pos hm_pos).le
  · have hdist : dist (polygonVertexInt m 0) (polygonVertexInt m k) =
        Real.pi - Real.pi / m := by
      have h := dist_polygonVertexInt_add_nat (n := m) 0 (d := k) (by omega)
      rw [zero_add] at h
      have hmin : min (k : ℝ) ((m : ℝ) - k) = k := by
        refine min_eq_left ?_
        have : (2 : ℝ) * k ≤ m := by
          have : 2 * k ≤ m := by omega
          exact_mod_cast this
        linarith
      rw [h, hmin, mul_comm, htarget]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ _) (mem_univ _)

/-- Geodesic diameter of the inscribed equilateral triangle `RegularPolygon 3` is $2\pi / 3$. -/
theorem diam_regularPolygon_three_eq :
    Metric.diam (Set.univ : Set (RegularPolygon 3)) = 2 * Real.pi / 3 := by
  rw [diam_regularPolygon_odd (by decide) ⟨1, rfl⟩]
  ring

/-- At $m = 3$, the geodesic diameter of `RegularPolygon 3` is $2\pi / 3$, which is strictly
smaller than $\pi - \pi / (2 \cdot 3) = 5\pi / 6$. -/
theorem diam_regularPolygon_three_ne_pi_sub_pi_div_six :
    Metric.diam (Set.univ : Set (RegularPolygon 3)) ≠ Real.pi - Real.pi / (2 * 3) := by
  rw [diam_regularPolygon_three_eq]
  intro h
  linarith [Real.pi_pos]

/-- Exact geodesic diameter of a block of `k + 1` consecutive vertices of `RegularPolygon m`
when `2 * k ≤ m`. -/
theorem diam_range_polygonVertexInt_fin {m k : ℕ} [NeZero m] (hk : 2 * k ≤ m) (a : ℤ) :
    Metric.diam (Set.range fun j : Fin (k + 1) ↦ polygonVertexInt m (a + j.val)) =
      k * (2 * Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hij_bound (p q : Fin (k + 1)) (hpq : p.val ≤ q.val) :
        dist (polygonVertexInt m (a + p.val)) (polygonVertexInt m (a + q.val)) ≤
          k * (2 * Real.pi / m) := by
      let d := q.val - p.val
      have hq : (a + q.val : ℤ) = (a + p.val : ℤ) + d := by omega
      have hd_k : d ≤ k := by omega
      have hd_m : d ≤ m := by omega
      rw [hq, dist_polygonVertexInt_add_nat _ hd_m]
      have hmin : min (d : ℝ) ((m : ℝ) - d) = d := by
        refine min_eq_left ?_
        have : (2 : ℝ) * d ≤ m := by
          have : 2 * d ≤ m := by omega
          exact_mod_cast this
        linarith
      rw [hmin, mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_k) (div_pos Real.two_pi_pos hm_pos).le
    rcases le_total i.val j.val with hij | hji
    · exact hij_bound i j hij
    · rw [dist_comm]
      exact hij_bound j i hji
  · let i₀ : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    let i_k : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hdist :
        dist (polygonVertexInt m (a + i₀.val)) (polygonVertexInt m (a + i_k.val)) =
          k * (2 * Real.pi / m) := by
      change dist (polygonVertexInt m (a + (0 : ℕ))) (polygonVertexInt m (a + k)) = _
      rw [Nat.cast_zero, add_zero, dist_polygonVertexInt_add_nat a (by omega)]
      have hmin : min (k : ℝ) ((m : ℝ) - k) = k := by
        refine min_eq_left ?_
        have : (2 : ℝ) * k ≤ m := by exact_mod_cast hk
        linarith
      rw [hmin, mul_comm]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem isBounded_of_compactSpace ⟨i₀, rfl⟩ ⟨i_k, rfl⟩

private lemma exists_mem_dist_eq_diam {m : ℕ} [NeZero m] {S : Set (RegularPolygon m)}
    (hS : S.Nonempty) :
    ∃ u ∈ S, ∃ v ∈ S, dist u v = Metric.diam S := by
  classical
  have hfin : (S.toFinset ×ˢ S.toFinset).Nonempty := by
    have hSf : S.toFinset.Nonempty := Set.toFinset_nonempty.mpr hS
    exact hSf.product hSf
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (S.toFinset ×ˢ S.toFinset)
    (fun q : RegularPolygon m × RegularPolygon m ↦ dist q.1 q.2) hfin
  rw [Finset.mem_product, Set.mem_toFinset, Set.mem_toFinset] at hp
  refine ⟨p.1, hp.1, p.2, hp.2, le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem S.toFinite.isBounded hp.1 hp.2
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
    exact hmax (x, y) (Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩)

private lemma le_diam_of_cover_odd_aux {m k : ℕ} [NeZero m] (hm : m = 2 * k + 1)
    {A B : Set (RegularPolygon m)} (hA : A.Nonempty) (hcov : A ∪ B = Set.univ)
    (hle : Metric.diam B ≤ Metric.diam A) (hpos : 0 < Metric.diam A) :
    (k : ℝ) * (2 * Real.pi / m) ≤ Metric.diam A := by
  by_contra! hlt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hstep_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  obtain ⟨u₁, hu₁, v₁, hv₁, hdiamA⟩ := exists_mem_dist_eq_diam hA
  obtain ⟨a, s, _, hpair, hdist⟩ := exists_polygonVertexInt_arc u₁ v₁
  have hex : ∃ u ∈ A, ∃ v ∈ A, u = polygonVertexInt m a ∧ v = polygonVertexInt m (a + s) := by
    rcases hpair with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
    · exact ⟨u₁, hu₁, v₁, hv₁, hu_eq, hv_eq⟩
    · exact ⟨v₁, hv₁, u₁, hu₁, hv_eq, hu_eq⟩
  obtain ⟨u, hu, v, hv, hu_eq, hv_eq⟩ := hex
  have hd_eq : Metric.diam A = (s : ℝ) * (2 * Real.pi / m) := hdiamA.symm.trans hdist
  have hs_pos : 1 ≤ s := by
    by_contra! hs0
    have hs_zero : s = 0 := by omega
    rw [hs_zero, Nat.cast_zero, zero_mul] at hd_eq
    linarith
  have hs_lt_k : s < k := by
    rw [hd_eq] at hlt
    have : (s : ℝ) < k := lt_of_mul_lt_mul_right hlt hstep_pos.le
    exact_mod_cast this
  let u' : RegularPolygon m := polygonVertexInt m (a - 1)
  let v' : RegularPolygon m := polygonVertexInt m (a + (s + 1 : ℕ))
  have hdist_u'_v : dist u' v = ((s + 1 : ℕ) : ℝ) * (2 * Real.pi / m) := by
    have hv_idx : (a + s : ℤ) = (a - 1) + (s + 1 : ℕ) := by omega
    rw [hv_eq, hv_idx, dist_polygonVertexInt_add_nat (a - 1) (by omega)]
    have hmin : min ((s + 1 : ℕ) : ℝ) ((m : ℝ) - (s + 1 : ℕ)) = (s + 1 : ℕ) := by
      refine min_eq_left ?_
      have : 2 * (s + 1) ≤ m := by omega
      have : (2 : ℝ) * (s + 1 : ℕ) ≤ m := by exact_mod_cast this
      linarith
    rw [hmin, mul_comm]
  have hdist_u_v' : dist u v' = ((s + 1 : ℕ) : ℝ) * (2 * Real.pi / m) := by
    rw [hu_eq, dist_polygonVertexInt_add_nat a (by omega)]
    have hmin : min ((s + 1 : ℕ) : ℝ) ((m : ℝ) - (s + 1 : ℕ)) = (s + 1 : ℕ) := by
      refine min_eq_left ?_
      have : 2 * (s + 1) ≤ m := by omega
      have : (2 : ℝ) * (s + 1 : ℕ) ≤ m := by exact_mod_cast this
      linarith
    rw [hmin, mul_comm]
  have hgt : Metric.diam A < ((s + 1 : ℕ) : ℝ) * (2 * Real.pi / m) := by
    rw [hd_eq]
    refine mul_lt_mul_of_pos_right ?_ hstep_pos
    exact_mod_cast Nat.lt_succ_self s
  have hu'_B : u' ∈ B := by
    have hu'_notA : u' ∉ A := fun hu'_A ↦ by
      have hle_diam := Metric.dist_le_diam_of_mem A.toFinite.isBounded hu'_A hv
      linarith
    have hmem : u' ∈ A ∪ B := hcov.symm ▸ mem_univ u'
    exact hmem.resolve_left hu'_notA
  have hv'_B : v' ∈ B := by
    have hv'_notA : v' ∉ A := fun hv'_A ↦ by
      have hle_diam := Metric.dist_le_diam_of_mem A.toFinite.isBounded hu hv'_A
      linarith
    have hmem : v' ∈ A ∪ B := hcov.symm ▸ mem_univ v'
    exact hmem.resolve_left hv'_notA
  have hdist_u'_v' : ((s + 1 : ℕ) : ℝ) * (2 * Real.pi / m) ≤ dist u' v' := by
    have hv'_idx : (a + (s + 1 : ℕ) : ℤ) = (a - 1) + (s + 2 : ℕ) := by omega
    change _ ≤ dist (polygonVertexInt m (a - 1)) (polygonVertexInt m (a + (s + 1 : ℕ)))
    rw [hv'_idx, dist_polygonVertexInt_add_nat (a - 1) (by omega), mul_comm ((s + 1 : ℕ) : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hstep_pos.le
    rw [le_min_iff]
    refine ⟨by exact_mod_cast Nat.le_succ (s + 1), ?_⟩
    have : s + 1 ≤ m - (s + 2) := by omega
    have hcast : ((s + 1 : ℕ) : ℝ) ≤ ((m - (s + 2) : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega)] at hcast
  have hle_diamB : dist u' v' ≤ Metric.diam B :=
    Metric.dist_le_diam_of_mem B.toFinite.isBounded hu'_B hv'_B
  linarith

/-- For odd `m ≥ 3`, every partition of `RegularPolygon m` into two nonempty disjoint subsets
`X₁` and `X₂` has $\max(\mathrm{diam}\, X_1, \mathrm{diam}\, X_2) \ge \pi - \pi / m$. -/
theorem le_max_diam_of_cover_regularPolygon_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    {X₁ X₂ : Set (RegularPolygon m)} (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hdisj : Disjoint X₁ X₂) (hcov : X₁ ∪ X₂ = Set.univ) :
    Real.pi - Real.pi / m ≤ max (Metric.diam X₁) (Metric.diam X₂) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨k, hm_eq⟩ := hodd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have htarget : Real.pi - Real.pi / m = (k : ℝ) * (2 * Real.pi / m) := by
    rw [hm_eq]
    push_cast
    field_simp [hm_pos.ne']
    ring
  by_cases hd0 : max (Metric.diam X₁) (Metric.diam X₂) ≤ 0
  · exfalso
    obtain ⟨x₁, hx₁⟩ := hX₁
    obtain ⟨x₂, hx₂⟩ := hX₂
    have hX₁_eq : X₁ = {x₁} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ hx₁⟩
      have hd1 : Metric.diam X₁ ≤ 0 := (le_max_left _ _).trans hd0
      exact dist_le_zero.mp ((Metric.dist_le_diam_of_mem X₁.toFinite.isBounded hx hx₁).trans hd1)
    have hX₂_eq : X₂ = {x₂} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ hx₂⟩
      have hd2 : Metric.diam X₂ ≤ 0 := (le_max_right _ _).trans hd0
      exact dist_le_zero.mp ((Metric.dist_le_diam_of_mem X₂.toFinite.isBounded hx hx₂).trans hd2)
    have hcard := congrArg Set.ncard hcov
    rw [Set.ncard_union_eq hdisj, hX₁_eq, hX₂_eq, Set.ncard_singleton, Set.ncard_singleton,
      Set.ncard_univ, natCard_regularPolygon] at hcard
    omega
  · push Not at hd0
    rw [htarget]
    rcases le_total (Metric.diam X₂) (Metric.diam X₁) with h21 | h12
    · rw [max_eq_left h21] at hd0 ⊢
      exact le_diam_of_cover_odd_aux hm_eq hX₁ hcov h21 hd0
    · rw [max_eq_right h12] at hd0 ⊢
      rw [Set.union_comm] at hcov
      exact le_diam_of_cover_odd_aux hm_eq hX₂ hcov h12 hd0

/-- Any nonempty subset `Y ⊆ RegularPolygon m` (`3 * k < m`) of geodesic diameter at most
$k \cdot (2\pi / m)$ lies in a block of $s + 1 \le k + 1$ consecutive vertices and therefore has
cardinality `Y.ncard ≤ k + 1`. -/
theorem ncard_le_succ_of_diam_le_regularPolygon {m k : ℕ} (h3k : 3 * k < m)
    {Y : Set (RegularPolygon m)} (hY : Y.Nonempty)
    (hdiam : Metric.diam Y ≤ k * (2 * Real.pi / m)) :
    Y.ncard ≤ k + 1 := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hstep_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  obtain ⟨u₁, hu₁, v₁, hv₁, hdiamY⟩ := exists_mem_dist_eq_diam hY
  obtain ⟨a, s, _, hpair, hdist⟩ := exists_polygonVertexInt_arc u₁ v₁
  have hex : ∃ u ∈ Y, ∃ v ∈ Y, u = polygonVertexInt m a ∧ v = polygonVertexInt m (a + s) := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hu₁, _, hv₁, rfl, rfl⟩
    · exact ⟨_, hv₁, _, hu₁, rfl, rfl⟩
  obtain ⟨u, hu, v, hv, rfl, rfl⟩ := hex
  have hd_eq : Metric.diam Y = (s : ℝ) * (2 * Real.pi / m) := hdiamY.symm.trans hdist
  have hs_le_k : s ≤ k := by
    have hle : (s : ℝ) * (2 * Real.pi / m) ≤ (k : ℝ) * (2 * Real.pi / m) := hd_eq ▸ hdiam
    have : (s : ℝ) ≤ k := le_of_mul_le_mul_right hle hstep_pos
    exact_mod_cast this
  have hsub : Y ⊆ (fun j : Fin (s + 1) ↦ polygonVertexInt m (a + j.val)) '' Set.univ := by
    intro w hw
    let z : ZMod m := (polygonVertexEquivZMod m).symm w - (a : ZMod m)
    let t : ℕ := z.val
    have ht_lt : t < m := z.val_lt
    have hw_eq : w = polygonVertexInt m (a + t) := by
      rw [polygonVertexInt_def, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      dsimp [z]
      rw [add_sub_cancel]
      exact ((polygonVertexEquivZMod m).apply_symm_apply w).symm
    by_cases hts : t ≤ s
    · exact ⟨⟨t, Nat.lt_succ_of_le hts⟩, mem_univ _, hw_eq.symm⟩
    · exfalso
      push Not at hts
      have huw_le : min t (m - t) ≤ s := by
        have h1 : dist (polygonVertexInt m a) w ≤ (s : ℝ) * (2 * Real.pi / m) :=
          hd_eq ▸ Metric.dist_le_diam_of_mem Y.toFinite.isBounded hu hw
        rw [hw_eq, dist_polygonVertexInt_add_nat a ht_lt.le, mul_comm] at h1
        have h2 : min (t : ℝ) ((m : ℝ) - t) ≤ s := le_of_mul_le_mul_right h1 hstep_pos
        rw [← Nat.cast_sub ht_lt.le, ← Nat.cast_min] at h2
        exact_mod_cast h2
      have hvw_le : min (t - s) (m - (t - s)) ≤ s := by
        have h1 : dist (polygonVertexInt m (a + s)) w ≤ (s : ℝ) * (2 * Real.pi / m) :=
          hd_eq ▸ Metric.dist_le_diam_of_mem Y.toFinite.isBounded hv hw
        have hat : (a + t : ℤ) = (a + s) + (t - s : ℕ) := by omega
        rw [hw_eq, hat, dist_polygonVertexInt_add_nat (a + s) (by omega), mul_comm] at h1
        have h2 : min ((t - s : ℕ) : ℝ) ((m : ℝ) - (t - s : ℕ)) ≤ s :=
          le_of_mul_le_mul_right h1 hstep_pos
        rw [← Nat.cast_sub (by omega : t - s ≤ m), ← Nat.cast_min] at h2
        exact_mod_cast h2
      omega
  calc
    Y.ncard ≤ ((fun j : Fin (s + 1) ↦ polygonVertexInt m (a + j.val)) '' Set.univ).ncard :=
      Set.ncard_le_ncard hsub
    _ ≤ (Set.univ : Set (Fin (s + 1))).ncard := Set.ncard_image_le
    _ = s + 1 := by simp
    _ ≤ k + 1 := Nat.add_le_add_right hs_le_k 1

/-! ### 4. Piecewise-linear cyclic distance perturbation bound -/

/-- The folded absolute-value profile $t \mapsto \min(|t|, a - |t|)$ is $1$-Lipschitz on
$\mathbb{R}$ for every real parameter $a$. -/
theorem abs_min_sub_min_add_le (a x δ : ℝ) :
    |min |x| (a - |x|) - min |x + δ| (a - |x + δ|)| ≤ |δ| := by
  have hstep (u v : ℝ) : min |u| (a - |u|) ≤ min |u + v| (a - |u + v|) + |v| := by
    have h1 : |u| ≤ |u + v| + |v| := by
      have heq : u = (u + v) - v := by ring
      calc
        |u| = |(u + v) - v| := congrArg abs heq
        _ ≤ |u + v| + |v| := abs_sub _ _
    have h2 : |u + v| ≤ |u| + |v| := abs_add_le u v
    rw [← min_add_add_right, le_min_iff]
    exact ⟨(min_le_left _ _).trans h1, (min_le_right _ _).trans (by linarith)⟩
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep x δ], ?_⟩
  have hsymm := hstep (x + δ) (-δ)
  rw [add_neg_cancel_right, abs_neg] at hsymm
  linarith

/-- Rational-shift cyclic distance perturbation bound: for `1 ≤ p`, `n : ℕ`, and any integers
`i, j, k, l`, shifting `i - j` by `(k - l) / p` changes $\min(|t|, n - |t|)$ by at most
$|k - l| / p$. -/
theorem abs_min_sub_min_div_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (i j k l : ℤ) :
    |min |(i : ℝ) - j| ((n : ℝ) - |(i : ℝ) - j|) -
        min |(i : ℝ) - j + ((k : ℝ) - l) / p| ((n : ℝ) - |(i : ℝ) - j + ((k : ℝ) - l) / p|)| ≤
      |(k : ℝ) - l| / p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  simpa only [abs_div, abs_of_pos hp_pos] using
    abs_min_sub_min_add_le (n : ℝ) ((i : ℝ) - j) (((k : ℝ) - l) / p)

/-- Subtype `Set.Icc` specialization of `abs_min_sub_min_div_le` for indices `i, j ∈ {1, ..., n}`
and `k, l ∈ {1, ..., p - 1}` with `1 ≤ p`. -/
theorem abs_min_sub_min_div_le_Icc (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    (i j : Set.Icc 1 n) (k l : Set.Icc 1 (p - 1)) :
    |min |(i.val : ℝ) - j.val| ((n : ℝ) - |(i.val : ℝ) - j.val|) -
        min |(i.val : ℝ) - j.val + ((k.val : ℝ) - l.val) / p|
          ((n : ℝ) - |(i.val : ℝ) - j.val + ((k.val : ℝ) - l.val) / p|)| ≤
      |(k.val : ℝ) - l.val| / p := by
  simpa only [Int.cast_natCast] using abs_min_sub_min_div_le hp n i.val j.val k.val l.val

end Papers.arxiv_2210_09971
