module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.RoundMetric.Extremum
public import PaperLib.Topology.MetricSpace.RoundMetric.MetricConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace

/-!
# Circle, Smooth Curve, and Compact Surface Examples (`arXiv:2209.03101v1`)

This module formalizes Example 4.1 from Section 4 (lines 371--394) of Jitender
Singh and T. D. Narang, *"Round and sleek subspaces of linear metric spaces and metric spaces"*
(`arXiv:2209.03101v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Planar unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$**: defines `UnitCirclePlane`, its
   smooth parametrization `unitCircleParam` ($\gamma(t) = (\cos 2\pi t, \sin 2\pi t)$), the
   homeomorphism `unitCircleHomeomorphAddCircle` onto `AddCircle (1 : ℝ)`, and the normalized
   intrinsic arc metric `unitCircleArcMetric` satisfying
   $d_{\mathbb{S}^1}(\gamma(t), \gamma(s)) = \min\{|t - s|, 1 - |t - s|\}$ for $t, s \in [0, 1]$,
   proving subspace-topology compatibility, metric convexity, completeness, roundness, and
   non-sleekness and non-external-convexity under every compatible metric.
2. **Smooth curves in $\mathbb{R}^n$ (lines 385--388)**: defines `curveArcLength`
   ($\ell_\gamma(\gamma(t), \gamma(s)) = |\int_t^s \|\gamma'(u)\|\,du|$), proves rectifiability
   (`boundedVariationOn_of_contDiffOn`), and equates total variation on $[t, s]$ with arc length
   (`eVariationOn_uIcc_eq_ofReal_curveArcLength`).
3. **Compact Riemannian manifolds and $C^1$ immersed surfaces**: proves metric convexity and
   roundness of compact boundaryless smooth Riemannian manifolds and surfaces, metric convexity
   and roundness of arbitrary compact length spaces (`isMengerConvex_of_compact_isLengthSpace`,
   `isRoundSpace_of_compact_isLengthSpace`), necessity of preconnectedness for roundness of
   compact nonempty spaces (`preconnectedSpace_of_compact_isRoundSpace`), and topological
   roundness of compact preconnected $T_3$ $C^1$ surfaces admitting a $C^1$ immersion into
   $\mathbb{R}^n$ under their induced Riemannian path-length metric $d_A$
   (`isRoundSpace_of_compact_immersed_surface`).

## Main declarations

- `Papers.arxiv_2209_03101.UnitCirclePlane`,
  `Papers.arxiv_2209_03101.unitCirclePlane_def`,
  `Papers.arxiv_2209_03101.mem_unitCirclePlane_iff`,
  `Papers.arxiv_2209_03101.unitCircleParam`,
  `Papers.arxiv_2209_03101.unitCircleParam_mem`,
  `Papers.arxiv_2209_03101.contDiff_unitCircleParam`,
  `Papers.arxiv_2209_03101.circleIsometryEquivUnitCirclePlane`,
  `Papers.arxiv_2209_03101.unitCircleHomeomorphAddCircle`,
  `Papers.arxiv_2209_03101.unitCircleArcMetric`,
  `Papers.arxiv_2209_03101.unitCircleArcMetric_dist_param_eq_min`,
  `Papers.arxiv_2209_03101.unitCircleArcMetric_topologicalSpace_eq`,
  `Papers.arxiv_2209_03101.isMetricallyConvex_unitCircleArcMetric`,
  `Papers.arxiv_2209_03101.completeSpace_unitCircleArcMetric`,
  `Papers.arxiv_2209_03101.isRoundMetricSpace_unitCircleArcMetric`,
  `Papers.arxiv_2209_03101.isRoundSpace_unitCirclePlane`,
  `Papers.arxiv_2209_03101.nontrivial_unitCirclePlane`,
  `Papers.arxiv_2209_03101.not_isSleekSpace_unitCirclePlane`,
  `Papers.arxiv_2209_03101.not_isExternallyConvex_unitCirclePlane_of_compatible`.
- `Papers.arxiv_2209_03101.curveArcLength`,
  `Papers.arxiv_2209_03101.intervalIntegrable_norm_deriv_of_contDiffOn`,
  `Papers.arxiv_2209_03101.curveArcLength_eq_abs_integral_derivWithin`,
  `Papers.arxiv_2209_03101.boundedVariationOn_of_contDiffOn`,
  `Papers.arxiv_2209_03101.eVariationOn_uIcc_eq_ofReal_abs_integral_derivWithin`,
  `Papers.arxiv_2209_03101.eVariationOn_uIcc_eq_ofReal_curveArcLength`.
- `Papers.arxiv_2209_03101.isMetricallyConvex_of_compact_euclideanRiemannianManifold`,
  `Papers.arxiv_2209_03101.isRoundMetricSpace_of_compact_euclideanRiemannianManifold`,
  `Papers.arxiv_2209_03101.isRoundSpace_of_compact_euclideanRiemannianManifold`,
  `Papers.arxiv_2209_03101.isMetricallyConvex_of_compact_riemannianSurface`,
  `Papers.arxiv_2209_03101.isRoundMetricSpace_of_compact_riemannianSurface`,
  `Papers.arxiv_2209_03101.isRoundSpace_of_compact_riemannianSurface`,
  `Papers.arxiv_2209_03101.isMengerConvex_of_compact_isLengthSpace`,
  `Papers.arxiv_2209_03101.isRoundMetricSpace_of_compact_isLengthSpace`,
  `Papers.arxiv_2209_03101.isRoundSpace_of_compact_isLengthSpace`,
  `Papers.arxiv_2209_03101.preconnectedSpace_of_compact_isRoundSpace`,
  `Papers.arxiv_2209_03101.isRoundSpace_of_compact_immersed_surface`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 4:
  Example 4.1 (lines 371--394) and arc-length formula (lines 386--388).
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2209_03101

/-! ### 1. Planar Unit Circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$ -/

/-- The unit circle $\mathbb{S}^1 = \{p \in \mathbb{R}^2 \mid \|p\| = 1\}$ in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable abbrev UnitCirclePlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

theorem unitCirclePlane_def : UnitCirclePlane = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  rfl

theorem mem_unitCirclePlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ UnitCirclePlane ↔ ‖p‖ = 1 :=
  mem_sphere_zero_iff_norm

/-- Smooth unit-period parametrization $\gamma(t) = (\cos(2\pi t), \sin(2\pi t))$ of the planar
unit circle. -/
@[expose]
noncomputable def unitCircleParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

theorem unitCircleParam_def (t : ℝ) :
    unitCircleParam t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := rfl

@[simp, grind =]
theorem unitCircleParam_apply_zero (t : ℝ) :
    unitCircleParam t 0 = Real.cos (2 * Real.pi * t) := rfl

@[simp, grind =]
theorem unitCircleParam_apply_one (t : ℝ) :
    unitCircleParam t 1 = Real.sin (2 * Real.pi * t) := rfl

/-- Every point $\gamma(t) = (\cos(2\pi t), \sin(2\pi t))$ lies on `UnitCirclePlane`. -/
theorem unitCircleParam_mem (t : ℝ) : unitCircleParam t ∈ UnitCirclePlane := by
  rw [mem_unitCirclePlane_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitCircleParam_apply_zero, unitCircleParam_apply_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The parametrization `unitCircleParam` is smooth (indeed real-analytic) on $\mathbb{R}$. -/
theorem contDiff_unitCircleParam : ContDiff ℝ ⊤ unitCircleParam := by
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ 2 * Real.pi * t) := contDiff_const.mul contDiff_id
  have hpi : ContDiff ℝ ⊤ (fun t : ℝ ↦ ![Real.cos (2 * Real.pi * t),
      Real.sin (2 * Real.pi * t)]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp hlin
    · exact Real.contDiff_sin.comp hlin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

/-- Isometric equivalence between the complex unit circle `Circle` and the planar unit circle
`UnitCirclePlane` induced by `Complex.orthonormalBasisOneI`. -/
@[expose]
noncomputable def circleIsometryEquivUnitCirclePlane : Circle ≃ᵢ UnitCirclePlane where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), by
    rw [mem_unitCirclePlane_iff, LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe z⟩
  invFun p := ⟨Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)),
    show Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : ℂ) 1 by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_unitCirclePlane_iff.mp p.2⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
  right_inv p := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
  isometry_toFun z w := Complex.orthonormalBasisOneI.repr.isometry z.1 w.1

@[simp, grind =]
theorem circleIsometryEquivUnitCirclePlane_apply_coe (z : Circle) :
    (circleIsometryEquivUnitCirclePlane z : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr (z : ℂ) := rfl

@[simp, grind =]
theorem circleIsometryEquivUnitCirclePlane_symm_apply_coe (p : UnitCirclePlane) :
    (circleIsometryEquivUnitCirclePlane.symm p : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Canonical homeomorphism between the planar unit circle `UnitCirclePlane` and the additive
unit circle `AddCircle (1 : ℝ)` identifying $(\cos(2\pi t), \sin(2\pi t))$ with $(t \bmod 1)$. -/
noncomputable def unitCircleHomeomorphAddCircle : UnitCirclePlane ≃ₜ AddCircle (1 : ℝ) :=
  ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans
    circleIsometryEquivUnitCirclePlane.toHomeomorph).symm

@[simp, grind =]
theorem unitCircleHomeomorphAddCircle_symm_coe (t : ℝ) :
    unitCircleHomeomorphAddCircle.symm (t : AddCircle (1 : ℝ)) =
      ⟨unitCircleParam t, unitCircleParam_mem t⟩ := by
  rw [Subtype.ext_iff]
  simp only [unitCircleHomeomorphAddCircle, Homeomorph.symm_symm, Homeomorph.trans_apply,
    AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one,
    IsometryEquiv.coe_toHomeomorph, circleIsometryEquivUnitCirclePlane_apply_coe]
  ext i
  fin_cases i
  · change _ = Real.cos (2 * Real.pi * t)
    rw [← Complex.exp_ofReal_mul_I_re]
    simp [Complex.orthonormalBasisOneI_repr_apply]
  · change _ = Real.sin (2 * Real.pi * t)
    rw [← Complex.exp_ofReal_mul_I_im]
    simp [Complex.orthonormalBasisOneI_repr_apply]

@[simp, grind =]
theorem unitCircleHomeomorphAddCircle_param (t : ℝ) :
    unitCircleHomeomorphAddCircle ⟨unitCircleParam t, unitCircleParam_mem t⟩ =
      (t : AddCircle (1 : ℝ)) := by
  rw [← unitCircleHomeomorphAddCircle_symm_coe, Homeomorph.apply_symm_apply]

/-- Normalized intrinsic arc metric $d_{\mathbb{S}^1}$ on `UnitCirclePlane`, pulled back from
`AddCircle (1 : ℝ)` along `unitCircleHomeomorphAddCircle`. -/
@[expose, instance_reducible]
noncomputable def unitCircleArcMetric : MetricSpace UnitCirclePlane :=
  MetricSpace.induced unitCircleHomeomorphAddCircle unitCircleHomeomorphAddCircle.injective
    inferInstance

theorem unitCircleArcMetric_dist_def (x y : UnitCirclePlane) :
    @dist UnitCirclePlane unitCircleArcMetric.toDist x y =
      dist (unitCircleHomeomorphAddCircle x) (unitCircleHomeomorphAddCircle y) := rfl

private noncomputable def unitCircleArcIsometryEquiv :
    @IsometryEquiv UnitCirclePlane (AddCircle (1 : ℝ))
      unitCircleArcMetric.toPseudoEMetricSpace inferInstance :=
  @IsometryEquiv.mk UnitCirclePlane (AddCircle (1 : ℝ))
    unitCircleArcMetric.toPseudoEMetricSpace inferInstance
    unitCircleHomeomorphAddCircle.toEquiv (fun _ _ ↦ rfl)

private lemma addCircle_one_norm_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    ‖(u : AddCircle (1 : ℝ))‖ = min |u| (1 - |u|) := by
  rcases le_or_gt |u| (1 / 2) with hhalf | hhalf
  · have hnorm : ‖(u : AddCircle (1 : ℝ))‖ = |u| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hhalf)
    rw [hnorm, min_eq_left (by linarith)]
  · rcases le_or_gt 0 u with hu0 | hu0
    · have hu_pos : 1 / 2 < u := by rwa [abs_of_nonneg hu0] at hhalf
      have hu_le1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
      have h1u_abs : |1 - u| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_of_nonneg (by linarith)]
        linarith
      have hco : (u : AddCircle (1 : ℝ)) = -((1 - u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, neg_neg]
      rw [hco, norm_neg, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr h1u_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg hu0, min_eq_right (by linarith)]
    · have hu_neg : u < -(1 / 2) := by
        rw [abs_of_neg hu0] at hhalf
        linarith
      have hu_ge : -1 ≤ u := by
        rw [abs_of_neg hu0] at hu
        linarith
      have h1u_abs : |1 + u| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_of_nonneg (by linarith)]
        linarith
      have hco : (u : AddCircle (1 : ℝ)) = ((1 + u : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, zero_add]
      rw [hco, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr h1u_abs,
        abs_of_nonneg (by linarith), abs_of_neg hu0, show 1 - -u = 1 + u by ring,
        min_eq_right (by linarith)]

/-- On $[0, 1]$, the normalized arc metric `unitCircleArcMetric` satisfies
$d_{\mathbb{S}^1}(\gamma(t), \gamma(s)) = \min\{|t - s|, 1 - |t - s|\}$. -/
theorem unitCircleArcMetric_dist_param_eq_min {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    @dist UnitCirclePlane unitCircleArcMetric.toDist
        ⟨unitCircleParam t, unitCircleParam_mem t⟩ ⟨unitCircleParam s, unitCircleParam_mem s⟩ =
      min |t - s| (1 - |t - s|) := by
  rw [unitCircleArcMetric_dist_def, unitCircleHomeomorphAddCircle_param,
    unitCircleHomeomorphAddCircle_param, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact addCircle_one_norm_of_abs_le_one (abs_le.mpr ⟨by linarith [ht.1, hs.2],
    by linarith [ht.2, hs.1]⟩)

/-- The normalized arc metric `unitCircleArcMetric` induces the Euclidean subspace topology on
`UnitCirclePlane`. -/
theorem unitCircleArcMetric_topologicalSpace_eq :
    unitCircleArcMetric.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype :=
  (inferInstance : MetricSpace (AddCircle (1 : ℝ))).toUniformSpace.toTopologicalSpace_comap.trans
    unitCircleHomeomorphAddCircle.isInducing.eq_induced.symm

private lemma isMetricallyConvex_addCircle_one :
    Metric.IsMengerConvex (AddCircle (1 : ℝ)) := by
  refine Metric.isMengerConvex_iff.mpr fun x y hxy ↦ ?_
  have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y - x)
  have hu_ne : (u : AddCircle (1 : ℝ)) ≠ 0 := hu.symm ▸ hyx_ne
  let r : ℝ := u - round u
  have hr_coe : (r : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
    have hr_eq : r = u - round u • (1 : ℝ) := by simp [r]
    rw [hr_eq, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have hr_abs : |r| ≤ 1 / 2 := abs_sub_round u
  have hr_norm : ‖(r : AddCircle (1 : ℝ))‖ = |r| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hr_abs)
  have hr_pos : 0 < |r| := by
    rw [← hr_norm, norm_pos_iff, hr_coe]
    exact hu_ne
  let z : AddCircle (1 : ℝ) := x + ((r / 2 : ℝ) : AddCircle (1 : ℝ))
  have hr2_norm : ‖((r / 2 : ℝ) : AddCircle (1 : ℝ))‖ = |r| / 2 := by
    have hr2_abs : |r / 2| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_div, abs_two, abs_one]
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hr2_abs, abs_div, abs_two]
  have hxz : dist x z = |r| / 2 := by
    rw [dist_eq_norm, show x - z = -((r / 2 : ℝ) : AddCircle (1 : ℝ)) by simp [z],
      norm_neg, hr2_norm]
  have hzy : dist z y = |r| / 2 := by
    have hy_eq : y = x + (r : AddCircle (1 : ℝ)) := by
      rw [hr_coe, hu]
      exact (add_sub_cancel x y).symm
    have hdiff : z - y = -((r / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hy_eq]
      simp only [z, add_sub_add_left_eq_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg]
      congr 1
      ring
    rw [dist_eq_norm, hdiff, norm_neg, hr2_norm]
  have hxy_dist : dist x y = |r| := by
    rw [dist_comm, dist_eq_norm, ← hu, ← hr_coe, hr_norm]
  refine ⟨z, fun h ↦ ?_, fun h ↦ ?_, by linarith⟩
  · rw [h, dist_self] at hxz
    linarith
  · rw [h, dist_self] at hzy
    linarith

/-- Equipped with `unitCircleArcMetric`, `UnitCirclePlane` is a Menger-convex metric space. -/
theorem isMetricallyConvex_unitCircleArcMetric :
    @Metric.IsMengerConvex UnitCirclePlane unitCircleArcMetric.toPseudoMetricSpace :=
  (@IsometryEquiv.isMengerConvex_iff UnitCirclePlane unitCircleArcMetric.toPseudoMetricSpace
    (AddCircle (1 : ℝ)) inferInstance unitCircleArcIsometryEquiv).mpr
    isMetricallyConvex_addCircle_one

/-- Equipped with `unitCircleArcMetric`, `UnitCirclePlane` is a complete metric space. -/
theorem completeSpace_unitCircleArcMetric :
    @CompleteSpace UnitCirclePlane unitCircleArcMetric.toUniformSpace := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact (@IsometryEquiv.completeSpace_iff UnitCirclePlane (AddCircle (1 : ℝ))
    unitCircleArcMetric.toPseudoEMetricSpace inferInstance unitCircleArcIsometryEquiv).mpr
    inferInstance

private def UnitCircleArc : Type := UnitCirclePlane

/-- Equipped with `unitCircleArcMetric`, `UnitCirclePlane` is a round metric space. -/
theorem isRoundMetricSpace_unitCircleArcMetric :
    @Metric.IsRoundMetricSpace UnitCirclePlane unitCircleArcMetric.toPseudoMetricSpace := by
  let _ : MetricSpace UnitCircleArc := unitCircleArcMetric
  have _ : CompleteSpace UnitCircleArc := completeSpace_unitCircleArcMetric
  have _ : Metric.IsMengerConvex UnitCircleArc := isMetricallyConvex_unitCircleArcMetric
  exact (inferInstance : Metric.IsRoundMetricSpace UnitCircleArc)

/-- The planar unit circle `UnitCirclePlane` is a round topological space in the subspace topology
inherited from `EuclideanSpace ℝ (Fin 2)`. -/
theorem isRoundSpace_unitCirclePlane : TopologicalSpace.IsRoundSpace UnitCirclePlane :=
  ⟨⟨unitCircleArcMetric, unitCircleArcMetric_topologicalSpace_eq,
    isRoundMetricSpace_unitCircleArcMetric⟩⟩

/-- `UnitCirclePlane` contains at least two distinct points. -/
theorem nontrivial_unitCirclePlane : Nontrivial UnitCirclePlane := by
  refine ⟨⟨unitCircleParam 0, unitCircleParam_mem 0⟩,
    ⟨unitCircleParam (1 / 2), unitCircleParam_mem (1 / 2)⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : UnitCirclePlane ↦ (p : EuclideanSpace ℝ (Fin 2)) 0) h
  simp only [unitCircleParam_apply_zero, mul_zero, Real.cos_zero,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at h0
  norm_num at h0

/-- No metric inducing the Euclidean subspace topology on `UnitCirclePlane` is sleek. -/
theorem not_isSleekSpace_unitCirclePlane : ¬ TopologicalSpace.IsSleekSpace UnitCirclePlane := by
  have _ : CompactSpace UnitCirclePlane := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : Nontrivial UnitCirclePlane := nontrivial_unitCirclePlane
  exact TopologicalSpace.not_isSleekSpace_of_compactSpace

/-- `UnitCirclePlane` is not externally convex with respect to any metric inducing its Euclidean
subspace topology. -/
theorem not_isExternallyConvex_unitCirclePlane_of_compatible (m : MetricSpace UnitCirclePlane)
    (hm : m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype) :
    ¬ @Metric.IsExternallyConvex UnitCirclePlane m.toPseudoMetricSpace := by
  have hcpt : @CompactSpace UnitCirclePlane m.toUniformSpace.toTopologicalSpace := by
    rw [hm]
    exact isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact @Metric.not_isExternallyConvex_of_compactSpace UnitCirclePlane m hcpt
    nontrivial_unitCirclePlane

/-! ### 2. Smooth Curve Rectifiability and Arc Length (lines 385--388) -/

/-- The integral arc length $\ell_\gamma(\gamma(t), \gamma(s)) =
\bigl|\int_t^s \|\gamma'(u)\|\,du\bigr|$ of a curve $\gamma : \mathbb{R} \to \mathbb{R}^n$
between parameters $t$ and $s$. -/
@[expose]
noncomputable def curveArcLength {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t s : ℝ) : ℝ :=
  |∫ u in t..s, ‖deriv γ u‖|

theorem curveArcLength_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    curveArcLength γ t s = |∫ u in t..s, ‖deriv γ u‖| := rfl

@[simp, grind =]
theorem curveArcLength_self {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    curveArcLength γ t t = 0 := by
  simp [curveArcLength]

theorem curveArcLength_comm {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    curveArcLength γ t s = curveArcLength γ s t := by
  rw [curveArcLength_def, curveArcLength_def, intervalIntegral.integral_symm, abs_neg]

/-- For a $C^1$ curve $\gamma$ on $[a, b]$ and parameters $t, s \in [a, b]$, the speed
$u \mapsto \|\gamma'(u)\|$ is interval integrable from $t$ to $s$. -/
theorem intervalIntegrable_norm_deriv_of_contDiffOn {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b)) {t s : ℝ} (ht : t ∈ Icc a b)
    (hs : s ∈ Icc a b) :
    IntervalIntegrable (fun u ↦ ‖deriv γ u‖) volume t s := by
  rcases eq_or_ne t s with rfl | hts
  · exact IntervalIntegrable.refl
  · have hab : a < b := by
      rcases lt_or_gt_of_ne hts with hlt | hgt
      · exact (ht.1.trans_lt hlt).trans_le hs.2
      · exact (hs.1.trans_lt hgt).trans_le ht.2
    have hcont : ContinuousOn (fun u ↦ ‖derivWithin γ (Icc a b) u‖) (uIcc t s) :=
      ((hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm).mono
        (uIcc_subset_Icc ht hs)
    refine hcont.intervalIntegrable.congr_uIoo fun u hu ↦ ?_
    have hu_Ioo : u ∈ Ioo a b := by
      rcases lt_or_gt_of_ne hts with hlt | hgt
      · rw [uIoo_of_le hlt.le] at hu
        exact ⟨ht.1.trans_lt hu.1, hu.2.trans_le hs.2⟩
      · rw [uIoo_of_ge hgt.le] at hu
        exact ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)]

/-- For a $C^1$ curve $\gamma$ on $[a, b]$ and $t, s \in [a, b]$, `curveArcLength γ t s` agrees
with $\bigl|\int_t^s \|\mathrm{derivWithin}\,\gamma\,[a, b](u)\|\,du\bigr|$. -/
theorem curveArcLength_eq_abs_integral_derivWithin {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    curveArcLength γ t s = |∫ u in t..s, ‖derivWithin γ (Icc a b) u‖| := by
  rw [curveArcLength_def]
  congr 1
  refine intervalIntegral.integral_congr_uIoo fun u hu ↦ ?_
  have hu_Ioo : u ∈ Ioo a b := by
    rcases le_total t s with hts | hst
    · rw [uIoo_of_le hts] at hu
      exact ⟨ht.1.trans_lt hu.1, hu.2.trans_le hs.2⟩
    · rw [uIoo_of_ge hst] at hu
      exact ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)]

private lemma eVariationOn_Icc_eq_ofReal_integral_derivWithin {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    {u v : ℝ} (huv : u ≤ v) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    eVariationOn γ (Icc u v) =
      ENNReal.ofReal (∫ r in u..v, ‖derivWithin γ (Icc a b) r‖) := by
  rcases eq_or_lt_of_le huv with rfl | _
  · rw [Icc_self, intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact eVariationOn.subsingleton γ subsingleton_singleton
  · let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ω)
    have hγM : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b) := contMDiffOn_iff_contDiffOn.mpr hγ
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    rw [TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (hγM.mono hsub),
      hγM.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hsub]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [norm_tangentSpace_vectorSpace]
    have hvel : NormedSpace.fromTangentSpace (γ r)
        (TauCeti.Manifold.curveVelocityWithin I γ (Icc a b) r) = derivWithin γ (Icc a b) r :=
      TauCeti.Manifold.curveVelocityWithin_eq_derivWithin
    rw [hvel]

/-- Every continuously differentiable curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ on $[a, b]$ has
bounded variation (is rectifiable) on $[a, b]$. -/
theorem boundedVariationOn_of_contDiffOn {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    BoundedVariationOn γ (Icc a b) := by
  rw [BoundedVariationOn,
    eVariationOn_Icc_eq_ofReal_integral_derivWithin hγ hab (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab)]
  exact ENNReal.ofReal_ne_top

/-- For a $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ on $[a, b]$ and $t, s \in [a, b]$,
the total variation of $\gamma$ on `[t, s]` equals
$\mathrm{ENNReal.ofReal}\,\bigl|\int_t^s \|\mathrm{derivWithin}\,\gamma\,[a, b](u)\|\,du\bigr|$. -/
theorem eVariationOn_uIcc_eq_ofReal_abs_integral_derivWithin {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    eVariationOn γ (uIcc t s) =
      ENNReal.ofReal |∫ u in t..s, ‖derivWithin γ (Icc a b) u‖| := by
  rcases le_total t s with hts | hst
  · rw [uIcc_of_le hts, eVariationOn_Icc_eq_ofReal_integral_derivWithin hγ hts ht hs,
      abs_of_nonneg (intervalIntegral.integral_nonneg hts fun _ _ ↦ norm_nonneg _)]
  · rw [uIcc_of_ge hst, eVariationOn_Icc_eq_ofReal_integral_derivWithin hγ hst hs ht,
      intervalIntegral.integral_symm s t, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _)]

/-- For a $C^1$ curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ on $[a, b]$ and $t, s \in [a, b]$,
the total variation of $\gamma$ between $t$ and $s$ equals
$\mathrm{ENNReal.ofReal}(\ell_\gamma(\gamma(t), \gamma(s)))$. -/
theorem eVariationOn_uIcc_eq_ofReal_curveArcLength {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    eVariationOn γ (uIcc t s) = ENNReal.ofReal (curveArcLength γ t s) := by
  rw [curveArcLength_eq_abs_integral_derivWithin ht hs,
    eVariationOn_uIcc_eq_ofReal_abs_integral_derivWithin hγ ht hs]

/-! ### 3. Compact Smooth Riemannian Manifolds and Surfaces -/

section CompactRiemannianManifold

variable {k : ℕ} {A : Type*} [MetricSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ A]
  [RiemannianBundle (fun x : A ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (EuclideanSpace ℝ (Fin k))
    (fun x : A ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x)]
  [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) A] [CompactSpace A]
include k

/-- Every compact boundaryless smooth $k$-dimensional Riemannian manifold (with metric induced by
curve lengths) is Menger-convex. -/
theorem isMetricallyConvex_of_compact_euclideanRiemannianManifold :
    Metric.IsMengerConvex A := by
  have _ : TauCeti.IsGeodesicSpace A :=
    TauCeti.Manifold.isGeodesicSpace_of_completeSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
  exact inferInstance

/-- Every compact boundaryless smooth $k$-dimensional Riemannian manifold (with metric induced by
curve lengths) is a round metric space. -/
theorem isRoundMetricSpace_of_compact_euclideanRiemannianManifold :
    Metric.IsRoundMetricSpace A := by
  have _ : Metric.IsMengerConvex A :=
    isMetricallyConvex_of_compact_euclideanRiemannianManifold (k := k)
  exact inferInstance

/-- Every compact boundaryless smooth $k$-dimensional Riemannian manifold is a round topological
space. -/
theorem isRoundSpace_of_compact_euclideanRiemannianManifold :
    TopologicalSpace.IsRoundSpace A := by
  have _ : Metric.IsRoundMetricSpace A :=
    isRoundMetricSpace_of_compact_euclideanRiemannianManifold (k := k)
  infer_instance

end CompactRiemannianManifold

section CompactRiemannianSurface

variable {A : Type*} [MetricSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ A]
  [RiemannianBundle (fun x : A ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : A ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)]
  [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) A] [CompactSpace A]

/-- Surface ($k = 2$) specialization: every compact boundaryless smooth Riemannian surface is
Menger-convex. -/
theorem isMetricallyConvex_of_compact_riemannianSurface : Metric.IsMengerConvex A :=
  isMetricallyConvex_of_compact_euclideanRiemannianManifold (k := 2)

/-- Surface ($k = 2$) specialization: every compact boundaryless smooth Riemannian surface is a
round metric space. -/
theorem isRoundMetricSpace_of_compact_riemannianSurface : Metric.IsRoundMetricSpace A :=
  isRoundMetricSpace_of_compact_euclideanRiemannianManifold (k := 2)

/-- Surface ($k = 2$) specialization: every compact boundaryless smooth Riemannian surface is a
round topological space. -/
theorem isRoundSpace_of_compact_riemannianSurface : TopologicalSpace.IsRoundSpace A :=
  isRoundSpace_of_compact_euclideanRiemannianManifold (k := 2)

end CompactRiemannianSurface

/-- Every compact length space is Menger-convex. -/
theorem isMengerConvex_of_compact_isLengthSpace {A : Type*} [MetricSpace A] [CompactSpace A]
    [TauCeti.IsLengthSpace A] : Metric.IsMengerConvex A := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hex : ∀ k : ℕ, ∃ z : A, dist x z = dist x y / 2 ∧
      dist x z + dist z y < dist x y + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : dist x y < dist x y + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨γ, hγ, hlen⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hlt
    have hcont : ContinuousOn (fun t : ℝ ↦ dist x (γ t)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
    have hmid_mem : dist x y / 2 ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
      rw [hγ.source, hγ.target, dist_self]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hdist_t⟩ := intermediate_value_Icc zero_le_one hcont hmid_mem
    refine ⟨γ t, hdist_t, ?_⟩
    have hvar1 : edist x (γ t) ≤ eVariationOn γ (Icc 0 t) := by
      rw [← hγ.source]
      exact eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have hvar2 : edist (γ t) y ≤ eVariationOn γ (Icc t 1) := by
      rw [← hγ.target]
      exact eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
    have hsplit : eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) =
        eVariationOn γ (Icc 0 1) := by
      simpa only [univ_inter] using
        eVariationOn.Icc_add_Icc γ (s := univ) ht.1 ht.2 (mem_univ t)
    have hed : edist x (γ t) + edist (γ t) y <
        ENNReal.ofReal (dist x y + 1 / ((k : ℝ) + 1)) :=
      (add_le_add hvar1 hvar2).trans_lt (hsplit ▸ hlen)
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
  choose z hz_mid hz_sum using hex
  obtain ⟨w, -, φ, hφ_mono, hz_tend⟩ := isCompact_univ.tendsto_subseq fun k ↦ mem_univ (z k)
  have hwx : dist x w = dist x y / 2 := by
    have htend : Tendsto (fun k ↦ dist x (z (φ k))) atTop (nhds (dist x w)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hz_tend
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (hz_mid (φ k)).symm)
  have hsum_le : dist x w + dist w y ≤ dist x y := by
    have htend1 : Tendsto (fun k ↦ dist x (z (φ k)) + dist (z (φ k)) y) atTop
        (nhds (dist x w + dist w y)) :=
      ((continuous_const.dist continuous_id).add
        (continuous_id.dist continuous_const)).continuousAt.tendsto.comp hz_tend
    have htend2 : Tendsto (fun k : ℕ ↦ dist x y + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop
        (nhds (dist x y + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h0.comp hφ_mono.tendsto_atTop
    rw [add_zero] at htend2
    exact le_of_tendsto_of_tendsto htend1 htend2 (Eventually.of_forall fun k ↦ (hz_sum (φ k)).le)
  have hsum_eq : dist x w + dist w y = dist x y := le_antisymm hsum_le (dist_triangle x w y)
  have hwy : dist w y = dist x y / 2 := by linarith
  have hwx_ne : w ≠ x := fun h ↦ by rw [h, dist_self] at hwx; linarith
  have hwy_ne : w ≠ y := fun h ↦ by rw [h, dist_self] at hwy; linarith
  exact ⟨w, hwx_ne, hwy_ne, hsum_eq⟩

/-- Every compact length space is a round metric space (by Menger-convexity and Wong's theorem). -/
theorem isRoundMetricSpace_of_compact_isLengthSpace {A : Type*} [MetricSpace A] [CompactSpace A]
    [TauCeti.IsLengthSpace A] : Metric.IsRoundMetricSpace A := by
  have _ : CompleteSpace A := complete_of_compact
  have _ : Metric.IsMengerConvex A := isMengerConvex_of_compact_isLengthSpace
  exact inferInstance

/-- Every compact length space is a round topological space. -/
theorem isRoundSpace_of_compact_isLengthSpace {A : Type*} [MetricSpace A] [CompactSpace A]
    [TauCeti.IsLengthSpace A] : TopologicalSpace.IsRoundSpace A := by
  have _ : Metric.IsRoundMetricSpace A := isRoundMetricSpace_of_compact_isLengthSpace
  infer_instance

private lemma not_isRoundMetricSpace_of_compact_clopen {A : Type*} [MetricSpace A] [CompactSpace A]
    {U : Set A} (hU_open : IsOpen U) (hU_closed : IsClosed U) {x y : A} (hxU : x ∈ U)
    (hyU : y ∈ Uᶜ) : ¬ Metric.IsRoundMetricSpace A := by
  obtain ⟨z, hzU, hz_min⟩ := hU_closed.isCompact.exists_isMinOn ⟨x, hxU⟩
    (continuous_const.dist continuous_id).continuousOn
  exact Metric.not_isRoundMetricSpace_iff_isMinOn.mpr ⟨U, hU_open, y, hyU, z, hzU, hz_min⟩

/-- Any compact round topological space is preconnected: a nonempty proper clopen subset is compact,
so any exterior point would attain a minimum distance on it, contradicting roundness. -/
theorem preconnectedSpace_of_compact_isRoundSpace {A : Type*} [tA : TopologicalSpace A]
    [hcA : CompactSpace A] [hR : TopologicalSpace.IsRoundSpace A] : PreconnectedSpace A := by
  refine ⟨fun U V hU hV hsub ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩
  by_contra hdisj
  have hU_sub_compl : U ⊆ Vᶜ := fun z hzU hzV ↦ hdisj ⟨z, mem_univ z, hzU, hzV⟩
  have hcompl_sub_U : Vᶜ ⊆ U := fun z hzV ↦ (hsub (mem_univ z)).elim id fun h ↦ absurd h hzV
  have hU_closed : IsClosed U := (subset_antisymm hU_sub_compl hcompl_sub_U) ▸ hV.isClosed_compl
  have hyU : y ∈ Uᶜ := fun hyU ↦ hdisj ⟨y, mem_univ y, hyU, hyV⟩
  obtain ⟨m, hm_top, hm_round⟩ := TopologicalSpace.isRoundSpace_iff.mp hR
  have hU_open_m : @IsOpen A m.toUniformSpace.toTopologicalSpace U := hm_top ▸ hU
  have hU_closed_m : @IsClosed A m.toUniformSpace.toTopologicalSpace U := hm_top ▸ hU_closed
  have hcA_m : @CompactSpace A m.toUniformSpace.toTopologicalSpace := hm_top ▸ hcA
  exact @not_isRoundMetricSpace_of_compact_clopen A m hcA_m U hU_open_m hU_closed_m x y hxU hyU
    hm_round

/-- Every compact preconnected $T_3$ $C^1$ surface $A$ admitting a $C^1$ immersion
$f : A \to \mathbb{R}^n$ into Euclidean space is a round topological space, witnessed by its
induced Riemannian path-length metric $d_A$. -/
theorem isRoundSpace_of_compact_immersed_surface {n : ℕ} {A : Type*} [tA : TopologicalSpace A]
    [T3Space A] [PreconnectedSpace A] [CompactSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 A]
    (f : A → EuclideanSpace ℝ (Fin n))
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 f)
    (hinj : ∀ x : A, Function.Injective (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x)) :
    TopologicalSpace.IsRoundSpace A := by
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  have hf1 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((0 : ℕ∞ω) + 1) f := hf
  let g := TauCeti.inducedRiemannianMetric (n := 0) f hf1 hinj
  let _ : RiemannianBundle (fun x : A ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle I 0 (EuclideanSpace ℝ (Fin 2))
      (fun x : A ↦ TangentSpace I x) := Bundle.instIsContMDiffRiemannianBundle g
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : A ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  let mA : MetricSpace A := TauCeti.MetricSpace.ofRiemannianMetric I A
  have hmA_top : mA.toUniformSpace.toTopologicalSpace = tA := rfl
  let _ : MetricSpace A := mA
  have _ : IsRiemannianManifold I A := inferInstance
  have _ : TauCeti.IsLengthSpace A := TauCeti.Manifold.isLengthSpace I
  have hround : @Metric.IsRoundMetricSpace A mA.toPseudoMetricSpace :=
    isRoundMetricSpace_of_compact_isLengthSpace
  exact ⟨⟨mA, hmA_top, hround⟩⟩

end Papers.arxiv_2209_03101
