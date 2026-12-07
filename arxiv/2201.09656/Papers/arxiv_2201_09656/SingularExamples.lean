module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v2), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import PaperLib.Geometry.RiemannianMetric.SingularPseudoDist
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2201_09656.ChainFramework

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries and Concrete Singular Riemannian Examples

This module formalizes the geometric examples, coordinate pullback formulas, curve length and
energy characterizations, and concrete degenerate pullback computations from Section 2
(*Preliminaries*) of Alessandro Benfenati and Alessio Marta, *A singular Riemannian geometry
approach to Deep Neural Networks I. Theoretical foundations* (`arXiv:2201.09656v2`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.09656».openHalfSpace`, `openHalfSpaceDiffeomorph`,
  `not_exists_isOpenEmbedding_circle_real`, `isEmpty_circle_homeomorph_real`: global coordinate
  chart examples on $\mathbb{R}^d$ and $\mathbb{R}_+ \times \mathbb{R}^d$, contrasted with the
  non-existence of a global coordinate chart on the unit circle $S^1$.
* `Papers.«arxiv-2201.09656».canonicalEuclideanSingularMetric`,
  `pseudoLength_eq_zero_iff_forall_Icc_eq`, `pseudoLength_eq_zero_iff_curveEnergy_eq_zero`,
  `curveEnergy_le_of_pseudoLength_le_of_const_speed`: canonical Euclidean singular metric on
  $\mathbb{R}^d$ and the equivalences between vanishing curve length, constancy, and vanishing
  curve energy, together with length-versus-energy minimization for constant-speed curves.
* `Papers.«arxiv-2201.09656».jacobianMatrix`, `metricMatrix`, `metricMatrix_pullback`,
  `twoStepPullback_eq`, `metricMatrix_twoStepPullback`, `twoStepPullback_form_eq_gramMatrix`:
  coordinate matrix representation $J_\Lambda^T G J_\Lambda$ of single-step and two-step pullbacks
  along $M_0 \xrightarrow{\Lambda_1} M_1 \xrightarrow{\Lambda_2} M_2$.
* `Papers.«arxiv-2201.09656».polarDomain`, `polarMap`, `polarMap_pullback_form`,
  `isPosDef_polarMap_pullback`: polar-coordinate pullback $\mathrm{diag}(1, r^2)$ of the
  canonical metric of $\mathbb{R}^2$ on the first quadrant.
* `Papers.«arxiv-2201.09656».sphericalDomain`, `sphericalImmersion`,
  `sphericalImmersion_pullback_form`, `sphericalImmersion_diag_swapped_ne`,
  `sphericalDomainPolarFirst`, `sphericalImmersionPolarFirst_pullback_form`,
  `unitSquareDomain`, `unitSquare_euclidean_ne_spherical`: induced round metric on $S^2$,
  coordinate-order counterexample, repaired polar-first parameterization, and distinctness of flat
  and spherical geometries on $(0, 1) \times (0, 1)$.
* `Papers.«arxiv-2201.09656».linearPullbackMatrix`, `linearPullbackMap`,
  `linearPullbackGramMatrix`, `linearPullbackMetric`, `linearPullbackNullVec`,
  `linearPullbackGramMatrix_rank`, `linearPullbackMetric_form_eq_gramMatrix`,
  `linearPullbackMetric_nullSubspace_eq`, `linearPullbackMetric_pseudoDist_eq`,
  `linearPullbackMetric_pseudoDist_eq_zero_iff`: degenerate rank-$2$ linear pullback metric on
  $\mathbb{R}^3$ with one-dimensional null space $\mathrm{Span}\{(8, 1, -5)\}$ and parallel-line
  indistinguishability classes.

## Source correspondence

* `\label{sec:basic_definitions}`, `\label{subsec:basic_differential_geometry}`,
  `\label{def:manifold}` (global chart examples): `euclideanSpace_chartAt_source_eq_univ`,
  `openHalfSpace`, `openHalfSpaceDiffeomorph`, `instConnectedSpaceOpenHalfSpace`,
  `not_exists_isOpenEmbedding_circle_real`, `isEmpty_circle_homeomorph_real`,
  `isEmpty_circle_homeomorph_euclideanSpace`.
* `\label{subsec:riemannian_geometry}`, `\label{def:general_metric}`,
  `\label{def:simplified_metric}`, `\label{eq:metric_change_of_charts}`,
  `\label{eq:induced_metric_rn}`, `\label{eq:metric_pullback}`, and the two-step chain pullback:
  `canonicalEuclideanSingularMetric`, `isPosDef_canonicalEuclideanSingularMetric`,
  `canonicalEuclideanSingularMetric_pseudoDist`, `jacobianMatrix`, `metricMatrix`,
  `metricMatrix_canonicalEuclideanSingularMetric`, `metricMatrix_pullback`, `twoStepPullback_eq`,
  `metricMatrix_twoStepPullback`, `metricMatrix_twoStepPullback_apply`,
  `twoStepPullback_form_eq_gramMatrix`.
* `\label{ex:canonical_metric_r2}`: `polarDomain`, `polarCoords`, `polarMap`,
  `contMDiff_polarMap`, `polarMap_pullback_form`, `isPosDef_polarMap_pullback`.
* `\label{eq:induced_metric_S2}` and subsequent geometric comparison remark: `sphericalDomain`,
  `sphericalCoords`, `sphericalImmersion`, `norm_sphericalImmersion`,
  `sphericalImmersion_pullback_form`, `isPosDef_sphericalImmersion_pullback`,
  `sphericalImmersion_diag_swapped_ne`, `sphericalDomainPolarFirst`,
  `sphericalImmersionPolarFirst`, `sphericalImmersionPolarFirst_pullback_form`,
  `unitSquareDomain`, `unitSquare_euclidean_ne_spherical`.
* `\label{def:lenght}`, `\label{def:distance}`, and length/energy remarks:
  `pseudoLength_eq_zero_iff_forall_Icc_eq`, `pseudoLength_eq_zero_iff_curveEnergy_eq_zero`,
  `curveEnergy_eq_zero_iff_forall_Icc_eq`, `curveEnergy_eq_pseudoLength_sq_of_const_speed`,
  `curveEnergy_le_of_pseudoLength_le_of_const_speed`.
* `\label{subsec:singular_riemannian_geometry}`, `\label{def:general_singular_metric}`,
  `\label{def:simplified_singular_metric}`, `\label{ex:singular_pullback_linear}`:
  `linearPullbackMatrix`, `linearPullbackMap`, `linearPullbackGramMatrix`,
  `linearPullbackMatrix_transpose_mul_self`, `linearPullbackGramMatrix_rank`,
  `linearPullbackMetric`, `linearPullbackMetric_form_eq_gramMatrix`, `linearPullbackNullVec`,
  `linearPullbackMetric_nullSubspace_eq`, `linearPullbackMetric_pseudoDist_eq`,
  `linearPullbackMetric_pseudoDist_eq_zero_iff`,
  `linearPullbackMetric_indistinguishable_iff_exists_smul`.
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Matrix Topology

namespace Papers.arxiv_2201_09656

/-! ### Global Coordinate Chart Examples and Non-Existence on the Unit Circle -/

private abbrev coordProj (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i

/-- Euclidean space `EuclideanSpace ℝ (Fin d)` is covered by a single global coordinate chart. -/
theorem euclideanSpace_chartAt_source_eq_univ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (chartAt (EuclideanSpace ℝ (Fin d)) x).source = Set.univ := by
  rfl

/-- The open upper half-space $\mathbb{R}_+ \times \mathbb{R}^d = \{x \in \mathbb{R}^{d+1} \mid
x_0 > 0\}$ as an open manifold subset of `EuclideanSpace ℝ (Fin (d + 1))`. -/
def openHalfSpace (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := {x | 0 < x 0}
  is_open' := isOpen_lt continuous_const (coordProj (d + 1) 0).continuous

/-- Unfolding formula for `openHalfSpace`. -/
theorem openHalfSpace_def (d : ℕ) :
    (openHalfSpace d : Set (EuclideanSpace ℝ (Fin (d + 1)))) = {x | 0 < x 0} := by
  rfl

@[simp]
theorem mem_openHalfSpace_iff (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    x ∈ openHalfSpace d ↔ 0 < x 0 := by
  rfl

private def openHalfSpaceToEuc (d : ℕ) (x : openHalfSpace d) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then Real.log (x.1 0) else x.1 i

private def eucToOpenHalfSpaceVal (d : ℕ) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then Real.exp (y 0) else y i

/-- Global $C^\infty$ coordinate diffeomorphism between `openHalfSpace d` and
`EuclideanSpace ℝ (Fin (d + 1))`, taking $x_0 > 0$ to $\log x_0$ and fixing the remaining
coordinates. -/
def openHalfSpaceDiffeomorph (d : ℕ) :
    openHalfSpace d ≃ₘ^∞⟮eucModel (d + 1), eucModel (d + 1)⟯
      EuclideanSpace ℝ (Fin (d + 1)) where
  toFun := openHalfSpaceToEuc d
  invFun y := ⟨eucToOpenHalfSpaceVal d y, by simp [eucToOpenHalfSpaceVal, Real.exp_pos]⟩
  left_inv x := by
    ext i
    simp only [openHalfSpaceToEuc, eucToOpenHalfSpaceVal, WithLp.ofLp_toLp]
    split_ifs with hi
    · subst hi
      exact Real.exp_log x.2
    · rfl
  right_inv y := by
    ext i
    simp only [openHalfSpaceToEuc, eucToOpenHalfSpaceVal, WithLp.ofLp_toLp]
    split_ifs with hi
    · subst hi
      exact Real.log_exp (y 0)
    · rfl
  contMDiff_toFun := by
    let g : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun z ↦ WithLp.toLp 2 fun i ↦ if i = 0 then Real.log (z 0) else z i
    have hg : ContDiffOn ℝ ∞ g (openHalfSpace d) := by
      intro z hz
      have hpi : ContDiffAt ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
            fun i : Fin (d + 1) ↦ if i = 0 then Real.log (w 0) else w i) z := by
        rw [contDiffAt_pi]
        intro i
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          exact (Real.contDiffAt_log.mpr hz.ne').comp z (coordProj (d + 1) 0).contDiff.contDiffAt
        · simp only [hi, ↓reduceIte]
          exact (coordProj (d + 1) i).contDiff.contDiffAt
      exact ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.contDiffAt.comp z
        hpi).contDiffWithinAt
    intro x
    exact (contMDiffWithinAt_iff_contDiffWithinAt.mpr (hg x.1 x.2) |>.contMDiffAt
      ((openHalfSpace d).isOpen.mem_nhds x.2)).comp x (contMDiff_subtype_val x)
  contMDiff_invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    refine contMDiff_iff_contDiff.mpr ?_
    refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    change ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      if i = 0 then Real.exp (y 0) else y i
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact Real.contDiff_exp.comp (coordProj (d + 1) 0).contDiff
    · simp only [hi, ↓reduceIte]
      exact (coordProj (d + 1) i).contDiff

@[simp]
theorem openHalfSpaceDiffeomorph_apply (d : ℕ) (x : openHalfSpace d) (i : Fin (d + 1)) :
    openHalfSpaceDiffeomorph d x i = if i = 0 then Real.log (x.1 0) else x.1 i := by
  rfl

@[simp]
theorem openHalfSpaceDiffeomorph_symm_coe_apply (d : ℕ)
    (y : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    ((openHalfSpaceDiffeomorph d).symm y : EuclideanSpace ℝ (Fin (d + 1))) i =
      if i = 0 then Real.exp (y 0) else y i := by
  rfl

/-- The open upper half-space $\mathbb{R}_+ \times \mathbb{R}^d$ is connected. -/
instance instConnectedSpaceOpenHalfSpace (d : ℕ) : ConnectedSpace (openHalfSpace d) :=
  (openHalfSpaceDiffeomorph d).symm.toHomeomorph.surjective.connectedSpace
    (openHalfSpaceDiffeomorph d).symm.continuous

private theorem not_isCompact_univ_real : ¬ IsCompact (Set.univ : Set ℝ) := by
  intro hcomp
  obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
  have hmem : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C := hC (Set.mem_univ _)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_abs_self C, le_abs_self (|C| + 1)]

/-- The compact unit circle `Circle` admits no open topological embedding (hence no global
coordinate chart) into `ℝ`. -/
theorem not_exists_isOpenEmbedding_circle_real :
    ¬ ∃ φ : Circle → ℝ, Topology.IsOpenEmbedding φ := by
  rintro ⟨φ, hφ⟩
  have hclopen : IsClopen (Set.range φ) :=
    ⟨(isCompact_range hφ.continuous).isClosed, hφ.isOpen_range⟩
  have huniv : Set.range φ = Set.univ := hclopen.eq_univ (Set.range_nonempty φ)
  exact not_isCompact_univ_real (huniv ▸ isCompact_range hφ.continuous)

/-- The unit circle `Circle` is not homeomorphic to `ℝ`. -/
theorem isEmpty_circle_homeomorph_real : IsEmpty (Circle ≃ₜ ℝ) :=
  ⟨fun e ↦ not_exists_isOpenEmbedding_circle_real ⟨e, e.isOpenEmbedding⟩⟩

/-- The unit circle `Circle` is not homeomorphic to the one-dimensional Euclidean model space
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isEmpty_circle_homeomorph_euclideanSpace :
    IsEmpty (Circle ≃ₜ EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun e ↦ (isEmpty_circle_homeomorph_real).false <|
    e.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))⟩

/-! ### Canonical Euclidean Singular Metric and Curve Length–Energy Equivalences -/

/-- The canonical Euclidean Riemannian metric on `EuclideanSpace ℝ (Fin d)`, viewed as a $C^\infty$
singular Riemannian metric. -/
def canonicalEuclideanSingularMetric (d : ℕ) :
    Manifold.SingularRiemannianMetric (eucModel d) ∞ (EuclideanSpace ℝ (Fin d)) :=
  Manifold.SingularRiemannianMetric.ofRiemannianMetric (euclideanRiemannianMetric d)

/-- Unfolding formula for `canonicalEuclideanSingularMetric`. -/
theorem canonicalEuclideanSingularMetric_def (d : ℕ) :
    canonicalEuclideanSingularMetric d =
      Manifold.SingularRiemannianMetric.ofRiemannianMetric (euclideanRiemannianMetric d) := by
  rfl

@[simp]
theorem canonicalEuclideanSingularMetric_form (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace (eucModel d) x) :
    (canonicalEuclideanSingularMetric d).form x v w =
      inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  rw [canonicalEuclideanSingularMetric_def,
    Manifold.SingularRiemannianMetric.ofRiemannianMetric_form, euclideanRiemannianMetric_inner]

/-- The canonical Euclidean singular Riemannian metric on `EuclideanSpace ℝ (Fin d)` is positive
definite. -/
theorem isPosDef_canonicalEuclideanSingularMetric (d : ℕ) :
    (canonicalEuclideanSingularMetric d).IsPosDef :=
  Manifold.SingularRiemannianMetric.isPosDef_ofRiemannianMetric (euclideanRiemannianMetric d)

/-- The pseudodistance induced by `canonicalEuclideanSingularMetric d` coincides with the standard
Euclidean metric distance on `EuclideanSpace ℝ (Fin d)`. -/
theorem canonicalEuclideanSingularMetric_pseudoDist (d : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (canonicalEuclideanSingularMetric d).pseudoDist x y = dist x y := by
  rw [canonicalEuclideanSingularMetric_def,
    Manifold.SingularRiemannianMetric.pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist]
  have heq : euclideanRiemannianMetric d =
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).ofLE (m := ∞) le_top :=
    Bundle.ContMDiffRiemannianMetric.ext fun z v w ↦ by
      rw [euclideanRiemannianMetric_inner, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
        NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]
      rfl
  have htoR : (euclideanRiemannianMetric d).toRiemannianMetric =
      (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))).toRiemannianMetric := by
    rw [heq]
    exact Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ le_top
  have hed : (let _ : RiemannianBundle _ := ⟨(euclideanRiemannianMetric d).toRiemannianMetric⟩
      Manifold.riemannianEDist (eucModel d) x y) =
      Manifold.riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x y := by
    rw [htoR]
  rw [hed, ← IsRiemannianManifold.out x y, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- For a positive-definite singular Riemannian metric on a Hausdorff manifold, a piecewise $C^1$
curve on `[a, b]` has zero pseudolength if and only if it is constant on `[a, b]`. -/
theorem pseudoLength_eq_zero_iff_forall_Icc_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    (g : Manifold.SingularRiemannianMetric I n M) (hg : g.IsPosDef)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    g.pseudoLength γ a b = 0 ↔ ∀ t ∈ Set.Icc a b, γ t = γ a := by
  refine ⟨g.eqOn_const_of_pseudoLength_eq_zero hg hγ, fun hconst ↦ ?_⟩
  rw [g.pseudoLength_congr (γ₂ := fun _ ↦ γ a) hconst,
    Manifold.SingularRiemannianMetric.pseudoLength_def]
  have h0 : ∀ t : ℝ, g.seminorm (γ a) (mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ γ a) t 1) = 0 := fun t ↦ by
    rw [mfderiv_const, zero_apply, Manifold.SingularRiemannianMetric.seminorm_zero]
  simp_rw [h0, integral_zero]

/-- Along any piecewise $C^1$ curve on `[a, b]`, the pseudolength vanishes if and only if the
curve energy vanishes. -/
theorem pseudoLength_eq_zero_iff_curveEnergy_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : Manifold.SingularRiemannianMetric I n M)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    g.pseudoLength γ a b = 0 ↔ g.curveEnergy γ a b = 0 := by
  refine ⟨fun hlen ↦ ?_, fun henergy ↦ ?_⟩
  · rw [Manifold.SingularRiemannianMetric.pseudoLength_def] at hlen
    have hae : (fun t ↦ g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1)) =ᵐ[volume.restrict (Icc a b)]
        0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun t ↦ g.seminorm_nonneg (γ t) _)
        (g.integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ)).mp hlen
    rw [Manifold.SingularRiemannianMetric.curveEnergy_def]
    refine integral_eq_zero_of_ae (hae.mono fun t ht ↦ ?_)
    change g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) = 0 at ht
    change g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) = 0
    rw [← g.seminorm_sq, ht, sq, zero_mul]
  · have hsq := g.pseudoLength_sq_le_curveEnergy hγ
    rw [henergy, mul_zero] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- For a positive-definite singular Riemannian metric on a Hausdorff manifold, the energy of a
piecewise $C^1$ curve on `[a, b]` vanishes if and only if the curve is constant on `[a, b]`. -/
theorem curveEnergy_eq_zero_iff_forall_Icc_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    (g : Manifold.SingularRiemannianMetric I n M) (hg : g.IsPosDef)
    {γ : ℝ → M} {a b : ℝ} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b) :
    g.curveEnergy γ a b = 0 ↔ ∀ t ∈ Set.Icc a b, γ t = γ a :=
  (pseudoLength_eq_zero_iff_curveEnergy_eq_zero g hγ).symm.trans
    (pseudoLength_eq_zero_iff_forall_Icc_eq g hg hγ)

/-- Along a constant-speed curve on `(a, b)` ($a \le b$), the product `(b - a) * E(γ)` equals
`L(γ)^2`. -/
theorem curveEnergy_eq_pseudoLength_sq_of_const_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : Manifold.SingularRiemannianMetric I n M)
    {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b)
    (hspeed : ∀ t ∈ Set.Ioo a b, g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) = c) :
    (b - a) * g.curveEnergy γ a b = g.pseudoLength γ a b ^ 2 := by
  have hlen : g.pseudoLength γ a b = (b - a) * c := by
    rw [Manifold.SingularRiemannianMetric.pseudoLength_def,
      ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
      setIntegral_congr_fun measurableSet_Ioo hspeed, setIntegral_const,
      Real.volume_real_Ioo_of_le hab, smul_eq_mul]
  have hen : g.curveEnergy γ a b = (b - a) * c ^ 2 := by
    rw [Manifold.SingularRiemannianMetric.curveEnergy_def,
      ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [← g.seminorm_sq, hspeed t ht],
      setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]
  rw [hlen, hen]
  ring

/-- Any constant-speed piecewise $C^1$ curve on `[a, b]` whose pseudolength does not exceed that
of another piecewise $C^1$ curve `η` also has curve energy at most `g.curveEnergy η a b`. -/
theorem curveEnergy_le_of_pseudoLength_le_of_const_speed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (g : Manifold.SingularRiemannianMetric I n M)
    {γ η : ℝ → M} {a b c : ℝ}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b)
    (hη : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 η a b)
    (hspeed : ∀ t ∈ Set.Ioo a b, g.seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1) = c)
    (hlen : g.pseudoLength γ a b ≤ g.pseudoLength η a b) :
    g.curveEnergy γ a b ≤ g.curveEnergy η a b := by
  have hba : 0 < b - a := sub_pos.mpr hγ.lt
  have hsq : g.pseudoLength γ a b ^ 2 ≤ g.pseudoLength η a b ^ 2 :=
    pow_le_pow_left₀ (g.pseudoLength_nonneg γ a b) hlen 2
  have h1 := curveEnergy_eq_pseudoLength_sq_of_const_speed g hγ.lt.le hspeed
  have h2 := g.pseudoLength_sq_le_curveEnergy hη
  nlinarith

/-! ### Coordinate Pullback Matrices and Two-Step Chain Pullback Formula -/

/-- The Jacobian matrix $J_\Lambda(x) \in \mathbb{R}^{d_N \times d_M}$ of a map between Euclidean
spaces at `x`, with `(i, j)`-entry $\partial \Lambda^i / \partial x^j (x)$. -/
def jacobianMatrix {dM dN : ℕ}
    (Λ : EuclideanSpace ℝ (Fin dM) → EuclideanSpace ℝ (Fin dN))
    (x : EuclideanSpace ℝ (Fin dM)) : Matrix (Fin dN) (Fin dM) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ Λ x (EuclideanSpace.single j 1) i

/-- Unfolding formula for `jacobianMatrix`. -/
theorem jacobianMatrix_def {dM dN : ℕ}
    (Λ : EuclideanSpace ℝ (Fin dM) → EuclideanSpace ℝ (Fin dN))
    (x : EuclideanSpace ℝ (Fin dM)) :
    jacobianMatrix Λ x = Matrix.of fun i j ↦ fderiv ℝ Λ x (EuclideanSpace.single j 1) i := by
  rfl

@[simp]
theorem jacobianMatrix_apply {dM dN : ℕ}
    (Λ : EuclideanSpace ℝ (Fin dM) → EuclideanSpace ℝ (Fin dN))
    (x : EuclideanSpace ℝ (Fin dM)) (i : Fin dN) (j : Fin dM) :
    jacobianMatrix Λ x i j = fderiv ℝ Λ x (EuclideanSpace.single j 1) i := by
  rfl

/-- The coordinate Gram matrix $G(x) \in \mathbb{R}^{d \times d}$ of a singular Riemannian metric
`g` on `EuclideanSpace ℝ (Fin d)` in the standard Cartesian frame at `x`. -/
def metricMatrix {d : ℕ} {n : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric (eucModel d) n (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    g.form x ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i 1))
      ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single j 1))

/-- Unfolding formula for `metricMatrix`. -/
theorem metricMatrix_def {d : ℕ} {n : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric (eucModel d) n (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    metricMatrix g x = Matrix.of fun i j ↦
      g.form x ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i 1))
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single j 1)) := by
  rfl

@[simp]
theorem metricMatrix_apply {d : ℕ} {n : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric (eucModel d) n (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    metricMatrix g x i j =
      g.form x ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i 1))
        ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single j 1)) := by
  rfl

private theorem euclidean_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Evaluation of any singular Riemannian metric on `EuclideanSpace ℝ (Fin d)` in terms of its
coordinate Gram matrix `metricMatrix g x`. -/
theorem form_eq_dotProduct_metricMatrix {d : ℕ} {n : ℕ∞ω}
    (g : Manifold.SingularRiemannianMetric (eucModel d) n (EuclideanSpace ℝ (Fin d)))
    (x v w : EuclideanSpace ℝ (Fin d)) :
    g.form x ((NormedSpace.fromTangentSpace x).symm v)
      ((NormedSpace.fromTangentSpace x).symm w) =
      dotProduct v.ofLp ((metricMatrix g x).mulVec w.ofLp) := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [euclidean_eq_sum_single w]
  simp only [map_sum, map_smul, smul_eq_mul, metricMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The coordinate matrix of `canonicalEuclideanSingularMetric d` in Cartesian coordinates is the
identity matrix. -/
@[simp]
theorem metricMatrix_canonicalEuclideanSingularMetric (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    metricMatrix (canonicalEuclideanSingularMetric d) x = 1 := by
  ext i j
  simp [metricMatrix_apply, PiLp.inner_apply, Matrix.one_apply, eq_comm]

private theorem mfderiv_eucModel_symm_eq {dM dN : ℕ}
    (Λ : EuclideanSpace ℝ (Fin dM) → EuclideanSpace ℝ (Fin dN))
    (x v : EuclideanSpace ℝ (Fin dM)) :
    mfderiv (eucModel dM) (eucModel dN) Λ x ((NormedSpace.fromTangentSpace x).symm v) =
      (NormedSpace.fromTangentSpace (Λ x)).symm (fderiv ℝ Λ x v) := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- Coordinate matrix formula $G_{\Lambda^* g}(x) = J_\Lambda(x)^T G_g(\Lambda(x)) J_\Lambda(x)$
for pulling back a singular Riemannian metric between Euclidean spaces. -/
theorem metricMatrix_pullback {d₀ d₁ : ℕ} {n : ℕ∞ω}
    (g₁ : Manifold.SingularRiemannianMetric (eucModel d₁) n (EuclideanSpace ℝ (Fin d₁)))
    (Λ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁))
    (hΛ : ContMDiff (eucModel d₀) (eucModel d₁) (n + 1) Λ)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    metricMatrix (g₁.pullback Λ hΛ) x =
      (jacobianMatrix Λ x)ᵀ * metricMatrix g₁ (Λ x) * jacobianMatrix Λ x := by
  ext i j
  rw [metricMatrix_apply, Manifold.SingularRiemannianMetric.pullback_form,
    mfderiv_eucModel_symm_eq, mfderiv_eucModel_symm_eq, form_eq_dotProduct_metricMatrix]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    jacobianMatrix_apply, metricMatrix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Two-step pullback identity along a chain of smooth maps
$M_0 \xrightarrow{\Lambda_1} M_1 \xrightarrow{\Lambda_2} M_2$ between Euclidean-modelled
manifolds. -/
theorem twoStepPullback_eq {d₀ d₁ d₂ : ℕ} {n : ℕ∞ω}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (EuclideanSpace ℝ (Fin d₀)) M₀]
    [IsManifold (eucModel d₀) 1 M₀]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) M₁]
    [IsManifold (eucModel d₁) 1 M₁]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) M₂]
    [IsManifold (eucModel d₂) 1 M₂]
    (g₂ : Manifold.SingularRiemannianMetric (eucModel d₂) n M₂)
    (Λ₁ : M₀ → M₁) (Λ₂ : M₁ → M₂)
    (hΛ₁ : ContMDiff (eucModel d₀) (eucModel d₁) (n + 1) Λ₁)
    (hΛ₂ : ContMDiff (eucModel d₁) (eucModel d₂) (n + 1) Λ₂) :
    g₂.pullback (Λ₂ ∘ Λ₁) (hΛ₂.comp hΛ₁) = (g₂.pullback Λ₂ hΛ₂).pullback Λ₁ hΛ₁ :=
  g₂.pullback_comp Λ₂ Λ₁ hΛ₂ hΛ₁

/-- Iterated Jacobian Gram-matrix formula
$J_{\Lambda_1}^T (J_{\Lambda_2}^T G^{(2)} J_{\Lambda_2}) J_{\Lambda_1}$ for a two-layer Euclidean
pullback $M_0 \xrightarrow{\Lambda_1} M_1 \xrightarrow{\Lambda_2} M_2$. -/
theorem metricMatrix_twoStepPullback {d₀ d₁ d₂ : ℕ} {n : ℕ∞ω}
    (g₂ : Manifold.SingularRiemannianMetric (eucModel d₂) n (EuclideanSpace ℝ (Fin d₂)))
    (Λ₁ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁))
    (Λ₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (hΛ₁ : ContMDiff (eucModel d₀) (eucModel d₁) (n + 1) Λ₁)
    (hΛ₂ : ContMDiff (eucModel d₁) (eucModel d₂) (n + 1) Λ₂)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    metricMatrix (g₂.pullback (Λ₂ ∘ Λ₁) (hΛ₂.comp hΛ₁)) x =
      (jacobianMatrix Λ₁ x)ᵀ *
        ((jacobianMatrix Λ₂ (Λ₁ x))ᵀ * metricMatrix g₂ (Λ₂ (Λ₁ x)) *
          jacobianMatrix Λ₂ (Λ₁ x)) *
        jacobianMatrix Λ₁ x := by
  rw [twoStepPullback_eq g₂ Λ₁ Λ₂ hΛ₁ hΛ₂, metricMatrix_pullback, metricMatrix_pullback]

/-- Explicit double-sum coordinate expansion of the two-step pullback metric entries
$(g^{(0)})_{ij}$ in terms of the partial derivatives of $\Lambda_1$ and $\Lambda_2$. -/
theorem metricMatrix_twoStepPullback_apply {d₀ d₁ d₂ : ℕ} {n : ℕ∞ω}
    (g₂ : Manifold.SingularRiemannianMetric (eucModel d₂) n (EuclideanSpace ℝ (Fin d₂)))
    (Λ₁ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁))
    (Λ₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (hΛ₁ : ContMDiff (eucModel d₀) (eucModel d₁) (n + 1) Λ₁)
    (hΛ₂ : ContMDiff (eucModel d₁) (eucModel d₂) (n + 1) Λ₂)
    (x : EuclideanSpace ℝ (Fin d₀)) (i j : Fin d₀) :
    metricMatrix (g₂.pullback (Λ₂ ∘ Λ₁) (hΛ₂.comp hΛ₁)) x i j =
      ∑ h : Fin d₁, ∑ k : Fin d₁,
        jacobianMatrix Λ₁ x h i *
          (∑ p : Fin d₂, ∑ q : Fin d₂,
            jacobianMatrix Λ₂ (Λ₁ x) p h * metricMatrix g₂ (Λ₂ (Λ₁ x)) p q *
              jacobianMatrix Λ₂ (Λ₁ x) q k) *
          jacobianMatrix Λ₁ x k j := by
  rw [metricMatrix_twoStepPullback g₂ Λ₁ Λ₂ hΛ₁ hΛ₂ x]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, metricMatrix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]

/-- Bilinear-form evaluation of the two-step Euclidean pullback via the iterated Jacobian Gram
matrix $J_{\Lambda_1}^T (J_{\Lambda_2}^T G^{(2)} J_{\Lambda_2}) J_{\Lambda_1}$. -/
theorem twoStepPullback_form_eq_gramMatrix {d₀ d₁ d₂ : ℕ} {n : ℕ∞ω}
    (g₂ : Manifold.SingularRiemannianMetric (eucModel d₂) n (EuclideanSpace ℝ (Fin d₂)))
    (Λ₁ : EuclideanSpace ℝ (Fin d₀) → EuclideanSpace ℝ (Fin d₁))
    (Λ₂ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (hΛ₁ : ContMDiff (eucModel d₀) (eucModel d₁) (n + 1) Λ₁)
    (hΛ₂ : ContMDiff (eucModel d₁) (eucModel d₂) (n + 1) Λ₂)
    (x v w : EuclideanSpace ℝ (Fin d₀)) :
    (g₂.pullback (Λ₂ ∘ Λ₁) (hΛ₂.comp hΛ₁)).form x
      ((NormedSpace.fromTangentSpace x).symm v) ((NormedSpace.fromTangentSpace x).symm w) =
      dotProduct v.ofLp (((jacobianMatrix Λ₁ x)ᵀ *
        ((jacobianMatrix Λ₂ (Λ₁ x))ᵀ * metricMatrix g₂ (Λ₂ (Λ₁ x)) *
          jacobianMatrix Λ₂ (Λ₁ x)) *
        jacobianMatrix Λ₁ x).mulVec w.ofLp) := by
  rw [form_eq_dotProduct_metricMatrix, metricMatrix_twoStepPullback g₂ Λ₁ Λ₂ hΛ₁ hΛ₂ x]

/-! ### Polar-Coordinate Pullback Metric on the First Quadrant -/

private theorem isOpen_gt2 (i : Fin 2) (c : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | c < p i} :=
  isOpen_lt continuous_const (coordProj 2 i).continuous

private theorem isOpen_lt2 (i : Fin 2) (c : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | p i < c} :=
  isOpen_lt (coordProj 2 i).continuous continuous_const

private theorem fderiv_toLp {d : ℕ} {f : EuclideanSpace ℝ (Fin 2) → Fin d → ℝ}
    {f' : Fin d → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i, HasFDerivAt (fun p ↦ f p i) (f' i) q) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun p ↦ WithLp.toLp 2 (f p)) q v = WithLp.toLp 2 (fun i ↦ f' i v) := by
  rw [show (fun p ↦ WithLp.toLp 2 (f p)) = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ f from rfl,
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp q (hasFDerivAt_pi.mpr hf)).fderiv]
  ext i
  rfl

private theorem contDiff_toLp {d : ℕ} {f : EuclideanSpace ℝ (Fin 2) → Fin d → ℝ}
    (hf : ∀ i, ContDiff ℝ ω (fun p ↦ f p i)) : ContDiff ℝ ω (fun p ↦ WithLp.toLp 2 (f p)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

private theorem fderiv_toLp2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f₀' f₁' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {q v : EuclideanSpace ℝ (Fin 2)}
    (h₀ : HasFDerivAt f₀ f₀' q) (h₁ : HasFDerivAt f₁ f₁' q) :
    fderiv ℝ (fun p ↦ WithLp.toLp 2 ![f₀ p, f₁ p]) q v = WithLp.toLp 2 ![f₀' v, f₁' v] :=
  (fderiv_toLp (q := q) (f := fun p ↦ ![f₀ p, f₁ p]) (f' := ![f₀', f₁'])
    (fun i ↦ by fin_cases i <;> simpa) v).trans (by ext i; fin_cases i <;> rfl)

private theorem fderiv_toLp3 {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f₀' f₁' f₂' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {q v : EuclideanSpace ℝ (Fin 2)}
    (h₀ : HasFDerivAt f₀ f₀' q) (h₁ : HasFDerivAt f₁ f₁' q) (h₂ : HasFDerivAt f₂ f₂' q) :
    fderiv ℝ (fun p ↦ WithLp.toLp 2 ![f₀ p, f₁ p, f₂ p]) q v =
      WithLp.toLp 2 ![f₀' v, f₁' v, f₂' v] :=
  (fderiv_toLp (q := q) (f := fun p ↦ ![f₀ p, f₁ p, f₂ p]) (f' := ![f₀', f₁', f₂'])
    (fun i ↦ by fin_cases i <;> simpa) v).trans (by ext i; fin_cases i <;> rfl)

private theorem mfderiv_comp_subtype_val_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens E} {g : E → F} (p : U)
    (hg : DifferentiableAt ℝ g p.1) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (g ∘ Subtype.val) p
      ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm u) = fderiv ℝ g p.1 u := by
  rw [mfderiv_comp p hg.mdifferentiableAt (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    mfderiv_eq_fderiv]
  rfl

/-- The open polar-coordinate chart domain $(0, \infty) \times (0, \pi / 2) \subset \mathbb{R}^2$
parameterizing the open first quadrant. -/
def polarDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi / 2}
  is_open' := (isOpen_gt2 0 0).inter ((isOpen_gt2 1 0).inter (isOpen_lt2 1 (Real.pi / 2)))

/-- Unfolding formula for `polarDomain`. -/
theorem polarDomain_def :
    (polarDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | 0 < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi / 2} := by
  rfl

@[simp]
theorem mem_polarDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ polarDomain ↔ 0 < p 0 ∧ 0 < p 1 ∧ p 1 < Real.pi / 2 := by
  rfl

/-- Polar-to-Cartesian coordinate map $(r, \theta) \mapsto (r \cos \theta, r \sin \theta)$ on
$\mathbb{R}^2$. -/
def polarCoords (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]

/-- Unfolding formula for `polarCoords`. -/
theorem polarCoords_def (p : EuclideanSpace ℝ (Fin 2)) :
    polarCoords p = WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)] := by
  rfl

@[simp]
theorem polarCoords_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    polarCoords p 0 = p 0 * Real.cos (p 1) := by
  rfl

@[simp]
theorem polarCoords_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    polarCoords p 1 = p 0 * Real.sin (p 1) := by
  rfl

/-- Polar-to-Cartesian map from `polarDomain` into the first quadrant of $\mathbb{R}^2$. -/
def polarMap (p : polarDomain) : EuclideanSpace ℝ (Fin 2) :=
  polarCoords p.1

/-- Unfolding formula for `polarMap`. -/
theorem polarMap_def (p : polarDomain) : polarMap p = polarCoords p.1 := by
  rfl

@[simp]
theorem polarMap_apply (p : polarDomain) : polarMap p = polarCoords p.1 := by
  rfl

/-- Every point of `polarDomain` maps under `polarMap` into the open first quadrant
$(0, \infty) \times (0, \infty)$. -/
theorem polarMap_mem_firstQuadrant (p : polarDomain) :
    0 < polarMap p 0 ∧ 0 < polarMap p 1 :=
  ⟨mul_pos p.2.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [p.2.2.1, Real.pi_pos], p.2.2.2⟩),
   mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 (by linarith [p.2.2.2, Real.pi_pos]))⟩

private theorem contDiff_polarCoords : ContDiff ℝ ω polarCoords :=
  contDiff_toLp (f := fun p ↦ ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]) fun
    | 0 => (coordProj 2 0).contDiff.mul (Real.contDiff_cos.comp (coordProj 2 1).contDiff)
    | 1 => (coordProj 2 0).contDiff.mul (Real.contDiff_sin.comp (coordProj 2 1).contDiff)

/-- Smoothness of `polarMap` on `polarDomain`. -/
theorem contMDiff_polarMap :
    ContMDiff (eucModel 2) (eucModel 2) ((∞ : ℕ∞ω) + 1) polarMap :=
  (contDiff_polarCoords.contMDiff.of_le le_top).comp contMDiff_subtype_val

/-- Pulling back `canonicalEuclideanSingularMetric 2` along `polarMap` yields the polar metric
$dr^2 + r^2 d\theta^2$, i.e. $1 \cdot v_0 w_0 + r^2 \cdot v_1 w_1$ with coordinate matrix
$\mathrm{diag}(1, r^2)$. -/
theorem polarMap_pullback_form (p : polarDomain) (v w : EuclideanSpace ℝ (Fin 2)) :
    ((canonicalEuclideanSingularMetric 2).pullback polarMap contMDiff_polarMap).form p
      ((tangentSpaceCastModel (eucModel 2) p).symm v)
      ((tangentSpaceCastModel (eucModel 2) p).symm w) =
      1 * (v 0 * w 0) + (p.1 0) ^ 2 * (v 1 * w 1) := by
  have hdf : ∀ u : EuclideanSpace ℝ (Fin 2), NormedSpace.fromTangentSpace _
      (mfderiv (eucModel 2) (eucModel 2) polarMap p
        ((tangentSpaceCastModel (eucModel 2) p).symm u)) =
      WithLp.toLp 2 ![u 0 * Real.cos (p.1 1) - p.1 0 * Real.sin (p.1 1) * u 1,
        u 0 * Real.sin (p.1 1) + p.1 0 * Real.cos (p.1 1) * u 1] := fun u ↦ by
    rw [show polarMap = polarCoords ∘ Subtype.val from funext polarMap_def,
      mfderiv_comp_subtype_val_opens p (contDiff_polarCoords.differentiable (by simp) p.1) u]
    have hfd := fderiv_toLp2 (v := u) ((coordProj 2 0).hasFDerivAt.mul
        ((Real.hasDerivAt_cos (p.1 1)).comp_hasFDerivAt p.1 (coordProj 2 1).hasFDerivAt))
      ((coordProj 2 0).hasFDerivAt.mul
        ((Real.hasDerivAt_sin (p.1 1)).comp_hasFDerivAt p.1 (coordProj 2 1).hasFDerivAt))
    refine hfd.trans ?_
    ext i
    fin_cases i <;> simp <;> ring
  rw [Manifold.SingularRiemannianMetric.pullback_form, canonicalEuclideanSingularMetric_form,
    hdf v, hdf w]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  linear_combination (v 0 * w 0 + (p.1 0) ^ 2 * (v 1 * w 1)) * Real.cos_sq_add_sin_sq (p.1 1)

/-- On `polarDomain`, where $r = p_0 > 0$, the polar-coordinate pullback metric is positive
definite. -/
theorem isPosDef_polarMap_pullback :
    ((canonicalEuclideanSingularMetric 2).pullback polarMap contMDiff_polarMap).IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff]
  intro p vt hvt
  let v : EuclideanSpace ℝ (Fin 2) := tangentSpaceCastModel (eucModel 2) p vt
  have hv_ne : v ≠ 0 := (map_ne_zero_iff _ (tangentSpaceCastModel (eucModel 2) p).injective).mpr hvt
  have hvt_eq : vt = (tangentSpaceCastModel (eucModel 2) p).symm v :=
    ((tangentSpaceCastModel (eucModel 2) p).symm_apply_apply vt).symm
  rw [hvt_eq, polarMap_pullback_form]
  have hr : 0 < (p.1 0) ^ 2 := sq_pos_of_pos p.2.1
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    have hpos : 0 < (p.1 0) ^ 2 * (v 1 * v 1) := mul_pos hr (mul_self_pos.mpr hv1)
    nlinarith [mul_self_nonneg (v 0)]
  · have hpos : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
    nlinarith [mul_nonneg hr.le (mul_self_nonneg (v 1))]

/-! ### Spherical-Coordinate Pullback Metric and Coordinate-Order Discrepancy -/

/-- The open spherical-coordinate domain $(0, 2\pi) \times (0, \pi) \subset \mathbb{R}^2$ for
coordinates ordered as $(\phi, \theta)$. -/
def sphericalDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 < p 0 ∧ p 0 < 2 * Real.pi ∧ 0 < p 1 ∧ p 1 < Real.pi}
  is_open' :=
    (isOpen_gt2 0 0).inter
      ((isOpen_lt2 0 (2 * Real.pi)).inter ((isOpen_gt2 1 0).inter (isOpen_lt2 1 Real.pi)))

/-- Unfolding formula for `sphericalDomain`. -/
theorem sphericalDomain_def :
    (sphericalDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | 0 < p 0 ∧ p 0 < 2 * Real.pi ∧ 0 < p 1 ∧ p 1 < Real.pi} := by
  rfl

@[simp]
theorem mem_sphericalDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sphericalDomain ↔ 0 < p 0 ∧ p 0 < 2 * Real.pi ∧ 0 < p 1 ∧ p 1 < Real.pi := by
  rfl

/-- Spherical parameterization
$(\phi, \theta) \mapsto (\sin\theta \cos\phi, \sin\theta \sin\phi, \cos\theta)$ from $\mathbb{R}^2$
into $\mathbb{R}^3$. -/
def sphericalCoords (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (p 1) * Real.cos (p 0), Real.sin (p 1) * Real.sin (p 0), Real.cos (p 1)]

/-- Unfolding formula for `sphericalCoords`. -/
theorem sphericalCoords_def (p : EuclideanSpace ℝ (Fin 2)) :
    sphericalCoords p = WithLp.toLp 2
      ![Real.sin (p 1) * Real.cos (p 0), Real.sin (p 1) * Real.sin (p 0), Real.cos (p 1)] := by
  rfl

@[simp]
theorem sphericalCoords_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    sphericalCoords p 0 = Real.sin (p 1) * Real.cos (p 0) := by
  rfl

@[simp]
theorem sphericalCoords_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    sphericalCoords p 1 = Real.sin (p 1) * Real.sin (p 0) := by
  rfl

@[simp]
theorem sphericalCoords_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    sphericalCoords p 2 = Real.cos (p 1) := by
  rfl

/-- Spherical immersion of $(0, 2\pi) \times (0, \pi)$ into $\mathbb{R}^3$. -/
def sphericalImmersion (p : sphericalDomain) : EuclideanSpace ℝ (Fin 3) :=
  sphericalCoords p.1

/-- Unfolding formula for `sphericalImmersion`. -/
theorem sphericalImmersion_def (p : sphericalDomain) :
    sphericalImmersion p = sphericalCoords p.1 := by
  rfl

@[simp]
theorem sphericalImmersion_apply (p : sphericalDomain) :
    sphericalImmersion p = sphericalCoords p.1 := by
  rfl

/-- Every point in the image of `sphericalCoords` has unit Euclidean norm. -/
@[simp]
theorem norm_sphericalCoords (q : EuclideanSpace ℝ (Fin 2)) :
    ‖sphericalCoords q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h1 : ‖sphericalCoords q 0‖ ^ 2 + ‖sphericalCoords q 1‖ ^ 2 + ‖sphericalCoords q 2‖ ^ 2 =
      1 := by
    simp only [Real.norm_eq_abs, sq_abs, sphericalCoords_apply_zero, sphericalCoords_apply_one,
      sphericalCoords_apply_two]
    linear_combination Real.sin (q 1) ^ 2 * Real.cos_sq_add_sin_sq (q 0) +
      Real.cos_sq_add_sin_sq (q 1)
  rw [h1, Real.sqrt_one]

/-- The spherical immersion maps `sphericalDomain` into the unit sphere $S^2 \subset \mathbb{R}^3$:
$\|\iota(\phi, \theta)\| = 1$. -/
theorem norm_sphericalImmersion (p : sphericalDomain) :
    ‖sphericalImmersion p‖ = 1 :=
  norm_sphericalCoords p.1

/-- Every point of `sphericalDomain` maps into `Metric.sphere 0 1` in $\mathbb{R}^3$. -/
theorem sphericalImmersion_mem_sphere (p : sphericalDomain) :
    sphericalImmersion p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_sphericalImmersion p

private theorem contDiff_sphericalCoords : ContDiff ℝ ω sphericalCoords :=
  contDiff_toLp (f := fun p ↦
    ![Real.sin (p 1) * Real.cos (p 0), Real.sin (p 1) * Real.sin (p 0), Real.cos (p 1)]) fun
    | 0 => (Real.contDiff_sin.comp (coordProj 2 1).contDiff).mul
        (Real.contDiff_cos.comp (coordProj 2 0).contDiff)
    | 1 => (Real.contDiff_sin.comp (coordProj 2 1).contDiff).mul
        (Real.contDiff_sin.comp (coordProj 2 0).contDiff)
    | 2 => Real.contDiff_cos.comp (coordProj 2 1).contDiff

/-- Smoothness of `sphericalImmersion` on `sphericalDomain`. -/
theorem contMDiff_sphericalImmersion :
    ContMDiff (eucModel 2) (eucModel 3) ((∞ : ℕ∞ω) + 1) sphericalImmersion :=
  (contDiff_sphericalCoords.contMDiff.of_le le_top).comp contMDiff_subtype_val

private theorem inner_fderiv_sphericalCoords (q v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (fderiv ℝ sphericalCoords q v) (fderiv ℝ sphericalCoords q w) =
      Real.sin (q 1) ^ 2 * (v 0 * w 0) + 1 * (v 1 * w 1) := by
  have hdf : ∀ u : EuclideanSpace ℝ (Fin 2), fderiv ℝ sphericalCoords q u =
      WithLp.toLp 2
        ![Real.cos (q 1) * Real.cos (q 0) * u 1 - Real.sin (q 1) * Real.sin (q 0) * u 0,
          Real.cos (q 1) * Real.sin (q 0) * u 1 + Real.sin (q 1) * Real.cos (q 0) * u 0,
          -Real.sin (q 1) * u 1] := fun u ↦ by
    have hs1 := (Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q (coordProj 2 1).hasFDerivAt
    have hfd := fderiv_toLp3 (v := u)
      (hs1.mul ((Real.hasDerivAt_cos (q 0)).comp_hasFDerivAt q (coordProj 2 0).hasFDerivAt))
      (hs1.mul ((Real.hasDerivAt_sin (q 0)).comp_hasFDerivAt q (coordProj 2 0).hasFDerivAt))
      ((Real.hasDerivAt_cos (q 1)).comp_hasFDerivAt q (coordProj 2 1).hasFDerivAt)
    refine hfd.trans ?_
    ext i
    fin_cases i <;> simp <;> ring
  rw [hdf v, hdf w]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (Real.sin (q 1) ^ 2 * (v 0 * w 0) + Real.cos (q 1) ^ 2 * (v 1 * w 1)) *
    Real.cos_sq_add_sin_sq (q 0) + (v 1 * w 1) * Real.cos_sq_add_sin_sq (q 1)

/-- Pulling back `canonicalEuclideanSingularMetric 3` along `sphericalImmersion` in $(\phi, \theta)$
coordinates yields $\sin^2(\theta) v_0 w_0 + 1 \cdot v_1 w_1$, corresponding to the diagonal
matrix $\mathrm{diag}(\sin^2\theta, 1)$. -/
theorem sphericalImmersion_pullback_form (p : sphericalDomain)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersion
      contMDiff_sphericalImmersion).form p
      ((tangentSpaceCastModel (eucModel 2) p).symm v)
      ((tangentSpaceCastModel (eucModel 2) p).symm w) =
      Real.sin (p.1 1) ^ 2 * (v 0 * w 0) + 1 * (v 1 * w 1) := by
  rw [Manifold.SingularRiemannianMetric.pullback_form, canonicalEuclideanSingularMetric_form,
    show sphericalImmersion = sphericalCoords ∘ Subtype.val from funext sphericalImmersion_def,
    mfderiv_comp_subtype_val_opens p (contDiff_sphericalCoords.differentiable (by simp) p.1) v,
    mfderiv_comp_subtype_val_opens p (contDiff_sphericalCoords.differentiable (by simp) p.1) w]
  exact inner_fderiv_sphericalCoords p.1 v w

/-- On `sphericalDomain`, where $\theta \in (0, \pi)$ satisfies $\sin\theta > 0$, the pulled-back
metric of `sphericalImmersion` is positive definite. -/
theorem isPosDef_sphericalImmersion_pullback :
    ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersion
      contMDiff_sphericalImmersion).IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff]
  intro p vt hvt
  let v : EuclideanSpace ℝ (Fin 2) := tangentSpaceCastModel (eucModel 2) p vt
  have hv_ne : v ≠ 0 := (map_ne_zero_iff _ (tangentSpaceCastModel (eucModel 2) p).injective).mpr hvt
  have hvt_eq : vt = (tangentSpaceCastModel (eucModel 2) p).symm v :=
    ((tangentSpaceCastModel (eucModel 2) p).symm_apply_apply vt).symm
  rw [hvt_eq, sphericalImmersion_pullback_form]
  have hsin : 0 < Real.sin (p.1 1) ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi p.2.2.2.1 p.2.2.2.2)
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    have hpos : 0 < v 1 * v 1 := mul_self_pos.mpr hv1
    nlinarith [mul_nonneg hsin.le (mul_self_nonneg (v 0))]
  · have hpos : 0 < Real.sin (p.1 1) ^ 2 * (v 0 * v 0) := mul_pos hsin (mul_self_pos.mpr hv0)
    nlinarith [mul_self_nonneg (v 1)]

/-- Concrete evaluation at $(\pi, \pi / 4) \in (0, 2\pi) \times (0, \pi)$ along $e_0 = (1, 0)$
showing the $(0, 0)$-entry of the pulled-back metric in $(\phi, \theta)$ order equals $1 / 2$ and
therefore differs from the swapped diagonal formula $\mathrm{diag}(1, \sin^2\theta)$. -/
theorem sphericalImmersion_diag_swapped_ne :
    let p : sphericalDomain := ⟨WithLp.toLp 2 ![Real.pi, Real.pi / 4], by
      have hpi := Real.pi_pos
      change 0 < Real.pi ∧ Real.pi < 2 * Real.pi ∧ 0 < Real.pi / 4 ∧ Real.pi / 4 < Real.pi
      exact ⟨hpi, by linarith, by linarith, by linarith⟩⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersion
        contMDiff_sphericalImmersion).form p
        ((tangentSpaceCastModel (eucModel 2) p).symm e₀)
        ((tangentSpaceCastModel (eucModel 2) p).symm e₀) = 1 / 2 ∧
      ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersion
        contMDiff_sphericalImmersion).form p
        ((tangentSpaceCastModel (eucModel 2) p).symm e₀)
        ((tangentSpaceCastModel (eucModel 2) p).symm e₀) ≠
        1 * (e₀ 0 * e₀ 0) + Real.sin (p.1 1) ^ 2 * (e₀ 1 * e₀ 1) := by
  intro p e₀
  have hval : ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersion
      contMDiff_sphericalImmersion).form p
      ((tangentSpaceCastModel (eucModel 2) p).symm e₀)
      ((tangentSpaceCastModel (eucModel 2) p).symm e₀) = 1 / 2 := by
    rw [sphericalImmersion_pullback_form, show p.1 1 = Real.pi / 4 by simp [p],
      show e₀ 0 = 1 by simp [e₀], show e₀ 1 = 0 by simp [e₀], Real.sin_pi_div_four]
    norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hval, ?_⟩
  rw [hval, show e₀ 0 = 1 by simp [e₀], show e₀ 1 = 0 by simp [e₀]]
  norm_num

/-- The open domain $(0, \pi) \times (0, 2\pi) \subset \mathbb{R}^2$ for spherical coordinates
ordered polar-first as $(\theta, \phi)$. -/
def sphericalDomainPolarFirst : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 < p 0 ∧ p 0 < Real.pi ∧ 0 < p 1 ∧ p 1 < 2 * Real.pi}
  is_open' :=
    (isOpen_gt2 0 0).inter
      ((isOpen_lt2 0 Real.pi).inter ((isOpen_gt2 1 0).inter (isOpen_lt2 1 (2 * Real.pi))))

/-- Unfolding formula for `sphericalDomainPolarFirst`. -/
theorem sphericalDomainPolarFirst_def :
    (sphericalDomainPolarFirst : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | 0 < p 0 ∧ p 0 < Real.pi ∧ 0 < p 1 ∧ p 1 < 2 * Real.pi} := by
  rfl

@[simp]
theorem mem_sphericalDomainPolarFirst_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sphericalDomainPolarFirst ↔ 0 < p 0 ∧ p 0 < Real.pi ∧ 0 < p 1 ∧ p 1 < 2 * Real.pi := by
  rfl

/-- Continuous linear coordinate swap $(\theta, \phi) \mapsto (\phi, \theta)$ on $\mathbb{R}^2$. -/
def swapFin2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Unfolding formula for `swapFin2CLM`. -/
theorem swapFin2CLM_def :
    swapFin2CLM =
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rfl

@[simp]
theorem swapFin2CLM_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    swapFin2CLM p 0 = p 1 := by
  simp [swapFin2CLM_def]

@[simp]
theorem swapFin2CLM_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    swapFin2CLM p 1 = p 0 := by
  simp [swapFin2CLM_def]

/-- Polar-first spherical immersion
$(\theta, \phi) \mapsto (\sin\theta \cos\phi, \sin\theta \sin\phi, \cos\theta)$ on
$(0, \pi) \times (0, 2\pi)$. -/
def sphericalImmersionPolarFirst (p : sphericalDomainPolarFirst) : EuclideanSpace ℝ (Fin 3) :=
  sphericalCoords (swapFin2CLM p.1)

/-- Unfolding formula for `sphericalImmersionPolarFirst`. -/
theorem sphericalImmersionPolarFirst_def (p : sphericalDomainPolarFirst) :
    sphericalImmersionPolarFirst p = sphericalCoords (swapFin2CLM p.1) := by
  rfl

@[simp]
theorem sphericalImmersionPolarFirst_apply (p : sphericalDomainPolarFirst) :
    sphericalImmersionPolarFirst p = sphericalCoords (swapFin2CLM p.1) := by
  rfl

/-- Smoothness of `sphericalImmersionPolarFirst`. -/
theorem contMDiff_sphericalImmersionPolarFirst :
    ContMDiff (eucModel 2) (eucModel 3) ((∞ : ℕ∞ω) + 1) sphericalImmersionPolarFirst :=
  ((contDiff_sphericalCoords.comp swapFin2CLM.contDiff).contMDiff.of_le le_top).comp
    contMDiff_subtype_val

/-- In polar-first coordinate order $(\theta, \phi) \in (0, \pi) \times (0, 2\pi)$, pulling back
`canonicalEuclideanSingularMetric 3` yields $1 \cdot v_0 w_0 + \sin^2(\theta) v_1 w_1$, matching
the diagonal matrix $\mathrm{diag}(1, \sin^2\theta)$. -/
theorem sphericalImmersionPolarFirst_pullback_form (p : sphericalDomainPolarFirst)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    ((canonicalEuclideanSingularMetric 3).pullback sphericalImmersionPolarFirst
      contMDiff_sphericalImmersionPolarFirst).form p
      ((tangentSpaceCastModel (eucModel 2) p).symm v)
      ((tangentSpaceCastModel (eucModel 2) p).symm w) =
      1 * (v 0 * w 0) + Real.sin (p.1 0) ^ 2 * (v 1 * w 1) := by
  have hdf : ∀ u : EuclideanSpace ℝ (Fin 2), NormedSpace.fromTangentSpace _
      (mfderiv (eucModel 2) (eucModel 3) sphericalImmersionPolarFirst p
        ((tangentSpaceCastModel (eucModel 2) p).symm u)) =
      fderiv ℝ sphericalCoords (swapFin2CLM p.1) (swapFin2CLM u) := fun u ↦ by
    rw [show sphericalImmersionPolarFirst = (sphericalCoords ∘ swapFin2CLM) ∘ Subtype.val from
          funext sphericalImmersionPolarFirst_def,
      mfderiv_comp_subtype_val_opens p
        ((contDiff_sphericalCoords.comp swapFin2CLM.contDiff).differentiable (by simp) p.1) u,
      (by simpa [Function.comp_def] using ((contDiff_sphericalCoords.differentiable (by simp)
        (swapFin2CLM p.1)).hasFDerivAt.comp p.1 swapFin2CLM.hasFDerivAt).fderiv :
        fderiv ℝ (sphericalCoords ∘ swapFin2CLM) p.1 = _)]
    rfl
  rw [Manifold.SingularRiemannianMetric.pullback_form, canonicalEuclideanSingularMetric_form,
    hdf v, hdf w]
  simpa [add_comm] using
    inner_fderiv_sphericalCoords (swapFin2CLM p.1) (swapFin2CLM v) (swapFin2CLM w)

/-- The open unit square $S = (0, 1) \times (0, 1) \subset \mathbb{R}^2$. -/
def unitSquareDomain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
  is_open' :=
    (isOpen_gt2 0 0).inter ((isOpen_lt2 0 1).inter ((isOpen_gt2 1 0).inter (isOpen_lt2 1 1)))

/-- Unfolding formula for `unitSquareDomain`. -/
theorem unitSquareDomain_def :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1} := by
  rfl

@[simp]
theorem mem_unitSquareDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitSquareDomain ↔ 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 := by
  rfl

/-- Restriction of the polar-first spherical immersion to `unitSquareDomain`. -/
def unitSquareSphericalImmersion (p : unitSquareDomain) : EuclideanSpace ℝ (Fin 3) :=
  sphericalCoords (swapFin2CLM p.1)

/-- Unfolding formula for `unitSquareSphericalImmersion`. -/
theorem unitSquareSphericalImmersion_def (p : unitSquareDomain) :
    unitSquareSphericalImmersion p = sphericalCoords (swapFin2CLM p.1) := by
  rfl

/-- Smoothness of `unitSquareSphericalImmersion`. -/
theorem contMDiff_unitSquareSphericalImmersion :
    ContMDiff (eucModel 2) (eucModel 3) ((∞ : ℕ∞ω) + 1) unitSquareSphericalImmersion :=
  ((contDiff_sphericalCoords.comp swapFin2CLM.contDiff).contMDiff.of_le le_top).comp
    contMDiff_subtype_val

/-- On the open unit square $S = (0, 1) \times (0, 1)$, the flat Euclidean metric and the induced
round spherical metric are distinct Riemannian metrics. -/
theorem unitSquare_euclidean_ne_spherical :
    Manifold.SingularRiemannianMetric.ofRiemannianMetric (opensEuclideanMetric unitSquareDomain) ≠
      (canonicalEuclideanSingularMetric 3).pullback unitSquareSphericalImmersion
        contMDiff_unitSquareSphericalImmersion := by
  intro heq
  let p : unitSquareDomain := ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by
    change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    norm_num⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let vt : TangentSpace (eucModel 2) p := (tangentSpaceCastModel (eucModel 2) p).symm e₁
  have hval := congrArg (fun g ↦ g.form p vt vt) heq
  have hlhs : (Manifold.SingularRiemannianMetric.ofRiemannianMetric
      (opensEuclideanMetric unitSquareDomain)).form p vt vt = 1 := by
    rw [Manifold.SingularRiemannianMetric.ofRiemannianMetric_form, opensEuclideanMetric_inner,
      euclideanRiemannianMetric_inner]
    have hmf : mfderiv (eucModel 2) (eucModel 2) Subtype.val p vt = e₁ := by
      simpa [vt] using mfderiv_comp_subtype_val_opens (g := id) p differentiableAt_id e₁
    rw [hmf]
    change inner ℝ e₁ e₁ = 1
    simp [e₁]
  have hrhs : ((canonicalEuclideanSingularMetric 3).pullback unitSquareSphericalImmersion
      contMDiff_unitSquareSphericalImmersion).form p vt vt = Real.sin (1 / 2) ^ 2 := by
    have hdf : NormedSpace.fromTangentSpace _
        (mfderiv (eucModel 2) (eucModel 3) unitSquareSphericalImmersion p vt) =
        fderiv ℝ sphericalCoords (swapFin2CLM p.1) (swapFin2CLM e₁) := by
      rw [show unitSquareSphericalImmersion = (sphericalCoords ∘ swapFin2CLM) ∘ Subtype.val from
            funext unitSquareSphericalImmersion_def,
        mfderiv_comp_subtype_val_opens p
          ((contDiff_sphericalCoords.comp swapFin2CLM.contDiff).differentiable (by simp) p.1) e₁,
        (by simpa [Function.comp_def] using ((contDiff_sphericalCoords.differentiable (by simp)
          (swapFin2CLM p.1)).hasFDerivAt.comp p.1 swapFin2CLM.hasFDerivAt).fderiv :
          fderiv ℝ (sphericalCoords ∘ swapFin2CLM) p.1 = _)]
      rfl
    rw [Manifold.SingularRiemannianMetric.pullback_form, canonicalEuclideanSingularMetric_form,
      hdf, inner_fderiv_sphericalCoords]
    simp [p, e₁]
  rw [hlhs, hrhs] at hval
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlt1 : Real.sin (1 / 2) < 1 :=
    calc Real.sin (1 / 2)
        < Real.sin (Real.pi / 2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
      _ = 1 := Real.sin_pi_div_two
  have hpos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  nlinarith

/-! ### Degenerate Rank-2 Linear Pullback Metric on $\mathbb{R}^3$ -/

/-- The $2 \times 3$ matrix $A = \begin{pmatrix} 1 & 2 & 2 \\ 3 & 1 & 5 \end{pmatrix}$ defining
the linear submersion $\mathbb{R}^3 \to \mathbb{R}^2$. -/
def linearPullbackMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 2], ![3, 1, 5]]

/-- Unfolding formula for `linearPullbackMatrix`. -/
theorem linearPullbackMatrix_def :
    linearPullbackMatrix = Matrix.of ![![1, 2, 2], ![3, 1, 5]] := by
  rfl

/-- The continuous linear map $A : \mathbb{R}^3 \to \mathbb{R}^2$ represented by
`linearPullbackMatrix` in the standard Euclidean bases. -/
def linearPullbackMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin linearPullbackMatrix).toContinuousLinearMap

/-- Unfolding formula for `linearPullbackMap`. -/
theorem linearPullbackMap_def :
    linearPullbackMap = (Matrix.toEuclideanLin linearPullbackMatrix).toContinuousLinearMap := by
  rfl

/-- The $3 \times 3$ Gram matrix
$A^T A = \begin{pmatrix} 10 & 5 & 17 \\ 5 & 5 & 9 \\ 17 & 9 & 29 \end{pmatrix}$ of the singular
pullback metric on $\mathbb{R}^3$. -/
def linearPullbackGramMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![10, 5, 17], ![5, 5, 9], ![17, 9, 29]]

/-- Unfolding formula for `linearPullbackGramMatrix`. -/
theorem linearPullbackGramMatrix_def :
    linearPullbackGramMatrix = Matrix.of ![![10, 5, 17], ![5, 5, 9], ![17, 9, 29]] := by
  rfl

/-- Matrix identity $A^T A = G$ for `linearPullbackMatrix` and `linearPullbackGramMatrix`. -/
theorem linearPullbackMatrix_transpose_mul_self :
    linearPullbackMatrixᵀ * linearPullbackMatrix = linearPullbackGramMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linearPullbackMatrix_def, linearPullbackGramMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    norm_num

/-- The $2 \times 3$ matrix `linearPullbackMatrix` has full row rank $2$. -/
theorem linearPullbackMatrix_rank : linearPullbackMatrix.rank = 2 := by
  have hinj : Function.Injective linearPullbackMatrix.vecMul := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, linearPullbackMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext k
    fin_cases k <;> dsimp <;> linarith
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective linearPullbackMatrix).mpr hinj

/-- The $3 \times 3$ Gram matrix `linearPullbackGramMatrix` has rank $2$. -/
theorem linearPullbackGramMatrix_rank : linearPullbackGramMatrix.rank = 2 := by
  rw [← linearPullbackMatrix_transpose_mul_self, Matrix.rank_transpose_mul_self,
    linearPullbackMatrix_rank]

/-- The singular Riemannian metric $h = A^* g$ on $\mathbb{R}^3$ obtained by pulling back
`canonicalEuclideanSingularMetric 2` along `linearPullbackMap`. -/
def linearPullbackMetric :
    Manifold.SingularRiemannianMetric (eucModel 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
  (canonicalEuclideanSingularMetric 2).pullback linearPullbackMap
    (linearPullbackMap.contMDiff (n := (∞ : ℕ∞ω) + 1))

/-- Unfolding formula for `linearPullbackMetric`. -/
theorem linearPullbackMetric_def :
    linearPullbackMetric =
      (canonicalEuclideanSingularMetric 2).pullback linearPullbackMap
        (linearPullbackMap.contMDiff (n := (∞ : ℕ∞ω) + 1)) := by
  rfl

/-- The generator $(8, 1, -5)^T \in \mathbb{R}^3$ of $\ker(A) = \ker(h_x)$. -/
def linearPullbackNullVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![8, 1, -5]

/-- Unfolding formula for `linearPullbackNullVec`. -/
theorem linearPullbackNullVec_def :
    linearPullbackNullVec = WithLp.toLp 2 ![8, 1, -5] := by
  rfl

private theorem linearPullbackMap_apply (v : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMap v 0 = v 0 + 2 * v 1 + 2 * v 2 ∧
      linearPullbackMap v 1 = 3 * v 0 + v 1 + 5 * v 2 := by
  constructor <;>
    simp [linearPullbackMap_def, linearPullbackMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin,
      dotProduct, Fin.sum_univ_three, add_assoc]

private theorem mfderiv_linearPullbackMap_symm (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (eucModel 3) (eucModel 2) linearPullbackMap x
      ((NormedSpace.fromTangentSpace x).symm v) =
      (NormedSpace.fromTangentSpace (linearPullbackMap x)).symm (linearPullbackMap v) := by
  rw [mfderiv_eq_fderiv, linearPullbackMap.fderiv]
  rfl

/-- Quadratic-form representation $h_x(v, w) = v^T G w$ of `linearPullbackMetric` via
`linearPullbackGramMatrix`. -/
theorem linearPullbackMetric_form_eq_gramMatrix (x v w : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMetric.form x ((NormedSpace.fromTangentSpace x).symm v)
      ((NormedSpace.fromTangentSpace x).symm w) =
      dotProduct v.ofLp (linearPullbackGramMatrix.mulVec w.ofLp) := by
  rw [linearPullbackMetric_def, Manifold.SingularRiemannianMetric.pullback_form,
    mfderiv_linearPullbackMap_symm, mfderiv_linearPullbackMap_symm,
    canonicalEuclideanSingularMetric_form, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  obtain ⟨hv0, hv1⟩ := linearPullbackMap_apply v
  obtain ⟨hw0, hw1⟩ := linearPullbackMap_apply w
  simp only [RCLike.inner_apply, conj_trivial, hv0, hv1, hw0, hw1, dotProduct, Matrix.mulVec,
    linearPullbackGramMatrix_def, Matrix.of_apply, Fin.sum_univ_three]
  norm_num
  ring

/-- The coordinate Gram matrix `metricMatrix linearPullbackMetric x` at every point $x \in
\mathbb{R}^3$ equals `linearPullbackGramMatrix`. -/
@[simp]
theorem metricMatrix_linearPullbackMetric (x : EuclideanSpace ℝ (Fin 3)) :
    metricMatrix linearPullbackMetric x = linearPullbackGramMatrix := by
  ext i j
  rw [metricMatrix_apply, linearPullbackMetric_form_eq_gramMatrix]
  simp [dotProduct, Matrix.mulVec]

private theorem linearPullbackMap_eq_zero_iff (u : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMap u = 0 ↔ u ∈ Submodule.span ℝ {linearPullbackNullVec} := by
  rw [Submodule.mem_span_singleton]
  obtain ⟨hu0, hu1⟩ := linearPullbackMap_apply u
  refine ⟨fun h0 ↦ ⟨u 1, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0' : u 0 + 2 * u 1 + 2 * u 2 = 0 := hu0 ▸ congrFun (congrArg WithLp.ofLp h0) 0
    have h1' : 3 * u 0 + u 1 + 5 * u 2 = 0 := hu1 ▸ congrFun (congrArg WithLp.ofLp h0) 1
    ext i
    fin_cases i <;> simp [linearPullbackNullVec_def] <;> linarith
  · subst hc
    rw [map_smul, smul_eq_zero]
    right
    obtain ⟨h0, h1⟩ := linearPullbackMap_apply linearPullbackNullVec
    ext i
    fin_cases i
    · change (linearPullbackMap linearPullbackNullVec).ofLp 0 = 0
      rw [h0]
      simp [linearPullbackNullVec_def]
      norm_num
    · change (linearPullbackMap linearPullbackNullVec).ofLp 1 = 0
      rw [h1]
      simp [linearPullbackNullVec_def]
      norm_num

/-- At every point $x \in \mathbb{R}^3$, the null subspace of `linearPullbackMetric` is the
one-dimensional line spanned by $(8, 1, -5)^T$. -/
theorem linearPullbackMetric_nullSubspace_eq (x : EuclideanSpace ℝ (Fin 3)) :
    (linearPullbackMetric.nullSubspace x).map (NormedSpace.fromTangentSpace x).toLinearMap =
      Submodule.span ℝ {linearPullbackNullVec} := by
  ext u
  rw [Submodule.mem_map]
  refine ⟨?_, fun hu ↦ ⟨(NormedSpace.fromTangentSpace x).symm u, ?_,
    (NormedSpace.fromTangentSpace x).apply_symm_apply u⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rw [Manifold.SingularRiemannianMetric.mem_nullSubspace_iff, linearPullbackMetric_def,
      Manifold.SingularRiemannianMetric.pullback_form, canonicalEuclideanSingularMetric_form,
      inner_self_eq_zero (𝕜 := ℝ)] at hv
    rw [← linearPullbackMap_eq_zero_iff]
    simpa [mfderiv_eq_fderiv, linearPullbackMap.fderiv, NormedSpace.fromTangentSpace] using hv
  · rw [Manifold.SingularRiemannianMetric.mem_nullSubspace_iff, linearPullbackMetric_def,
      Manifold.SingularRiemannianMetric.pullback_form, mfderiv_linearPullbackMap_symm,
      canonicalEuclideanSingularMetric_form, ContinuousLinearEquiv.apply_symm_apply,
      inner_self_eq_zero, linearPullbackMap_eq_zero_iff]
    exact hu

/-- The degenerate rank-$2$ pullback metric `linearPullbackMetric` on $\mathbb{R}^3$ is not
positive definite. -/
theorem not_isPosDef_linearPullbackMetric : ¬ linearPullbackMetric.IsPosDef := by
  rw [Manifold.SingularRiemannianMetric.isPosDef_iff_nullSubspace_eq_bot]
  push Not
  refine ⟨0, fun hbot ↦ ?_⟩
  have hmem : linearPullbackNullVec ∈
      (linearPullbackMetric.nullSubspace 0).map
        (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).toLinearMap := by
    rw [linearPullbackMetric_nullSubspace_eq]
    exact Submodule.mem_span_singleton_self linearPullbackNullVec
  rw [hbot, Submodule.map_bot, Submodule.mem_bot] at hmem
  have h8 : linearPullbackNullVec 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (· 0) hmem
  simp [linearPullbackNullVec_def] at h8

/-- The pseudodistance induced by `linearPullbackMetric` on $\mathbb{R}^3$ equals the Euclidean
distance between the images under `linearPullbackMap` in $\mathbb{R}^2$. -/
theorem linearPullbackMetric_pseudoDist_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMetric.pseudoDist x y = dist (linearPullbackMap x) (linearPullbackMap y) := by
  refine le_antisymm ?_ ((canonicalEuclideanSingularMetric_pseudoDist 2 (linearPullbackMap x)
    (linearPullbackMap y)).symm.trans_le <|
    (canonicalEuclideanSingularMetric 2).le_pseudoDist_pullback
      linearPullbackMap (linearPullbackMap.contMDiff (n := (∞ : ℕ∞ω) + 1)) x y)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x + t • (y - x)
  have hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn (eucModel 3) 1 γ 0 1 :=
    .of_contMDiffOn zero_lt_one (((contDiff_const (n := 1)).add
      (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn)
  refine (linearPullbackMetric.pseudoDist_le_pseudoLength (x := x) (y := y) hγ
    (by dsimp only [γ]; simp) (by dsimp only [γ]; simp)).trans ?_
  rw [linearPullbackMetric_def,
    Manifold.SingularRiemannianMetric.pseudoLength_pullback _ _ _ hγ,
    Manifold.SingularRiemannianMetric.pseudoLength_def,
    setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_,
    setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have hd : HasDerivAt (linearPullbackMap ∘ γ) (linearPullbackMap y - linearPullbackMap x) t := by
    have hfn : (linearPullbackMap ∘ γ) =
        fun s ↦ linearPullbackMap x + s • (linearPullbackMap y - linearPullbackMap x) :=
      funext fun s ↦ by simp [γ, map_add, map_smul, map_sub]
    rw [hfn]
    simpa using ((hasDerivAt_id t).smul_const
      (linearPullbackMap y - linearPullbackMap x)).const_add (linearPullbackMap x)
  have hmf : NormedSpace.fromTangentSpace ((linearPullbackMap ∘ γ) t)
      (mfderiv 𝓘(ℝ) (eucModel 2) (linearPullbackMap ∘ γ) t 1) =
      linearPullbackMap y - linearPullbackMap x := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (linearPullbackMap ∘ γ) t (1 : ℝ) = _
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [Manifold.SingularRiemannianMetric.seminorm_def, canonicalEuclideanSingularMetric_form, hmf,
    ← norm_eq_sqrt_real_inner, dist_eq_norm, norm_sub_rev]

/-- Two points $x, y \in \mathbb{R}^3$ have zero `linearPullbackMetric`-pseudodistance if and only
if $x - y \in \mathrm{Span}\{(8, 1, -5)^T\}$. -/
theorem linearPullbackMetric_pseudoDist_eq_zero_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMetric.pseudoDist x y = 0 ↔
      x - y ∈ Submodule.span ℝ {linearPullbackNullVec} := by
  rw [linearPullbackMetric_pseudoDist_eq, dist_eq_zero, ← sub_eq_zero, ← map_sub,
    linearPullbackMap_eq_zero_iff]

/-- The metric-indistinguishability equivalence classes of `linearPullbackMetric` are affine lines
parallel to $\mathrm{Span}\{(8, 1, -5)^T\}$. -/
theorem linearPullbackMetric_indistinguishable_iff_exists_smul
    (x y : EuclideanSpace ℝ (Fin 3)) :
    linearPullbackMetric.indistinguishableSetoid x y ↔
      ∃ c : ℝ, y = x + c • linearPullbackNullVec := by
  rw [Manifold.SingularRiemannianMetric.indistinguishableSetoid_rel,
    linearPullbackMetric_pseudoDist_eq_zero_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨-c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨-c, ?_⟩⟩
  · rw [neg_smul, hc]
    abel
  · subst hc
    rw [neg_smul]
    abel

end Papers.arxiv_2201_09656
end
