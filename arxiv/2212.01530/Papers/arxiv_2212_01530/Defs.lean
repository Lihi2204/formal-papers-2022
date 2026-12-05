module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Core Definitions for Nonlocal Mean Curvature with Integrable Kernel

Defines the signed characteristic function `signedIndicator`, the nonlocal mean curvature
functional `nonlocalCurvature`, the ball-volume and constant-kernel curvatures
`ballVolumeCurvature` and `signedBallCurvature`, the truncated jump kernel `jumpKernel`, the
three radial integrable kernel classes (`IsGlobalDecreasingKernel`,
`IsCompactSmoothDecreasingKernel`, `IsCompactJumpDecreasingKernel`), and separated ball unions
(`IsSeparatedBallUnion`, `IsEqualRadiusSeparatedBallUnion`), together with reflection
symmetries, integrability, and constant curvature of Euclidean balls.

## Main declarations

- `signedIndicator`, `nonlocalCurvature`, `ballVolumeCurvature`, `signedBallCurvature`, `jumpKernel`
- `reflectLinearEquiv`, `measurePreserving_reflectHyperplane`
- `nonlocalCurvature_reflectHyperplane`, `nonlocalCurvature_sub_reflect`,
  `nonlocalCurvature_ball_const`
- `IsGlobalDecreasingKernel`, `IsCompactSmoothDecreasingKernel`, `IsCompactJumpDecreasingKernel`
- `integrable_radial_of_bounds`, `IsGlobalDecreasingKernel.integrable`,
  `IsCompactSmoothDecreasingKernel.integrable`, `IsCompactJumpDecreasingKernel.integrable`
- `IsSeparatedBallUnion`, `IsEqualRadiusSeparatedBallUnion`

## Source correspondence

Corresponds to Section 1 (`eq:exam_kernel`, `curvat`, `eq:prescribed_curv`, `eq:J estimate`,
`eq:J estimate_2`) and the reflection curvature identities in Section 2 (`eq: interior`) and
Section 5 (`eq:interior constant kernel`) of `arXiv:2212.01530`.

## Sign convention

In `arXiv:2212.01530`, equation (1.3) (`curvat`, line 186) writes $\chi_\Omega - \chi_{\Omega^c}$
whereas the abstract (line 144), equations (1.1) and (1.4) (`eq:nlc_caffa`, `eq:prescribed_curv`),
the proof of Theorem 1.1 (line 343), and Section 5 (line 731) use $\chi_{\Omega^c} - \chi_\Omega$.
We adopt $\tau_\Omega = \chi_{\Omega^c} - \chi_\Omega$ consistently throughout. See
`README.md#formalization-notes` for all formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Signed indicator, nonlocal mean curvature, and reflections -/

section CurvatureDefs

variable {n : ℕ}

/-- The signed characteristic function $\tau_\Omega(y) = \chi_{\Omega^c}(y) - \chi_\Omega(y)$
taking value `-1` on `Ω` and `1` on `Ωᶜ`. -/
def signedIndicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  by classical exact if y ∈ Ω then -1 else 1

theorem signedIndicator_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    signedIndicator Ω = fun y ↦ by classical exact if y ∈ Ω then -1 else 1 := by
  ext y; unfold signedIndicator; rfl

@[simp] theorem signedIndicator_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) : signedIndicator Ω y = -1 := by
  classical simp [signedIndicator, hy]

@[simp] theorem signedIndicator_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ Ω) : signedIndicator Ω y = 1 := by
  classical simp [signedIndicator, hy]

theorem signedIndicator_eq_one_sub_two_indicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    signedIndicator Ω y = 1 - 2 * Ω.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hy : y ∈ Ω
  · simp [hy]; norm_num
  · simp [hy]

theorem norm_signedIndicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ‖signedIndicator Ω y‖ = 1 := by
  by_cases hy : y ∈ Ω <;> simp [hy]

theorem abs_signedIndicator (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : |signedIndicator Ω y| = 1 := by
  by_cases hy : y ∈ Ω <;> simp [hy]

theorem measurable_signedIndicator {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) : Measurable (signedIndicator Ω) := by
  have heq : signedIndicator Ω = fun y ↦ 1 - 2 * Ω.indicator (fun _ ↦ (1 : ℝ)) y :=
    funext (signedIndicator_eq_one_sub_two_indicator Ω)
  rw [heq]
  exact measurable_const.sub (measurable_const.mul (measurable_const.indicator hΩ))

/-- The nonlocal mean curvature $H^J_\Omega(x) = \int_{\mathbb{R}^n} J(x - y)\tau_\Omega(y)\,dy$
of a set `Ω ⊆ ℝⁿ` at `x ∈ ℝⁿ` with respect to an integrable kernel `J`. -/
def nonlocalCurvature (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, J (x - y) * signedIndicator Ω y

theorem nonlocalCurvature_def (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalCurvature J Ω x = ∫ y, J (x - y) * signedIndicator Ω y := by
  rw [nonlocalCurvature]

/-- The constant-kernel indicator ball-volume functional
$H^c_\Omega(x) = \int_{\mathbb{R}^n} \chi_\Omega(y) \chi_{B_r(x)}(y)\,dy = |\Omega \cap B_r(x)|$. -/
def ballVolumeCurvature (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, Ω.indicator (fun _ ↦ (1 : ℝ)) y * (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y

theorem ballVolumeCurvature_def (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballVolumeCurvature r Ω x =
      ∫ y, Ω.indicator (fun _ ↦ (1 : ℝ)) y * (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y := by
  rw [ballVolumeCurvature]

/-- The signed nonlocal mean curvature for the constant kernel $J = \chi_{B_r}$. -/
def signedBallCurvature (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  nonlocalCurvature ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ 1)) Ω x

theorem signedBallCurvature_def (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    signedBallCurvature r Ω x =
      nonlocalCurvature
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ 1)) Ω x := by
  rw [signedBallCurvature]

/-- The truncated radial jump kernel $J(z) = \phi(|z|) \chi_{B_r}(z)$. -/
def jumpKernel (r : ℝ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun w ↦ φ ‖w‖) z

theorem jumpKernel_def (r : ℝ) (φ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    jumpKernel r φ z =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun w ↦ φ ‖w‖) z := by
  rw [jumpKernel]

@[simp] theorem jumpKernel_of_lt {r : ℝ} {φ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ < r) : jumpKernel r φ z = φ ‖z‖ := by
  simp [jumpKernel, Metric.mem_ball, dist_zero_right, hz]

@[simp] theorem jumpKernel_of_ge {r : ℝ} {φ : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : r ≤ ‖z‖) : jumpKernel r φ z = 0 := by
  have hnot : z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    simp [Metric.mem_ball, dist_zero_right, not_lt.mpr hz]
  simp [jumpKernel, hnot]

/-- Expresses `ballVolumeCurvature r Ω x` as the Lebesgue measure `volume.real (Ω ∩ ball x r)`. -/
theorem ballVolumeCurvature_eq_volume_real {r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ballVolumeCurvature r Ω x = volume.real (Ω ∩ Metric.ball x r) := by
  have hprod :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
          Ω.indicator (fun _ ↦ (1 : ℝ)) y * (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y) =
        (Ω ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases h1 : y ∈ Ω <;> by_cases h2 : y ∈ Metric.ball x r <;> simp [h1, h2]
  rw [ballVolumeCurvature_def, hprod, integral_indicator (hΩ.inter measurableSet_ball),
    setIntegral_const, smul_eq_mul, mul_one]

/-- Integrability of `y ↦ J (x - y) * signedIndicator Ω y` from integrability of `J`. -/
theorem integrable_kernel_mul_signedIndicator {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : Integrable J volume) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ J (x - y) * signedIndicator Ω y) volume := by
  have hJshift : Integrable (fun y ↦ J (x - y)) volume := by
    have h1 : Integrable (fun y ↦ J (-(y - x))) volume := (hJ.comp_neg).comp_sub_right x
    simpa [neg_sub] using h1
  refine hJshift.mono
    (hJshift.aestronglyMeasurable.mul (measurable_signedIndicator hΩ).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_signedIndicator, mul_one]

/-- Rewrite `nonlocalCurvature J Ω x` as `(∫ z, J z) - 2 * ∫ y in Ω, J (x - y)`. -/
theorem nonlocalCurvature_eq_integral_sub_two_mul {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : Integrable J volume) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalCurvature J Ω x = (∫ z, J z) - 2 * ∫ y in Ω, J (x - y) := by
  have hJshift : Integrable (fun y ↦ J (x - y)) volume := by
    have h1 : Integrable (fun y ↦ J (-(y - x))) volume := (hJ.comp_neg).comp_sub_right x
    simpa [neg_sub] using h1
  have h1 :
      (fun y ↦ J (x - y) * signedIndicator Ω y) =
        fun y ↦ J (x - y) - 2 * Ω.indicator (fun w ↦ J (x - w)) y := by
    ext y
    by_cases hy : y ∈ Ω
    · simp [hy]; ring
    · simp [hy]
  rw [nonlocalCurvature_def, h1, integral_sub hJshift
    ((hJshift.indicator hΩ).const_mul 2), integral_const_mul, integral_indicator hΩ]
  congr 1
  calc ∫ y, J (x - y) = ∫ y, J (-(y - x)) := by simp_rw [neg_sub]
    _ = ∫ z, J (-z) := integral_sub_right_eq_self (fun z ↦ J (-z)) x
    _ = ∫ z, J z := integral_neg_eq_self J volume

/-- Expresses `signedBallCurvature r Ω x` as
`volume.real (ball 0 r) - 2 * ballVolumeCurvature r Ω x`. -/
theorem signedBallCurvature_eq_volume_sub_two_mul {r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (x : EuclideanSpace ℝ (Fin n)) :
    signedBallCurvature r Ω x =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) -
        2 * ballVolumeCurvature r Ω x := by
  have hJ : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ (1 : ℝ)))
      volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  rw [signedBallCurvature_def, nonlocalCurvature_eq_integral_sub_two_mul hJ hΩ x,
    integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
    ballVolumeCurvature_eq_volume_real hΩ x]
  congr 2
  have hind :
      ∀ y : EuclideanSpace ℝ (Fin n),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ (1 : ℝ)) (x - y) =
          (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
    have hiff : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ↔ y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_comm, dist_eq_norm]
    by_cases hy : y ∈ Metric.ball x r
    · simp [hy, hiff.mpr hy]
    · simp [hy, mt hiff.mp hy]
  simp_rw [hind]
  rw [← integral_indicator hΩ]
  have hcomp :
      Ω.indicator ((Metric.ball x r).indicator (fun _ ↦ (1 : ℝ))) =
        (Ω ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases h1 : y ∈ Ω <;> by_cases h2 : y ∈ Metric.ball x r <;> simp [h1, h2]
  rw [hcomp, integral_indicator (hΩ.inter measurableSet_ball), setIntegral_const, smul_eq_mul,
    mul_one]

/-- Linear orthogonal reflection across the hyperplane orthogonal to a unit vector `e`, bundled
as a `LinearIsometryEquiv`. -/
def reflectLinearEquiv (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectLinear e
  map_add' := reflectLinear_add e
  map_smul' := reflectLinear_smul e
  invFun := reflectLinear e
  left_inv := reflectLinear_involutive he
  right_inv := reflectLinear_involutive he
  norm_map' := norm_reflectLinear he

@[simp] theorem reflectLinearEquiv_apply (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : reflectLinearEquiv e he v = reflectLinear e v := by
  unfold reflectLinearEquiv; rfl

@[simp] theorem reflectLinearEquiv_symm_apply (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : (reflectLinearEquiv e he).symm v = reflectLinear e v := by
  unfold reflectLinearEquiv; rfl

/-- Orthogonal reflection `reflectHyperplane e l` preserves Lebesgue measure on `ℝⁿ`. -/
theorem measurePreserving_reflectHyperplane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (l : ℝ) : MeasurePreserving (reflectHyperplane e l) volume volume := by
  have hmp_lin : MeasurePreserving (reflectLinear e) volume volume :=
    (reflectLinearEquiv e he).measurePreserving
  have hmp_add : MeasurePreserving (fun y ↦ y + (2 * l) • e) volume volume :=
    measurePreserving_add_right volume ((2 * l) • e)
  have hcomp : reflectHyperplane e l = (fun y ↦ y + (2 * l) • e) ∘ reflectLinear e := by
    ext x
    simp only [Function.comp_apply, reflectHyperplane_def, reflectLinear_def, mul_sub, sub_smul]
    abel_nf
  rw [hcomp]
  exact hmp_add.comp hmp_lin

/-- For a radial kernel `J`, nonlocal mean curvature commutes with hyperplane reflections:
$H^J_\Omega(R(x)) = H^J_{R(\Omega)}(x)$. -/
theorem nonlocalCurvature_reflectHyperplane {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJrad : ∀ x y, ‖x‖ = ‖y‖ → J x = J y) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (l : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalCurvature J Ω (reflectHyperplane e l x) =
      nonlocalCurvature J (reflectHyperplane e l '' Ω) x := by
  have hmp := measurePreserving_reflectHyperplane he l
  have hinv := reflectHyperplane_involutive he l
  let hEquiv := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = reflectHyperplane e l :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hmp' : MeasurePreserving hEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
    rwa [hfun]
  rw [nonlocalCurvature_def, nonlocalCurvature_def]
  rw [← hmp'.integral_comp'
    (g := fun y ↦ J (reflectHyperplane e l x - y) * signedIndicator Ω y)
    (f := hEquiv.toHomeomorph.toMeasurableEquiv)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hy_eq : hEquiv.toHomeomorph.toMeasurableEquiv y = reflectHyperplane e l y :=
    congrFun hfun y
  rw [hy_eq]
  have hnorm : ‖reflectHyperplane e l x - reflectHyperplane e l y‖ = ‖x - y‖ := by
    rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
  have hmem : reflectHyperplane e l y ∈ Ω ↔ y ∈ reflectHyperplane e l '' Ω := by
    constructor
    · intro hy; exact ⟨reflectHyperplane e l y, hy, hinv y⟩
    · rintro ⟨z, hz, hzy⟩; rw [← hzy, hinv z]; exact hz
  have hsig : signedIndicator Ω (reflectHyperplane e l y) =
      signedIndicator (reflectHyperplane e l '' Ω) y := by
    by_cases hy : y ∈ reflectHyperplane e l '' Ω
    · simp [hy, hmem.mpr hy]
    · simp [hy, mt hmem.mp hy]
  rw [hJrad _ _ hnorm, hsig]

/-- Reflection difference identity for radial integrable kernels:
$H^J_\Omega(x) - H^J_{R(\Omega)}(x) = 2 \int_{\Omega \setminus R(\Omega)}
(J(x - R(y)) - J(x - y))\,dy$. -/
theorem nonlocalCurvature_sub_reflect {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : Integrable J volume) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (l : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalCurvature J Ω x - nonlocalCurvature J (reflectHyperplane e l '' Ω) x =
      2 * ∫ y in Ω \ (reflectHyperplane e l '' Ω),
        (J (x - reflectHyperplane e l y) - J (x - y)) := by
  set R := reflectHyperplane e l
  set RΩ := R '' Ω
  have hmp := measurePreserving_reflectHyperplane he l
  have hinv := reflectHyperplane_involutive he l
  let hEquiv := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = R :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hemb : MeasurableEmbedding R := by
    rw [← hfun]
    exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hRΩ : MeasurableSet RΩ := by
    have := hEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hΩ
    rwa [hfun] at this
  have hJshift : Integrable (fun y ↦ J (x - y)) volume := by
    have h1 : Integrable (fun y ↦ J (-(y - x))) volume := (hJ.comp_neg).comp_sub_right x
    simpa [neg_sub] using h1
  have hJshiftR : Integrable (fun y ↦ J (x - R y)) volume :=
    (hmp.integrable_comp_emb hemb).mpr hJshift
  rw [nonlocalCurvature_eq_integral_sub_two_mul hJ hΩ x,
    nonlocalCurvature_eq_integral_sub_two_mul hJ hRΩ x]
  have hdiff :
      ((∫ z, J z) - 2 * ∫ y in Ω, J (x - y)) -
        ((∫ z, J z) - 2 * ∫ y in RΩ, J (x - y)) =
      2 * ((∫ y in RΩ, J (x - y)) - ∫ y in Ω, J (x - y)) := by ring
  rw [hdiff]
  congr 1
  have hsplit1 :
      ∫ y in RΩ, J (x - y) =
        (∫ y in RΩ \ Ω, J (x - y)) + ∫ y in RΩ ∩ Ω, J (x - y) := by
    rw [← setIntegral_union disjoint_sdiff_inter (hRΩ.inter hΩ)
      hJshift.integrableOn hJshift.integrableOn, sdiff_union_inter]
  have hsplit2 :
      ∫ y in Ω, J (x - y) =
        (∫ y in Ω \ RΩ, J (x - y)) + ∫ y in Ω ∩ RΩ, J (x - y) := by
    rw [← setIntegral_union disjoint_sdiff_inter (hΩ.inter hRΩ)
      hJshift.integrableOn hJshift.integrableOn, sdiff_union_inter]
  rw [hsplit1, hsplit2, inter_comm RΩ Ω]
  have hcancel :
      ((∫ y in RΩ \ Ω, J (x - y)) + ∫ y in Ω ∩ RΩ, J (x - y)) -
        ((∫ y in Ω \ RΩ, J (x - y)) + ∫ y in Ω ∩ RΩ, J (x - y)) =
      (∫ y in RΩ \ Ω, J (x - y)) - ∫ y in Ω \ RΩ, J (x - y) := by ring
  rw [hcancel]
  have himg : R '' (Ω \ RΩ) = RΩ \ Ω := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzΩ, hznot⟩, rfl⟩
      refine ⟨⟨z, hzΩ, rfl⟩, fun hRz ↦ hznot ?_⟩
      exact ⟨R z, hRz, hinv z⟩
    · rintro ⟨⟨z, hzΩ, rfl⟩, hznot⟩
      refine ⟨z, ⟨hzΩ, fun hzR ↦ ?_⟩, rfl⟩
      rcases hzR with ⟨w, hwΩ, hwz⟩
      have hzw : R z = w := by rw [← hwz]; exact hinv w
      exact hznot (hzw ▸ hwΩ)
  have hch : ∫ y in RΩ \ Ω, J (x - y) = ∫ y in Ω \ RΩ, J (x - R y) := by
    rw [← himg, hmp.setIntegral_image_emb hemb]
  rw [hch, ← integral_sub hJshiftR.integrableOn hJshift.integrableOn]

/-- Algebraic squared-distance comparison for hyperplane reflections:
$\|x - R(y)\|^2 - \|x - y\|^2 = 4(l - \langle x, e\rangle)(l - \langle y, e\rangle)$. -/
theorem norm_sub_reflectHyperplane_sq_sub {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (l : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - reflectHyperplane e l y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (l - inner ℝ x e) * (l - inner ℝ y e) := by
  have he2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hsub : x - reflectHyperplane e l y = (x - y) - (2 * (l - inner ℝ y e)) • e := by
    simp only [reflectHyperplane_def]; module
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    real_inner_smul_right, inner_sub_left]
  ring

/-- Strict distance comparison under reflection: if `inner ℝ x e < l` and `inner ℝ y e < l`, then
`‖x - y‖ < ‖x - reflectHyperplane e l y‖`. -/
theorem norm_sub_lt_norm_sub_reflectHyperplane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {l : ℝ} {x y : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ x e < l) (hy : inner ℝ y e < l) :
    ‖x - y‖ < ‖x - reflectHyperplane e l y‖ := by
  have hsq := norm_sub_reflectHyperplane_sq_sub he l x y
  have hpos : 0 < 4 * (l - inner ℝ x e) * (l - inner ℝ y e) := by
    have h1 : 0 < l - inner ℝ x e := sub_pos.mpr hx
    have h2 : 0 < l - inner ℝ y e := sub_pos.mpr hy
    positivity
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - reflectHyperplane e l y)]

/-- For any radial kernel `J`, the nonlocal mean curvature of a Euclidean ball `Metric.ball c R`
is constant on its boundary `Metric.sphere c R`. -/
theorem nonlocalCurvature_ball_const {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJrad : ∀ x y, ‖x‖ = ‖y‖ → J x = J y) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ H₀ : ℝ, ∀ x ∈ Metric.sphere c R, nonlocalCurvature J (Metric.ball c R) x = H₀ := by
  by_cases hne : (Metric.sphere c R).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨nonlocalCurvature J (Metric.ball c R) x₀, fun x hx ↦ ?_⟩
    by_cases hxx : x = x₀
    · rw [hxx]
    · set v := x - x₀
      have hv : v ≠ 0 := sub_ne_zero.mpr hxx
      set e := ‖v‖⁻¹ • v
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      set l := inner ℝ c e
      have hRx₀ : reflectHyperplane e l x₀ = x := by
        have hnorm_eq : ‖x - c‖ = ‖x₀ - c‖ := by
          rw [Metric.mem_sphere, dist_eq_norm] at hx hx₀; rw [hx, hx₀]
        have hinner : inner ℝ (x + x₀ - (2 : ℝ) • c) (x - x₀) = 0 := by
          have h1 : x + x₀ - (2 : ℝ) • c = (x - c) + (x₀ - c) := by module
          have h2 : x - x₀ = (x - c) - (x₀ - c) := by abel
          rw [h1, h2]
          generalize x - c = a at hnorm_eq ⊢
          generalize x₀ - c = b at hnorm_eq ⊢
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm b a,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_eq]
          ring
        have hlx : 2 * (l - inner ℝ x₀ e) = ‖v‖ := by
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hinner_e : inner ℝ (x + x₀ - (2 : ℝ) • c) e = 0 := by
            simp only [e, real_inner_smul_right, v, hinner, mul_zero]
          have hsub_e : inner ℝ (x - x₀) e = ‖v‖ := by
            simp only [e, v, real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hvpos.ne']
          have hlin : inner ℝ (x + x₀ - (2 : ℝ) • c) e =
              inner ℝ x e + inner ℝ x₀ e - 2 * l := by
            simp only [l, inner_sub_left, inner_add_left, real_inner_smul_left]
          have hlin2 : inner ℝ (x - x₀) e = inner ℝ x e - inner ℝ x₀ e := inner_sub_left x x₀ e
          linarith
        rw [reflectHyperplane_def, hlx]
        simp only [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul, v]
        abel
      have hRball : reflectHyperplane e l '' Metric.ball c R = Metric.ball c R := by
        have hRc : reflectHyperplane e l c = c := (reflectHyperplane_eq_self_iff he l c).mpr rfl
        let hEq := reflectHyperplaneIsometryEquiv e he l
        have hfun : (hEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
            reflectHyperplane e l := funext (reflectHyperplaneIsometryEquiv_apply he l)
        have himg := hEq.image_ball c R
        rw [hfun, hRc] at himg
        exact himg
      rw [← hRx₀, nonlocalCurvature_reflectHyperplane hJrad he l, hRball]
  · exact ⟨0, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

end CurvatureDefs

/-! ### 2. Radial kernel classes and integrability -/

section KernelClasses

/-- Radial profile of a globally supported, smooth, strictly decreasing integrable kernel
satisfying the two-sided power decay estimates near `0` and `∞`. -/
def IsGlobalDecreasingKernel (n : ℕ) (α α₁ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < α ∧ 0 < α₁ ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
    (∀ t > 0, 0 ≤ φ t) ∧ (∀ t > 0, deriv φ t < 0) ∧
    ∃ C > 0, ∀ t > 0,
      φ t ≤ min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁)) ∧
      |deriv φ t| ≤ min (C / t ^ ((n : ℝ) + 1 - α)) (C / t ^ ((n : ℝ) + 1 + α₁))

theorem isGlobalDecreasingKernel_def (n : ℕ) (α α₁ : ℝ) (φ : ℝ → ℝ) :
    IsGlobalDecreasingKernel n α α₁ φ =
      (0 < α ∧ 0 < α₁ ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
        (∀ t > 0, 0 ≤ φ t) ∧ (∀ t > 0, deriv φ t < 0) ∧
        ∃ C > 0, ∀ t > 0,
          φ t ≤ min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁)) ∧
          |deriv φ t| ≤ min (C / t ^ ((n : ℝ) + 1 - α)) (C / t ^ ((n : ℝ) + 1 + α₁))) := by
  rw [IsGlobalDecreasingKernel]

/-- Radial profile of a compactly supported smooth kernel in $B_r$ strictly decreasing on $(0, r)$
and satisfying the local power growth bounds near `0`. -/
def IsCompactSmoothDecreasingKernel (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < r ∧ 0 < α ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
    (∀ t > 0, 0 ≤ φ t) ∧ (∀ t ∈ Set.Ioo 0 r, deriv φ t < 0) ∧ (∀ t ≥ r, φ t = 0) ∧
    ∃ C > 0, ∀ t > 0,
      φ t ≤ C / t ^ ((n : ℝ) - α) ∧ |deriv φ t| ≤ C / t ^ ((n : ℝ) + 1 - α)

theorem isCompactSmoothDecreasingKernel_def (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) :
    IsCompactSmoothDecreasingKernel n r α φ =
      (0 < r ∧ 0 < α ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
        (∀ t > 0, 0 ≤ φ t) ∧ (∀ t ∈ Set.Ioo 0 r, deriv φ t < 0) ∧ (∀ t ≥ r, φ t = 0) ∧
        ∃ C > 0, ∀ t > 0,
          φ t ≤ C / t ^ ((n : ℝ) - α) ∧ |deriv φ t| ≤ C / t ^ ((n : ℝ) + 1 - α)) := by
  rw [IsCompactSmoothDecreasingKernel]

/-- Radial profile $\phi$ of a compactly supported jump kernel $J(x) = \phi(|x|) \chi_{B_r}(x)$
strictly decreasing on $(0, r)$ with jump $\phi(r) > 0$ at $r$ and power growth bounds on
$(0, r)$. -/
def IsCompactJumpDecreasingKernel (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < r ∧ 0 < α ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
    (∀ t > 0, 0 ≤ φ t) ∧ (∀ t ∈ Set.Ioo 0 r, deriv φ t < 0) ∧ 0 < φ r ∧
    ∃ C > 0, ∀ t ∈ Set.Ioo 0 r,
      φ t ≤ C / t ^ ((n : ℝ) - α) ∧ |deriv φ t| ≤ C / t ^ ((n : ℝ) + 1 - α)

theorem isCompactJumpDecreasingKernel_def (n : ℕ) (r α : ℝ) (φ : ℝ → ℝ) :
    IsCompactJumpDecreasingKernel n r α φ =
      (0 < r ∧ 0 < α ∧ ContDiffOn ℝ ∞ φ (Set.Ioi 0) ∧
        (∀ t > 0, 0 ≤ φ t) ∧ (∀ t ∈ Set.Ioo 0 r, deriv φ t < 0) ∧ 0 < φ r ∧
        ∃ C > 0, ∀ t ∈ Set.Ioo 0 r,
          φ t ≤ C / t ^ ((n : ℝ) - α) ∧ |deriv φ t| ≤ C / t ^ ((n : ℝ) + 1 - α)) := by
  rw [IsCompactJumpDecreasingKernel]

/-- Strict monotonicity on `(0, ∞)` of a global decreasing kernel profile. -/
theorem IsGlobalDecreasingKernel.strictAntiOn {n : ℕ} {α α₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) : StrictAntiOn φ (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hφ.2.2.1.continuousOn fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  exact hφ.2.2.2.2.1 t ht

/-- Strict monotonicity on `(0, r]` of a compactly supported smooth decreasing kernel profile. -/
theorem IsCompactSmoothDecreasingKernel.strictAntiOn {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ) : StrictAntiOn φ (Set.Ioc 0 r) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r)
    (hφ.2.2.1.continuousOn.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  exact hφ.2.2.2.2.1 t ht

/-- Strict monotonicity on `(0, r]` of a jump kernel profile. -/
theorem IsCompactJumpDecreasingKernel.strictAntiOn {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) : StrictAntiOn φ (Set.Ioc 0 r) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r)
    (hφ.2.2.1.continuousOn.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  exact hφ.2.2.2.2.1 t ht

/-- Antitonicity on `(0, ∞)` of a compactly supported smooth decreasing kernel profile. -/
theorem IsCompactSmoothDecreasingKernel.antitoneOn {n : ℕ} {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ) : AntitoneOn φ (Set.Ioi 0) := by
  intro a ha b hb hab
  by_cases hbr : b ≤ r
  · exact hφ.strictAntiOn.antitoneOn ⟨ha, hab.trans hbr⟩ ⟨hb, hbr⟩ hab
  · push Not at hbr
    rw [hφ.2.2.2.2.2.1 b hbr.le]
    exact hφ.2.2.2.1 a ha

/-- A radial function `x ↦ φ ‖x‖` bounded by `min(C / ‖x‖^(n-α), C / ‖x‖^(n+α₁))` is integrable
on `ℝⁿ` (`n ≥ 1`, `α > 0`, `α₁ > 0`). -/
theorem integrable_radial_of_bounds {n : ℕ} (hn : 1 ≤ n) {α α₁ C : ℝ} (hα : 0 < α)
    (hα₁ : 0 < α₁) {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioi 0))
    (hbound : ∀ t > 0, |φ t| ≤ min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) volume := by
    have hcomp : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ({0}ᶜ) :=
      hcont.comp continuous_norm.continuousOn fun x hx ↦ norm_pos_iff.mpr hx
    have hmeas0 : MeasurableSet (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ) :=
      (measurableSet_singleton 0).compl
    have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) =ᵐ[volume]
        (({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ).indicator (fun x ↦ φ ‖x‖) := by
      filter_upwards [hne0] with x hx
      simp [Set.indicator_of_mem (Set.mem_compl_singleton_iff.mpr hx)]
    exact ((aestronglyMeasurable_indicator_iff hmeas0).mpr
      (hcomp.aestronglyMeasurable hmeas0)).congr hae.symm
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlint_le :
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖φ ‖x‖‖ₑ ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (min (C / ‖x‖ ^ ((n : ℝ) - α)) (C / ‖x‖ ^ ((n : ℝ) + α₁))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hne0] with x hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hbound ‖x‖ (norm_pos_iff.mpr hx))
  refine lt_of_le_of_lt hlint_le ?_
  have hmeas_dom : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (min (C / ‖x‖ ^ ((n : ℝ) - α)) (C / ‖x‖ ^ ((n : ℝ) + α₁))) := by
    fun_prop
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_dom]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simp_rw [hdim]
  have hinner_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) *
        ENNReal.ofReal (min (C / ‖t • (u : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) - α))
          (C / ‖t • (u : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + α₁)))) =
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1) *
        min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁)))) := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htpos : 0 < t := ht
    have hnu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hnu, mul_one,
      ENNReal.ofReal_mul (pow_nonneg htpos.le _)]
  simp_rw [hinner_eq]
  rw [lintegral_const]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) :=
    (Set.Ioo_union_Ici_eq_Ioi zero_lt_one).symm
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht2 ht1.2
  have hrad_fin :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1) *
        min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))) < ⊤ := by
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (n - 1) *
            min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max C 0 * t ^ (α - 1)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht ↦ ?_)
        have htpos : 0 < t := ht.1
        refine ENNReal.ofReal_le_ofReal ?_
        calc t ^ (n - 1) * min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))
            ≤ t ^ (n - 1) * (C / t ^ ((n : ℝ) - α)) := by gcongr; exact min_le_left _ _
          _ ≤ t ^ (n - 1) * (max C 0 / t ^ ((n : ℝ) - α)) := by gcongr; exact le_max_left _ _
          _ = max C 0 * t ^ (α - 1) := by
              rw [← Real.rpow_natCast t (n - 1), Nat.cast_sub hn, Nat.cast_one,
                mul_div_assoc', mul_comm (t ^ ((n : ℝ) - 1)), mul_div_assoc,
                ← Real.rpow_sub htpos]
              ring_nf
      refine lt_of_le_of_lt h1 ?_
      have hint_ioc : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ (α - 1)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by linarith : (-1 : ℝ) < α - 1)).1.const_mul _
      have hint : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ (α - 1)) (Set.Ioo 0 1) volume :=
        hint_ioc.mono_set Set.Ioo_subset_Ioc_self
      exact (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun t ht ↦ mul_nonneg (le_max_right _ _)
          (Real.rpow_nonneg ht.1.le _)))).mp hint.hasFiniteIntegral
    · have h2 : ∫⁻ t in Set.Ici (1 : ℝ),
          ENNReal.ofReal (t ^ (n - 1) *
            min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))) ≤
          ∫⁻ t in Set.Ici (1 : ℝ), ENNReal.ofReal (max C 0 * t ^ (-1 - α₁)) := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht ↦ ?_)
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        refine ENNReal.ofReal_le_ofReal ?_
        calc t ^ (n - 1) * min (C / t ^ ((n : ℝ) - α)) (C / t ^ ((n : ℝ) + α₁))
            ≤ t ^ (n - 1) * (C / t ^ ((n : ℝ) + α₁)) := by gcongr; exact min_le_right _ _
          _ ≤ t ^ (n - 1) * (max C 0 / t ^ ((n : ℝ) + α₁)) := by gcongr; exact le_max_left _ _
          _ = max C 0 * t ^ (-1 - α₁) := by
              rw [← Real.rpow_natCast t (n - 1), Nat.cast_sub hn, Nat.cast_one,
                mul_div_assoc', mul_comm (t ^ ((n : ℝ) - 1)), mul_div_assoc,
                ← Real.rpow_sub htpos]
              ring_nf
      refine lt_of_le_of_lt h2 ?_
      have hint_ioi : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ (-1 - α₁)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α₁ < -1) zero_lt_one).const_mul _
      have hint_ici : IntegrableOn (fun t : ℝ ↦ max C 0 * t ^ (-1 - α₁)) (Set.Ici 1) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_ioi
      exact (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ fun t ht ↦ mul_nonneg (le_max_right _ _)
          (Real.rpow_nonneg (zero_le_one.trans ht) _)))).mp hint_ici.hasFiniteIntegral
  exact ENNReal.mul_lt_top hrad_fin (measure_lt_top _ _)

/-- Every `IsGlobalDecreasingKernel` yields an integrable radial kernel `x ↦ φ ‖x‖` on `ℝⁿ`
(`n ≥ 1`). -/
theorem IsGlobalDecreasingKernel.integrable {n : ℕ} (hn : 1 ≤ n) {α α₁ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) volume := by
  obtain ⟨hα, hα₁, hcd, hnn, _, C, _, hbd⟩ := hφ
  exact integrable_radial_of_bounds hn hα hα₁ hcd.continuousOn fun t ht ↦ by
    rw [abs_of_nonneg (hnn t ht)]; exact (hbd t ht).1

/-- Every `IsCompactSmoothDecreasingKernel` yields an integrable radial kernel `x ↦ φ ‖x‖` on
`ℝⁿ` (`n ≥ 1`). -/
theorem IsCompactSmoothDecreasingKernel.integrable {n : ℕ} (hn : 1 ≤ n) {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) volume := by
  obtain ⟨hr, hα, hcd, hnn, _, hsupp, C, hC, hbd⟩ := hφ
  refine integrable_radial_of_bounds hn hα zero_lt_one hcd.continuousOn
    (C := max C (C * r ^ (1 + α))) fun t ht ↦ ?_
  rw [abs_of_nonneg (hnn t ht)]
  refine le_min ?_ ?_
  · exact (hbd t ht).1.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
  · by_cases htr : t < r
    · have h1 : φ t ≤ C / t ^ ((n : ℝ) - α) := (hbd t ht).1
      have hpow : t ^ (1 + α) ≤ r ^ (1 + α) :=
        Real.rpow_le_rpow ht.le htr.le (by linarith)
      have hdiv : C / t ^ ((n : ℝ) - α) ≤ C * r ^ (1 + α) / t ^ ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos ht _)]
        calc C * t ^ ((n : ℝ) + 1)
            = C * (t ^ (1 + α) * t ^ ((n : ℝ) - α)) := by
              rw [← Real.rpow_add ht]; ring_nf
          _ ≤ C * (r ^ (1 + α) * t ^ ((n : ℝ) - α)) := by gcongr
          _ = C * r ^ (1 + α) * t ^ ((n : ℝ) - α) := by ring
      exact h1.trans (hdiv.trans (div_le_div_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht.le _)))
    · push Not at htr
      rw [hsupp t htr]
      exact div_nonneg (le_trans hC.le (le_max_left _ _)) (Real.rpow_nonneg ht.le _)

/-- Every `IsCompactJumpDecreasingKernel` yields an integrable jump kernel `jumpKernel r φ` on
`ℝⁿ` (`n ≥ 1`). -/
theorem IsCompactJumpDecreasingKernel.integrable {n : ℕ} (hn : 1 ≤ n) {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactJumpDecreasingKernel n r α φ) :
    Integrable (jumpKernel r φ : EuclideanSpace ℝ (Fin n) → ℝ) volume := by
  obtain ⟨hr, hα, hcd, hnn, _, _, C, hC, hbd⟩ := hφ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hrad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      min (C / ‖x‖ ^ ((n : ℝ) - α)) (C * r ^ (1 + α) / ‖x‖ ^ ((n : ℝ) + 1))) volume := by
    have hcd1 : ContinuousOn (fun t : ℝ ↦ C / t ^ ((n : ℝ) - α)) (Set.Ioi 0) :=
      continuousOn_const.div (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht))
        fun t ht ↦ (Real.rpow_pos_of_pos ht _).ne'
    have hcd2 : ContinuousOn (fun t : ℝ ↦ C * r ^ (1 + α) / t ^ ((n : ℝ) + 1)) (Set.Ioi 0) :=
      continuousOn_const.div (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht))
        fun t ht ↦ (Real.rpow_pos_of_pos ht _).ne'
    have hcd' : ContinuousOn (fun t : ℝ ↦ min (C / t ^ ((n : ℝ) - α))
        (C * r ^ (1 + α) / t ^ ((n : ℝ) + 1))) (Set.Ioi 0) :=
      continuous_min.comp_continuousOn (hcd1.prodMk hcd2)
    refine integrable_radial_of_bounds hn hα zero_lt_one (C := max C (C * r ^ (1 + α))) hcd'
      fun t ht ↦ ?_
    have hnn' : 0 ≤ min (C / t ^ ((n : ℝ) - α)) (C * r ^ (1 + α) / t ^ ((n : ℝ) + 1)) :=
      le_min (div_nonneg hC.le (Real.rpow_nonneg ht.le _))
        (div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg ht.le _))
    rw [abs_of_nonneg hnn']
    exact min_le_min
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.le _))
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
  refine hrad.mono' ?_ ?_
  · have hmeas_ball : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0}) :=
      measurableSet_ball.diff (measurableSet_singleton 0)
    have hcont_ball : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖)
        (Metric.ball 0 r \ {0}) :=
      hcd.continuousOn.comp continuous_norm.continuousOn fun x hx ↦ norm_pos_iff.mpr hx.2
    have hae : (jumpKernel r φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0}).indicator (fun x ↦ φ ‖x‖) := by
      filter_upwards [hne0] with x hx
      by_cases hxr : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
      · simp [jumpKernel, hxr, hx]
      · simp [jumpKernel, hxr]
    exact ((aestronglyMeasurable_indicator_iff hmeas_ball).mpr
      (hcont_ball.aestronglyMeasurable hmeas_ball)).congr hae.symm
  · filter_upwards [hne0] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases hxr : ‖x‖ < r
    · rw [jumpKernel_of_lt hxr, Real.norm_eq_abs, abs_of_nonneg (hnn _ hxpos)]
      have h1 : φ ‖x‖ ≤ C / ‖x‖ ^ ((n : ℝ) - α) := (hbd ‖x‖ ⟨hxpos, hxr⟩).1
      have hpow : ‖x‖ ^ (1 + α) ≤ r ^ (1 + α) :=
        Real.rpow_le_rpow hxpos.le hxr.le (by linarith)
      have h2 : C / ‖x‖ ^ ((n : ℝ) - α) ≤ C * r ^ (1 + α) / ‖x‖ ^ ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hxpos _)]
        calc C * ‖x‖ ^ ((n : ℝ) + 1)
            = C * (‖x‖ ^ (1 + α) * ‖x‖ ^ ((n : ℝ) - α)) := by
              rw [← Real.rpow_add hxpos]; ring_nf
          _ ≤ C * (r ^ (1 + α) * ‖x‖ ^ ((n : ℝ) - α)) := by gcongr
          _ = C * r ^ (1 + α) * ‖x‖ ^ ((n : ℝ) - α) := by ring
      exact le_min h1 (h1.trans h2)
    · push Not at hxr
      rw [jumpKernel_of_ge hxr, norm_zero]
      exact le_min (div_nonneg hC.le (Real.rpow_nonneg hxpos.le _))
        (div_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hxpos.le _))

end KernelClasses

/-! ### 3. Separated unions of Euclidean balls -/

section BallUnions

variable {n : ℕ}

/-- A set `Ω ⊆ ℝⁿ` is a nonempty finite union of open Euclidean balls at pairwise distance at
least `r` (i.e. `r + Rᵢ + Rⱼ ≤ dist (cᵢ) (cⱼ)` for `i ≠ j`). -/
def IsSeparatedBallUnion (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (c : Fin k → EuclideanSpace ℝ (Fin n)) (R : Fin k → ℝ),
    (∀ i, 0 < R i) ∧
    (∀ i j, i ≠ j → r + R i + R j ≤ dist (c i) (c j)) ∧
    Ω = ⋃ i, Metric.ball (c i) (R i)

theorem isSeparatedBallUnion_def (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsSeparatedBallUnion r Ω =
      (∃ (k : ℕ) (_ : 0 < k) (c : Fin k → EuclideanSpace ℝ (Fin n)) (R : Fin k → ℝ),
        (∀ i, 0 < R i) ∧
        (∀ i j, i ≠ j → r + R i + R j ≤ dist (c i) (c j)) ∧
        Ω = ⋃ i, Metric.ball (c i) (R i)) := by
  rw [IsSeparatedBallUnion]

/-- A set `Ω ⊆ ℝⁿ` is a nonempty finite union of open Euclidean balls of equal radius `R > 0`
at pairwise distance at least `r`. -/
def IsEqualRadiusSeparatedBallUnion (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (c : Fin k → EuclideanSpace ℝ (Fin n)) (R : ℝ),
    0 < R ∧
    (∀ i j, i ≠ j → r + 2 * R ≤ dist (c i) (c j)) ∧
    Ω = ⋃ i, Metric.ball (c i) R

theorem isEqualRadiusSeparatedBallUnion_def (r : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsEqualRadiusSeparatedBallUnion r Ω =
      (∃ (k : ℕ) (_ : 0 < k) (c : Fin k → EuclideanSpace ℝ (Fin n)) (R : ℝ),
        0 < R ∧
        (∀ i j, i ≠ j → r + 2 * R ≤ dist (c i) (c j)) ∧
        Ω = ⋃ i, Metric.ball (c i) R) := by
  rw [IsEqualRadiusSeparatedBallUnion]

theorem IsEqualRadiusSeparatedBallUnion.isSeparatedBallUnion {r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsEqualRadiusSeparatedBallUnion r Ω) :
    IsSeparatedBallUnion r Ω := by
  obtain ⟨k, hk, c, R, hR, hsep, hΩ⟩ := h
  exact ⟨k, hk, c, fun _ ↦ R, fun _ ↦ hR, fun i j hij ↦ by
    have := hsep i j hij; linarith, hΩ⟩

/-- A connected separated ball union (with `r ≥ 0`) is a single open ball. -/
theorem IsSeparatedBallUnion.exists_eq_ball_of_isPreconnected {r : ℝ} (hr : 0 ≤ r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSeparatedBallUnion r Ω)
    (hconn : IsPreconnected Ω) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨k, hk, c, R, hR, hsep, rfl⟩ := hΩ
  let i₀ : Fin k := ⟨0, hk⟩
  have hsingle : ∀ j : Fin k, j = i₀ := by
    intro j
    by_contra hne
    have hdisj : Disjoint (Metric.ball (c i₀) (R i₀))
        (⋃ i ∈ ({i₀}ᶜ : Set (Fin k)), Metric.ball (c i) (R i)) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hsep' := hsep i₀ i (Ne.symm hi)
      have htri := dist_triangle (c i₀) x (c i)
      rw [dist_comm x (c i)] at htri
      rw [Metric.mem_ball] at hx1 hx2
      rw [dist_comm] at hx1 hx2
      linarith
    have hcov : (⋃ i, Metric.ball (c i) (R i)) ⊆
        Metric.ball (c i₀) (R i₀) ∪ ⋃ i ∈ ({i₀}ᶜ : Set (Fin k)), Metric.ball (c i) (R i) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      by_cases hii : i = i₀
      · exact Or.inl (hii ▸ hi)
      · exact Or.inr (Set.mem_biUnion hii hi)
    have hne1 : ((⋃ i, Metric.ball (c i) (R i)) ∩ Metric.ball (c i₀) (R i₀)).Nonempty :=
      ⟨c i₀, Set.mem_iUnion.mpr ⟨i₀, Metric.mem_ball_self (hR i₀)⟩, Metric.mem_ball_self (hR i₀)⟩
    have hne2 : ((⋃ i, Metric.ball (c i) (R i)) ∩
        ⋃ i ∈ ({i₀}ᶜ : Set (Fin k)), Metric.ball (c i) (R i)).Nonempty :=
      ⟨c j, Set.mem_iUnion.mpr ⟨j, Metric.mem_ball_self (hR j)⟩,
        Set.mem_biUnion hne (Metric.mem_ball_self (hR j))⟩
    obtain ⟨x, _, hx1, hx2⟩ := hconn _ _ Metric.isOpen_ball
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hcov hne1 hne2
    exact Set.disjoint_left.mp hdisj hx1 hx2
  refine ⟨c i₀, R i₀, hR i₀, ?_⟩
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ hsingle j ▸ hj, fun hx ↦ ⟨i₀, hx⟩⟩

end BallUnions

end Papers.arxiv_2212_01530
