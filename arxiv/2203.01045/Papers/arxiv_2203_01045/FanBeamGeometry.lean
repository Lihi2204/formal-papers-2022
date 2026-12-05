module

/- Source paper attribution (adapted work):
   Adapted from: Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   "A Bayesian Approach to CT Reconstruction with Uncertain Geometry",
   arXiv:2203.01045 (v1), https://arxiv.org/abs/2203.01045.
   Copyright (c) 2022 Frederik H. Pedersen, Jakob S. Jørgensen, and Martin S. Andersen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Analysis.RadonTransform.GaussianInversion

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# 2D Fan-Beam Misalignment Geometry, Forward Operator, and Nonnegative Tikhonov Reconstruction

This module formalizes the geometric, analytic, and variational foundations of 2D fan-beam CT
reconstruction with an uncertain center-of-rotation offset $c \in \mathbb{R}$:
1. **Fan-beam misalignment geometry**: source, detector, and midline coordinates centered at
   $O = (0, 0)$, midline-detector orthogonality, signed and Euclidean distance $|c|$ from the
   midline to $O$, midline incidence at $c = 0$, and exact ray-line incidence.
2. **Planar Radon fan-beam X-ray transform and forward operator $A_c$**: closed-form Gaussian
   projections, discretized matrices `fanBeamGaussianMatrix`, superposition linearity, $C^\omega$
   smoothness and measurability in $c$, non-affinity on SparseBeads ($R_{\mathrm{src}} = 122$,
   $R_{\mathrm{det}} = 1400$), $360^\circ$ conjugate-ray symmetry, and $[0^\circ, 210^\circ]$
   fast-scan breakdown.
3. **Nonnegative Tikhonov reconstruction and FISTA convergence**: Hilbert adjointness
   (`inner_toEuclideanLin_eq_transpose`), nonnegative orthant cone and exact proximal projection
   `ctOrthantProj`, convexity, strict/strong convexity, coercivity, unique minimizer
   `tikhonovReconMinimizer`, variational inequality and KKT characterizations, non-uniqueness at
   $\alpha = 0$, and $O(1 / (k + 2)^2)$ objective and iterate convergence of `tikhonovFistaIter`.

## Main declarations

- `ProbabilityTheory.BayesianCT.sourceDetectorDist`, `ProbabilityTheory.BayesianCT.fanAngle`,
  `ProbabilityTheory.BayesianCT.fanBeamNormalAngle`,
  `ProbabilityTheory.BayesianCT.fanBeamSignedOffset`,
  `ProbabilityTheory.BayesianCT.fanBeamSourcePos`,
  `ProbabilityTheory.BayesianCT.fanBeamDetectorPos`,
  `ProbabilityTheory.BayesianCT.fanBeamMidlineFoot`
- `ProbabilityTheory.BayesianCT.fanBeamXRayTransform`,
  `ProbabilityTheory.BayesianCT.shiftedPlanarGaussian`,
  `ProbabilityTheory.BayesianCT.fanBeamGaussianMatrix`,
  `ProbabilityTheory.BayesianCT.not_affine_fanBeamGaussianMatrix_sparseBeads`,
  `ProbabilityTheory.BayesianCT.fanBeamXRayTransform_conjugate_ray`,
  `ProbabilityTheory.BayesianCT.not_exists_antipodal_normal_fastScan_Icc`
- `ProbabilityTheory.BayesianCT.ctNonnegOrthant`, `ProbabilityTheory.BayesianCT.ctOrthantProj`,
  `ProbabilityTheory.BayesianCT.ctNonnegIndicator`,
  `ProbabilityTheory.BayesianCT.inner_toEuclideanLin_eq_transpose`,
  `ProbabilityTheory.BayesianCT.tikhonovReconObj`,
  `ProbabilityTheory.BayesianCT.tikhonovReconMinimizer`,
  `ProbabilityTheory.BayesianCT.tikhonovFistaIter`,
  `ProbabilityTheory.BayesianCT.tendsto_tikhonovFistaIter_nhds_minimizer`

## Source correspondence

- Section 2.1 (line 77) & Section 3.1 (, lines 80–90):
  `sourceDetectorDist`, `fanAngle`, `fanBeamNormalAngle`, `fanBeamSignedOffset`, `fanBeamSourcePos`,
  `fanBeamDetectorPos`, `fanBeamMidlineFoot`, `inner_fanBeamMidline_planarUnitNormal`,
  `signedDist_fanBeamMidline_origin`, `isLeast_norm_fanBeamMidline`,
  `fanBeamSignedOffset_zero_eq_neg`, `fanBeamSignedOffset_zero_eq_zero_iff`,
  `pos_iff_fanBeamSignedOffset_zero_neg`, `fanBeamSourcePos_ray_incidence`,
  `fanBeamDetectorPos_ray_incidence`.
- Section 3.1 (, lines 91–96): `ctNonnegOrthant`, `ctOrthantProj`,
  `ctNonnegIndicator`, `inner_toEuclideanLin_eq_transpose`, `tikhonovReconObj`, `tikhonovReconGrad`,
  `tikhonovLipschitzConst`, `convexOn_tikhonovReconObj`, `strictConvexOn_tikhonovReconObj`,
  `tikhonovReconObj_strong_convex_ineq`, `tendsto_tikhonovReconObj_cobounded_atTop`,
  `existsUnique_tikhonovReconMinimizer`, `tikhonovReconMinimizer`,
  `isMinOn_tikhonovReconObj_iff_variational`, `mem_and_isMinOn_tikhonovReconObj_iff_kkt`,
  `not_existsUnique_isMinOn_tikhonovReconObj_zero`, `proximalMap_ctNonnegIndicator`,
  `tikhonovFistaIter`, `tikhonovFistaIter_obj_sub_le`, `tendsto_tikhonovFistaIter_nhds_minimizer`.
- Section 4 (line 132): `fanBeamXRayTransform`, `shiftedPlanarGaussian`,
  `fanBeamXRayTransform_shiftedPlanarGaussian`, `fanBeamGaussianMatrix`,
  `toEuclideanLin_fanBeamGaussianMatrix_apply`, `contDiff_fanBeamGaussianMatrix`,
  `measurable_fanBeamGaussianMatrix`, `not_affine_fanBeamGaussianMatrix_sparseBeads`.
- Section 5 (lines 247–250 & 276–286): `fanBeamXRayTransform_conjugate_ray`,
  `exists_conjugate_ray_mem_Ico_two_pi`, `not_exists_antipodal_normal_fastScan_Icc`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped BigOperators ContDiff Matrix NNReal

namespace ProbabilityTheory.BayesianCT

/-! ### 1. 2D Fan-Beam Misalignment Geometry -/

section FanBeamGeometry

/-- Total perpendicular source-to-detector distance $R_{\mathrm{src}} + R_{\mathrm{det}}$. -/
def sourceDetectorDist (R_src R_det : ℝ) : ℝ := R_src + R_det
lemma sourceDetectorDist_def (R_src R_det : ℝ) :
    sourceDetectorDist R_src R_det = R_src + R_det := by rfl
@[simp, grind =] theorem sourceDetectorDist_apply (R_src R_det : ℝ) :
    sourceDetectorDist R_src R_det = R_src + R_det := by rfl
/-- Strict positivity of `sourceDetectorDist` for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem sourceDetectorDist_pos {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det) :
    0 < sourceDetectorDist R_src R_det := add_pos hsrc hdet

/-- Fan angle $\gamma(u) = \arctan(u / (R_{\mathrm{src}} + R_{\mathrm{det}}))$. -/
def fanAngle (R_src R_det u : ℝ) : ℝ := Real.arctan (u / (R_src + R_det))
lemma fanAngle_def (R_src R_det : ℝ) :
    fanAngle R_src R_det = fun u ↦ Real.arctan (u / (R_src + R_det)) := by rfl
@[simp, grind =] theorem fanAngle_apply (R_src R_det u : ℝ) :
    fanAngle R_src R_det u = Real.arctan (u / (R_src + R_det)) := by rfl
/-- At the midline foot $u = 0$, the fan angle vanishes. -/
theorem fanAngle_zero (R_src R_det : ℝ) : fanAngle R_src R_det 0 = 0 := by simp [fanAngle_apply]
/-- Odd symmetry $\gamma(-u) = -\gamma(u)$ of `fanAngle`. -/
theorem fanAngle_neg (R_src R_det u : ℝ) : fanAngle R_src R_det (-u) = -fanAngle R_src R_det u := by
  rw [fanAngle_apply, fanAngle_apply, neg_div, Real.arctan_neg]

/-- Exact cosine of `fanAngle` for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem cos_fanAngle {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det) (u : ℝ) :
    Real.cos (fanAngle R_src R_det u) =
      (R_src + R_det) / Real.sqrt (u ^ 2 + (R_src + R_det) ^ 2) := by
  have hL : 0 < R_src + R_det := add_pos hsrc hdet
  have hrad : 1 + (u / (R_src + R_det)) ^ 2 =
      (u ^ 2 + (R_src + R_det) ^ 2) / (R_src + R_det) ^ 2 := by field_simp; ring
  rw [fanAngle_apply, Real.cos_arctan, hrad, Real.sqrt_div (by positivity),
    Real.sqrt_sq hL.le, one_div_div]

/-- Exact sine of `fanAngle` for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem sin_fanAngle {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det) (u : ℝ) :
    Real.sin (fanAngle R_src R_det u) = u / Real.sqrt (u ^ 2 + (R_src + R_det) ^ 2) := by
  have hL : 0 < R_src + R_det := add_pos hsrc hdet
  have hrad : 1 + (u / (R_src + R_det)) ^ 2 =
      (u ^ 2 + (R_src + R_det) ^ 2) / (R_src + R_det) ^ 2 := by field_simp; ring
  rw [fanAngle_apply, Real.sin_arctan, hrad, Real.sqrt_div (by positivity),
    Real.sqrt_sq hL.le, div_div_div_cancel_right₀ hL.ne']

/-- Normal angle $\varphi(\theta, u) = \theta + \gamma(u)$ of the fan-beam ray. -/
def fanBeamNormalAngle (R_src R_det θ u : ℝ) : ℝ := θ + fanAngle R_src R_det u
lemma fanBeamNormalAngle_def (R_src R_det θ : ℝ) :
    fanBeamNormalAngle R_src R_det θ = fun u ↦ θ + fanAngle R_src R_det u := by rfl
@[simp, grind =] theorem fanBeamNormalAngle_apply (R_src R_det θ u : ℝ) :
    fanBeamNormalAngle R_src R_det θ u = θ + fanAngle R_src R_det u := by rfl
/-- Along the midline ($u = 0$), `fanBeamNormalAngle` reduces to $\theta$. -/
theorem fanBeamNormalAngle_zero (R_src R_det θ : ℝ) : fanBeamNormalAngle R_src R_det θ 0 = θ := by
  simp [fanBeamNormalAngle_apply]

/-- Signed Radon line offset from $O = (0, 0)$ to the fan-beam ray at detector coordinate $u$. -/
def fanBeamSignedOffset (R_src R_det c u : ℝ) : ℝ :=
  (u * R_src - c * (R_src + R_det)) / Real.sqrt (u ^ 2 + (R_src + R_det) ^ 2)
lemma fanBeamSignedOffset_def (R_src R_det c : ℝ) : fanBeamSignedOffset R_src R_det c =
    fun u ↦ (u * R_src - c * (R_src + R_det)) / Real.sqrt (u ^ 2 + (R_src + R_det) ^ 2) := by rfl
@[simp, grind =] theorem fanBeamSignedOffset_apply (R_src R_det c u : ℝ) :
    fanBeamSignedOffset R_src R_det c u =
      (u * R_src - c * (R_src + R_det)) / Real.sqrt (u ^ 2 + (R_src + R_det) ^ 2) := by rfl
/-- At detector center $u = 0$, the midline signed Radon offset equals $-c$ for
$R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem fanBeamSignedOffset_zero_eq_neg {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det)
    (c : ℝ) : fanBeamSignedOffset R_src R_det c 0 = -c := by
  have hL : 0 < R_src + R_det := add_pos hsrc hdet
  rw [fanBeamSignedOffset_apply, zero_pow two_ne_zero, zero_add, zero_mul, zero_sub,
    Real.sqrt_sq hL.le]; field_simp
/-- Midline incidence iff characterization: for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$, the
midline passes through $O = (0, 0)$ iff $c = 0$. -/
theorem fanBeamSignedOffset_zero_eq_zero_iff {R_src R_det : ℝ} (hsrc : 0 < R_src)
    (hdet : 0 < R_det) (c : ℝ) : fanBeamSignedOffset R_src R_det c 0 = 0 ↔ c = 0 := by
  rw [fanBeamSignedOffset_zero_eq_neg hsrc hdet c, neg_eq_zero]
/-- Sign orientation characterization: for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$, $0 < c$ holds
iff `fanBeamSignedOffset R_src R_det c 0 < 0`. -/
theorem pos_iff_fanBeamSignedOffset_zero_neg {R_src R_det : ℝ} (hsrc : 0 < R_src)
    (hdet : 0 < R_det) (c : ℝ) : 0 < c ↔ fanBeamSignedOffset R_src R_det c 0 < 0 := by
  rw [fanBeamSignedOffset_zero_eq_neg hsrc hdet c, Right.neg_neg_iff]

/-- Physical position $S = -c\,\omega(\theta) + R_{\mathrm{src}}\,\omega^\perp(\theta)$ of the
radiation source in the object frame centered at $O = (0, 0)$. -/
def fanBeamSourcePos (R_src c θ : ℝ) : ℝ × ℝ :=
  (-c) • planarUnitNormal θ + R_src • planarUnitTangent θ
lemma fanBeamSourcePos_def (R_src c : ℝ) :
    fanBeamSourcePos R_src c = fun θ ↦ (-c) • planarUnitNormal θ + R_src • planarUnitTangent θ := by
  rfl
@[simp, grind =] theorem fanBeamSourcePos_fst (R_src c θ : ℝ) :
    (fanBeamSourcePos R_src c θ).1 = -c * Real.cos θ - R_src * Real.sin θ := by
  simp [fanBeamSourcePos, sub_eq_add_neg]
@[simp, grind =] theorem fanBeamSourcePos_snd (R_src c θ : ℝ) :
    (fanBeamSourcePos R_src c θ).2 = -c * Real.sin θ + R_src * Real.cos θ := by
  simp [fanBeamSourcePos]

/-- Physical position $P(u) = (u - c)\,\omega(\theta) - R_{\mathrm{det}}\,\omega^\perp(\theta)$ of
detector coordinate $u$ in the object frame centered at $O = (0, 0)$. -/
def fanBeamDetectorPos (R_det c θ u : ℝ) : ℝ × ℝ :=
  (u - c) • planarUnitNormal θ - R_det • planarUnitTangent θ
lemma fanBeamDetectorPos_def (R_det c θ : ℝ) : fanBeamDetectorPos R_det c θ =
    fun u ↦ (u - c) • planarUnitNormal θ - R_det • planarUnitTangent θ := by rfl
@[simp, grind =] theorem fanBeamDetectorPos_fst (R_det c θ u : ℝ) :
    (fanBeamDetectorPos R_det c θ u).1 = (u - c) * Real.cos θ + R_det * Real.sin θ := by
  simp [fanBeamDetectorPos, sub_eq_add_neg]
@[simp, grind =] theorem fanBeamDetectorPos_snd (R_det c θ u : ℝ) :
    (fanBeamDetectorPos R_det c θ u).2 = (u - c) * Real.sin θ - R_det * Real.cos θ := by
  simp [fanBeamDetectorPos, sub_eq_add_neg]

/-- Perpendicular foot $D = P(0)$ of the midline on the linear detector. -/
def fanBeamMidlineFoot (R_det c θ : ℝ) : ℝ × ℝ := fanBeamDetectorPos R_det c θ 0
lemma fanBeamMidlineFoot_def (R_det c : ℝ) :
    fanBeamMidlineFoot R_det c = fun θ ↦ fanBeamDetectorPos R_det c θ 0 := by rfl
@[simp, grind =] theorem fanBeamMidlineFoot_fst (R_det c θ : ℝ) :
    (fanBeamMidlineFoot R_det c θ).1 = -c * Real.cos θ + R_det * Real.sin θ := by
  simp [fanBeamMidlineFoot]
@[simp, grind =] theorem fanBeamMidlineFoot_snd (R_det c θ : ℝ) :
    (fanBeamMidlineFoot R_det c θ).2 = -c * Real.sin θ - R_det * Real.cos θ := by
  simp [fanBeamMidlineFoot]

/-- Displacement along the detector from $D$ to $P(u)$ equals $u\,\omega(\theta)$. -/
theorem fanBeamDetectorPos_sub_midlineFoot (R_det c θ u : ℝ) :
    fanBeamDetectorPos R_det c θ u - fanBeamMidlineFoot R_det c θ = u • planarUnitNormal θ := by
  ext <;> simp <;> ring
/-- Midline displacement vector $D - S$ from source $S$ to detector midline foot $D$. -/
theorem fanBeamMidline_vec (R_src R_det c θ : ℝ) :
    fanBeamMidlineFoot R_det c θ - fanBeamSourcePos R_src c θ =
      (-sourceDetectorDist R_src R_det) • planarUnitTangent θ := by ext <;> simp <;> ring

/-- Perpendicularity of the midline $S \to D$ to the detector direction $\omega(\theta)$. -/
theorem inner_fanBeamMidline_planarUnitNormal (R_src R_det c θ : ℝ) :
    ⟪planarEuclideanEquiv (fanBeamMidlineFoot R_det c θ - fanBeamSourcePos R_src c θ),
      planarEuclideanEquiv (planarUnitNormal θ)⟫_ℝ = 0 := by
  rw [inner_planarEuclideanEquiv_pair]
  simp only [Prod.fst_sub, Prod.snd_sub, fanBeamMidlineFoot_fst, fanBeamSourcePos_fst,
    fanBeamMidlineFoot_snd, fanBeamSourcePos_snd, planarUnitNormal_fst, planarUnitNormal_snd]; ring

/-- Euclidean length $\|D - S\|_2 = R_{\mathrm{src}} + R_{\mathrm{det}}$ for
$R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem norm_fanBeamMidline {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det) (c θ : ℝ) :
    ‖planarEuclideanEquiv (fanBeamMidlineFoot R_det c θ - fanBeamSourcePos R_src c θ)‖ =
      sourceDetectorDist R_src R_det := by
  have hL : 0 < sourceDetectorDist R_src R_det := sourceDetectorDist_pos hsrc hdet
  refine (sq_eq_sq₀ (norm_nonneg _) hL.le).mp ?_
  rw [fanBeamMidline_vec, map_smul, norm_smul, norm_neg, Real.norm_of_nonneg hL.le, mul_pow,
    norm_planarEuclideanEquiv_pair_sq, planarUnitTangent_norm_sq, mul_one]

/-- Signed displacement from any point $(1 - t) S + t D$ on the midline to $O = (0, 0)$ along
$\omega(\theta)$ equals $c$. -/
theorem signedDist_fanBeamMidline_origin (R_src R_det c θ t : ℝ) :
    ⟪planarEuclideanEquiv
        ((0 : ℝ × ℝ) - ((1 - t) • fanBeamSourcePos R_src c θ + t • fanBeamMidlineFoot R_det c θ)),
      planarEuclideanEquiv (planarUnitNormal θ)⟫_ℝ = c := by
  rw [inner_planarEuclideanEquiv_pair]
  simp only [zero_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, fanBeamSourcePos_fst, fanBeamSourcePos_snd, fanBeamMidlineFoot_fst,
    fanBeamMidlineFoot_snd, planarUnitNormal_fst, planarUnitNormal_snd]
  linear_combination c * Real.cos_sq_add_sin_sq θ

/-- Exact Euclidean distance $|c|$ from the midline line $t \mapsto (1 - t) S + t D$ to $O = (0, 0)$
for $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem isLeast_norm_fanBeamMidline {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det)
    (c θ : ℝ) :
    IsLeast (Set.range fun t : ℝ ↦
      ‖planarEuclideanEquiv
        ((1 - t) • fanBeamSourcePos R_src c θ + t • fanBeamMidlineFoot R_det c θ)‖) |c| := by
  have hL : 0 < R_src + R_det := add_pos hsrc hdet
  have hnorm_sq : ∀ t : ℝ, ‖planarEuclideanEquiv
        ((1 - t) • fanBeamSourcePos R_src c θ + t • fanBeamMidlineFoot R_det c θ)‖ ^ 2 =
      c ^ 2 + ((1 - t) * R_src - t * R_det) ^ 2 := fun t ↦ by
    rw [norm_planarEuclideanEquiv_pair_sq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      fanBeamSourcePos_fst, fanBeamSourcePos_snd, fanBeamMidlineFoot_fst, fanBeamMidlineFoot_snd]
    linear_combination (c ^ 2 + ((1 - t) * R_src - t * R_det) ^ 2) * Real.cos_sq_add_sin_sq θ
  refine ⟨⟨R_src / (R_src + R_det), ?_⟩, ?_⟩
  · dsimp only
    have hzero : (1 - R_src / (R_src + R_det)) * R_src - R_src / (R_src + R_det) * R_det = 0 := by
      field_simp; ring
    have hsq := hnorm_sq (R_src / (R_src + R_det))
    rw [hzero, zero_pow two_ne_zero, add_zero, ← sq_abs c] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp hsq
  · rintro _ ⟨t, rfl⟩
    refine (sq_le_sq₀ (abs_nonneg c) (norm_nonneg _)).mp ?_
    rw [sq_abs, hnorm_sq t]; linarith [sq_nonneg ((1 - t) * R_src - t * R_det)]

private lemma pair_dot_normal_add (a b θ α : ℝ) :
    (a * Real.cos θ - b * Real.sin θ) * Real.cos (θ + α) +
      (a * Real.sin θ + b * Real.cos θ) * Real.sin (θ + α) = a * Real.cos α + b * Real.sin α := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (a * Real.cos α + b * Real.sin α) * Real.cos_sq_add_sin_sq θ

/-- Exact ray-line incidence for source $S$ when $R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem fanBeamSourcePos_ray_incidence {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det)
    (c θ u : ℝ) :
    (fanBeamSourcePos R_src c θ).1 * Real.cos (fanBeamNormalAngle R_src R_det θ u) +
        (fanBeamSourcePos R_src c θ).2 * Real.sin (fanBeamNormalAngle R_src R_det θ u) =
      fanBeamSignedOffset R_src R_det c u := by
  rw [fanBeamNormalAngle_apply, fanBeamSourcePos_fst, fanBeamSourcePos_snd,
    pair_dot_normal_add (-c) R_src θ (fanAngle R_src R_det u), cos_fanAngle hsrc hdet u,
    sin_fanAngle hsrc hdet u, fanBeamSignedOffset_apply]; ring

/-- Exact ray-line incidence for detector coordinate $P(u)$ when
$R_{\mathrm{src}}, R_{\mathrm{det}} > 0$. -/
theorem fanBeamDetectorPos_ray_incidence {R_src R_det : ℝ} (hsrc : 0 < R_src) (hdet : 0 < R_det)
    (c θ u : ℝ) :
    (fanBeamDetectorPos R_det c θ u).1 * Real.cos (fanBeamNormalAngle R_src R_det θ u) +
        (fanBeamDetectorPos R_det c θ u).2 * Real.sin (fanBeamNormalAngle R_src R_det θ u) =
      fanBeamSignedOffset R_src R_det c u := by
  have hd := pair_dot_normal_add (u - c) (-R_det) θ (fanAngle R_src R_det u)
  simp only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hd
  rw [fanBeamNormalAngle_apply, fanBeamDetectorPos_fst, fanBeamDetectorPos_snd, hd,
    cos_fanAngle hsrc hdet u, sin_fanAngle hsrc hdet u, fanBeamSignedOffset_apply]; ring

end FanBeamGeometry

/-! ### 2. Fan-Beam X-Ray Transform, Discretized Forward Matrix $A_c$, and Angular Symmetry -/

section ForwardOperatorAndSymmetry

/-- The 2D fan-beam X-ray transform $(\mathcal{P}_c f)(\theta, u) =
(\mathcal{R}f)(\varphi(\theta, u), p_c(u))$ under center-of-rotation offset $c$. -/
def fanBeamXRayTransform (R_src R_det c : ℝ) (f : ℝ × ℝ → ℝ) (θ u : ℝ) : ℝ :=
  planarRadonTransform f (fanBeamNormalAngle R_src R_det θ u) (fanBeamSignedOffset R_src R_det c u)
lemma fanBeamXRayTransform_def (R_src R_det c : ℝ) (f : ℝ × ℝ → ℝ) :
    fanBeamXRayTransform R_src R_det c f = fun θ u ↦
      planarRadonTransform f
        (fanBeamNormalAngle R_src R_det θ u) (fanBeamSignedOffset R_src R_det c u) := by rfl
@[simp, grind =] theorem fanBeamXRayTransform_apply (R_src R_det c : ℝ) (f : ℝ × ℝ → ℝ) (θ u : ℝ) :
    fanBeamXRayTransform R_src R_det c f θ u =
      planarRadonTransform f
        (fanBeamNormalAngle R_src R_det θ u) (fanBeamSignedOffset R_src R_det c u) := by rfl

/-- $2\pi$-periodicity of `fanBeamXRayTransform` in the gantry angle $\theta$. -/
theorem fanBeamXRayTransform_add_int_mul_two_pi (R_src R_det c : ℝ) (f : ℝ × ℝ → ℝ) (θ u : ℝ)
    (k : ℤ) :
    fanBeamXRayTransform R_src R_det c f (θ + k * (2 * Real.pi)) u =
      fanBeamXRayTransform R_src R_det c f θ u := by
  simp only [fanBeamXRayTransform_apply, fanBeamNormalAngle_apply, planarRadonTransform_apply]
  congr 1 with s
  rw [show θ + ↑k * (2 * Real.pi) + fanAngle R_src R_det u =
    (θ + fanAngle R_src R_det u) + ↑k * (2 * Real.pi) by ring]
  congr 1; ext <;> simp [planarRadonLinePoint_fst, planarRadonLinePoint_snd,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Shifted isotropic planar Gaussian centered at `center` with decay parameter $a$. -/
def shiftedPlanarGaussian (a : ℝ) (center p : ℝ × ℝ) : ℝ :=
  planarGaussian a (p.1 - center.1, p.2 - center.2)
lemma shiftedPlanarGaussian_def (a : ℝ) (center : ℝ × ℝ) : shiftedPlanarGaussian a center =
    fun p : ℝ × ℝ ↦ planarGaussian a (p.1 - center.1, p.2 - center.2) := by rfl
@[simp, grind =] theorem shiftedPlanarGaussian_apply (a : ℝ) (center p : ℝ × ℝ) :
    shiftedPlanarGaussian a center p = planarGaussian a (p.1 - center.1, p.2 - center.2) := by rfl
/-- Strict positivity of `shiftedPlanarGaussian` everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem shiftedPlanarGaussian_pos (a : ℝ) (center p : ℝ × ℝ) :
    0 < shiftedPlanarGaussian a center p := planarGaussian_pos a _

private lemma shiftedPlanarGaussian_planarRadonLinePoint (a : ℝ) (center : ℝ × ℝ) (φ p₀ s : ℝ) :
    shiftedPlanarGaussian a center (planarRadonLinePoint φ p₀ s) =
      planarGaussian a
        (planarRadonLinePoint φ (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ))
          (s - (-center.1 * Real.sin φ + center.2 * Real.cos φ))) := by
  rw [shiftedPlanarGaussian_apply]; congr 1; ext
  · simp only [planarRadonLinePoint_fst]; linear_combination center.1 * Real.cos_sq_add_sin_sq φ
  · simp only [planarRadonLinePoint_snd]; linear_combination center.2 * Real.cos_sq_add_sin_sq φ

/-- Line integrability of `shiftedPlanarGaussian a center` along every Radon line when $a > 0$. -/
theorem integrable_shiftedPlanarGaussian_planarRadonLinePoint {a : ℝ} (ha : 0 < a)
    (center : ℝ × ℝ) (φ p₀ : ℝ) :
    Integrable (fun s : ℝ ↦ shiftedPlanarGaussian a center (planarRadonLinePoint φ p₀ s)) := by
  simp_rw [shiftedPlanarGaussian_planarRadonLinePoint]
  exact (integrable_planarGaussian_planarRadonLinePoint ha φ
    (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ))).comp_sub_right
      (-center.1 * Real.sin φ + center.2 * Real.cos φ)

private lemma planarRadonTransform_shiftedPlanarGaussian_uncond (a : ℝ) (center : ℝ × ℝ)
    (φ p₀ : ℝ) :
    planarRadonTransform (shiftedPlanarGaussian a center) φ p₀ =
      Real.sqrt (Real.pi / a) *
        Real.exp (-a * (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ)) ^ 2) := by
  rw [planarRadonTransform_apply]; simp_rw [shiftedPlanarGaussian_planarRadonLinePoint]
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ planarGaussian a
      (planarRadonLinePoint φ (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ)) t)),
    ← planarRadonTransform_apply, planarRadonTransform_planarGaussian]

/-- Closed-form fan-beam X-ray transform of `shiftedPlanarGaussian a center` for $a > 0$. -/
theorem fanBeamXRayTransform_shiftedPlanarGaussian (R_src R_det c : ℝ) {a : ℝ} (ha : 0 < a)
    (center : ℝ × ℝ) (θ u : ℝ) :
    fanBeamXRayTransform R_src R_det c (shiftedPlanarGaussian a center) θ u =
      Real.sqrt (Real.pi / a) *
        Real.exp (-a * (fanBeamSignedOffset R_src R_det c u -
          (center.1 * Real.cos (fanBeamNormalAngle R_src R_det θ u) +
            center.2 * Real.sin (fanBeamNormalAngle R_src R_det θ u))) ^ 2) := by
  set φ := fanBeamNormalAngle R_src R_det θ u
  set p₀ := fanBeamSignedOffset R_src R_det c u
  rw [fanBeamXRayTransform_apply, planarRadonTransform_apply]
  simp_rw [shiftedPlanarGaussian_planarRadonLinePoint]
  rw [integral_sub_right_eq_self (fun t : ℝ ↦ planarGaussian a
      (planarRadonLinePoint φ (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ)) t)),
    ← planarRadonTransform_apply,
    (integrable_and_planarRadonTransform_planarGaussian ha φ
      (p₀ - (center.1 * Real.cos φ + center.2 * Real.sin φ))).2.1]

/-- Discretized $m \times n$ fan-beam forward projection matrix $A_c$ for shifted Gaussian basis
functions along rays $(\theta_i, u_i)$. -/
def fanBeamGaussianMatrix {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (c : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fanBeamXRayTransform R_src R_det c
      (shiftedPlanarGaussian (a j) (centers j)) (rays i).1 (rays i).2
lemma fanBeamGaussianMatrix_def {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (c : ℝ) :
    fanBeamGaussianMatrix R_src R_det a centers rays c = Matrix.of fun i j ↦
      fanBeamXRayTransform R_src R_det c
        (shiftedPlanarGaussian (a j) (centers j)) (rays i).1 (rays i).2 := by rfl
@[simp, grind =] theorem fanBeamGaussianMatrix_apply {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (c : ℝ) (i : Fin m) (j : Fin n) :
    fanBeamGaussianMatrix R_src R_det a centers rays c i j =
      fanBeamXRayTransform R_src R_det c
        (shiftedPlanarGaussian (a j) (centers j)) (rays i).1 (rays i).2 := by rfl

/-- Entrywise strict positivity of `fanBeamGaussianMatrix` when $a_j > 0$ for all $j$. -/
theorem fanBeamGaussianMatrix_pos {m n : ℕ} (R_src R_det : ℝ) {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, 0 < a j) (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (c : ℝ)
    (i : Fin m) (j : Fin n) : 0 < fanBeamGaussianMatrix R_src R_det a centers rays c i j := by
  rw [fanBeamGaussianMatrix_apply,
    fanBeamXRayTransform_shiftedPlanarGaussian R_src R_det c (ha j) (centers j)
      (rays i).1 (rays i).2]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (ha j))) (Real.exp_pos _)

/-- Superposition linearity of $(A_c x)_i$ with `fanBeamXRayTransform` when $\forall j, a_j > 0$. -/
theorem toEuclideanLin_fanBeamGaussianMatrix_apply {m n : ℕ} (R_src R_det : ℝ) {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, 0 < a j) (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((fanBeamGaussianMatrix R_src R_det a centers rays c).toEuclideanLin x) i =
      fanBeamXRayTransform R_src R_det c
        (fun p ↦ ∑ j : Fin n, x j * shiftedPlanarGaussian (a j) (centers j) p)
        (rays i).1 (rays i).2 := by
  set φ := fanBeamNormalAngle R_src R_det (rays i).1 (rays i).2
  set p₀ := fanBeamSignedOffset R_src R_det c (rays i).2
  rw [fanBeamXRayTransform_apply, planarRadonTransform_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (fun s : ℝ ↦
      x j * shiftedPlanarGaussian (a j) (centers j) (planarRadonLinePoint φ p₀ s)) := fun j _ ↦
    (integrable_shiftedPlanarGaussian_planarRadonLinePoint (ha j) (centers j) φ p₀).const_mul (x j)
  rw [integral_finsetSum Finset.univ hint]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    fanBeamGaussianMatrix_apply, fanBeamXRayTransform_apply, planarRadonTransform_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_comm]

/-- Entrywise real-analytic ($C^\omega$) smoothness of $c \mapsto A_c(i, j)$. -/
theorem contDiff_fanBeamGaussianMatrix_apply {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) (i : Fin m) (j : Fin n) :
    ContDiff ℝ ⊤ (fun c : ℝ ↦ fanBeamGaussianMatrix R_src R_det a centers rays c i j) := by
  set φ := fanBeamNormalAngle R_src R_det (rays i).1 (rays i).2
  let q : ℝ → ℝ := fun c ↦ -a j * (((rays i).2 * R_src - c * (R_src + R_det)) /
    Real.sqrt ((rays i).2 ^ 2 + (R_src + R_det) ^ 2) -
      ((centers j).1 * Real.cos φ + (centers j).2 * Real.sin φ)) ^ 2
  have hq : ContDiff ℝ ⊤ q := by fun_prop
  have heq : (fun c : ℝ ↦ fanBeamGaussianMatrix R_src R_det a centers rays c i j) =
      fun c : ℝ ↦ Real.sqrt (Real.pi / a j) * Real.exp (q c) := by
    ext c; rw [fanBeamGaussianMatrix_apply, fanBeamXRayTransform_apply,
      planarRadonTransform_shiftedPlanarGaussian_uncond, fanBeamSignedOffset_apply]
  rw [heq]; exact contDiff_const.mul (Real.contDiff_exp.comp hq)

open scoped Matrix.Norms.Elementwise in
/-- Smoothness (`ContDiff ℝ ⊤`) of the forward projection operator $c \mapsto A_c$. -/
theorem contDiff_fanBeamGaussianMatrix {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) :
    ContDiff ℝ ⊤ (fun c : ℝ ↦ fanBeamGaussianMatrix R_src R_det a centers rays c) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
    contDiff_fanBeamGaussianMatrix_apply R_src R_det a centers rays i j

/-- Continuity of the forward projection operator $c \mapsto A_c$. -/
theorem continuous_fanBeamGaussianMatrix {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) :
    Continuous (fun c : ℝ ↦ fanBeamGaussianMatrix R_src R_det a centers rays c) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (contDiff_fanBeamGaussianMatrix_apply R_src R_det a centers rays i j).continuous

/-- Borel measurability of the forward projection operator $c \mapsto A_c$. -/
theorem measurable_fanBeamGaussianMatrix {m n : ℕ} (R_src R_det : ℝ) (a : Fin n → ℝ)
    (centers : Fin n → ℝ × ℝ) (rays : Fin m → ℝ × ℝ) :
    Measurable (fun c : ℝ ↦ fanBeamGaussianMatrix R_src R_det a centers rays c) :=
  (continuous_fanBeamGaussianMatrix R_src R_det a centers rays).measurable

/-- Genuine nonlinearity of $c \mapsto A_c$ on the SparseBeads distances ($R_{\mathrm{src}} = 122$,
$R_{\mathrm{det}} = 1400$): no affine matrix family $M_0 + c \cdot M_1$ equals $A_c$ for all $c$. -/
theorem not_affine_fanBeamGaussianMatrix_sparseBeads :
    ¬ ∃ M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ, ∀ c : ℝ,
      fanBeamGaussianMatrix 122 1400 (fun _ : Fin 2 ↦ (1 : ℝ))
        ![((0 : ℝ), (0 : ℝ)), (1, 0)] ![((0 : ℝ), (0 : ℝ)), (Real.pi / 2, 0)] c = M₀ + c • M₁ := by
  rintro ⟨M₀, M₁, hM⟩
  have eval_entry (c : ℝ) : fanBeamGaussianMatrix 122 1400 (fun _ : Fin 2 ↦ (1 : ℝ))
      ![((0 : ℝ), (0 : ℝ)), (1, 0)] ![((0 : ℝ), (0 : ℝ)), (Real.pi / 2, 0)] c 0 0 =
      Real.sqrt Real.pi * Real.exp (-c ^ 2) := by
    rw [fanBeamGaussianMatrix_apply,
      fanBeamXRayTransform_shiftedPlanarGaussian 122 1400 c zero_lt_one _ _ _]
    simp only [Matrix.cons_val_zero, fanBeamSignedOffset_zero_eq_neg (by norm_num : (0 : ℝ) < 122)
      (by norm_num : (0 : ℝ) < 1400) c, div_one, zero_mul, add_zero, sub_zero]; ring_nf
  have h0 := congr_fun (congr_fun (hM 0) 0) 0
  have h1 := congr_fun (congr_fun (hM 1) 0) 0
  have hm1 := congr_fun (congr_fun (hM (-1)) 0) 0
  rw [eval_entry 0] at h0; rw [eval_entry 1] at h1; rw [eval_entry (-1)] at hm1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_pow two_ne_zero, neg_zero,
    Real.exp_zero, mul_one, zero_mul, add_zero, one_pow, one_mul, even_two.neg_pow, neg_one_mul]
    at h0 h1 hm1
  have hexp1 : Real.exp (-1) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne' (by linarith)
  exact (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)).ne hexp1

/-- Full $360^\circ$ conjugate-ray symmetry at $c = 0$: $(\theta + \pi + 2\gamma(u), -u)$ has the
same fan-beam X-ray transform as $(\theta, u)$. -/
theorem fanBeamXRayTransform_conjugate_ray (R_src R_det : ℝ) (f : ℝ × ℝ → ℝ) (θ u : ℝ) :
    fanBeamXRayTransform R_src R_det 0 f (θ + Real.pi + 2 * fanAngle R_src R_det u) (-u) =
      fanBeamXRayTransform R_src R_det 0 f θ u := by
  rw [fanBeamXRayTransform_apply, fanBeamXRayTransform_apply]
  have hangle : fanBeamNormalAngle R_src R_det (θ + Real.pi + 2 * fanAngle R_src R_det u) (-u) =
      fanBeamNormalAngle R_src R_det θ u + Real.pi := by
    rw [fanBeamNormalAngle_apply, fanBeamNormalAngle_apply, fanAngle_neg]; ring
  have hoffset : fanBeamSignedOffset R_src R_det 0 (-u) = -fanBeamSignedOffset R_src R_det 0 u := by
    simp only [fanBeamSignedOffset_apply, zero_mul, sub_zero, even_two.neg_pow, neg_mul, neg_div]
  rw [hangle, hoffset, planarRadonTransform_add_pi_neg]

/-- Every $(\theta, u)$ admits a $2\pi$-shifted conjugate angle $\theta' \in [0, 2\pi)$ reversing
the ray normal and preserving `fanBeamXRayTransform` at $c = 0$. -/
theorem exists_conjugate_ray_mem_Ico_two_pi (R_src R_det : ℝ) (f : ℝ × ℝ → ℝ) (θ u : ℝ) :
    ∃ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      (∃ k : ℤ, θ' = θ + Real.pi + 2 * fanAngle R_src R_det u + k * (2 * Real.pi)) ∧
      planarUnitNormal (fanBeamNormalAngle R_src R_det θ' (-u)) =
        -planarUnitNormal (fanBeamNormalAngle R_src R_det θ u) ∧
      fanBeamXRayTransform R_src R_det 0 f θ' (-u) = fanBeamXRayTransform R_src R_det 0 f θ u := by
  set α := θ + Real.pi + 2 * fanAngle R_src R_det u
  set θ' := toIcoMod Real.two_pi_pos 0 α
  have hmem : θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 α
  set k : ℤ := -toIcoDiv Real.two_pi_pos 0 α
  have hk : θ' = α + k * (2 * Real.pi) := by
    have hsub := toIcoMod_sub_self_eq_mul Real.two_pi_pos 0 α
    simp only [k, Int.cast_neg, neg_mul] at hsub ⊢; linarith
  refine ⟨θ', hmem, ⟨k, hk⟩, ?_, ?_⟩
  · rw [show fanBeamNormalAngle R_src R_det θ' (-u) =
      (fanBeamNormalAngle R_src R_det θ u + Real.pi) + k * (2 * Real.pi) by
        rw [hk, fanBeamNormalAngle_apply, fanBeamNormalAngle_apply, fanAngle_neg]; ring]
    ext <;> simp [planarUnitNormal_fst, planarUnitNormal_snd, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
  · rw [hk, fanBeamXRayTransform_add_int_mul_two_pi, fanBeamXRayTransform_conjugate_ray]

/-- Fast-scan $[0^\circ, 210^\circ] = [0, 7\pi / 6]$ breakdown: at $(\theta, u) = (\pi / 2, 0)$, no
gantry angle $\theta' \in [0, 7\pi / 6]$ yields the antipodal normal. -/
theorem not_exists_antipodal_normal_fastScan_Icc (R_src R_det : ℝ) :
    ¬ ∃ θ' ∈ Set.Icc (0 : ℝ) (7 * Real.pi / 6),
      planarUnitNormal (fanBeamNormalAngle R_src R_det θ' 0) =
        -planarUnitNormal (fanBeamNormalAngle R_src R_det (Real.pi / 2) 0) := by
  rintro ⟨θ', ⟨h0, h76⟩, heq⟩
  rw [fanBeamNormalAngle_zero, fanBeamNormalAngle_zero] at heq
  have hcos : Real.cos θ' = 0 := by simpa [planarUnitNormal_fst] using congr_arg Prod.fst heq
  have hsin : Real.sin θ' = -1 := by simpa [planarUnitNormal_snd] using congr_arg Prod.snd heq
  rcases le_or_gt θ' Real.pi with hle_pi | hgt_pi
  · linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hle_pi]
  · have hcos_pos : 0 < Real.cos (θ' - Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_neg := Real.cos_add_pi (θ' - Real.pi)
    rw [sub_add_cancel] at hcos_neg; linarith

end ForwardOperatorAndSymmetry

/-! ### 3. Nonnegative Tikhonov Reconstruction and FISTA Convergence -/

section NonnegativeOrthant

/-- The nonnegative orthant $\{x \in \mathbb{R}^n \mid \forall i,\, 0 \le x_i\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
def ctNonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i}
lemma ctNonnegOrthant_def (n : ℕ) :
    ctNonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} := by rfl
@[simp, grind =] theorem mem_ctNonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ctNonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x i := by rfl
/-- The origin belongs to `ctNonnegOrthant n`. -/
theorem zero_mem_ctNonnegOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ ctNonnegOrthant n :=
  fun _ ↦ le_rfl
/-- Nonemptiness of `ctNonnegOrthant n`. -/
theorem ctNonnegOrthant_nonempty (n : ℕ) : (ctNonnegOrthant n).Nonempty :=
  ⟨0, zero_mem_ctNonnegOrthant n⟩

/-- Closedness of `ctNonnegOrthant n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_ctNonnegOrthant (n : ℕ) : IsClosed (ctNonnegOrthant n) := by
  have heq : ctNonnegOrthant n =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ici 0 := by ext x; simp
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)

/-- Closure of `ctNonnegOrthant n` under vector addition. -/
theorem add_mem_ctNonnegOrthant {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ctNonnegOrthant n) (hy : y ∈ ctNonnegOrthant n) : x + y ∈ ctNonnegOrthant n :=
  fun i ↦ add_nonneg (hx i) (hy i)
/-- Closure of `ctNonnegOrthant n` under nonnegative scalar multiplication. -/
theorem smul_mem_ctNonnegOrthant {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ctNonnegOrthant n) : c • x ∈ ctNonnegOrthant n := fun i ↦ mul_nonneg hc (hx i)
/-- Convexity of `ctNonnegOrthant n`. -/
theorem convex_ctNonnegOrthant (n : ℕ) : Convex ℝ (ctNonnegOrthant n) :=
  fun _ hx _ hy _ _ ha hb _ ↦
    add_mem_ctNonnegOrthant (smul_mem_ctNonnegOrthant ha hx) (smul_mem_ctNonnegOrthant hb hy)

/-- Bundled convex cone structure on `ctNonnegOrthant n`. -/
def ctNonnegCone (n : ℕ) : ConvexCone ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := ctNonnegOrthant n
  smul_mem' _ hc _ hx := smul_mem_ctNonnegOrthant hc.le hx
  add_mem' _ hx _ hy := add_mem_ctNonnegOrthant hx hy
lemma ctNonnegCone_def (n : ℕ) :
    (ctNonnegCone n : Set (EuclideanSpace ℝ (Fin n))) = ctNonnegOrthant n := by rfl
@[simp] theorem mem_ctNonnegCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ctNonnegCone n ↔ x ∈ ctNonnegOrthant n := by rfl

/-- Coordinatewise nonnegative truncation $(P_+(x))_i = \max(x_i, 0)$ onto `ctNonnegOrthant n`. -/
def ctOrthantProj {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max (x i) 0
lemma ctOrthantProj_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ctOrthantProj x = WithLp.toLp 2 fun i ↦ max (x i) 0 := by rfl
@[simp, grind =] theorem ctOrthantProj_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ctOrthantProj x i = max (x i) 0 := by rfl
/-- Every projected vector `ctOrthantProj x` belongs to `ctNonnegOrthant n`. -/
theorem ctOrthantProj_mem_ctNonnegOrthant {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ctOrthantProj x ∈ ctNonnegOrthant n := fun i ↦ le_max_right (x i) 0
/-- Fixed-point characterization: `ctOrthantProj x = x` iff `x ∈ ctNonnegOrthant n`. -/
@[simp] theorem ctOrthantProj_eq_self_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    ctOrthantProj x = x ↔ x ∈ ctNonnegOrthant n :=
  ⟨fun h i ↦ by rw [← h, ctOrthantProj_apply]; exact le_max_right _ _,
    fun hx ↦ by ext i; exact max_eq_left (hx i)⟩

/-- Metric-projection obtuse-angle inequality for `ctOrthantProj` on `ctNonnegOrthant n`. -/
theorem inner_sub_ctOrthantProj_le_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ctNonnegOrthant n) :
    ⟪x - ctOrthantProj x, z - ctOrthantProj x⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ctOrthantProj_apply]
  rcases le_or_gt 0 (x i) with hxi | hxi
  · rw [max_eq_left hxi, sub_self, mul_zero]
  · rw [max_eq_right hxi.le, sub_zero, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hz i) hxi.le

/-- Extended-real convex indicator of `ctNonnegOrthant n` ($0$ inside, $\top$ outside). -/
def ctNonnegIndicator (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical exact if x ∈ ctNonnegOrthant n then 0 else ⊤
lemma ctNonnegIndicator_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ctNonnegIndicator n x =
    @ite EReal (x ∈ ctNonnegOrthant n) (Classical.propDecidable _) 0 ⊤ := by rfl
/-- Evaluation of `ctNonnegIndicator` on `ctNonnegOrthant n`. -/
theorem ctNonnegIndicator_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ctNonnegOrthant n) : ctNonnegIndicator n x = 0 := by
  rw [ctNonnegIndicator_def]; simp [hx]
/-- Evaluation of `ctNonnegIndicator` outside `ctNonnegOrthant n`. -/
theorem ctNonnegIndicator_of_notMem {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ ctNonnegOrthant n) : ctNonnegIndicator n x = ⊤ := by
  rw [ctNonnegIndicator_def]; simp [hx]
@[simp, grind =] theorem ctNonnegIndicator_eq_top_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    ctNonnegIndicator n x = ⊤ ↔ x ∉ ctNonnegOrthant n := by
  rw [ctNonnegIndicator_def]; split_ifs with hx <;> simp [hx]
/-- Non-infinite value characterization of `ctNonnegIndicator`. -/
@[grind =] theorem ctNonnegIndicator_ne_top_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    ctNonnegIndicator n x ≠ ⊤ ↔ x ∈ ctNonnegOrthant n := by
  rw [ne_eq, ctNonnegIndicator_eq_top_iff, Classical.not_not]
@[simp, grind =] theorem toReal_ctNonnegIndicator (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (ctNonnegIndicator n x).toReal = 0 := by rw [ctNonnegIndicator_def]; split_ifs <;> simp

/-- Properness of `ctNonnegIndicator n`. -/
theorem isProper_ctNonnegIndicator (n : ℕ) : TauCeti.IsProper (ctNonnegIndicator n) :=
  TauCeti.isProper_iff.mpr ⟨fun x ↦ by rw [ctNonnegIndicator_def]; split_ifs <;> simp,
    0, ctNonnegIndicator_ne_top_iff.mpr (zero_mem_ctNonnegOrthant n)⟩

/-- Epigraph convexity of `ctNonnegIndicator n`. -/
theorem convex_epigraph_ctNonnegIndicator (n : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ctNonnegIndicator n p.1 ≤ p.2} := by
  rintro ⟨x, a⟩ hxa ⟨y, b⟩ hyb t₁ t₂ ht₁ ht₂ ht
  simp only [Set.mem_ofPred_eq] at hxa hyb ⊢
  have hx := ctNonnegIndicator_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top a) hxa)
  have hy := ctNonnegIndicator_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top b) hyb)
  rw [ctNonnegIndicator_of_mem hx] at hxa; rw [ctNonnegIndicator_of_mem hy] at hyb
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
    ctNonnegIndicator_of_mem (convex_ctNonnegOrthant n hx hy ht₁ ht₂ ht)]
  exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ht₁ (EReal.coe_nonneg.mp hxa))
    (mul_nonneg ht₂ (EReal.coe_nonneg.mp hyb)))

/-- Lower semicontinuity of `ctNonnegIndicator n`. -/
theorem lowerSemicontinuous_ctNonnegIndicator (n : ℕ) :
    LowerSemicontinuous (ctNonnegIndicator n) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · convert isClosed_univ; ext x; simp
  · rcases lt_or_ge y 0 with hy_neg | hy_nonneg
    · convert isClosed_empty; ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      rw [ctNonnegIndicator_def]; split_ifs
      · exact not_le_of_gt hy_neg
      · exact not_le_of_gt (lt_top_iff_ne_top.mpr hy_top)
    · convert isClosed_ctNonnegOrthant n; ext x; simp only [mem_preimage, mem_Iic]
      by_cases hx : x ∈ ctNonnegOrthant n
      · simp [ctNonnegIndicator_of_mem hx, hx, hy_nonneg]
      · simp [ctNonnegIndicator_of_notMem hx, hx, hy_top]

/-- `ctOrthantProj` is the exact proximal operator of `ctNonnegIndicator n` ($\gamma > 0$). -/
theorem proximalMap_ctNonnegIndicator {n : ℕ} {γ : ℝ≥0} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (ctNonnegIndicator n) γ x = ctOrthantProj x := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_ctNonnegIndicator n)
    (convex_epigraph_ctNonnegIndicator n) (lowerSemicontinuous_ctNonnegIndicator n) hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_ctNonnegIndicator n)
      (convex_epigraph_ctNonnegIndicator n) hγ]
  have hp_top := ctNonnegIndicator_ne_top_iff.mpr (ctOrthantProj_mem_ctNonnegOrthant x)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (EuclideanSpace ℝ (Fin n)))
    (isProper_ctNonnegIndicator n).ne_bot hp_top).2 fun z hz ↦ ?_
  rw [toReal_ctNonnegIndicator, toReal_ctNonnegIndicator, zero_add, innerₗ_apply_apply,
    real_inner_smul_right, real_inner_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (NNReal.coe_nonneg γ))
    (inner_sub_ctOrthantProj_le_zero x (ctNonnegIndicator_ne_top_iff.mp hz))

/-- Proximal-gradient step with `ctNonnegIndicator n` ($\gamma > 0$) equals
`ctOrthantProj (x - γ • g x)`. -/
theorem proxGradStep_ctNonnegIndicator {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {γ : ℝ≥0} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proxGradStep g (ctNonnegIndicator n) γ x = ctOrthantProj (x - (γ : ℝ) • g x) := by
  rw [TauCeti.proxGradStep_def, proximalMap_ctNonnegIndicator hγ]

end NonnegativeOrthant

section TikhonovAndFista

variable {m n : ℕ}

/-- Forward/back-projection Hilbert adjoint identity $\langle M x, y \rangle_{\mathbb{R}} =
\langle x, M^{\mathsf{T}} y \rangle_{\mathbb{R}}$. -/
theorem inner_toEuclideanLin_eq_transpose (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tikhonov-regularized least-squares objective $J_{M, b, \alpha}(x) = \|M x - b\|_2^2 +
\alpha \|x\|_2^2$. -/
def tikhonovReconObj (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖M.toEuclideanLin x - b‖ ^ 2 + α * ‖x‖ ^ 2
lemma tikhonovReconObj_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    tikhonovReconObj M b α = fun x ↦ ‖M.toEuclideanLin x - b‖ ^ 2 + α * ‖x‖ ^ 2 := by rfl
@[simp, grind =] theorem tikhonovReconObj_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovReconObj M b α x = ‖M.toEuclideanLin x - b‖ ^ 2 + α * ‖x‖ ^ 2 := by rfl

/-- Gradient $\nabla J_{M, b, \alpha}(x) = 2(M^{\mathsf{T}}(M x - b) + \alpha x)$ of
`tikhonovReconObj`. -/
def tikhonovReconGrad (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • (Mᵀ.toEuclideanLin (M.toEuclideanLin x - b) + α • x)
lemma tikhonovReconGrad_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    tikhonovReconGrad M b α =
      fun x ↦ (2 : ℝ) • (Mᵀ.toEuclideanLin (M.toEuclideanLin x - b) + α • x) := by rfl
@[simp, grind =] theorem tikhonovReconGrad_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovReconGrad M b α x =
      (2 : ℝ) • (Mᵀ.toEuclideanLin (M.toEuclideanLin x - b) + α • x) := by rfl

/-- Gradient smoothness constant $L_{M, \alpha} = 2(\|M\|_{2 \to 2}^2 + \alpha)$ of
`tikhonovReconObj`. -/
def tikhonovLipschitzConst (M : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) : ℝ :=
  2 * (‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + α)
lemma tikhonovLipschitzConst_def (M : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    tikhonovLipschitzConst M α = 2 * (‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + α) := by rfl
@[simp, grind =] theorem tikhonovLipschitzConst_apply (M : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    tikhonovLipschitzConst M α = 2 * (‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + α) := by rfl
/-- Strict positivity of `tikhonovLipschitzConst M α` when $\alpha > 0$. -/
theorem tikhonovLipschitzConst_pos (M : Matrix (Fin m) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) :
    0 < tikhonovLipschitzConst M α := by rw [tikhonovLipschitzConst_apply]; positivity

/-- Exact second-order Taylor identity for `tikhonovReconObj`. -/
theorem tikhonovReconObj_eq_add_inner_add (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    tikhonovReconObj M b α y = tikhonovReconObj M b α x + ⟪tikhonovReconGrad M b α x, y - x⟫_ℝ +
      ‖M.toEuclideanLin (y - x)‖ ^ 2 + α * ‖y - x‖ ^ 2 := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  have hMy : M.toEuclideanLin y - b = (M.toEuclideanLin x - b) + M.toEuclideanLin (y - x) := by
    nth_rw 1 [hy]; rw [map_add]; abel
  have hx_norm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    nth_rw 1 [hy]; exact norm_add_sq_real x (y - x)
  have hM_norm : ‖M.toEuclideanLin y - b‖ ^ 2 = ‖M.toEuclideanLin x - b‖ ^ 2 +
      2 * ⟪M.toEuclideanLin x - b, M.toEuclideanLin (y - x)⟫_ℝ +
      ‖M.toEuclideanLin (y - x)‖ ^ 2 := by
    rw [hMy]; exact norm_add_sq_real (M.toEuclideanLin x - b) (M.toEuclideanLin (y - x))
  have hadj : ⟪M.toEuclideanLin x - b, M.toEuclideanLin (y - x)⟫_ℝ =
      ⟪Mᵀ.toEuclideanLin (M.toEuclideanLin x - b), y - x⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, real_inner_comm]
  rw [tikhonovReconObj_apply, tikhonovReconObj_apply, tikhonovReconGrad_apply, hM_norm, hx_norm,
    hadj, real_inner_smul_left, inner_add_left, real_inner_smul_left]; ring

/-- Quadratic smoothness upper bound for `tikhonovReconObj` with any $L \ge L_{M, \alpha}$. -/
theorem tikhonovReconObj_le_add_inner_add_div (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {L : ℝ} (hL : tikhonovLipschitzConst M α ≤ L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    tikhonovReconObj M b α y ≤
      tikhonovReconObj M b α x + ⟪tikhonovReconGrad M b α x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  rw [tikhonovReconObj_eq_add_inner_add M b α x y]
  have hop : ‖M.toEuclideanLin (y - x)‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y - x‖ :=
    M.toEuclideanLin.toContinuousLinearMap.le_opNorm (y - x)
  have hop_sq : ‖M.toEuclideanLin (y - x)‖ ^ 2 ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖y - x‖ ^ 2 := by
    have hmul := pow_le_pow_left₀ (norm_nonneg (M.toEuclideanLin (y - x))) hop 2
    rwa [mul_pow] at hmul
  rw [tikhonovLipschitzConst_apply] at hL
  linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg ‖y - x‖)]

/-- Strong convexity tangent-paraboloid inequality for `tikhonovReconObj`. -/
theorem tikhonovReconObj_strong_convex_ineq (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    tikhonovReconObj M b α x + ⟪tikhonovReconGrad M b α x, y - x⟫_ℝ + α * ‖y - x‖ ^ 2 ≤
      tikhonovReconObj M b α y := by
  rw [tikhonovReconObj_eq_add_inner_add M b α x y]; linarith [sq_nonneg ‖M.toEuclideanLin (y - x)‖]

/-- Convexity of `tikhonovReconObj M b α` on `Set.univ` for $\alpha \ge 0$. -/
theorem convexOn_tikhonovReconObj (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 ≤ α) : ConvexOn ℝ Set.univ (tikhonovReconObj M b α) :=
  TauCeti.convexOn_univ_of_forall_add_inner_le fun x y ↦ by
    linarith [tikhonovReconObj_strong_convex_ineq M b α x y, mul_nonneg hα (sq_nonneg ‖y - x‖)]

private lemma norm_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {t₁ t₂ : ℝ} (ht : t₁ + t₂ = 1) :
    ‖t₁ • u + t₂ • v‖ ^ 2 = t₁ * ‖u‖ ^ 2 + t₂ * ‖v‖ ^ 2 - t₁ * t₂ * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have ht1 : t₁ ^ 2 = t₁ * (1 - t₂) := by linear_combination t₁ * ht
  have ht2 : t₂ ^ 2 = t₂ * (1 - t₁) := by linear_combination t₂ * ht
  linear_combination (‖u‖ ^ 2) * ht1 + (‖v‖ ^ 2) * ht2

/-- Strict convexity of `tikhonovReconObj M b α` on `Set.univ` when $\alpha > 0$. -/
theorem strictConvexOn_tikhonovReconObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ Set.univ (tikhonovReconObj M b α) := by
  refine ⟨convex_univ, fun x _ y _ hxy t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [tikhonovReconObj_apply, smul_eq_mul]
  have hM : M.toEuclideanLin (t₁ • x + t₂ • y) - b =
      t₁ • (M.toEuclideanLin x - b) + t₂ • (M.toEuclideanLin y - b) := by
    calc M.toEuclideanLin (t₁ • x + t₂ • y) - b
        = t₁ • M.toEuclideanLin x + t₂ • M.toEuclideanLin y - (t₁ + t₂) • b := by
          rw [map_add, map_smul, map_smul, ht, one_smul]
      _ = t₁ • (M.toEuclideanLin x - b) + t₂ • (M.toEuclideanLin y - b) := by module
  have hM_sub : (M.toEuclideanLin x - b) - (M.toEuclideanLin y - b) = M.toEuclideanLin (x - y) := by
    rw [sub_sub_sub_cancel_right, map_sub]
  rw [hM, norm_combo_sq _ _ ht, hM_sub, norm_combo_sq x y ht]
  linarith [mul_pos (mul_pos ht₁ ht₂)
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖M.toEuclideanLin (x - y)‖)
      (mul_pos hα (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))))]

/-- Quadratic lower bound $\alpha \|x\|_2^2 \le J_{M, b, \alpha}(x)$. -/
theorem mul_norm_sq_le_tikhonovReconObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    α * ‖x‖ ^ 2 ≤ tikhonovReconObj M b α x := by
  rw [tikhonovReconObj_apply]; linarith [sq_nonneg ‖M.toEuclideanLin x - b‖]

/-- Coercivity of `tikhonovReconObj M b α` at infinity when $\alpha > 0$. -/
theorem tendsto_tikhonovReconObj_cobounded_atTop (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    Tendsto (tikhonovReconObj M b α) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
  tendsto_atTop_mono (mul_norm_sq_le_tikhonovReconObj M b α)
    (Tendsto.const_mul_atTop hα ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop))

/-- Continuity of `tikhonovReconObj`. -/
theorem continuous_tikhonovReconObj (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) : Continuous (tikhonovReconObj M b α) := by
  have heq : tikhonovReconObj M b α = fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖M.toEuclideanLin.toContinuousLinearMap x - b‖ ^ 2 + α * ‖x‖ ^ 2 := rfl
  rw [heq]; fun_prop

/-- First-order variational inequality characterization of minimizers on `ctNonnegOrthant n`
($\alpha \ge 0$). -/
theorem isMinOn_tikhonovReconObj_iff_variational (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ ctNonnegOrthant n) :
    IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) xStar ↔
      ∀ y ∈ ctNonnegOrthant n, 0 ≤ ⟪tikhonovReconGrad M b α xStar, y - xStar⟫_ℝ := by
  rw [isMinOn_iff]; refine ⟨fun hmin y hy ↦ ?_, fun hvi y hy ↦ ?_⟩
  · by_contra! hlt
    set δ := -⟪tikhonovReconGrad M b α xStar, y - xStar⟫_ℝ
    have hδ : 0 < δ := neg_pos.mpr hlt
    set C := ‖M.toEuclideanLin (y - xStar)‖ ^ 2 + α * ‖y - xStar‖ ^ 2
    have hC : 0 ≤ C := add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg _))
    set t := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
    set w := (1 - t) • xStar + t • y
    have hw_sub : w - xStar = t • (y - xStar) := by simp only [w]; module
    have hmin_w := hmin w (convex_ctNonnegOrthant n hxStar hy h1t ht_pos.le (sub_add_cancel 1 t))
    rw [tikhonovReconObj_eq_add_inner_add M b α xStar w, hw_sub, real_inner_smul_right,
      map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, mul_pow] at hmin_w
    have hle : t * δ ≤ t ^ 2 * C := by simp only [δ, C]; linarith
    have hδ_le : δ ≤ t * C := le_of_mul_le_mul_left (by nlinarith) ht_pos
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  · linarith [tikhonovReconObj_strong_convex_ineq M b α xStar y, hvi y hy,
      mul_nonneg hα (sq_nonneg ‖y - xStar‖)]

/-- Quadratic growth bound around any minimizer on `ctNonnegOrthant n` ($\alpha \ge 0$). -/
theorem mul_norm_sub_sq_le_tikhonovReconObj_sub (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α)
    {xStar y : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ ctNonnegOrthant n)
    (hmin : IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) xStar)
    (hy : y ∈ ctNonnegOrthant n) :
    α * ‖y - xStar‖ ^ 2 ≤ tikhonovReconObj M b α y - tikhonovReconObj M b α xStar := by
  linarith [(isMinOn_tikhonovReconObj_iff_variational M b hα hxStar).mp hmin y hy,
    tikhonovReconObj_strong_convex_ineq M b α xStar y]

/-- KKT complementarity characterization of nonnegative Tikhonov minimizers ($\alpha \ge 0$). -/
theorem mem_and_isMinOn_tikhonovReconObj_iff_kkt (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ ctNonnegOrthant n ∧ IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) x) ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, 0 ≤ tikhonovReconGrad M b α x i) ∧
        (∀ i : Fin n, x i * tikhonovReconGrad M b α x i = 0) := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun ⟨hx, hgrad, hcomp⟩ ↦ ?_⟩
  · have hvi := (isMinOn_tikhonovReconObj_iff_variational M b hα hx).mp hmin
    have hgrad_nonneg : ∀ i : Fin n, 0 ≤ tikhonovReconGrad M b α x i := fun i ↦ by
      let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
      have hei_mem : x + ei ∈ ctNonnegOrthant n := fun j ↦ by
        simp only [PiLp.add_apply, ei, PiLp.single_apply]; split_ifs <;> linarith [hx j]
      have htest := hvi (x + ei) hei_mem
      rw [add_sub_cancel_left, real_inner_comm, EuclideanSpace.inner_single_left] at htest
      simpa using htest
    have hcomp : ∀ i : Fin n, x i * tikhonovReconGrad M b α x i = 0 := by
      have h0 := hvi 0 (zero_mem_ctNonnegOrthant n)
      rw [zero_sub, inner_neg_right, Right.nonneg_neg_iff, PiLp.inner_apply] at h0
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ x j * tikhonovReconGrad M b α x j := fun j _ ↦ mul_nonneg (hx j) (hgrad_nonneg j)
      have hsum_eq : (∑ j : Fin n, x j * tikhonovReconGrad M b α x j) = 0 :=
        le_antisymm (by simpa only [RCLike.inner_apply, conj_trivial] using h0)
          (Finset.sum_nonneg hnonneg)
      exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq i (Finset.mem_univ i)
    exact ⟨hx, hgrad_nonneg, hcomp⟩
  · have hx_mem : x ∈ ctNonnegOrthant n := hx
    refine ⟨hx_mem, (isMinOn_tikhonovReconObj_iff_variational M b hα hx_mem).mpr fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    rw [sub_mul, hcomp i, sub_zero]; exact mul_nonneg (hy i) (hgrad i)

/-- Global existence and uniqueness of the nonnegative Tikhonov minimizer on `ctNonnegOrthant n`
for $\alpha > 0$. -/
theorem existsUnique_tikhonovReconMinimizer (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      x ∈ ctNonnegOrthant n ∧ IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) x := by
  set R := Real.sqrt (tikhonovReconObj M b α 0 / α)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hf0_nonneg : 0 ≤ tikhonovReconObj M b α 0 := by rw [tikhonovReconObj_apply]; positivity
  have hR_sq : α * R ^ 2 = tikhonovReconObj M b α 0 := by
    rw [Real.sq_sqrt (div_nonneg hf0_nonneg hα.le), mul_div_cancel₀ _ hα.ne']
  set K : Set (EuclideanSpace ℝ (Fin n)) := ctNonnegOrthant n ∩ Metric.closedBall 0 R
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
    ⟨zero_mem_ctNonnegOrthant n, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨xStar, hxStarK, hxStarMinK⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).inter_left
      (isClosed_ctNonnegOrthant n)).exists_isMinOn ⟨0, h0K⟩
      (continuous_tikhonovReconObj M b α).continuousOn
  have hxStarMin : IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) xStar := by
    rw [isMinOn_iff] at hxStarMinK ⊢; intro y hy
    by_cases hyB : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hxStarMinK y ⟨hy, hyB⟩
    · have hgt : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hyB
      nlinarith [hxStarMinK 0 h0K, mul_norm_sq_le_tikhonovReconObj M b α y,
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgt hR_nonneg two_ne_zero) hα]
  refine ⟨xStar, ⟨hxStarK.1, hxStarMin⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  by_contra hy_ne
  linarith [mul_norm_sub_sq_le_tikhonovReconObj_sub M b hα.le hxStarK.1 hxStarMin hy_mem,
    isMinOn_iff.mp hy_min xStar hxStarK.1,
    mul_pos hα (sq_pos_of_pos (norm_sub_pos_iff.mpr hy_ne))]

/-- Canonical nonnegative Tikhonov reconstruction minimizer (the unique minimizer on
`ctNonnegOrthant n` when $\alpha > 0$, and $0$ otherwise). -/
def tikhonovReconMinimizer (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) := by
  classical exact if hα : 0 < α then (existsUnique_tikhonovReconMinimizer M b hα).choose else 0
lemma tikhonovReconMinimizer_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α : ℝ) : tikhonovReconMinimizer M b α = @dite (EuclideanSpace ℝ (Fin n)) (0 < α)
      (Classical.propDecidable _)
      (fun hα ↦ (existsUnique_tikhonovReconMinimizer M b hα).choose) (fun _ ↦ 0) := by rfl
/-- For $\alpha > 0$, `tikhonovReconMinimizer M b α` belongs to `ctNonnegOrthant n`. -/
theorem tikhonovReconMinimizer_mem (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) : tikhonovReconMinimizer M b α ∈ ctNonnegOrthant n := by
  rw [tikhonovReconMinimizer_def]; simp only [hα, ↓reduceDIte]
  exact (existsUnique_tikhonovReconMinimizer M b hα).choose_spec.1.1
/-- For $\alpha > 0$, `tikhonovReconMinimizer M b α` globally minimizes `tikhonovReconObj M b α`
over `ctNonnegOrthant n`. -/
theorem isMinOn_tikhonovReconMinimizer (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) :
    IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) (tikhonovReconMinimizer M b α) := by
  rw [tikhonovReconMinimizer_def]; simp only [hα, ↓reduceDIte]
  exact (existsUnique_tikhonovReconMinimizer M b hα).choose_spec.1.2
/-- Uniqueness characterization of `tikhonovReconMinimizer M b α` for $\alpha > 0$. -/
theorem eq_tikhonovReconMinimizer_iff (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    x = tikhonovReconMinimizer M b α ↔
      x ∈ ctNonnegOrthant n ∧ IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) x := by
  refine ⟨by rintro rfl; exact ⟨tikhonovReconMinimizer_mem M b hα,
    isMinOn_tikhonovReconMinimizer M b hα⟩, fun hx ↦ ?_⟩
  rw [tikhonovReconMinimizer_def]; simp only [hα, ↓reduceDIte]
  exact (existsUnique_tikhonovReconMinimizer M b hα).choose_spec.2 x hx

/-- Sharpness of $\alpha > 0$ for uniqueness: at $\alpha = 0$ and $M = 0$ ($n \ge 1$), multiple
distinct vectors in `ctNonnegOrthant n` globally minimize `tikhonovReconObj`. -/
theorem not_existsUnique_isMinOn_tikhonovReconObj_zero (hn : 1 ≤ n)
    (b : EuclideanSpace ℝ (Fin m)) :
    ¬ ∃! x : EuclideanSpace ℝ (Fin n), x ∈ ctNonnegOrthant n ∧
      IsMinOn (tikhonovReconObj (0 : Matrix (Fin m) (Fin n) ℝ) b 0) (ctNonnegOrthant n) x := by
  intro huniq
  have hconst : ∀ x : EuclideanSpace ℝ (Fin n),
      tikhonovReconObj (0 : Matrix (Fin m) (Fin n) ℝ) b 0 x = ‖b‖ ^ 2 := fun x ↦ by
    simp [tikhonovReconObj_apply]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h0_min : (0 : EuclideanSpace ℝ (Fin n)) ∈ ctNonnegOrthant n ∧
      IsMinOn (tikhonovReconObj (0 : Matrix (Fin m) (Fin n) ℝ) b 0) (ctNonnegOrthant n) 0 :=
    ⟨zero_mem_ctNonnegOrthant n, isMinOn_iff.mpr fun y _ ↦ by rw [hconst, hconst]⟩
  have he_min : e₀ ∈ ctNonnegOrthant n ∧
      IsMinOn (tikhonovReconObj (0 : Matrix (Fin m) (Fin n) ℝ) b 0) (ctNonnegOrthant n) e₀ :=
    ⟨fun i ↦ by simp only [e₀, PiLp.single_apply]; split_ifs <;> norm_num,
      isMinOn_iff.mpr fun y _ ↦ by rw [hconst, hconst]⟩
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩)
    (huniq.unique h0_min he_min)
  simp [e₀] at hcoord

/-- Canonical FISTA primal iterates for $\min_{x \ge 0} \|M x - b\|_2^2 + \alpha \|x\|_2^2$. -/
def tikhonovFistaIter (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (α τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.fistaX (tikhonovReconGrad M b α) (ctNonnegIndicator n)
    (Real.toNNReal τ) TauCeti.nesterovWeight x₀ k
lemma tikhonovFistaIter_def (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tikhonovFistaIter M b α τ x₀ k = TauCeti.fistaX (tikhonovReconGrad M b α)
      (ctNonnegIndicator n) (Real.toNNReal τ) TauCeti.nesterovWeight x₀ k := by rfl
@[simp, grind =] theorem tikhonovFistaIter_zero (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    tikhonovFistaIter M b α τ x₀ 0 = x₀ := by rfl

/-- Every positive-step FISTA iterate `tikhonovFistaIter M b α τ x₀ (k + 1)` ($\tau > 0$) lies in
`ctNonnegOrthant n`. -/
theorem tikhonovFistaIter_succ_mem_ctNonnegOrthant (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tikhonovFistaIter M b α τ x₀ (k + 1) ∈ ctNonnegOrthant n := by
  have hγ : 0 < Real.toNNReal τ := Real.toNNReal_pos.mpr hτ
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (tikhonovReconGrad M b α)
    (ctNonnegIndicator n) (Real.toNNReal τ) TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  exact ctNonnegIndicator_ne_top_iff.mp
    (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq (isProper_ctNonnegIndicator n)
      (lowerSemicontinuous_ctNonnegIndicator n) (convex_epigraph_ctNonnegIndicator n) hγ htraj k)

private lemma tau_mul_le_one_of_le_one_div {τ L : ℝ} (hτ : 0 < τ) (hle : τ ≤ 1 / L) :
    τ * L ≤ 1 := by
  have hL_pos : 0 < L := by
    by_contra! hL_nonpos
    rcases lt_or_eq_of_le hL_nonpos with hL_neg | rfl
    · linarith [one_div_neg.mpr hL_neg]
    · simp only [div_zero] at hle; linarith
  exact (le_div_iff₀ hL_pos).mp hle

/-- Accelerated $O(1 / (k + 2)^2)$ FISTA objective suboptimality bound against any minimizer
`xStar ∈ ctNonnegOrthant n` for $\alpha \ge 0$, $L_{M, \alpha} \le L$, and $0 < \tau \le 1 / L$. -/
theorem tikhonovFistaIter_obj_sub_le (M : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {α L τ : ℝ} (hα : 0 ≤ α) (hL : tikhonovLipschitzConst M α ≤ L) (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ 1 / L) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_mem : xStar ∈ ctNonnegOrthant n)
    (hxStar_min : IsMinOn (tikhonovReconObj M b α) (ctNonnegOrthant n) xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tikhonovReconObj M b α (tikhonovFistaIter M b α τ x₀ (k + 1)) -
        tikhonovReconObj M b α xStar ≤ 2 * ‖x₀ - xStar‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2) := by
  set γ : ℝ≥0 := Real.toNNReal τ
  have hγ_pos : 0 < γ := Real.toNNReal_pos.mpr hτ_pos
  have hγ_coe : (γ : ℝ) = τ := Real.coe_toNNReal τ hτ_pos.le
  have hγL : (γ : ℝ) * L ≤ 1 := hγ_coe ▸ tau_mul_le_one_of_le_one_div hτ_pos hτ_le
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (tikhonovReconGrad M b α)
    (ctNonnegIndicator n) γ TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hsmooth : ∀ w y : EuclideanSpace ℝ (Fin n), tikhonovReconObj M b α w ≤
      tikhonovReconObj M b α y + ⟪tikhonovReconGrad M b α y, w - y⟫_ℝ + L / 2 * ‖w - y‖ ^ 2 :=
    fun w y ↦ tikhonovReconObj_le_add_inner_add_div M b α hL y w
  have hf_conv : ∀ y z : EuclideanSpace ℝ (Fin n),
      tikhonovReconObj M b α y + ⟪tikhonovReconGrad M b α y, z - y⟫_ℝ ≤
        tikhonovReconObj M b α z := fun y z ↦ by
    linarith [tikhonovReconObj_strong_convex_ineq M b α y z, mul_nonneg hα (sq_nonneg ‖z - y‖)]
  have hxStar_dom : ctNonnegIndicator n xStar ≠ ⊤ := ctNonnegIndicator_ne_top_iff.mpr hxStar_mem
  have hxStar_comp_min : ∀ w : EuclideanSpace ℝ (Fin n), ctNonnegIndicator n w ≠ ⊤ →
      TauCeti.compositeObj (tikhonovReconObj M b α) (ctNonnegIndicator n) xStar ≤
        TauCeti.compositeObj (tikhonovReconObj M b α) (ctNonnegIndicator n) w := fun w hw ↦ by
    simp only [TauCeti.compositeObj_def, toReal_ctNonnegIndicator, add_zero]
    exact isMinOn_iff.mp hxStar_min w (ctNonnegIndicator_ne_top_iff.mp hw)
  have hrate := TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin
    (isProper_ctNonnegIndicator n) (lowerSemicontinuous_ctNonnegIndicator n)
    (convex_epigraph_ctNonnegIndicator n) hγ_pos hsmooth hf_conv hγL htraj
    hxStar_dom hxStar_comp_min k
  simp only [TauCeti.compositeObj_def, toReal_ctNonnegIndicator, add_zero, TauCeti.fistaX_zero,
    hγ_coe] at hrate
  rw [tikhonovFistaIter_def]; refine hrate.trans ?_
  have hwt_sq := pow_le_pow_left₀ (by positivity) (TauCeti.half_add_two_le_nesterovWeight k) 2
  have hden : τ * ((k : ℝ) + 2) ^ 2 / 2 ≤ 2 * τ * TauCeti.nesterovWeight k ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hwt_sq (by positivity : (0 : ℝ) ≤ 2 * τ),
      show 2 * τ * ((((k : ℝ) + 2) / 2) ^ 2) = τ * ((k : ℝ) + 2) ^ 2 / 2 by ring]
  rw [← show ‖x₀ - xStar‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2 / 2) =
    2 * ‖x₀ - xStar‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2) by field_simp]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-- Accelerated $O(1 / (k + 2)^2)$ squared-distance decay of FISTA iterates to
`tikhonovReconMinimizer M b α` for $\alpha > 0$, $L_{M, \alpha} \le L$, and $0 < \tau \le 1 / L$. -/
theorem norm_tikhonovFistaIter_sub_minimizer_sq_le (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α L τ : ℝ} (hα : 0 < α)
    (hL : tikhonovLipschitzConst M α ≤ L) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖tikhonovFistaIter M b α τ x₀ (k + 1) - tikhonovReconMinimizer M b α‖ ^ 2 ≤
      2 * ‖x₀ - tikhonovReconMinimizer M b α‖ ^ 2 / (α * τ * ((k : ℝ) + 2) ^ 2) := by
  set xStar := tikhonovReconMinimizer M b α
  have hquad := mul_norm_sub_sq_le_tikhonovReconObj_sub M b hα.le
    (tikhonovReconMinimizer_mem M b hα) (isMinOn_tikhonovReconMinimizer M b hα)
    (tikhonovFistaIter_succ_mem_ctNonnegOrthant M b α hτ_pos x₀ k)
  have hobj := tikhonovFistaIter_obj_sub_le M b hα.le hL hτ_pos hτ_le
    (tikhonovReconMinimizer_mem M b hα) (isMinOn_tikhonovReconMinimizer M b hα) x₀ k
  refine ((le_div_iff₀ hα).mpr (by linarith :
    ‖tikhonovFistaIter M b α τ x₀ (k + 1) - xStar‖ ^ 2 * α ≤
      2 * ‖x₀ - xStar‖ ^ 2 / (τ * ((k : ℝ) + 2) ^ 2))).trans_eq ?_
  rw [div_div]; ring

/-- Global norm convergence $\lim_{k \to \infty} x_k = x^*$ of `tikhonovFistaIter` to
`tikhonovReconMinimizer M b α` for $\alpha > 0$, $L_{M, \alpha} \le L$, and $0 < \tau \le 1 / L$. -/
theorem tendsto_tikhonovFistaIter_nhds_minimizer (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α L τ : ℝ} (hα : 0 < α)
    (hL : tikhonovLipschitzConst M α ≤ L) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / L)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ ↦ tikhonovFistaIter M b α τ x₀ k) atTop
      (𝓝 (tikhonovReconMinimizer M b α)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  set xStar := tikhonovReconMinimizer M b α
  have hden_atTop : Tendsto (fun k : ℕ ↦ α * τ * ((k : ℝ) + 2) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hα hτ_pos)
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hsq_zero :
      Tendsto (fun k : ℕ ↦ ‖tikhonovFistaIter M b α τ x₀ (k + 1) - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hden_atTop) (fun _ ↦ sq_nonneg _)
      (fun k ↦ norm_tikhonovFistaIter_sub_minimizer_sq_le M b hα hL hτ_pos hτ_le x₀ k)
  have hsqrt :
      Tendsto (fun k : ℕ ↦ Real.sqrt (‖tikhonovFistaIter M b α τ x₀ (k + 1) - xStar‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

end TikhonovAndFista

end ProbabilityTheory.BayesianCT
