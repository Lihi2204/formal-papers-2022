module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.PlanckDistribution
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Core Definitions for the Decomposed Multi-Group FRTE Scheme (`arXiv:2211.16695v1`)

Shared canonical definitions for the formalization of Zhang, Song, Shi, and Tang,
*A fully asymptotic preserving decomposed multi-group method for the frequency-dependent
radiative transfer equations* (`arXiv:2211.16695v1`), built on:
- `EuclideanSpace ℝ (Fin 3)` for 3D spatial coordinates,
- `KineticTransport.UnitSphere 3` and `KineticTransport.sphereMeasure 3` for angular directions,
- `TauCeti.PDE.pointwiseDiv` and `gradient` for spatial differential operators,
- `KineticTransport.planckDistribution` and `KineticTransport.dimensionlessPlanck` for Planck
  blackbody distributions.

## Main declarations

- `Papers.arxiv_2211_16695.angAvg`, `angRho`, `angR`, `angQ`, `angSecondMoment`:
  3D angular average `⟨·⟩ = (4π)⁻¹ ∫_{S²} · dΩ`, three-part decomposition
  `I = ρ + Ω · R + Q`, and second-moment tensor `K_f = ⟨Ω Ω f⟩`.
- `Papers.arxiv_2211_16695.slabAvg`, `evenPart`, `oddPart`:
  1D slab angular average `(1/2) ∫_{-1}^1 · dΩ` and even-odd parity decomposition.
- `Papers.arxiv_2211_16695.FreqGrid`: strictly increasing frequency-group partition on `[0, ∞)`
  with group integrals `groupInt`, `groupPlanck`, `groupPlanckDerivT`.
- Group opacity functionals (`piecewiseMean`, `rosselandAbsorb`, `rosselandScatter`,
  `planckMeanAbsorb`, `weightedAbsorb`, `decomposedTotalOpacity`, `fddlScatterOpacityInv`)
  and frequency reconstruction (`slopeRho`, `slopeFlux`, `reconstructedIntensity`).
- PDE predicates (`SolvesDimensionalFRTE`, `SolvesDimensionlessFRTE`, `SolvesScaledFRTE`,
  `SolvesGrayDiffusion`, `SolvesFDDL`, `SolvesClassicalMultiGroup`, `SolvesDecomposedMultiGroup`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. 3D Euclidean space, unit sphere `S²`, and three-part angular decomposition -/

/-- Three-dimensional Euclidean physical space `ℝ³`. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- Unit sphere of photon propagation directions `S² ⊆ ℝ³`. -/
noncomputable abbrev Sphere3 := KineticTransport.UnitSphere 3

/-- Normalized angular average `⟨f⟩ = (4π)⁻¹ ∫_{S²} f(Ω) dΩ` over `S²`. -/
noncomputable def angAvg (f : Sphere3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ Ω, f Ω ∂sphereMeasure 3

/-- Unfolding lemma for `angAvg`. -/
theorem angAvg_def (f : Sphere3 → ℝ) :
    angAvg f = (4 * Real.pi)⁻¹ * ∫ Ω, f Ω ∂sphereMeasure 3 := by
  rw [angAvg]

/-- Zeroth angular moment `ρ = ⟨I⟩`. -/
noncomputable def angRho (f : Sphere3 → ℝ) : ℝ :=
  angAvg f

/-- Unfolding lemma for `angRho`. -/
theorem angRho_def (f : Sphere3 → ℝ) : angRho f = angAvg f := by
  rw [angRho]

/-- Scaled first angular moment `R = 3 ⟨Ω I⟩ ∈ ℝ³`. -/
noncomputable def angR (f : Sphere3 → ℝ) : Space3 :=
  (3 * (4 * Real.pi)⁻¹) • sphereFirstMoment f

/-- Unfolding lemma for `angR`. -/
theorem angR_def (f : Sphere3 → ℝ) :
    angR f = (3 * (4 * Real.pi)⁻¹) • sphereFirstMoment f := by
  rw [angR]

/-- Non-hydrodynamic angular residual `Q = I - ρ - Ω · R` (coincides with
`KineticTransport.hydrodynamicRemainder`). -/
noncomputable def angQ (f : Sphere3 → ℝ) (Ω : Sphere3) : ℝ :=
  hydrodynamicRemainder f Ω

/-- Unfolding lemma for `angQ`. -/
theorem angQ_def (f : Sphere3 → ℝ) (Ω : Sphere3) :
    angQ f Ω = hydrodynamicRemainder f Ω := by
  rw [angQ]

/-- Exact formula `Q(Ω) = I(Ω) - ρ - Ω · R`. -/
theorem angQ_eq (f : Sphere3 → ℝ) (Ω : Sphere3) :
    angQ f Ω = f Ω - angRho f - ⟪Ω.1, angR f⟫_ℝ := by
  rw [angQ_def, hydrodynamicRemainder_def, hydrodynamicProj_def, sphereArea_three,
    angRho_def, angAvg_def, angR_def, sphereZerothMoment_def, inner_smul_right]
  push_cast
  ring

/-- Three-part angular decomposition (eq. 4.1): `I(Ω) = ρ + Ω · R + Q(Ω)`. -/
theorem ang_decomp (f : Sphere3 → ℝ) (Ω : Sphere3) :
    f Ω = angRho f + ⟪Ω.1, angR f⟫_ℝ + angQ f Ω := by
  rw [angQ_eq]; ring

/-- Angular average of a constant function is that constant. -/
@[simp] theorem angAvg_const (c : ℝ) : angAvg (fun _ ↦ c) = c := by
  rw [angAvg_def, integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Angular average of zero is zero. -/
theorem angAvg_zero : angAvg (fun _ ↦ (0 : ℝ)) = 0 := angAvg_const 0

/-- Scaling linearity of `angAvg`. -/
theorem angAvg_const_mul (c : ℝ) (f : Sphere3 → ℝ) :
    angAvg (fun Ω ↦ c * f Ω) = c * angAvg f := by
  rw [angAvg_def, angAvg_def, integral_const_mul]; ring

/-- Additivity of `angAvg`. -/
theorem angAvg_add {f g : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    angAvg (fun Ω ↦ f Ω + g Ω) = angAvg f + angAvg g := by
  rw [angAvg_def, angAvg_def, angAvg_def, integral_add hf hg]; ring

/-- Subtraction linearity of `angAvg`. -/
theorem angAvg_sub {f g : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    angAvg (fun Ω ↦ f Ω - g Ω) = angAvg f - angAvg g := by
  rw [angAvg_def, angAvg_def, angAvg_def, integral_sub hf hg]; ring

/-- `⟨Ω · w⟩ = 0` for all `w ∈ ℝ³`. -/
@[simp] theorem angAvg_inner (w : Space3) : angAvg (fun Ω ↦ ⟪Ω.1, w⟫_ℝ) = 0 := by
  rw [angAvg_def, integral_sphere_inner_eq_zero, mul_zero]

/-- `⟨(Ω · u)(Ω · w)⟩ = (1/3) ⟪u, w⟫` (the isotropic Eddington tensor `D_d = (1/3) I₃`). -/
theorem angAvg_inner_mul_inner (u w : Space3) :
    angAvg (fun Ω ↦ ⟪Ω.1, u⟫_ℝ * ⟪Ω.1, w⟫_ℝ) = (1 / 3 : ℝ) * ⟪u, w⟫_ℝ := by
  rw [angAvg_def, integral_sphere_inner_mul_inner (by omega) u w, sphereArea_three]
  push_cast
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Coordinate form of the Eddington tensor: `⟨Ω_i Ω_j⟩ = (1/3) δ_{ij}`. -/
theorem angAvg_coord_mul_coord (i j : Fin 3) :
    angAvg (fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j) = if i = j then (1 / 3 : ℝ) else 0 := by
  rw [angAvg_def, integral_sphere_coord_mul_coord (by omega) i j, sphereArea_three]
  split_ifs
  · push_cast; field_simp [Real.pi_ne_zero]
  · simp

/-- Oddness on `S²`: antipodal reflection `Ω ↦ -Ω` preserves `sphereMeasure 3`, so any odd
function on `S²` has zero angular average. -/
theorem angAvg_eq_zero_of_odd {f : Sphere3 → ℝ}
    (hodd : ∀ Ω : Sphere3, f ⟨-Ω.1, by simp⟩ = -f Ω) :
    angAvg f = 0 := by
  let negIso : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  let me : Sphere3 ≃ᵐ Sphere3 := negIso.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : Sphere3 → Sphere3) = negIso.unitSphereEquiv :=
    funext fun _ ↦ Subtype.ext (by simp [me])
  have hmp : MeasurePreserving me (sphereMeasure 3) (sphereMeasure 3) :=
    hcoe ▸ measurePreserving_unitSphereEquiv negIso
  have hneg_eq : ∀ Ω : Sphere3, f (me Ω) = -f Ω := fun Ω ↦ by
    have hsub : me Ω = ⟨-Ω.1, by simp⟩ := by
      apply Subtype.ext
      rw [hcoe]
      simp [negIso]
    rw [hsub, hodd]
  have hint : ∫ Ω, f (me Ω) ∂sphereMeasure 3 = ∫ Ω, f Ω ∂sphereMeasure 3 :=
    hmp.integral_comp' f
  simp_rw [hneg_eq, integral_neg] at hint
  have hzero : ∫ Ω, f Ω ∂sphereMeasure 3 = 0 := by linarith
  rw [angAvg_def, hzero, mul_zero]

/-- Every cubic angular moment vanishes: `⟨(Ω · u)(Ω · v)(Ω · w)⟩ = 0`. -/
theorem angAvg_triple_inner_eq_zero (u v w : Space3) :
    angAvg (fun Ω ↦ ⟪Ω.1, u⟫_ℝ * ⟪Ω.1, v⟫_ℝ * ⟪Ω.1, w⟫_ℝ) = 0 := by
  refine angAvg_eq_zero_of_odd fun Ω ↦ ?_
  simp only [inner_neg_left]
  ring

/-- Inner product with `R = 3 ⟨Ω I⟩` equals `3 ⟨(Ω · ξ) I⟩`. -/
theorem inner_angR {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) (ξ : Space3) :
    ⟪angR f, ξ⟫_ℝ = 3 * angAvg (fun Ω ↦ f Ω * ⟪Ω.1, ξ⟫_ℝ) := by
  rw [angR_def, inner_smul_left, RCLike.conj_to_real, inner_sphereFirstMoment hf ξ, angAvg_def]
  ring

/-- Zeroth-moment orthogonality of `Q` (eq. 4.3): `⟨Q⟩ = 0`. -/
theorem angAvg_angQ_eq_zero {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3)) :
    angAvg (angQ f) = 0 := by
  rw [angAvg_def]
  have heq : angQ f = hydrodynamicRemainder f := funext (angQ_def f)
  rw [heq, integral_hydrodynamicRemainder_eq_zero (by omega) hf, mul_zero]

/-- First-moment orthogonality of `Q` (eq. 4.2): `⟨(Ω · ξ) Q⟩ = 0` for all `ξ ∈ ℝ³`. -/
theorem angAvg_mul_inner_angQ_eq_zero {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (ξ : Space3) :
    angAvg (fun Ω ↦ angQ f Ω * ⟪Ω.1, ξ⟫_ℝ) = 0 := by
  rw [angAvg_def]
  have heq : (fun Ω ↦ angQ f Ω * ⟪Ω.1, ξ⟫_ℝ) =
      fun Ω ↦ hydrodynamicRemainder f Ω * ⟪Ω.1, ξ⟫_ℝ :=
    funext fun Ω ↦ by rw [angQ_def]
  rw [heq, integral_hydrodynamicRemainder_mul_inner_eq_zero (by omega) hf ξ, mul_zero]

/-- Coordinate form of eq. (4.2): `⟨Ω_i Q⟩ = 0` for each `i : Fin 3`. -/
theorem angAvg_coord_mul_angQ_eq_zero {f : Sphere3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (i : Fin 3) :
    angAvg (fun Ω ↦ Ω.1.ofLp i * angQ f Ω) = 0 := by
  have h := angAvg_mul_inner_angQ_eq_zero hf (EuclideanSpace.single i 1)
  refine Eq.trans ?_ h
  congr 1; funext Ω
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- Second angular moment tensor `K_f(i, j) = ⟨Ω_i Ω_j f⟩`. -/
noncomputable def angSecondMoment (f : Sphere3 → ℝ) (i j : Fin 3) : ℝ :=
  angAvg (fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j * f Ω)

/-- Unfolding lemma for `angSecondMoment`. -/
theorem angSecondMoment_def (f : Sphere3 → ℝ) (i j : Fin 3) :
    angSecondMoment f i j = angAvg (fun Ω ↦ Ω.1.ofLp i * Ω.1.ofLp j * f Ω) := by
  rw [angSecondMoment]

/-- Fundamental directional-flux divergence identity:
`⟨Ω · ∇(Ω · R(x))⟩ = (1/3) (∇ · R)(x)` for differentiable `R : ℝ³ → ℝ³`. -/
theorem angAvg_directional_grad_inner_eq_div {R : Space3 → Space3} {x : Space3}
    (hR : DifferentiableAt ℝ R x) :
    angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ) =
      (1 / 3 : ℝ) * pointwiseDiv R x := by
  have hpoint : ∀ Ω : Sphere3,
      ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x⟫_ℝ =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1) := by
    intro Ω
    have hcomp : fderiv ℝ (fun y ↦ ⟪Ω.1, R y⟫_ℝ) x = (innerSL ℝ Ω.1).comp (fderiv ℝ R x) :=
      ((innerSL ℝ Ω.1).hasFDerivAt.comp x hR.hasFDerivAt).fderiv
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hcomp,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hlin : fderiv ℝ R x Ω.1 =
        ∑ i : Fin 3, Ω.1.ofLp i • fderiv ℝ R x (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr Ω.1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rw [hlin, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : (fderiv ℝ R x (EuclideanSpace.single i 1)).ofLp j =
        fderiv ℝ (fun y ↦ (R y).ofLp j) x (EuclideanSpace.single i 1) := by
      have hproj : HasFDerivAt (fun y ↦ (R y).ofLp j)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ R x)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hR.hasFDerivAt
      simpa using congr_arg (fun L : Space3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
        hproj.fderiv.symm
    rw [hcoord]
    ring
  simp_rw [hpoint]
  have hcont_term : ∀ (i j : Fin 3), Integrable (fun Ω : Sphere3 ↦
      (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1))
      (sphereMeasure 3) := fun i j ↦ by
    have hcont : Continuous (fun Ω : Sphere3 ↦
        (Ω.1.ofLp i * Ω.1.ofLp j) *
          fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)).mul
        continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum3 : ∀ {f : Fin 3 → Sphere3 → ℝ},
      (∀ k, Integrable (f k) (sphereMeasure 3)) →
      angAvg (fun Ω ↦ ∑ k : Fin 3, f k Ω) = ∑ k : Fin 3, angAvg (f k) := by
    intro f hf
    simp only [Fin.sum_univ_three]
    have h01 : Integrable (fun Ω ↦ f 0 Ω + f 1 Ω) (sphereMeasure 3) := (hf 0).add (hf 1)
    rw [angAvg_add h01 (hf 2), angAvg_add (hf 0) (hf 1)]
  have hint_inner : ∀ i : Fin 3, Integrable (fun Ω : Sphere3 ↦
      ∑ j : Fin 3,
        (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1))
      (sphereMeasure 3) := fun i ↦ by
    simp only [Fin.sum_univ_three]
    exact ((hcont_term i 0).add (hcont_term i 1)).add (hcont_term i 2)
  rw [hint_sum3 hint_inner, pointwiseDiv_eq_sum hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hint_sum3 (hcont_term i)]
  have hterm : ∀ j : Fin 3,
      angAvg (fun Ω : Sphere3 ↦
          (Ω.1.ofLp i * Ω.1.ofLp j) * fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1)) =
        (if i = j then (1 / 3 : ℝ) else 0) *
          fderiv ℝ (fun y ↦ R y j) x (EuclideanSpace.single i 1) := fun j ↦ by
    rw [angAvg_def, integral_mul_const, ← mul_assoc, ← angAvg_def, angAvg_coord_mul_coord]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq]

/-! ### 2. 1D slab geometry angular average and even-odd parity -/

/-- 1D slab angular average `⟨f⟩ = (1/2) ∫_{-1}^1 f(Ω) dΩ` (Section 6). -/
noncomputable def slabAvg (f : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ Ω in (-1 : ℝ)..1, f Ω

/-- Unfolding lemma for `slabAvg`. -/
theorem slabAvg_def (f : ℝ → ℝ) :
    slabAvg f = (1 / 2 : ℝ) * ∫ Ω in (-1 : ℝ)..1, f Ω := by
  rw [slabAvg]

/-- `⟨1⟩ = 1` in 1D slab geometry. -/
@[simp] theorem slabAvg_one : slabAvg (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [slabAvg_def]; norm_num

/-- `⟨Ω⟩ = 0` in 1D slab geometry. -/
@[simp] theorem slabAvg_id : slabAvg (fun Ω ↦ Ω) = 0 := by
  rw [slabAvg_def, integral_id]; norm_num

/-- `⟨Ω²⟩ = 1/3` in 1D slab geometry. -/
@[simp] theorem slabAvg_sq : slabAvg (fun Ω ↦ Ω ^ 2) = 1 / 3 := by
  rw [slabAvg_def, integral_pow]; norm_num

/-- `⟨Ω³⟩ = 0` in 1D slab geometry. -/
@[simp] theorem slabAvg_cube : slabAvg (fun Ω ↦ Ω ^ 3) = 0 := by
  rw [slabAvg_def, integral_pow]; norm_num

/-- Even parity component `E(Ω) = (1/2)(I(Ω) + I(-Ω))` (eq. 6.2). -/
noncomputable def evenPart (f : ℝ → ℝ) (Ω : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f Ω + f (-Ω))

/-- Unfolding lemma for `evenPart`. -/
theorem evenPart_def (f : ℝ → ℝ) (Ω : ℝ) :
    evenPart f Ω = (1 / 2 : ℝ) * (f Ω + f (-Ω)) := by
  rw [evenPart]

/-- Odd parity component `O(Ω) = (1/2)(I(Ω) - I(-Ω))` (eq. 6.2). -/
noncomputable def oddPart (f : ℝ → ℝ) (Ω : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f Ω - f (-Ω))

/-- Unfolding lemma for `oddPart`. -/
theorem oddPart_def (f : ℝ → ℝ) (Ω : ℝ) :
    oddPart f Ω = (1 / 2 : ℝ) * (f Ω - f (-Ω)) := by
  rw [oddPart]

/-- `E(Ω) + O(Ω) = I(Ω)`. -/
@[simp] theorem evenPart_add_oddPart (f : ℝ → ℝ) (Ω : ℝ) :
    evenPart f Ω + oddPart f Ω = f Ω := by
  rw [evenPart_def, oddPart_def]; ring

/-- `E(Ω) - O(Ω) = I(-Ω)`. -/
@[simp] theorem evenPart_sub_oddPart (f : ℝ → ℝ) (Ω : ℝ) :
    evenPart f Ω - oddPart f Ω = f (-Ω) := by
  rw [evenPart_def, oddPart_def]; ring

/-- `evenPart f` is an even function. -/
@[simp] theorem evenPart_neg (f : ℝ → ℝ) (Ω : ℝ) : evenPart f (-Ω) = evenPart f Ω := by
  rw [evenPart_def, evenPart_def, neg_neg]; ring

/-- `oddPart f` is an odd function. -/
@[simp] theorem oddPart_neg (f : ℝ → ℝ) (Ω : ℝ) : oddPart f (-Ω) = -oddPart f Ω := by
  rw [oddPart_def, oddPart_def, neg_neg]; ring

/-- For an even function `f(-Ω) = f(Ω)`, `slabAvg f = ∫_0^1 f(Ω) dΩ`. -/
theorem slabAvg_of_even {f : ℝ → ℝ} (heven : ∀ Ω, f (-Ω) = f Ω)
    (hint : IntervalIntegrable f volume 0 1) :
    slabAvg f = ∫ Ω in (0 : ℝ)..1, f Ω := by
  rw [slabAvg_def]
  have hint_neg : IntervalIntegrable f volume (-1) 0 := by
    have hcomp : IntervalIntegrable (fun x ↦ f (-x)) volume (-1) 0 := by
      simpa [neg_zero] using (hint.comp_mul_left (c := (-1 : ℝ))).symm
    exact hcomp.congr fun x _ ↦ heven x
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint]
  have hneg : ∫ Ω in (-1 : ℝ)..0, f Ω = ∫ Ω in (0 : ℝ)..1, f Ω := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero, heven] at h
    exact h.symm
  rw [hneg]; ring

/-- For an odd function `f(-Ω) = -f(Ω)`, `slabAvg f = 0`. -/
theorem slabAvg_of_odd {f : ℝ → ℝ} (hodd : ∀ Ω, f (-Ω) = -f Ω)
    (hint : IntervalIntegrable f volume 0 1) :
    slabAvg f = 0 := by
  rw [slabAvg_def]
  have hint_neg : IntervalIntegrable f volume (-1) 0 := by
    have hcomp : IntervalIntegrable (fun x ↦ (-f) (-x)) volume (-1) 0 := by
      simpa [neg_zero] using ((hint.neg).comp_mul_left (c := (-1 : ℝ))).symm
    exact hcomp.congr fun x _ ↦ by simp [hodd]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint]
  have hneg : ∫ Ω in (-1 : ℝ)..0, f Ω = -(∫ Ω in (0 : ℝ)..1, f Ω) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero, hodd, intervalIntegral.integral_neg] at h
    exact h.symm
  rw [hneg]; ring

/-! ### 3. Frequency-group grid and group opacity functionals -/

/-- A finite frequency-group partition `0 ≤ ν_{1/2} < ν_{3/2} < … < ν_{G+1/2}` of `G` groups. -/
@[ext] structure FreqGrid (G : ℕ) where
  /-- Group boundary points `ν_{g-1/2}` (`g = 0, …, G`). -/
  bounds : Fin (G + 1) → ℝ
  /-- Lowest frequency endpoint is nonnegative. -/
  bounds_nonneg : 0 ≤ bounds 0
  /-- Group boundary points are strictly increasing. -/
  strictMono : StrictMono bounds

/-- Lower endpoint `ν_{g-1/2}` of group `g`. -/
def FreqGrid.lo {G : ℕ} (grid : FreqGrid G) (g : Fin G) : ℝ :=
  grid.bounds g.castSucc

/-- Upper endpoint `ν_{g+1/2}` of group `g`. -/
def FreqGrid.hi {G : ℕ} (grid : FreqGrid G) (g : Fin G) : ℝ :=
  grid.bounds g.succ

/-- Width `Δν_g = ν_{g+1/2} - ν_{g-1/2}` of group `g`. -/
def FreqGrid.width {G : ℕ} (grid : FreqGrid G) (g : Fin G) : ℝ :=
  grid.hi g - grid.lo g

/-- Unfolding lemma for `FreqGrid.lo`. -/
theorem FreqGrid.lo_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) :
    grid.lo g = grid.bounds g.castSucc := by rw [FreqGrid.lo]

/-- Unfolding lemma for `FreqGrid.hi`. -/
theorem FreqGrid.hi_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) :
    grid.hi g = grid.bounds g.succ := by rw [FreqGrid.hi]

/-- Unfolding lemma for `FreqGrid.width`. -/
theorem FreqGrid.width_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) :
    grid.width g = grid.hi g - grid.lo g := by rw [FreqGrid.width]

/-- Every group has strictly positive width `Δν_g > 0`. -/
theorem FreqGrid.width_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G) : 0 < grid.width g := by
  rw [FreqGrid.width_def, FreqGrid.hi_def, FreqGrid.lo_def]
  exact sub_pos.mpr (grid.strictMono g.castSucc_lt_succ)

/-- Every group lower endpoint is nonnegative. -/
theorem FreqGrid.lo_nonneg {G : ℕ} (grid : FreqGrid G) (g : Fin G) : 0 ≤ grid.lo g := by
  rw [FreqGrid.lo_def]
  exact grid.bounds_nonneg.trans (grid.strictMono.monotone (Fin.zero_le _))

/-- Frequency integral over group `g`: `∫_{ν_{g-1/2}}^{ν_{g+1/2}} f(ν) dν`. -/
noncomputable def FreqGrid.groupInt {G : ℕ} (grid : FreqGrid G) (g : Fin G) (f : ℝ → ℝ) : ℝ :=
  ∫ ν in grid.lo g..grid.hi g, f ν

/-- Unfolding lemma for `FreqGrid.groupInt`. -/
theorem FreqGrid.groupInt_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) (f : ℝ → ℝ) :
    grid.groupInt g f = ∫ ν in grid.lo g..grid.hi g, f ν := by
  rw [FreqGrid.groupInt]

/-- Integral of a constant over group `g` equals `c * Δν_g`. -/
@[simp] theorem FreqGrid.groupInt_const {G : ℕ} (grid : FreqGrid G) (g : Fin G) (c : ℝ) :
    grid.groupInt g (fun _ ↦ c) = grid.width g * c := by
  rw [FreqGrid.groupInt_def, intervalIntegral.integral_const, smul_eq_mul, FreqGrid.width_def]

/-- Group-integrated dimensionless Planck function `B_g(T) = ∫_{I_g} B̂(ν, T) dν` (eq. 3.3). -/
noncomputable def FreqGrid.groupPlanck {G : ℕ} (grid : FreqGrid G) (g : Fin G) (T : ℝ) : ℝ :=
  grid.groupInt g (fun ν ↦ dimensionlessPlanck ν T)

/-- Unfolding lemma for `FreqGrid.groupPlanck`. -/
theorem FreqGrid.groupPlanck_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) (T : ℝ) :
    grid.groupPlanck g T = grid.groupInt g (fun ν ↦ dimensionlessPlanck ν T) := by
  rw [FreqGrid.groupPlanck]

/-- Group-integrated temperature derivative `∂_T B_g(T) = ∫_{I_g} ∂_T B̂(ν, T) dν`. -/
noncomputable def FreqGrid.groupPlanckDerivT {G : ℕ} (grid : FreqGrid G) (g : Fin G) (T : ℝ) :
    ℝ :=
  grid.groupInt g (fun ν ↦ dimensionlessPlanckDerivT ν T)

/-- Unfolding lemma for `FreqGrid.groupPlanckDerivT`. -/
theorem FreqGrid.groupPlanckDerivT_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) (T : ℝ) :
    grid.groupPlanckDerivT g T = grid.groupInt g (fun ν ↦ dimensionlessPlanckDerivT ν T) := by
  rw [FreqGrid.groupPlanckDerivT]

/-- Fourth power of the radiation temperature `T_r^4 = 4π ∑_g ρ_g` (eq. 3.9). -/
noncomputable def radiationTempPow4 {G : ℕ} (ρ : Fin G → ℝ) : ℝ :=
  4 * Real.pi * ∑ g : Fin G, ρ g

/-- Unfolding lemma for `radiationTempPow4`. -/
theorem radiationTempPow4_def {G : ℕ} (ρ : Fin G → ℝ) :
    radiationTempPow4 ρ = 4 * Real.pi * ∑ g : Fin G, ρ g := by
  rw [radiationTempPow4]

/-- Continuous inverse mean opacity `1 / σ(x, T)` in the gray diffusion limit (eq. 2.7). -/
noncomputable def contMeanOpacityInv (L_a L_s C : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ ν in Ioi (0 : ℝ),
    (4 * Real.pi * C / (L_a * σ_a ν + L_s * σ_s ν)) * dimensionlessPlanckDerivT ν T) /
  (4 * T ^ 3)

/-- Unfolding lemma for `contMeanOpacityInv`. -/
theorem contMeanOpacityInv_def (L_a L_s C : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    contMeanOpacityInv L_a L_s C σ_a σ_s T =
      (∫ ν in Ioi (0 : ℝ),
        (4 * Real.pi * C / (L_a * σ_a ν + L_s * σ_s ν)) * dimensionlessPlanckDerivT ν T) /
      (4 * T ^ 3) := by
  rw [contMeanOpacityInv]

/-- Piecewise-constant group mean `(1 / Δν_g) ∫_{I_g} σ(ν) dν` (eqs. 3.7, 4.7). -/
noncomputable def piecewiseMean {G : ℕ} (grid : FreqGrid G) (g : Fin G) (σ : ℝ → ℝ) : ℝ :=
  (grid.width g)⁻¹ * grid.groupInt g σ

/-- Unfolding lemma for `piecewiseMean`. -/
theorem piecewiseMean_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) (σ : ℝ → ℝ) :
    piecewiseMean grid g σ = (grid.width g)⁻¹ * grid.groupInt g σ := by
  rw [piecewiseMean]

/-- Weighted group absorption mean `(1 / Δν_g) ∫_{I_g} ω(ν) σ_a(ν) dν` (eq. 4.7). -/
noncomputable def weightedAbsorb {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ω σ_a : ℝ → ℝ) : ℝ :=
  (grid.width g)⁻¹ * grid.groupInt g (fun ν ↦ ω ν * σ_a ν)

/-- Unfolding lemma for `weightedAbsorb`. -/
theorem weightedAbsorb_def {G : ℕ} (grid : FreqGrid G) (g : Fin G) (ω σ_a : ℝ → ℝ) :
    weightedAbsorb grid g ω σ_a = (grid.width g)⁻¹ * grid.groupInt g (fun ν ↦ ω ν * σ_a ν) := by
  rw [weightedAbsorb]

/-- Classical Rosseland-weighted absorption coefficient `σ_{a,g}` (eq. 3.8). -/
noncomputable def rosselandAbsorb {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  grid.groupInt g (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T) /
  grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T)

/-- Unfolding lemma for `rosselandAbsorb`. -/
theorem rosselandAbsorb_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    rosselandAbsorb grid g L_a L_s σ_a σ_s T =
      grid.groupInt g (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) *
          dimensionlessPlanckDerivT ν T) /
      grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
          dimensionlessPlanckDerivT ν T) := by
  rw [rosselandAbsorb]

/-- Classical Rosseland-weighted scattering coefficient `σ_{s,g}` (eq. 3.10). -/
noncomputable def rosselandScatter {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T_r : ℝ) : ℝ :=
  grid.groupInt g (fun ν ↦ (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T_r) /
  grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T_r)

/-- Unfolding lemma for `rosselandScatter`. -/
theorem rosselandScatter_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T_r : ℝ) :
    rosselandScatter grid g L_a L_s σ_a σ_s T_r =
      grid.groupInt g (fun ν ↦ (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) *
          dimensionlessPlanckDerivT ν T_r) /
      grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
          dimensionlessPlanckDerivT ν T_r) := by
  rw [rosselandScatter]

/-- Planck-weighted group absorption coefficient `∫_{I_g} σ_a B(ν, T) dν / B_g(T)` (eq. 3.24). -/
noncomputable def planckMeanAbsorb {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a : ℝ → ℝ) (T : ℝ) : ℝ :=
  grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) / grid.groupPlanck g T

/-- Unfolding lemma for `planckMeanAbsorb`. -/
theorem planckMeanAbsorb_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a : ℝ → ℝ) (T : ℝ) :
    planckMeanAbsorb grid g σ_a T =
      grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) / grid.groupPlanck g T := by
  rw [planckMeanAbsorb]

/-- Decomposed multi-group total opacity `σ_{t,g}` (eq. 4.7). -/
noncomputable def decomposedTotalOpacity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  (L_a + L_s)⁻¹ /
    (grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
        dimensionlessPlanckDerivT ν T) /
      grid.groupPlanckDerivT g T)

/-- Unfolding lemma for `decomposedTotalOpacity`. -/
theorem decomposedTotalOpacity_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s : ℝ → ℝ) (T : ℝ) :
    decomposedTotalOpacity grid g L_a L_s σ_a σ_s T =
      (L_a + L_s)⁻¹ /
        (grid.groupInt g (fun ν ↦ (1 / (L_a * σ_a ν + L_s * σ_s ν)) *
            dimensionlessPlanckDerivT ν T) /
          grid.groupPlanckDerivT g T) := by
  rw [decomposedTotalOpacity]

/-- Limiting FDDL inverse group scattering coefficient `1 / σ'_{s,g}`
(Sec. 4.2.2, `main.tex` L1206). -/
noncomputable def fddlScatterOpacityInv {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_s : ℝ → ℝ) (T : ℝ) : ℝ :=
  grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) /
    grid.groupPlanckDerivT g T

/-- Unfolding lemma for `fddlScatterOpacityInv`. -/
theorem fddlScatterOpacityInv_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_s : ℝ → ℝ) (T : ℝ) :
    fddlScatterOpacityInv grid g σ_s T =
      grid.groupInt g (fun ν ↦ (1 / σ_s ν) * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T := by
  rw [fddlScatterOpacityInv]

/-! ### 4. Frequency reconstruction in the decomposed multi-group method (eqs. 4.4--4.5) -/

/-- Zeroth-moment frequency slope `s_{ρ_g}(ν) = Δν_g B(ν, T) - ω₂(ν) B_g` (eq. 4.5). -/
noncomputable def slopeRho {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ω₂ B : ℝ → ℝ) (B_g ν : ℝ) : ℝ :=
  grid.width g * B ν - ω₂ ν * B_g

/-- Unfolding lemma for `slopeRho`. -/
theorem slopeRho_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ω₂ B : ℝ → ℝ) (B_g ν : ℝ) :
    slopeRho grid g ω₂ B B_g ν = grid.width g * B ν - ω₂ ν * B_g := by
  rw [slopeRho]

/-- First-moment frequency slope `s_{Ω · R_g}(Ω, ν)` (eq. 4.5). -/
noncomputable def slopeFlux {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s dB_dT : ℝ → ℝ) (R_g : Space3) (Ω : Sphere3) (ν : ℝ) : ℝ :=
  ((grid.width g / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν /
    grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)) *
      ⟪Ω.1, R_g⟫_ℝ - ⟪Ω.1, R_g⟫_ℝ

/-- Unfolding lemma for `slopeFlux`. -/
theorem slopeFlux_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (L_a L_s : ℝ) (σ_a σ_s dB_dT : ℝ → ℝ) (R_g : Space3) (Ω : Sphere3) (ν : ℝ) :
    slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω ν =
      ((grid.width g / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν /
        grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)) *
          ⟪Ω.1, R_g⟫_ℝ - ⟪Ω.1, R_g⟫_ℝ := by
  rw [slopeFlux]

/-- Reconstructed intensity `I(Ω, ν)` inside frequency group `g` (eq. 4.4). -/
noncomputable def reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ω₁ ω₂ : ℝ → ℝ) (L_a L_s : ℝ) (σ_a σ_s B dB_dT : ℝ → ℝ)
    (B_g ρ_g : ℝ) (R_g : Space3) (Q_g : Sphere3 → ℝ) (Ω : Sphere3) (ν : ℝ) : ℝ :=
  (grid.width g)⁻¹ *
    (ω₁ ν * ρ_g + ⟪Ω.1, R_g⟫_ℝ + Q_g Ω +
      slopeRho grid g ω₂ B B_g ν +
      slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω ν)

/-- Unfolding lemma for `reconstructedIntensity`. -/
theorem reconstructedIntensity_def {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (ω₁ ω₂ : ℝ → ℝ) (L_a L_s : ℝ) (σ_a σ_s B dB_dT : ℝ → ℝ)
    (B_g ρ_g : ℝ) (R_g : Space3) (Q_g : Sphere3 → ℝ) (Ω : Sphere3) (ν : ℝ) :
    reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν =
      (grid.width g)⁻¹ *
        (ω₁ ν * ρ_g + ⟪Ω.1, R_g⟫_ℝ + Q_g Ω +
          slopeRho grid g ω₂ B B_g ν +
          slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω ν) := by
  rw [reconstructedIntensity]

/-! ### 5. Continuous and multi-group FRTE / diffusion PDE predicates -/

/-- Dimensional FRTE system (eq. 2.1) at `(t, x)`. -/
def SolvesDimensionalFRTE (h k c C_v : ℝ)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
    (1 / c) * deriv (fun s ↦ I s x Ω ν) t +
      ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
    σ_a x ν (T t x) * (planckDistribution h k c ν (T t x) - I t x Ω ν) +
      σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
  C_v * deriv (fun s ↦ T s x) t =
    ∫ Ω, (∫ ν in Ioi (0 : ℝ),
      σ_a x ν (T t x) * (I t x Ω ν - planckDistribution h k c ν (T t x))) ∂sphereMeasure 3

/-- Dimensionless FRTE system (eq. 2.2) at `(t, x)`. -/
def SolvesDimensionlessFRTE (C P_0 C_v L_a L_s : ℝ)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
    (1 / C) * deriv (fun s ↦ I s x Ω ν) t +
      ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
    L_a * σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν) +
      L_s * σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
  C_v * deriv (fun s ↦ T s x) t =
    C * P_0 * ∫ Ω, (∫ ν in Ioi (0 : ℝ),
      L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))) ∂sphereMeasure 3

/-- Scaled FRTE system (eq. 2.4, with `P_0 = 1`, `C = 1 / ε`) at `(t, x)`. -/
def SolvesScaledFRTE (ε C_v L_a L_s : ℝ)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
    ε * deriv (fun s ↦ I s x Ω ν) t +
      ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
    L_a * σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν) +
      L_s * σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
  ε * C_v * deriv (fun s ↦ T s x) t =
    ∫ Ω, (∫ ν in Ioi (0 : ℝ),
      L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))) ∂sphereMeasure 3

/-- Gray radiation diffusion equation (eq. 2.6) with inverse mean opacity `invSigma`:
`∂_t (T^4) + C_v ∂_t T = ∇ · ((1/3) invSigma(x, T) ∇(T^4))`. -/
def SolvesGrayDiffusion (C_v : ℝ) (invSigma : Space3 → ℝ → ℝ)
    (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3) : Prop :=
  deriv (fun s ↦ (T s x) ^ 4) t + C_v * deriv (fun s ↦ T s x) t =
    pointwiseDiv (fun y ↦ ((1 / 3 : ℝ) * invSigma y (T t y)) •
      gradient (fun z ↦ (T t z) ^ 4) y) x

/-- Frequency-dependent diffusion limit (FDDL, eq. 2.10) at `(t, x)`. -/
def SolvesFDDL (C_v : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
    (ρ : ℝ → Space3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3) : Prop :=
  (∀ ν : ℝ, 0 < ν →
    deriv (fun s ↦ ρ s x ν) t -
      pointwiseDiv (fun y ↦ ((1 / (3 * σ_s y ν (T t y)))) •
        gradient (fun z ↦ ρ t z ν) y) x =
    σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - ρ t x ν)) ∧
  C_v * deriv (fun s ↦ T s x) t =
    ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * σ_a x ν (T t x) *
      (ρ t x ν - dimensionlessPlanck ν (T t x))

/-- Classical multi-group FRTE system (eq. 3.6) with group coefficients `σ_a_g, σ_s_g`. -/
def SolvesClassicalMultiGroup {G : ℕ} (C P_0 C_v L_a L_s : ℝ)
    (σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ) (B_g : Fin G → ℝ → ℝ)
    (I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ) (T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ (g : Fin G) (Ω : Sphere3),
    (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
      ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
    L_a * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
      L_s * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω)) ∧
  C_v * deriv (fun s ↦ T s x) t =
    C * P_0 * ∫ Ω, (∑ g : Fin G,
      L_a * σ_a_g g x (T t x) * (I_g g t x Ω - B_g g (T t x))) ∂sphereMeasure 3

/-- Decomposed multi-group FRTE system (eq. 4.6) at `(t, x)`. -/
def SolvesDecomposedMultiGroup {G : ℕ} (C P_0 C_v L_a L_s : ℝ)
    (σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ → ℝ) (B_g : Fin G → ℝ → ℝ)
    (I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ) (T : ℝ → Space3 → ℝ)
    (t : ℝ) (x : Space3) : Prop :=
  (∀ (g : Fin G) (Ω : Sphere3),
    (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
      ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
    L_a * σ_a2 g x (T t x) * B_g g (T t x) -
      L_a * σ_a1 g x (T t x) * angRho (I_g g t x) -
      (L_a + L_s) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
      (L_a * σ_a g x (T t x) + L_s * σ_s g x (T t x)) * angQ (I_g g t x) Ω) ∧
  C_v * deriv (fun s ↦ T s x) t =
    4 * Real.pi * C * P_0 * ∑ g : Fin G,
      L_a * (σ_a1 g x (T t x) * angRho (I_g g t x) - σ_a2 g x (T t x) * B_g g (T t x))

/-- Unfolding lemma for `SolvesDimensionalFRTE`. -/
@[simp] theorem solvesDimensionalFRTE_iff {h k c C_v : ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesDimensionalFRTE h k c C_v σ_a σ_s I T t x ↔
      (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
        (1 / c) * deriv (fun s ↦ I s x Ω ν) t +
          ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
        σ_a x ν (T t x) * (planckDistribution h k c ν (T t x) - I t x Ω ν) +
          σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
      C_v * deriv (fun s ↦ T s x) t =
        ∫ Ω, (∫ ν in Ioi (0 : ℝ),
          σ_a x ν (T t x) * (I t x Ω ν - planckDistribution h k c ν (T t x)))
            ∂sphereMeasure 3 := Iff.rfl

/-- Unfolding lemma for `SolvesDimensionlessFRTE`. -/
@[simp] theorem solvesDimensionlessFRTE_iff {C P_0 C_v L_a L_s : ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesDimensionlessFRTE C P_0 C_v L_a L_s σ_a σ_s I T t x ↔
      (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
        (1 / C) * deriv (fun s ↦ I s x Ω ν) t +
          ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
        L_a * σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν) +
          L_s * σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
      C_v * deriv (fun s ↦ T s x) t =
        C * P_0 * ∫ Ω, (∫ ν in Ioi (0 : ℝ),
          L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x)))
            ∂sphereMeasure 3 := Iff.rfl

/-- Unfolding lemma for `SolvesScaledFRTE`. -/
@[simp] theorem solvesScaledFRTE_iff {ε C_v L_a L_s : ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesScaledFRTE ε C_v L_a L_s σ_a σ_s I T t x ↔
      (∀ (Ω : Sphere3) (ν : ℝ), 0 < ν →
        ε * deriv (fun s ↦ I s x Ω ν) t +
          ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ =
        L_a * σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν) +
          L_s * σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) ∧
      ε * C_v * deriv (fun s ↦ T s x) t =
        ∫ Ω, (∫ ν in Ioi (0 : ℝ),
          L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x)))
            ∂sphereMeasure 3 := Iff.rfl

/-- Unfolding lemma for `SolvesGrayDiffusion`. -/
@[simp] theorem solvesGrayDiffusion_iff {C_v : ℝ} {invSigma : Space3 → ℝ → ℝ}
    {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesGrayDiffusion C_v invSigma T t x ↔
      deriv (fun s ↦ (T s x) ^ 4) t + C_v * deriv (fun s ↦ T s x) t =
        pointwiseDiv (fun y ↦ ((1 / 3 : ℝ) * invSigma y (T t y)) •
          gradient (fun z ↦ (T t z) ^ 4) y) x := Iff.rfl

/-- Unfolding lemma for `SolvesFDDL`. -/
@[simp] theorem solvesFDDL_iff {C_v : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {ρ : ℝ → Space3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesFDDL C_v σ_a σ_s ρ T t x ↔
      (∀ ν : ℝ, 0 < ν →
        deriv (fun s ↦ ρ s x ν) t -
          pointwiseDiv (fun y ↦ ((1 / (3 * σ_s y ν (T t y)))) •
            gradient (fun z ↦ ρ t z ν) y) x =
        σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - ρ t x ν)) ∧
      C_v * deriv (fun s ↦ T s x) t =
        ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * σ_a x ν (T t x) *
          (ρ t x ν - dimensionlessPlanck ν (T t x)) := Iff.rfl

/-- Unfolding lemma for `SolvesClassicalMultiGroup`. -/
@[simp] theorem solvesClassicalMultiGroup_iff {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesClassicalMultiGroup C P_0 C_v L_a L_s σ_a_g σ_s_g B_g I_g T t x ↔
      (∀ (g : Fin G) (Ω : Sphere3),
        (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
          ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        L_a * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
          L_s * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω)) ∧
      C_v * deriv (fun s ↦ T s x) t =
        C * P_0 * ∫ Ω, (∑ g : Fin G,
          L_a * σ_a_g g x (T t x) * (I_g g t x Ω - B_g g (T t x))) ∂sphereMeasure 3 := Iff.rfl

/-- Unfolding lemma for `SolvesDecomposedMultiGroup`. -/
@[simp] theorem solvesDecomposedMultiGroup_iff {G : ℕ} {C P_0 C_v L_a L_s : ℝ}
    {σ_a1 σ_a2 σ_a σ_s σ_t : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} :
    SolvesDecomposedMultiGroup C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g I_g T t x ↔
      (∀ (g : Fin G) (Ω : Sphere3),
        (1 / C) * deriv (fun s ↦ I_g g s x Ω) t +
          ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ =
        L_a * σ_a2 g x (T t x) * B_g g (T t x) -
          L_a * σ_a1 g x (T t x) * angRho (I_g g t x) -
          (L_a + L_s) * σ_t g x (T t x) * ⟪Ω.1, angR (I_g g t x)⟫_ℝ -
          (L_a * σ_a g x (T t x) + L_s * σ_s g x (T t x)) * angQ (I_g g t x) Ω) ∧
      C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * C * P_0 * ∑ g : Fin G,
          L_a * (σ_a1 g x (T t x) * angRho (I_g g t x) -
            σ_a2 g x (T t x) * B_g g (T t x)) := Iff.rfl

end Papers.arxiv_2211_16695

end
