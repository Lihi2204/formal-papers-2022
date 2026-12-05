module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.MomentumSpace
public import TauCeti.Topology.Algebra.Module.ModuleTopology

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fourier Transforms and the Tempered-Distribution Dirac Equation

Frequency-normalized Euclidean and Minkowski-phase Fourier transforms on
$\mathcal{S}(\mathbb{R}^4, \mathfrak{S})$ and their extension to spinor-valued tempered
distributions $\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$, together with the Fourier equivalence
for the Dirac equation (`main.tex` lines 970--975) and explicit nonzero
plane-wave / Dirac-delta solutions in Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`).

## Main definitions
- `diracFourierTransform`, `diracFourierTransformCLE`, `minkDiracFourierTransform`:
  Euclidean and Minkowski-phase Fourier transforms on $\mathcal{S}(\mathbb{R}^4, \mathfrak{S})$.
- `scalarDiracFourierTransform`, `scalarDiracFourierTransformCLE`: scalar transform on
  $\mathcal{S}(\mathbb{R}^4, \mathbb{C})$.
- `diracFourierTransformDist`, `diracFourierTransformDistCLE`, `diracSpinorDelta`:
  tempered-distribution Fourier transform and spinor-valued Dirac delta distributions.
- `gammaMatrixCLM`, `diracMomentumOpDist`, `diracPositionOpDist`: momentum-space and
  position-space Dirac operators on $\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$.

## Main results
- `lineDerivOp_diracFourierTransform`, `lineDerivOp_minkDiracFourierTransform`,
  `lineDerivOp_diracFourierTransformDist`: derivative-multiplication intertwining.
- `diracPositionOpDist_diracFourierTransformDist`, `dirac_equation_iff_fourier`:
  tempered-distribution Fourier equivalence for the Dirac equation.
- `diracMomentumOpDist_diracSpinorDelta`, `dirac_equation_of_diracSlashedOp`,
  `exists_nonzero_dirac_equation_solution`, `dirac_equation_solution_mass_unique`,
  `dirac_equation_nonvacuous`: explicit nonzero plane-wave / delta solutions and joint
  intended-domain non-vacuity.
- `diracFourierTransformDist_toTemperedDistributionCLM`: Schwartz/distribution compatibility.
- `diracSpinorDelta_ne_zero`, `diracFourierTransformDist_diracSpinorDelta_apply`:
  nonvanishing and plane-wave pairing of spinor delta distributions.

## Source correspondence
- `main.tex` line 599 and lines 970--975.

## Formalization Notes

None.
-/

public section

open scoped LineDeriv FourierTransform SchwartzMap

namespace Papers.arxiv_2204_12842

section SchwartzFourier

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

private noncomputable def scaleInvTwoPi :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) (2 * Real.pi)⁻¹
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).toContinuousLinearEquiv

private noncomputable def negTimeCLE :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then -p i else p i)
      map_add' := fun _ _ ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hff : f.comp f = LinearMap.id := LinearMap.ext fun p ↦ by
    ext i
    change (if i = 0 then -(if i = 0 then -p i else p i)
      else (if i = 0 then -p i else p i)) = p i
    split_ifs <;> simp
  { toLinearEquiv := LinearEquiv.ofLinearMap f f hff hff
    continuous_toFun := f.continuous_of_finiteDimensional
    continuous_invFun := f.continuous_of_finiteDimensional }

private lemma negTimeCLE_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    negTimeCLE x i = if i = 0 then -x i else x i := rfl

private lemma realFourierChar_eq_circleExp (t : ℝ) :
    Real.fourierChar t = Circle.exp (2 * Real.pi * t) :=
  Subtype.ext <| by rw [Real.fourierChar_apply, Circle.coe_exp]

private lemma inner_single_one_eq_coord (r : Fin 4) :
    (fun p : EuclideanSpace ℝ (Fin 4) ↦ inner ℝ p (EuclideanSpace.single r (1 : ℝ))) =
      (fun p ↦ p r) := by
  ext p; simp [EuclideanSpace.inner_single_right]

private lemma two_pi_mul_neg_inner_scaleInvTwoPi (p x : EuclideanSpace ℝ (Fin 4)) :
    2 * Real.pi * -inner ℝ p (scaleInvTwoPi x) = -inner ℝ p x := by
  change 2 * Real.pi * -inner ℝ p ((2 * Real.pi)⁻¹ • x) = -inner ℝ p x
  rw [inner_smul_right]; field_simp [Real.pi_ne_zero]

private noncomputable def scaledFourierCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] :
    𝓢(EuclideanSpace ℝ (Fin 4), E) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), E) :=
  let fwd : 𝓢(EuclideanSpace ℝ (Fin 4), E) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), E) :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi).comp
      (SchwartzMap.fourierTransformCLM ℂ)
  { toLinearEquiv :=
      { toFun := fwd
        invFun := fun Ψ ↦
          𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi.symm Ψ)
        map_add' := fwd.map_add
        map_smul' := fwd.map_smul
        left_inv := fun Φ ↦ by
          change 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi.symm
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi (𝓕 Φ))) = Φ
          have hcomp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi.symm
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi (𝓕 Φ)) = 𝓕 Φ := by
            apply SchwartzMap.ext; intro x; simp
          rw [hcomp, FourierPair.fourierInv_fourier_eq]
        right_inv := fun Ψ ↦ by
          change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi
            (𝓕 (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi.symm Ψ))) = Ψ
          rw [FourierInvPair.fourier_fourierInv_eq]; apply SchwartzMap.ext; intro x; simp }
    continuous_toFun := fwd.continuous
    continuous_invFun := ContinuousFourierInv.continuous_fourierInv.comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi.symm).continuous }

private lemma scaledFourier_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), E)) (x : EuclideanSpace ℝ (Fin 4)) :
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi).comp
      (SchwartzMap.fourierTransformCLM ℂ)) Φ x =
      ∫ p : EuclideanSpace ℝ (Fin 4), Circle.exp (-inner ℝ p x) • Φ p := by
  change (𝓕 (Φ : EuclideanSpace ℝ (Fin 4) → E)) (scaleInvTwoPi x) = _
  rw [Real.fourier_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [realFourierChar_eq_circleExp, two_pi_mul_neg_inner_scaleInvTwoPi]

private lemma completeSpace_diracSpinorSpace (hS : Module.finrank ℂ S = 2) :
    CompleteSpace (DiracSpinorSpace S) := by
  have _ : FiniteDimensional ℂ S := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional ℂ (ConjugateSpace S) :=
    (ConjugateSpace.finite_iff_finite_conjugateSpace).mpr inferInstance
  exact FiniteDimensional.completeSpace ℂ _

private lemma integrable_circleExp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), E)) (x : EuclideanSpace ℝ (Fin 4)) :
    MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin 4) ↦ Circle.exp (-inner ℝ p x) • Φ p) := by
  have hev : (fun p : EuclideanSpace ℝ (Fin 4) ↦ Circle.exp (-inner ℝ p x) • Φ p) =
      fun p ↦ Real.fourierChar (-inner ℝ p (scaleInvTwoPi x)) • Φ p := by
    funext p; rw [realFourierChar_eq_circleExp, two_pi_mul_neg_inner_scaleInvTwoPi]
  rw [hev]; exact (Real.fourierIntegral_convergent_iff (scaleInvTwoPi x)).mpr Φ.integrable

/-- Frequency-normalized Euclidean Schwartz Fourier transform
$(\mathcal{F}_{\mathrm{phys}}\Phi)(x) = \int_{\mathbb{R}^4} e^{-i \langle x, p \rangle}
\Phi(p)\,dp$. -/
noncomputable def diracFourierTransform :
    𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi).comp
    (SchwartzMap.fourierTransformCLM ℂ)

/-- Inverse of `diracFourierTransform` when $\dim_\mathbb{C} S = 2$. -/
noncomputable def diracFourierTransformCLE (hS : Module.finrank ℂ S = 2) :
    𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  let _ : CompleteSpace (DiracSpinorSpace S) := completeSpace_diracSpinorSpace hS
  scaledFourierCLE (DiracSpinorSpace S)

theorem diracFourierTransform_apply
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (x : EuclideanSpace ℝ (Fin 4)) :
    diracFourierTransform Φ x =
      ∫ p : EuclideanSpace ℝ (Fin 4), Circle.exp (-inner ℝ p x) • Φ p := by
  exact scaledFourier_apply Φ x

/-- Multiplication by $p_r$ corresponds under `diracFourierTransform` to
$i \frac{\partial}{\partial x_r}$. -/
theorem lineDerivOp_diracFourierTransform
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (r : Fin 4) :
    Complex.I • ∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransform Φ) =
      diracFourierTransform (SchwartzMap.smulLeftCLM (DiracSpinorSpace S)
        (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r) Φ) := by
  have h1 : ∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransform Φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi
        (∂_{scaleInvTwoPi (EuclideanSpace.single r (1 : ℝ))} (𝓕 Φ)) :=
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv
      ℂ (EuclideanSpace.single r (1 : ℝ)) scaleInvTwoPi (𝓕 Φ)
  have h2 : ∂_{scaleInvTwoPi (EuclideanSpace.single r (1 : ℝ))} (𝓕 Φ) =
      (2 * Real.pi)⁻¹ • ∂_{EuclideanSpace.single r (1 : ℝ)} (𝓕 Φ) :=
    LineDeriv.lineDerivOp_left_smul (2 * Real.pi)⁻¹ (EuclideanSpace.single r (1 : ℝ)) (𝓕 Φ)
  have h3 := SchwartzMap.lineDerivOp_fourier_eq Φ (EuclideanSpace.single r (1 : ℝ))
  rw [inner_single_one_eq_coord r] at h3
  rw [h1, h2, h3]
  apply SchwartzMap.ext; intro x
  simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    FourierSMul.fourier_smul, ← algebraMap_smul ℂ (2 * Real.pi)⁻¹, Complex.coe_algebraMap,
    smul_smul]
  have hcoeff : Complex.I * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * -(2 * Real.pi * Complex.I)) = 1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc Complex.I * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * -(2 * Real.pi * Complex.I))
        = -(Complex.I * Complex.I) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (2 * Real.pi)) := by
          push_cast; ring
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]; push_cast; field_simp [hpi]
  rw [hcoeff, one_smul]; rfl

theorem diracFourierTransform_postcompCLM (hS : Module.finrank ℂ S = 2)
    (L : DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    (diracFourierTransform Φ).postcompCLM L = diracFourierTransform (Φ.postcompCLM L) := by
  have _ : CompleteSpace (DiracSpinorSpace S) := completeSpace_diracSpinorSpace hS
  apply SchwartzMap.ext; intro x
  rw [SchwartzMap.postcompCLM_apply, diracFourierTransform_apply, diracFourierTransform_apply,
    ← L.integral_comp_comm (integrable_circleExp_smul Φ x)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [SchwartzMap.postcompCLM_apply, Circle.smul_def, Circle.smul_def, L.map_smul]

/-- Companion Minkowski-phase Schwartz Fourier transform
$(\mathcal{F}_{\mathrm{Mink}}\Phi)(x) = \int_{\mathbb{R}^4} e^{i (x_0 p_0 - x_1 p_1 -
x_2 p_2 - x_3 p_3)} \Phi(p)\,dp$, matching $\widehat{x}(p) = \exp(i g(x, p))$. -/
noncomputable def minkDiracFourierTransform :
    𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) →L[ℂ]
      𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negTimeCLE).comp diracFourierTransform

theorem minkDiracFourierTransform_apply
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (x : EuclideanSpace ℝ (Fin 4)) :
    minkDiracFourierTransform Φ x =
      ∫ p : EuclideanSpace ℝ (Fin 4),
        Circle.exp (x 0 * p 0 - x 1 * p 1 - x 2 * p 2 - x 3 * p 3) • Φ p := by
  change diracFourierTransform Φ (negTimeCLE x) = _
  rw [diracFourierTransform_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have harg : -inner ℝ p (negTimeCLE x) = x 0 * p 0 - x 1 * p 1 - x 2 * p 2 - x 3 * p 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [negTimeCLE_apply, RCLike.inner_apply, conj_trivial]; simp; ring
  dsimp only; rw [harg]

/-- Under `minkDiracFourierTransform`, $i \partial_{x_r}$ corresponds to
$(-1)^{\delta_{r,0}} p_r$. -/
theorem lineDerivOp_minkDiracFourierTransform
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (r : Fin 4) :
    Complex.I • ∂_{EuclideanSpace.single r (1 : ℝ)} (minkDiracFourierTransform Φ) =
      minkDiracFourierTransform (SchwartzMap.smulLeftCLM (DiracSpinorSpace S)
        (fun p : EuclideanSpace ℝ (Fin 4) ↦ if r = 0 then -p r else p r) Φ) := by
  have h1 : ∂_{EuclideanSpace.single r (1 : ℝ)} (minkDiracFourierTransform Φ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negTimeCLE
        (∂_{negTimeCLE (EuclideanSpace.single r (1 : ℝ))} (diracFourierTransform Φ)) :=
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv
      ℂ (EuclideanSpace.single r (1 : ℝ)) negTimeCLE (diracFourierTransform Φ)
  have hvec : negTimeCLE (EuclideanSpace.single r (1 : ℝ)) =
      (if r = 0 then (-1 : ℝ) else 1) • EuclideanSpace.single r (1 : ℝ) := by
    ext i
    simp only [negTimeCLE_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    fin_cases r <;> fin_cases i <;> simp
  have h2 : ∂_{negTimeCLE (EuclideanSpace.single r (1 : ℝ))} (diracFourierTransform Φ) =
      (if r = 0 then (-1 : ℝ) else 1) •
        ∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransform Φ) := by
    rw [hvec]; exact LineDeriv.lineDerivOp_left_smul _ (EuclideanSpace.single r (1 : ℝ)) _
  have ht : (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r).HasTemperateGrowth := by
    rw [← inner_single_one_eq_coord r]
    exact ((innerSL ℝ).flip (EuclideanSpace.single r (1 : ℝ))).hasTemperateGrowth
  have hfun : (fun p : EuclideanSpace ℝ (Fin 4) ↦ if r = 0 then -p r else p r) =
      (if r = 0 then (-1 : ℝ) else 1) • (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r) := by
    ext p; split_ifs <;> simp
  let c : ℂ := if r = 0 then -1 else 1
  have hsmul : ∀ (f : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)),
      (if r = 0 then (-1 : ℝ) else 1) • f = c • f := fun f ↦ by
    apply SchwartzMap.ext; intro y
    change (if r = 0 then (-1 : ℝ) else 1) • f y = c • f y
    rw [← algebraMap_smul ℂ (if r = 0 then (-1 : ℝ) else 1), Complex.coe_algebraMap]
    dsimp [c]; split_ifs <;> simp
  rw [h1, h2, hfun, SchwartzMap.smulLeftCLM_real_smul ht]
  apply SchwartzMap.ext; intro x
  simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  change Complex.I • ((if r = 0 then (-1 : ℝ) else 1) •
      (∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransform Φ) (negTimeCLE x))) =
    (diracFourierTransform ((if r = 0 then (-1 : ℝ) else 1) •
      SchwartzMap.smulLeftCLM (DiracSpinorSpace S)
        (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r) Φ)) (negTimeCLE x)
  rw [hsmul, diracFourierTransform.map_smul, smul_apply,
    ← algebraMap_smul ℂ (if r = 0 then (-1 : ℝ) else 1), Complex.coe_algebraMap,
    show ((if r = 0 then (-1 : ℝ) else 1 : ℝ) : ℂ) = c from by dsimp [c]; split_ifs <;> simp,
    smul_comm Complex.I c]
  congr 1
  exact congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) ↦ f (negTimeCLE x))
    (lineDerivOp_diracFourierTransform Φ r)

end SchwartzFourier

section TemperedDistributionFourier

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- Scalar frequency-normalized Euclidean Schwartz Fourier transform
$(\mathcal{F}_{\mathrm{phys}} g)(x) = \int_{\mathbb{R}^4} e^{-i \langle p, x \rangle}
g(p)\,dp$. -/
noncomputable def scalarDiracFourierTransform :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleInvTwoPi).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem scalarDiracFourierTransform_apply (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    scalarDiracFourierTransform g x =
      ∫ p : EuclideanSpace ℝ (Fin 4), Circle.exp (-inner ℝ p x) • g p := by
  exact scaledFourier_apply g x

/-- Continuous linear equivalence for `scalarDiracFourierTransform`. -/
noncomputable def scalarDiracFourierTransformCLE :
    𝓢(EuclideanSpace ℝ (Fin 4), ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
  scaledFourierCLE ℂ

@[simp] theorem scalarDiracFourierTransformCLE_apply (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    scalarDiracFourierTransformCLE g = scalarDiracFourierTransform g := by rfl

/-- Extension of the frequency-normalized Euclidean Fourier transform to spinor-valued
tempered distributions $\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$. -/
noncomputable def diracFourierTransformDist :
    𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  PointwiseConvergenceCLM.precomp (DiracSpinorSpace S) scalarDiracFourierTransform

@[simp] theorem diracFourierTransformDist_apply
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    diracFourierTransformDist T g = T (scalarDiracFourierTransform g) := by rfl

/-- Continuous linear equivalence for `diracFourierTransformDist`. -/
noncomputable def diracFourierTransformDistCLE :
    𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) ≃L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  let invCLM := PointwiseConvergenceCLM.precomp (DiracSpinorSpace S)
    scalarDiracFourierTransformCLE.symm.toContinuousLinearMap
  { toLinearEquiv :=
      { toFun := diracFourierTransformDist
        invFun := invCLM
        map_add' := diracFourierTransformDist.map_add
        map_smul' := diracFourierTransformDist.map_smul
        left_inv := fun T ↦ DFunLike.ext _ _ fun g ↦ by
          change T (scalarDiracFourierTransformCLE (scalarDiracFourierTransformCLE.symm g)) = T g
          rw [scalarDiracFourierTransformCLE.apply_symm_apply]
        right_inv := fun T ↦ DFunLike.ext _ _ fun g ↦ by
          change T (scalarDiracFourierTransformCLE.symm (scalarDiracFourierTransformCLE g)) = T g
          rw [scalarDiracFourierTransformCLE.symm_apply_apply] }
    continuous_toFun := diracFourierTransformDist.continuous
    continuous_invFun := invCLM.continuous }

@[simp] theorem diracFourierTransformDistCLE_apply
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    diracFourierTransformDistCLE T = diracFourierTransformDist T := by rfl

private lemma scalarDiracFourierTransform_lineDerivOp (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (r : Fin 4) :
    (-Complex.I) • scalarDiracFourierTransform (∂_{EuclideanSpace.single r (1 : ℝ)} g) =
      SchwartzMap.smulLeftCLM ℂ (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ))
        (scalarDiracFourierTransform g) := by
  have htR : (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r).HasTemperateGrowth := by
    rw [← inner_single_one_eq_coord r]
    exact ((innerSL ℝ).flip (EuclideanSpace.single r (1 : ℝ))).hasTemperateGrowth
  have htC : (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp htR
  have hF := SchwartzMap.fourier_lineDerivOp_eq g (EuclideanSpace.single r (1 : ℝ))
  rw [inner_single_one_eq_coord r] at hF
  apply SchwartzMap.ext; intro p
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htC]
  change (-Complex.I) * ((𝓕 (∂_{EuclideanSpace.single r (1 : ℝ)} g)) (scaleInvTwoPi p)) =
    (p r : ℂ) * ((𝓕 g) (scaleInvTwoPi p))
  rw [hF, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htR]
  change (-Complex.I) * ((2 * Real.pi * Complex.I) *
      (((2 * Real.pi)⁻¹ • p) r • (𝓕 g) (scaleInvTwoPi p))) = (p r : ℂ) * ((𝓕 g) (scaleInvTwoPi p))
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc (-Complex.I) * (2 * ↑Real.pi * Complex.I *
        (↑((2 * Real.pi)⁻¹ * p r) * (𝓕 g) (scaleInvTwoPi p)))
      = (-(Complex.I * Complex.I)) * ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) *
        ((p r : ℂ) * (𝓕 g) (scaleInvTwoPi p)) := by push_cast; ring
    _ = (p r : ℂ) * (𝓕 g) (scaleInvTwoPi p) := by
      rw [Complex.I_mul_I, neg_neg, one_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hpi), one_mul]

/-- Multiplication by $p_r$ corresponds under `diracFourierTransformDist` to
$i \frac{\partial}{\partial x_r}$ on tempered distributions. -/
theorem lineDerivOp_diracFourierTransformDist
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (r : Fin 4) :
    Complex.I • ∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransformDist T) =
      diracFourierTransformDist (TemperedDistribution.smulLeftCLM (DiracSpinorSpace S)
        (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ)) T) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  simp only [smul_apply, diracFourierTransformDist_apply,
    TemperedDistribution.lineDerivOp_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  rw [map_neg, map_neg, smul_neg, ← map_smul, ← map_neg, ← neg_smul,
    scalarDiracFourierTransform_lineDerivOp]

/-- `diracFourierTransformDist` commutes with postcomposition by any continuous linear operator
on `DiracSpinorSpace S`. -/
theorem diracFourierTransformDist_postcomp (L : DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S)
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    PointwiseConvergenceCLM.postcomp (𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) L
        (diracFourierTransformDist T) =
      diracFourierTransformDist
        (PointwiseConvergenceCLM.postcomp (𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) L T) := by
  exact DFunLike.ext _ _ fun _ ↦ rfl

/-- Compatibility between `diracFourierTransformDist` and `diracFourierTransform` under the
canonical embedding $\mathcal{S} \hookrightarrow \mathcal{S}'$. -/
theorem diracFourierTransformDist_toTemperedDistributionCLM (hS : Module.finrank ℂ S = 2)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    diracFourierTransformDist (SchwartzMap.toTemperedDistributionCLM _ _ MeasureTheory.volume Φ) =
      SchwartzMap.toTemperedDistributionCLM _ _ MeasureTheory.volume
        (diracFourierTransform Φ) := by
  have _ : CompleteSpace (DiracSpinorSpace S) := completeSpace_diracSpinorSpace hS
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [diracFourierTransformDist_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply (E := EuclideanSpace ℝ (Fin 4))
      (F := DiracSpinorSpace S) MeasureTheory.volume Φ (scalarDiracFourierTransform g),
    SchwartzMap.toTemperedDistributionCLM_apply_apply (E := EuclideanSpace ℝ (Fin 4))
      (F := DiracSpinorSpace S) MeasureTheory.volume (diracFourierTransform Φ) g]
  have hlhs : ∫ p : EuclideanSpace ℝ (Fin 4), (scalarDiracFourierTransform g p) • Φ p =
      ∫ p : EuclideanSpace ℝ (Fin 4), ∫ x : EuclideanSpace ℝ (Fin 4),
        (Circle.exp (-inner ℝ x p) • g x) • Φ p := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [scalarDiracFourierTransform_apply]
    let LΦ : ℂ →L[ℂ] DiracSpinorSpace S :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (Φ p)
    exact (LΦ.integral_comp_comm (integrable_circleExp_smul g p)).symm
  have hrhs : ∫ x : EuclideanSpace ℝ (Fin 4), g x • diracFourierTransform Φ x =
      ∫ x : EuclideanSpace ℝ (Fin 4), ∫ p : EuclideanSpace ℝ (Fin 4),
        (Circle.exp (-inner ℝ x p) • g x) • Φ p := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [diracFourierTransform_apply, ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [real_inner_comm x p, Circle.smul_def, Circle.smul_def, smul_smul, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs]
  have hint_prod : MeasureTheory.Integrable
      (Function.uncurry fun p x : EuclideanSpace ℝ (Fin 4) ↦
        (Circle.exp (-inner ℝ x p) • g x) • Φ p)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcont : Continuous (fun px : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (Circle.exp (-inner ℝ px.2 px.1) • g px.2) • Φ px.1) :=
      ((Circle.exp.continuous.comp ((continuous_inner.comp
          (continuous_snd.prodMk continuous_fst)).neg)).smul
        (g.continuous.comp continuous_snd)).smul (Φ.continuous.comp continuous_fst)
    refine (Φ.integrable.norm.mul_prod g.integrable.norm).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun px ↦ ?_)
    simp only [Function.uncurry, norm_smul, Circle.smul_def, Circle.norm_coe, one_mul]
    rw [mul_comm]
  exact MeasureTheory.integral_integral_swap hint_prod

/-- Spinor-valued Dirac delta distribution $\delta_p \otimes \Psi_0 \in
\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$. -/
noncomputable def diracSpinorDelta (p : EuclideanSpace ℝ (Fin 4)) (Ψ₀ : DiracSpinorSpace S) :
    𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  PointwiseConvergenceCLM.postcomp (𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) Ψ₀)
    (TemperedDistribution.delta p)

@[simp] theorem diracSpinorDelta_apply (p : EuclideanSpace ℝ (Fin 4)) (Ψ₀ : DiracSpinorSpace S)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) : diracSpinorDelta p Ψ₀ g = g p • Ψ₀ := by rfl

@[simp] theorem diracSpinorDelta_smul (p : EuclideanSpace ℝ (Fin 4)) (c : ℂ)
    (Ψ₀ : DiracSpinorSpace S) : diracSpinorDelta p (c • Ψ₀) = c • diracSpinorDelta p Ψ₀ := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  simp only [diracSpinorDelta_apply, smul_apply, smul_smul, mul_comm]

/-- A spinor-valued Dirac delta distribution with nonzero spinor amplitude is nonzero. -/
theorem diracSpinorDelta_ne_zero (p : EuclideanSpace ℝ (Fin 4)) {Ψ₀ : DiracSpinorSpace S}
    (hΨ₀ : Ψ₀ ≠ 0) : diracSpinorDelta p Ψ₀ ≠ 0 := by
  intro hzero
  let b : ContDiffBump p := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f : EuclideanSpace ℝ (Fin 4) → ℂ := fun x ↦ (b x : ℂ)
  have hf_supp : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  let g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) := hf_supp.toSchwartzMap hf_smooth
  have hgp : g p = 1 := by
    change (b p : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt b.rIn_pos))]; simp
  have h0 := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) ↦ T g) hzero
  simp only [diracSpinorDelta_apply, zero_apply, hgp, one_smul] at h0
  exact hΨ₀ h0

/-- The Fourier transform of a spinor-valued Dirac delta distribution $\delta_p \otimes \Psi_0$
acts on test functions by pairing with the plane wave $x \mapsto e^{-i \langle x, p \rangle}
\Psi_0$. -/
theorem diracFourierTransformDist_diracSpinorDelta_apply (p : EuclideanSpace ℝ (Fin 4))
    (Ψ₀ : DiracSpinorSpace S) (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    diracFourierTransformDist (diracSpinorDelta p Ψ₀) g =
      (∫ x : EuclideanSpace ℝ (Fin 4), Circle.exp (-inner ℝ x p) • g x) • Ψ₀ := by
  rw [diracFourierTransformDist_apply, diracSpinorDelta_apply, scalarDiracFourierTransform_apply]

end TemperedDistributionFourier

section DiracFourierEquiv

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

private lemma hasTemperateGrowth_coord_complex (r : Fin 4) :
    (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ)).HasTemperateGrowth := by
  have hinner : (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r) =
      fun p ↦ inner ℝ p (EuclideanSpace.single r (1 : ℝ)) := by
    ext p; simp [EuclideanSpace.inner_single_right]
  have htR : (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r).HasTemperateGrowth := by
    rw [hinner]
    exact ((innerSL ℝ).flip (EuclideanSpace.single r (1 : ℝ))).hasTemperateGrowth
  exact Complex.ofRealCLM.hasTemperateGrowth.comp htR

/-- Continuous linear map version of `gammaMatrix e r` on the finite-dimensional spinor space
$\mathfrak{S} = S \oplus \overline{S}$. -/
noncomputable def gammaMatrixCLM (e : Module.Basis (Fin 2) ℂ S) (r : Fin 4) :
    DiracSpinorSpace S →L[ℂ] DiracSpinorSpace S :=
  let _ : FiniteDimensional ℂ S :=
    Module.finite_of_finrank_pos (by rw [finrank_eq_two_of_basis e]; decide)
  let _ : FiniteDimensional ℂ (ConjugateSpace S) :=
    (ConjugateSpace.finite_iff_finite_conjugateSpace).mpr inferInstance
  let _ : FiniteDimensional ℂ (DiracSpinorSpace S) :=
    Module.finite_of_finrank_pos
      (by rw [finrank_diracSpinorSpace (finrank_eq_two_of_basis e)]; decide)
  LinearMap.toContinuousLinearMap (gammaMatrix e r)

@[simp] theorem gammaMatrixCLM_apply (e : Module.Basis (Fin 2) ℂ S) (r : Fin 4)
    (v : DiracSpinorSpace S) : gammaMatrixCLM e r v = gammaMatrix e r v := by rfl

/-- Momentum-space Dirac operator $\slashed{p} = \sum_{r=0}^3 \gamma_r p_r$ acting on
spinor-valued tempered distributions $\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$. -/
noncomputable def diracMomentumOpDist (e : Module.Basis (Fin 2) ℂ S) :
    𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  ∑ r : Fin 4,
    (PointwiseConvergenceCLM.postcomp (𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (gammaMatrixCLM e r)).comp
      (TemperedDistribution.smulLeftCLM (DiracSpinorSpace S)
        (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ)))

@[simp] theorem diracMomentumOpDist_apply (e : Module.Basis (Fin 2) ℂ S)
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S))
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    diracMomentumOpDist e T g =
      ∑ r : Fin 4, gammaMatrix e r
        (T (SchwartzMap.smulLeftCLM ℂ (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p r : ℂ)) g)) := by
  dsimp only [diracMomentumOpDist]
  rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rfl

/-- Position-space Dirac operator $i \gamma \cdot \partial = \sum_{r=0}^3 i \gamma_r
\frac{\partial}{\partial x_r}$ acting on spinor-valued tempered distributions
$\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$. -/
noncomputable def diracPositionOpDist (e : Module.Basis (Fin 2) ℂ S) :
    𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) →L[ℂ]
      𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) :=
  ∑ r : Fin 4,
    Complex.I •
      ((PointwiseConvergenceCLM.postcomp (𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
          (gammaMatrixCLM e r)).comp
        (LineDeriv.lineDerivOpCLM ℂ _ (EuclideanSpace.single r (1 : ℝ))))

theorem diracPositionOpDist_apply (e : Module.Basis (Fin 2) ℂ S)
    (Ψ : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S))
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    diracPositionOpDist e Ψ g =
      ∑ r : Fin 4, Complex.I • gammaMatrix e r (∂_{EuclideanSpace.single r (1 : ℝ)} Ψ g) := by
  dsimp only [diracPositionOpDist]
  rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rfl

/-- Intertwining of the position-space and momentum-space Dirac operators under
`diracFourierTransformDist`. -/
theorem diracPositionOpDist_diracFourierTransformDist (e : Module.Basis (Fin 2) ℂ S)
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    diracPositionOpDist e (diracFourierTransformDist T) =
      diracFourierTransformDist (diracMomentumOpDist e T) := by
  dsimp only [diracPositionOpDist, diracMomentumOpDist]
  rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]
  rw [← map_smul, lineDerivOp_diracFourierTransformDist T r,
    diracFourierTransformDist_postcomp (gammaMatrixCLM e r)]

/-- **Fourier equivalence for the Dirac equation (`main.tex` lines 970--975)**:
on spinor-valued tempered distributions $\mathcal{S}'(\mathbb{R}^4, \mathfrak{S})$, the
position-space Dirac equation $i \gamma \cdot \partial \Psi = m \Psi$ holds for
$\Psi = \mathcal{F}_{\mathrm{phys}} T$ iff the momentum-space Dirac equation
$\slashed{p} T = m T$ holds. -/
theorem dirac_equation_iff_fourier (e : Module.Basis (Fin 2) ℂ S) (m : ℂ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) :
    diracPositionOpDist e (diracFourierTransformDist T) = m • diracFourierTransformDist T ↔
      diracMomentumOpDist e T = m • T := by
  rw [diracPositionOpDist_diracFourierTransformDist, ← map_smul diracFourierTransformDist m T,
    ← diracFourierTransformDistCLE_apply, ← diracFourierTransformDistCLE_apply]
  exact diracFourierTransformDistCLE.injective.eq_iff

/-- Action of the momentum-space Dirac operator on a spinor-valued Dirac delta distribution
$\delta_p \otimes \Psi_0$. -/
theorem diracMomentumOpDist_diracSpinorDelta (e : Module.Basis (Fin 2) ℂ S)
    (p : EuclideanSpace ℝ (Fin 4)) (Ψ₀ : DiracSpinorSpace S) :
    diracMomentumOpDist e (diracSpinorDelta p Ψ₀) =
      diracSpinorDelta p (diracSlashedOp e (fun r ↦ p r) Ψ₀) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [diracMomentumOpDist_apply, diracSpinorDelta_apply, diracSlashedOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [diracSpinorDelta_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord_complex r),
    ← algebraMap_smul ℂ (p r), Complex.coe_algebraMap, smul_eq_mul,
    mul_comm, ← smul_smul, map_smul, map_smul]

/-- Every algebraic solution $\slashed{p}\Psi_0 = m\Psi_0$ at momentum $p \in \mathbb{R}^4$ yields
a Dirac-delta solution $T = \delta_p \otimes \Psi_0$ of the momentum-space Dirac equation and a
plane-wave solution $\mathcal{F}_{\mathrm{phys}} T$ of the position-space Dirac equation. -/
theorem dirac_equation_of_diracSlashedOp (e : Module.Basis (Fin 2) ℂ S) (m : ℂ)
    (p : EuclideanSpace ℝ (Fin 4)) (Ψ₀ : DiracSpinorSpace S)
    (hΨ : diracSlashedOp e (fun r ↦ p r) Ψ₀ = m • Ψ₀) :
    diracMomentumOpDist e (diracSpinorDelta p Ψ₀) = m • diracSpinorDelta p Ψ₀ ∧
      diracPositionOpDist e (diracFourierTransformDist (diracSpinorDelta p Ψ₀)) =
        m • diracFourierTransformDist (diracSpinorDelta p Ψ₀) := by
  have hmom : diracMomentumOpDist e (diracSpinorDelta p Ψ₀) = m • diracSpinorDelta p Ψ₀ := by
    rw [diracMomentumOpDist_diracSpinorDelta, hΨ, diracSpinorDelta_smul]
  exact ⟨hmom, (dirac_equation_iff_fourier e m (diracSpinorDelta p Ψ₀)).mpr hmom⟩

/-- For every real mass $m \in \mathbb{R}$, there exists a nonzero tempered distribution
$T = \delta_{(m,0,0,0)} \otimes \Psi_0$ whose Fourier transform is a nonzero plane-wave solution
of the position-space Dirac equation. -/
theorem exists_nonzero_dirac_equation_solution (e : Module.Basis (Fin 2) ℂ S) (m : ℝ) :
    ∃ T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S),
      T ≠ 0 ∧ diracFourierTransformDist T ≠ 0 ∧
      diracMomentumOpDist e T = (m : ℂ) • T ∧
      diracPositionOpDist e (diracFourierTransformDist T) =
        (m : ℂ) • diracFourierTransformDist T := by
  let Ψ₀ : DiracSpinorSpace S := gammaMatrix e 0 (e 0, 0) + (e 0, 0)
  have hgrad : gammaMatrix e 0 (e 0, 0) ∈ diracGrading S 1 := by
    rw [gammaMatrix_eq_cliffordMapComplex]
    exact cliffordMapComplex_mem_diracGrading_one (basisSymplecticIso e) (worldTetradTensor e 0)
      (mem_diracGrading_zero.mpr rfl)
  have hfst : (gammaMatrix e 0 (e 0, 0)).1 = 0 := mem_diracGrading_one.mp hgrad
  have hΨ₀ : Ψ₀ ≠ 0 := by
    intro h0
    have h1 : Ψ₀.1 = 0 := congrArg Prod.fst h0
    simp only [Ψ₀, Prod.fst_add, hfst, zero_add] at h1
    exact e.ne_zero 0 h1
  have hγΨ₀ : gammaMatrix e 0 Ψ₀ = Ψ₀ := by
    dsimp only [Ψ₀]
    rw [map_add]
    have hsq : gammaMatrix e 0 (gammaMatrix e 0 (e 0, 0)) = (e 0, 0) := by
      change (gammaMatrix e 0 * gammaMatrix e 0) (e 0, 0) = (e 0, 0)
      rw [gammaMatrix_zero_sq e]
      rfl
    rw [hsq, add_comm]
  let p : EuclideanSpace ℝ (Fin 4) := m • EuclideanSpace.single 0 (1 : ℝ)
  let T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) := diracSpinorDelta p Ψ₀
  have hT : T ≠ 0 := diracSpinorDelta_ne_zero p hΨ₀
  have hFT : diracFourierTransformDist T ≠ 0 := by
    intro h0
    apply hT
    apply diracFourierTransformDistCLE.injective
    rw [diracFourierTransformDistCLE_apply, map_zero]
    exact h0
  have hslashed : diracSlashedOp e (fun r ↦ p r) Ψ₀ = (m : ℂ) • Ψ₀ := by
    rw [diracSlashedOp_apply, Fin.sum_univ_four]
    have hp0 : p 0 = m := by simp [p]
    have hp1 : p 1 = 0 := by simp [p]
    have hp2 : p 2 = 0 := by simp [p]
    have hp3 : p 3 = 0 := by simp [p]
    simp only [hp0, hp1, hp2, hp3, zero_smul, add_zero, hγΨ₀, ← algebraMap_smul ℂ m,
      Complex.coe_algebraMap]
  have ⟨hmom, hpos⟩ := dirac_equation_of_diracSlashedOp e (m : ℂ) p Ψ₀ hslashed
  exact ⟨T, hT, hFT, hmom, hpos⟩

/-- A nonzero solution of the momentum-space Dirac equation determines the mass $m \in \mathbb{C}$
uniquely. -/
theorem dirac_equation_solution_mass_unique (e : Module.Basis (Fin 2) ℂ S) {m₁ m₂ : ℂ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)} (hT : T ≠ 0)
    (h₁ : diracMomentumOpDist e T = m₁ • T) (h₂ : diracMomentumOpDist e T = m₂ • T) :
    m₁ = m₂ := by
  have hsub : (m₁ - m₂) • T = 0 := by rw [sub_smul, ← h₁, ← h₂, sub_self]
  have ⟨g, hg⟩ : ∃ g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ), T g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (DFunLike.ext _ _ hall)
  have hsubg : (m₁ - m₂) • T g = 0 := by
    simpa only [smul_apply, zero_apply] using
      congrArg (fun F : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S) ↦ F g) hsub
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsubg).resolve_right hg)

/-- Pointwise Schwartz-space intertwining identity between the position-space and momentum-space
Dirac operators under `diracFourierTransform`. -/
theorem diracPositionOp_diracFourierTransform_eq (e : Module.Basis (Fin 2) ℂ S)
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S)) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ r : Fin 4, Complex.I • gammaMatrix e r
        (∂_{EuclideanSpace.single r (1 : ℝ)} (diracFourierTransform Φ) x) =
      diracFourierTransform
        (∑ r : Fin 4, (SchwartzMap.smulLeftCLM (DiracSpinorSpace S)
          (fun p : EuclideanSpace ℝ (Fin 4) ↦ p r) Φ).postcompCLM (gammaMatrixCLM e r)) x := by
  have hS : Module.finrank ℂ S = 2 := finrank_eq_two_of_basis e
  rw [map_sum diracFourierTransform, sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← diracFourierTransform_postcompCLM hS (gammaMatrixCLM e r),
    ← lineDerivOp_diracFourierTransform Φ r, SchwartzMap.postcompCLM_apply,
    ← gammaMatrixCLM_apply e r, ← map_smul (gammaMatrixCLM e r) Complex.I]
  rfl

end DiracFourierEquiv

section NonVacuity

/-- Intended-domain non-vacuity witness for `dirac_equation_iff_fourier` on
$S = \mathbb{C}^2$ with the canonical module topology on `worldSubspace S`: exhibits a nonzero
tempered distribution $T$ with nonzero Fourier transform solving the mass-$1$ Dirac equation in
both momentum and position space, while failing both sides at mass $-1$. -/
theorem dirac_equation_nonvacuous :
    let S := EuclideanSpace ℂ (Fin 2)
    let _ : TopologicalSpace (worldSubspace S) := moduleTopology ℝ (worldSubspace S)
    have _ : IsModuleTopology ℝ (worldSubspace S) := ⟨rfl⟩
    have _ : IsTopologicalAddGroup (worldSubspace S) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    have _ : ContinuousSMul ℝ (worldSubspace S) :=
      IsModuleTopology.toContinuousSMul ℝ (worldSubspace S)
    have _ : T2Space (worldSubspace S) := TauCeti.t2Space_moduleTopology
    let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ∃ T : 𝓢'(EuclideanSpace ℝ (Fin 4), DiracSpinorSpace S),
      T ≠ 0 ∧ diracFourierTransformDist T ≠ 0 ∧
      diracMomentumOpDist e T = (1 : ℂ) • T ∧
      diracPositionOpDist e (diracFourierTransformDist T) =
        (1 : ℂ) • diracFourierTransformDist T ∧
      diracMomentumOpDist e T ≠ (-1 : ℂ) • T ∧
      diracPositionOpDist e (diracFourierTransformDist T) ≠
        (-1 : ℂ) • diracFourierTransformDist T := by
  let S := EuclideanSpace ℂ (Fin 2)
  let _ : TopologicalSpace (worldSubspace S) := moduleTopology ℝ (worldSubspace S)
  have _ : IsModuleTopology ℝ (worldSubspace S) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (worldSubspace S) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have _ : ContinuousSMul ℝ (worldSubspace S) :=
    IsModuleTopology.toContinuousSMul ℝ (worldSubspace S)
  have _ : T2Space (worldSubspace S) := TauCeti.t2Space_moduleTopology
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  obtain ⟨T, hT, hFT, hmom, hpos⟩ := exists_nonzero_dirac_equation_solution e (1 : ℝ)
  have hmom' : diracMomentumOpDist e T = (1 : ℂ) • T := by simpa using hmom
  have hpos' : diracPositionOpDist e (diracFourierTransformDist T) =
      (1 : ℂ) • diracFourierTransformDist T := by simpa using hpos
  have hne_mom : diracMomentumOpDist e T ≠ (-1 : ℂ) • T := fun hneg ↦ by
    have h1 : (1 : ℂ) = -1 := dirac_equation_solution_mass_unique e hT hmom' hneg
    norm_num at h1
  have hne_pos : diracPositionOpDist e (diracFourierTransformDist T) ≠
      (-1 : ℂ) • diracFourierTransformDist T := fun hneg ↦
    hne_mom ((dirac_equation_iff_fourier e (-1 : ℂ) T).mp hneg)
  exact ⟨T, hT, hFT, hmom', hpos', hne_mom, hne_pos⟩

end NonVacuity

end Papers.arxiv_2204_12842
