module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2208_05954.TorusFourier

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Governing Water Wave Equations, Least-Squares Functional, and Symmetries

This module formalizes the conformal-mapping traveling water wave equations, the least-squares
objective functional, reality and evenness Fourier characterizations, oddness of the reconstructed
horizontal surface coordinate, reflection invariance, physical zero-mean post-processing, and
half-period shift symmetries from Sections 2.1–2.2 of `arXiv:2208.05954v2` (`eq:govern`,
`eq:assump:eta`, `eq:xi:def`, `rmk:hat:eta00`, `rmk:symmetry`, `eq:sym:trans`, `eq:FR:def`),
proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.surfaceArclengthSq`, `surfaceCurvature`, `bernoulliExpr`,
  `residualOp`, `objectiveFunc`, and `IsTravelingWaveSol`: the squared arclength element `J`,
  free-surface curvature `κ`, Bernoulli expression, nonlinear residual operator `ℛ`, least-squares
  functional `ℱ`, and smooth traveling-wave solution predicate with explicit `J ≠ 0` guard,
  together with continuity and the zero-residual equivalence `objectiveFunc_eq_zero_iff`.
* `Papers.arxiv_2208_05954.IsEvenTorus`, `IsRealTorus`, and `reflectTorus`: Fourier
  characterizations `torusFourierCoeff_real_iff`, `torusFourierCoeff_even_iff`, and
  `torusFourierCoeff_real_even_iff`, oddness `isOdd_reconstructXi` of the reconstructed horizontal
  coordinate, and reflection invariance `isTravelingWaveSol_reflectTorus`.
* `Papers.arxiv_2208_05954.physicalMeanShift` and `adjustPhysicalZeroMean`: constant-shift
  invariance `residualOp_add_const`, solution preservation
  `isTravelingWaveSol_adjustPhysicalZeroMean`, zero physical mean
  `physicalMean_adjustPhysicalZeroMean`, and Fourier-mode formula
  `torusFourierCoeff_adjustPhysicalZeroMean`.
* `Papers.arxiv_2208_05954.shiftPi1`, `shiftPi2`, and `shiftPi12`: half-period shift Fourier
  sign flips, preservation of evenness, and translation/shift invariance of traveling-wave
  solutions.

## Source correspondence

* `bifurcation.tex` `eq:govern`, `eq:FR:def`: `surfaceArclengthSq`, `surfaceCurvature`,
  `bernoulliExpr`, `residualOp`, `objectiveFunc`, `IsTravelingWaveSol`, `objectiveFunc_eq_zero_iff`.
* `bifurcation.tex` `eq:assump:eta`, `eq:xi:def`: `IsEvenTorus`, `IsRealTorus`, `reflectTorus`,
  `torusFourierCoeff_real_even_iff`, `isOdd_reconstructXi`, `isTravelingWaveSol_reflectTorus`.
* `bifurcation.tex` `rmk:hat:eta00`: `physicalMeanShift`, `adjustPhysicalZeroMean`,
  `isTravelingWaveSol_adjustPhysicalZeroMean`, `physicalMean_adjustPhysicalZeroMean`,
  `torusFourierCoeff_adjustPhysicalZeroMean`.
* `bifurcation.tex` `rmk:symmetry`, `eq:sym:trans`: `shiftPi1`, `shiftPi2`, `shiftPi12`,
  `torusFourierCoeff_shiftPi1`, `torusFourierCoeff_shiftPi2`, `torusFourierCoeff_shiftPi12`,
  `isTravelingWaveSol_shiftPi1`, `isTravelingWaveSol_shiftPi2`, `isTravelingWaveSol_shiftPi12`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate Real

namespace Papers.arxiv_2208_05954

/-- Positivity of the period `2 * π` for `Circle2Pi`. -/
local instance instFactPosTwoPiWaterWave : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 3: Governing Water Wave Equations and Least-Squares Functional -/

/-- Squared arclength element `J = (1 + ∂_α ξ)² + (∂_α η)²` where `ξ = H[η]`. -/
def surfaceArclengthSq (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : ℝ :=
  (1 + dirDeriv k (hilbertTransform k η) x) ^ 2 + (dirDeriv k η x) ^ 2

theorem surfaceArclengthSq_def (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    surfaceArclengthSq k η x =
      (1 + dirDeriv k (hilbertTransform k η) x) ^ 2 + (dirDeriv k η x) ^ 2 := by
  rfl

theorem surfaceArclengthSq_nonneg (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    0 ≤ surfaceArclengthSq k η x := by
  rw [surfaceArclengthSq_def]
  positivity

theorem surfaceArclengthSq_pos_iff_ne_zero (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    0 < surfaceArclengthSq k η x ↔ surfaceArclengthSq k η x ≠ 0 :=
  lt_iff_le_and_ne.trans ((and_iff_right (surfaceArclengthSq_nonneg k η x)).trans ne_comm)

theorem continuous_surfaceArclengthSq {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η) :
    Continuous (surfaceArclengthSq k η) := by
  have h1 : Continuous (dirDeriv k (hilbertTransform k η)) :=
    ((hη.hilbertTransform k).dirDeriv k).continuous
  have h2 : Continuous (dirDeriv k η) := (hη.dirDeriv k).continuous
  have heq : surfaceArclengthSq k η =
      fun x ↦ (1 + dirDeriv k (hilbertTransform k η) x) ^ 2 + (dirDeriv k η x) ^ 2 :=
    funext (surfaceArclengthSq_def k η)
  rw [heq]
  fun_prop

/-- Free-surface curvature `κ = ((1 + ∂_α ξ) ∂_α² η - ∂_α η ∂_α² ξ) / J^{3/2}`. -/
def surfaceCurvature (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) : ℝ :=
  let ξ := hilbertTransform k η
  let J := surfaceArclengthSq k η x
  ((1 + dirDeriv k ξ x) * dirDeriv k (dirDeriv k η) x -
    dirDeriv k η x * dirDeriv k (dirDeriv k ξ) x) / J ^ ((3 : ℝ) / 2)

theorem surfaceCurvature_def (k : ℝ) (η : Torus2 → ℝ) (x : Torus2) :
    surfaceCurvature k η x =
      ((1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (dirDeriv k η) x -
        dirDeriv k η x * dirDeriv k (dirDeriv k (hilbertTransform k η)) x) /
        (surfaceArclengthSq k η x) ^ ((3 : ℝ) / 2) := by
  rfl

theorem continuous_surfaceCurvature {k : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) :
    Continuous (surfaceCurvature k η) := by
  have heq : surfaceCurvature k η = fun x ↦
      ((1 + dirDeriv k (hilbertTransform k η) x) * dirDeriv k (dirDeriv k η) x -
        dirDeriv k η x * dirDeriv k (dirDeriv k (hilbertTransform k η)) x) /
        (surfaceArclengthSq k η x) ^ ((3 : ℝ) / 2) :=
    funext (surfaceCurvature_def k η)
  rw [heq]
  have hξ := hη.hilbertTransform k
  have h1 : Continuous (dirDeriv k (hilbertTransform k η)) := (hξ.dirDeriv k).continuous
  have h2 : Continuous (dirDeriv k (dirDeriv k η)) := ((hη.dirDeriv k).dirDeriv k).continuous
  have h3 : Continuous (dirDeriv k η) := (hη.dirDeriv k).continuous
  have h4 : Continuous (dirDeriv k (dirDeriv k (hilbertTransform k η))) :=
    ((hξ.dirDeriv k).dirDeriv k).continuous
  have hJcont : Continuous (surfaceArclengthSq k η) := continuous_surfaceArclengthSq hη
  refine Continuous.div ?_ (hJcont.rpow_const fun x ↦ Or.inl (hJ x)) fun x ↦ ?_
  · fun_prop
  · exact (Real.rpow_pos_of_pos ((surfaceArclengthSq_pos_iff_ne_zero k η x).2 (hJ x)) _).ne'

/-- Bernoulli expression `b / (2 J) + g η - τ κ` inside the projection `P`. -/
def bernoulliExpr (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) (x : Torus2) : ℝ :=
  b / (2 * surfaceArclengthSq k η x) + g * η x - τ * surfaceCurvature k η x

theorem bernoulliExpr_def (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) (x : Torus2) :
    bernoulliExpr k g η τ b x =
      b / (2 * surfaceArclengthSq k η x) + g * η x - τ * surfaceCurvature k η x := by
  rfl

theorem continuous_bernoulliExpr {k g : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) (τ b : ℝ) :
    Continuous (bernoulliExpr k g η τ b) := by
  have heq : bernoulliExpr k g η τ b = fun x ↦
      b / (2 * surfaceArclengthSq k η x) + g * η x - τ * surfaceCurvature k η x :=
    funext (bernoulliExpr_def k g η τ b)
  rw [heq]
  have hJcont : Continuous (surfaceArclengthSq k η) := continuous_surfaceArclengthSq hη
  have hκcont : Continuous (surfaceCurvature k η) := continuous_surfaceCurvature hη hJ
  refine Continuous.sub (Continuous.add ?_ (continuous_const.mul hη.continuous))
    (continuous_const.mul hκcont)
  exact continuous_const.div (continuous_const.mul hJcont) fun x ↦ mul_ne_zero two_ne_zero (hJ x)

/-- Nonlinear traveling water wave residual operator `ℛ[η, τ, b] = P[b / (2J) + g η - τ κ]`. -/
def residualOp (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) : Torus2 → ℝ :=
  projNonzero (bernoulliExpr k g η τ b)

theorem residualOp_def (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) :
    residualOp k g η τ b = projNonzero (bernoulliExpr k g η τ b) := by
  rfl

@[simp]
theorem residualOp_apply (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) (x : Torus2) :
    residualOp k g η τ b x =
      bernoulliExpr k g η τ b x - torusMean (bernoulliExpr k g η τ b) := by
  rw [residualOp_def, projNonzero_apply]

theorem continuous_residualOp {k g : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) (τ b : ℝ) :
    Continuous (residualOp k g η τ b) := by
  rw [residualOp_def, projNonzero_def]
  exact (continuous_bernoulliExpr hη hJ τ b).sub continuous_const

/-- Least-squares objective functional `ℱ[η, τ, b] = (8π²)⁻¹ ∬_{𝕋²} ℛ[η, τ, b]² dα₁ dα₂`. -/
def objectiveFunc (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x : Torus2, (residualOp k g η τ b x) ^ 2 ∂haarTorus2

theorem objectiveFunc_def (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) :
    objectiveFunc k g η τ b =
      (1 / 2 : ℝ) * ∫ x : Torus2, (residualOp k g η τ b x) ^ 2 ∂haarTorus2 := by
  rfl

theorem objectiveFunc_nonneg (k g : ℝ) (η : Torus2 → ℝ) (τ b : ℝ) :
    0 ≤ objectiveFunc k g η τ b := by
  rw [objectiveFunc_def]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

theorem objectiveFunc_eq_zero_iff {k g : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) (τ b : ℝ) :
    objectiveFunc k g η τ b = 0 ↔ residualOp k g η τ b = 0 := by
  have hcont : Continuous (fun x : Torus2 ↦ (residualOp k g η τ b x) ^ 2) :=
    (continuous_residualOp hη hJ τ b).pow 2
  have hint : Integrable (fun x : Torus2 ↦ (residualOp k g η τ b x) ^ 2) haarTorus2 :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [objectiveFunc_def, mul_eq_zero, or_iff_right (by norm_num)]
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun hae ↦ funext fun x ↦ ?_,
    fun hzero ↦ Filter.Eventually.of_forall fun x ↦ by rw [hzero]; simp⟩
  have hsq_zero : (fun y : Torus2 ↦ (residualOp k g η τ b y) ^ 2) = 0 :=
    (hcont.ae_eq_iff_eq haarTorus2 continuous_zero).1 hae
  exact sq_eq_zero_iff.1 (congrFun hsq_zero x)

/-- Predicate stating that `(η, τ, b)` is a smooth traveling water wave solution with `J ≠ 0`. -/
def IsTravelingWaveSol (k g τ b : ℝ) (η : Torus2 → ℝ) : Prop :=
  IsSmoothTorus2 η ∧ (∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) ∧
    residualOp k g η τ b = 0

theorem isTravelingWaveSol_def (k g τ b : ℝ) (η : Torus2 → ℝ) :
    IsTravelingWaveSol k g τ b η =
      (IsSmoothTorus2 η ∧ (∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) ∧
        residualOp k g η τ b = 0) := by
  rfl

@[simp]
theorem isTravelingWaveSol_iff {k g τ b : ℝ} {η : Torus2 → ℝ} :
    IsTravelingWaveSol k g τ b η ↔
      IsSmoothTorus2 η ∧ (∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) ∧
        residualOp k g η τ b = 0 :=
  Iff.rfl

theorem isTravelingWaveSol_iff_objectiveFunc_eq_zero {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η) (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) :
    IsTravelingWaveSol k g τ b η ↔ objectiveFunc k g η τ b = 0 := by
  rw [isTravelingWaveSol_iff, objectiveFunc_eq_zero_iff hη hJ]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hη, hJ, h⟩⟩

/-! ### Section 4: Evenness, Reality, Reflection, Zero-Mean Shift, and Half-Period Shifts -/

/-- Even symmetry `f(-α₁, -α₂) = f(α₁, α₂)` on `Torus2`. -/
def IsEvenTorus {β : Type*} (f : Torus2 → β) : Prop :=
  ∀ x : Torus2, f (-x) = f x

theorem isEvenTorus_def {β : Type*} (f : Torus2 → β) :
    IsEvenTorus f = ∀ x : Torus2, f (-x) = f x := by
  rfl

@[simp]
theorem isEvenTorus_iff {β : Type*} {f : Torus2 → β} :
    IsEvenTorus f ↔ ∀ x : Torus2, f (-x) = f x :=
  Iff.rfl

/-- Real-valuedness `conj (f(α₁, α₂)) = f(α₁, α₂)` for complex torus functions. -/
def IsRealTorus (f : Torus2 → ℂ) : Prop :=
  ∀ x : Torus2, starRingEnd ℂ (f x) = f x

theorem isRealTorus_def (f : Torus2 → ℂ) :
    IsRealTorus f = ∀ x : Torus2, starRingEnd ℂ (f x) = f x := by
  rfl

@[simp]
theorem isRealTorus_iff {f : Torus2 → ℂ} :
    IsRealTorus f ↔ ∀ x : Torus2, starRingEnd ℂ (f x) = f x :=
  Iff.rfl

/-- Reflection `(α₁, α₂) ↦ (-α₁, -α₂)` on `Torus2`. -/
def reflectTorus {β : Type*} (f : Torus2 → β) : Torus2 → β :=
  fun x ↦ f (-x)

theorem reflectTorus_def {β : Type*} (f : Torus2 → β) :
    reflectTorus f = fun x : Torus2 ↦ f (-x) := by
  rfl

@[simp]
theorem reflectTorus_apply {β : Type*} (f : Torus2 → β) (x : Torus2) :
    reflectTorus f x = f (-x) := by
  rfl

theorem IsSmoothTorus2.reflectTorus {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) :
    IsSmoothTorus2 (Papers.arxiv_2208_05954.reflectTorus f) := by
  have hcomp : torusLift (Papers.arxiv_2208_05954.reflectTorus f) =
      (torusLift f) ∘ (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) := by
    ext p
    simp [torusLift_apply]
  rw [isSmoothTorus2_def, hcomp]
  exact hf.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)

theorem IsSmoothTorus2C.reflectTorus {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsSmoothTorus2C (Papers.arxiv_2208_05954.reflectTorus f) := by
  have hcomp : torusLift (Papers.arxiv_2208_05954.reflectTorus f) =
      (torusLift f) ∘ (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) := by
    ext p
    simp [torusLift_apply]
  rw [isSmoothTorus2C_def, hcomp]
  exact hf.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)

theorem torusFourierCoeff_real_iff {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsRealTorus f ↔
      ∀ j : ℤ × ℤ, torusFourierCoeff f (-j) = starRingEnd ℂ (torusFourierCoeff f j) := by
  rw [isRealTorus_iff]
  refine ⟨fun hreal j ↦ ?_, fun hcoeff x ↦ ?_⟩
  · rw [torusFourierCoeff_def, torusFourierCoeff_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, ← torusFourier_neg (-j) x, hreal x]
  · have hs1 : HasSum (fun j : ℤ × ℤ ↦ starRingEnd ℂ (torusFourierCoeff f j * torusFourier j x))
        (starRingEnd ℂ (f x)) :=
      (hf.hasSum_fourier x).map (starRingEnd ℂ) Complex.continuous_conj
    have hs2 := hf.hasSum_fourier x
    rw [← (Equiv.neg (ℤ × ℤ)).hasSum_iff] at hs2
    refine hs1.unique (hs2.congr_fun fun j ↦ ?_)
    simp only [Function.comp_apply, Equiv.neg_apply, map_mul, hcoeff j, ← torusFourier_neg j x]

theorem torusFourierCoeff_even_iff {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    IsEvenTorus f ↔ ∀ j : ℤ × ℤ, torusFourierCoeff f (-j) = torusFourierCoeff f j := by
  rw [isEvenTorus_iff]
  refine ⟨fun heven j ↦ ?_, fun hcoeff x ↦ ?_⟩
  · rw [torusFourierCoeff_def, torusFourierCoeff_def, ← integral_torus2_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [torusFourier_neg_point (- -j) x, neg_neg, heven x]
  · have hs1 := hf.hasSum_fourier (-x)
    have hs2 := hf.hasSum_fourier x
    rw [← (Equiv.neg (ℤ × ℤ)).hasSum_iff] at hs1
    refine hs1.unique (hs2.congr_fun fun j ↦ ?_)
    simp only [Function.comp_apply, Equiv.neg_apply, hcoeff j, torusFourier_neg_point (-j) x,
      neg_neg]

theorem torusFourierCoeff_real_even_iff {f : Torus2 → ℂ} (hf : IsSmoothTorus2C f) :
    (IsRealTorus f ∧ IsEvenTorus f) ↔
      ∀ j : ℤ × ℤ, torusFourierCoeff f j = torusFourierCoeff f (-j) ∧
        torusFourierCoeff f (-j) = starRingEnd ℂ (torusFourierCoeff f j) := by
  rw [torusFourierCoeff_real_iff hf, torusFourierCoeff_even_iff hf]
  constructor
  · rintro ⟨hr, he⟩ j
    exact ⟨(he j).symm, hr j⟩
  · intro h
    exact ⟨fun j ↦ (h j).2, fun j ↦ (h j).1.symm⟩

theorem hilbertTransform_odd_of_even {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (heven : IsEvenTorus η) (k : ℝ) (x : Torus2) :
    hilbertTransform k η (-x) = -hilbertTransform k η x := by
  set F : Torus2 → ℂ := fun y ↦ (η y : ℂ)
  have hF : IsSmoothTorus2C F := hη.ofReal
  have hevenF : IsEvenTorus F := fun y ↦ by simp [F, heven y]
  have hcoeff := (torusFourierCoeff_even_iff hF).1 hevenF
  simp only [hilbertTransform_apply, hilbertTransformC_def, ← Complex.neg_re]
  congr 1
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.neg_apply, hilbertMult_neg_eq k j]
  rw [hcoeff j, torusFourier_neg_point (-j) x, neg_neg]
  ring

/-- For a smooth even wave profile `η`, the reconstructed horizontal coordinate
`x̃(α) = α + ξ(α, k α)` with `ξ = H[η]` is an odd function of `α`. -/
theorem isOdd_reconstructXi {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (heven : IsEvenTorus η) (k : ℝ) :
    Function.Odd (reconstructXi k (hilbertTransform k η)) := by
  intro α
  simp only [reconstructXi_apply, extract1D_apply]
  have hneg : (((-α : ℝ) : Circle2Pi), (((k * (-α) : ℝ) : ℝ) : Circle2Pi)) =
      -(((α : ℝ) : Circle2Pi), (((k * α : ℝ) : ℝ) : Circle2Pi)) := by
    ext
    · simp
    · simp [mul_neg]
  rw [hneg, hilbertTransform_odd_of_even hη heven k]
  ring

private lemma partialAlpha1_neg (f : Torus2 → ℝ) (x : Torus2) :
    partialAlpha1 (fun y ↦ -f y) x = -partialAlpha1 f x := by
  rw [partialAlpha1_def, partialAlpha1_def]
  exact deriv.neg (f := fun t : ℝ ↦ f (x.1 + (t : Circle2Pi), x.2))

private lemma partialAlpha2_neg (f : Torus2 → ℝ) (x : Torus2) :
    partialAlpha2 (fun y ↦ -f y) x = -partialAlpha2 f x := by
  rw [partialAlpha2_def, partialAlpha2_def]
  exact deriv.neg (f := fun t : ℝ ↦ f (x.1, x.2 + (t : Circle2Pi)))

private lemma dirDeriv_neg (f : Torus2 → ℝ) (k : ℝ) (x : Torus2) :
    dirDeriv k (fun y ↦ -f y) x = -dirDeriv k f x := by
  simp only [dirDeriv_apply, smul_eq_mul, partialAlpha1_neg, partialAlpha2_neg]
  ring

private lemma partialAlpha1_reflectTorus (f : Torus2 → ℝ) (x : Torus2) :
    partialAlpha1 (reflectTorus f) x = -partialAlpha1 f (-x) := by
  rw [partialAlpha1_def, partialAlpha1_def]
  have hfun : (fun t : ℝ ↦ reflectTorus f (x.1 + (t : Circle2Pi), x.2)) =
      fun t : ℝ ↦ f ((-x).1 + ((-t : ℝ) : Circle2Pi), (-x).2) := by
    ext t
    simp only [reflectTorus_apply, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, neg_add,
      AddCircle.coe_neg]
  rw [hfun]
  simpa using deriv_comp_neg (fun s : ℝ ↦ f ((-x).1 + (s : Circle2Pi), (-x).2)) (0 : ℝ)

private lemma partialAlpha2_reflectTorus (f : Torus2 → ℝ) (x : Torus2) :
    partialAlpha2 (reflectTorus f) x = -partialAlpha2 f (-x) := by
  rw [partialAlpha2_def, partialAlpha2_def]
  have hfun : (fun t : ℝ ↦ reflectTorus f (x.1, x.2 + (t : Circle2Pi))) =
      fun t : ℝ ↦ f ((-x).1, (-x).2 + ((-t : ℝ) : Circle2Pi)) := by
    ext t
    simp only [reflectTorus_apply, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, neg_add,
      AddCircle.coe_neg]
  rw [hfun]
  simpa using deriv_comp_neg (fun s : ℝ ↦ f ((-x).1, (-x).2 + (s : Circle2Pi))) (0 : ℝ)

private lemma dirDeriv_reflectTorus (f : Torus2 → ℝ) (k : ℝ) (x : Torus2) :
    dirDeriv k (reflectTorus f) x = -dirDeriv k f (-x) := by
  simp only [dirDeriv_apply, smul_eq_mul, partialAlpha1_reflectTorus, partialAlpha2_reflectTorus]
  ring

private lemma hilbertTransform_reflectTorus (η : Torus2 → ℝ) (k : ℝ) (x : Torus2) :
    hilbertTransform k (reflectTorus η) x = -hilbertTransform k η (-x) := by
  set F : Torus2 → ℂ := fun y ↦ (η y : ℂ)
  set Fr : Torus2 → ℂ := fun y ↦ ((reflectTorus η y : ℝ) : ℂ)
  have hcoeff : ∀ j : ℤ × ℤ, torusFourierCoeff Fr j = torusFourierCoeff F (-j) := by
    intro j
    rw [torusFourierCoeff_def, torusFourierCoeff_def, ← integral_torus2_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [torusFourier_neg_point (-j) y]
    simp [Fr, F]
  simp only [hilbertTransform_apply, hilbertTransformC_def, ← Complex.neg_re]
  congr 1
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.neg_apply, hilbertMult_neg_eq k j]
  change -hilbertMult k j * torusFourierCoeff Fr (-j) * torusFourier (-j) x =
    -(hilbertMult k j * torusFourierCoeff F j * torusFourier j (-x))
  rw [hcoeff (-j), neg_neg, ← torusFourier_neg_point j x]
  ring

/-- Reflection invariance: if `η(α₁, α₂)` solves the traveling wave equations, then so does
`η(-α₁, -α₂)`. -/
theorem isTravelingWaveSol_reflectTorus {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η) :
    IsTravelingWaveSol k g τ b (reflectTorus η) := by
  rw [isTravelingWaveSol_iff] at hsol ⊢
  rcases hsol with ⟨hη, hJ, hR⟩
  have hηr : IsSmoothTorus2 (reflectTorus η) := hη.reflectTorus
  have hξr : hilbertTransform k (reflectTorus η) =
      fun x ↦ -reflectTorus (hilbertTransform k η) x :=
    funext fun x ↦ by simpa [reflectTorus_apply] using hilbertTransform_reflectTorus η k x
  have hd1 : ∀ x, dirDeriv k (hilbertTransform k (reflectTorus η)) x =
      dirDeriv k (hilbertTransform k η) (-x) := by
    intro x
    rw [hξr, dirDeriv_neg, dirDeriv_reflectTorus, neg_neg]
  have hd2_eta : ∀ x, dirDeriv k (dirDeriv k (reflectTorus η)) x =
      dirDeriv k (dirDeriv k η) (-x) := by
    intro x
    have hfun : dirDeriv k (reflectTorus η) = fun y ↦ -reflectTorus (dirDeriv k η) y :=
      funext fun y ↦ by simpa [reflectTorus_apply] using dirDeriv_reflectTorus η k y
    rw [hfun, dirDeriv_neg, dirDeriv_reflectTorus, neg_neg]
  have hd2_xi : ∀ x, dirDeriv k (dirDeriv k (hilbertTransform k (reflectTorus η))) x =
      -dirDeriv k (dirDeriv k (hilbertTransform k η)) (-x) := by
    intro x
    have hfun : dirDeriv k (hilbertTransform k (reflectTorus η)) =
        reflectTorus (dirDeriv k (hilbertTransform k η)) :=
      funext hd1
    rw [hfun, dirDeriv_reflectTorus]
  have hJr : ∀ x, surfaceArclengthSq k (reflectTorus η) x = surfaceArclengthSq k η (-x) := by
    intro x
    simp only [surfaceArclengthSq_def, hd1 x, dirDeriv_reflectTorus]
    ring
  have hκr : ∀ x, surfaceCurvature k (reflectTorus η) x = surfaceCurvature k η (-x) := by
    intro x
    simp only [surfaceCurvature_def, hd1 x, hd2_eta x, dirDeriv_reflectTorus, hd2_xi x, hJr x]
    ring_nf
  have hBr : ∀ x, bernoulliExpr k g (reflectTorus η) τ b x = bernoulliExpr k g η τ b (-x) := by
    intro x
    simp only [bernoulliExpr_def, hJr x, hκr x, reflectTorus_apply]
  refine ⟨hηr, fun x ↦ ?_, ?_⟩
  · rw [hJr x]
    exact hJ (-x)
  · ext x
    simp only [residualOp_apply, Pi.zero_apply]
    have hmean : torusMean (bernoulliExpr k g (reflectTorus η) τ b) =
        torusMean (bernoulliExpr k g η τ b) := by
      simp_rw [torusMean_def, hBr]
      exact integral_torus2_neg_eq_self _
    rw [hBr x, hmean]
    have hRx := congrFun hR (-x)
    simpa [residualOp_apply] using hRx

/-- Physical zero-mean shift `-P₀[η⁰ (1 + ξ⁰_α)]` for post-processing traveling waves. -/
def physicalMeanShift (k : ℝ) (η₀ : Torus2 → ℝ) : ℝ :=
  -torusMean (fun x ↦ η₀ x * (1 + dirDeriv k (hilbertTransform k η₀) x))

theorem physicalMeanShift_def (k : ℝ) (η₀ : Torus2 → ℝ) :
    physicalMeanShift k η₀ =
      -torusMean (fun x ↦ η₀ x * (1 + dirDeriv k (hilbertTransform k η₀) x)) := by
  rfl

/-- Shifted profile `η = η⁰ - P₀[η⁰ (1 + ξ⁰_α)]` with zero physical mean `P₀[η (1 + ξ_α)] = 0`. -/
def adjustPhysicalZeroMean (k : ℝ) (η₀ : Torus2 → ℝ) : Torus2 → ℝ :=
  fun x ↦ η₀ x + physicalMeanShift k η₀

theorem adjustPhysicalZeroMean_def (k : ℝ) (η₀ : Torus2 → ℝ) :
    adjustPhysicalZeroMean k η₀ = fun x : Torus2 ↦ η₀ x + physicalMeanShift k η₀ := by
  rfl

@[simp]
theorem adjustPhysicalZeroMean_apply (k : ℝ) (η₀ : Torus2 → ℝ) (x : Torus2) :
    adjustPhysicalZeroMean k η₀ x = η₀ x + physicalMeanShift k η₀ := by
  rfl

theorem residualOp_add_const {k g : ℝ} {η : Torus2 → ℝ} (hη : IsSmoothTorus2 η)
    (hJ : ∀ x : Torus2, surfaceArclengthSq k η x ≠ 0) (τ b c : ℝ) :
    residualOp k g (fun x ↦ η x + c) τ b = residualOp k g η τ b := by
  have hξ : hilbertTransform k (fun x ↦ η x + c) = hilbertTransform k η := by
    ext x
    rw [hilbertTransform_add hη (IsSmoothTorus2.const c) k x, hilbertTransform_const k c,
      Pi.zero_apply, add_zero]
  have hd : dirDeriv k (fun x ↦ η x + c) = dirDeriv k η := by
    ext x
    rw [dirDeriv_add hη (IsSmoothTorus2.const c) k x, dirDeriv_const, Pi.zero_apply, add_zero]
  have hJc : ∀ x, surfaceArclengthSq k (fun y ↦ η y + c) x = surfaceArclengthSq k η x := by
    intro x
    rw [surfaceArclengthSq_def, surfaceArclengthSq_def, hξ, hd]
  have hκc : ∀ x, surfaceCurvature k (fun y ↦ η y + c) x = surfaceCurvature k η x := by
    intro x
    rw [surfaceCurvature_def, surfaceCurvature_def, hξ, hd, hJc x]
  have hBc : bernoulliExpr k g (fun y ↦ η y + c) τ b =
      fun x ↦ bernoulliExpr k g η τ b x + g * c := by
    ext x
    simp only [bernoulliExpr_def, hJc x, hκc x]
    ring
  rw [residualOp_def, residualOp_def, hBc]
  exact projNonzero_add_const
    ((continuous_bernoulliExpr hη hJ τ b).integrable_of_hasCompactSupport (.of_compactSpace _))
    (g * c)

theorem isTravelingWaveSol_adjustPhysicalZeroMean {k g τ b : ℝ} {η₀ : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η₀) :
    IsTravelingWaveSol k g τ b (adjustPhysicalZeroMean k η₀) := by
  rw [isTravelingWaveSol_iff] at hsol ⊢
  rcases hsol with ⟨hη, hJ, hR⟩
  have hξ : hilbertTransform k (adjustPhysicalZeroMean k η₀) = hilbertTransform k η₀ := by
    ext x
    rw [adjustPhysicalZeroMean_def, hilbertTransform_add hη (IsSmoothTorus2.const _) k x,
      hilbertTransform_const k _, Pi.zero_apply, add_zero]
  have hd : dirDeriv k (adjustPhysicalZeroMean k η₀) = dirDeriv k η₀ := by
    ext x
    rw [adjustPhysicalZeroMean_def, dirDeriv_add hη (IsSmoothTorus2.const _) k x,
      dirDeriv_const, Pi.zero_apply, add_zero]
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · rw [adjustPhysicalZeroMean_def]
    exact hη.add (IsSmoothTorus2.const _)
  · have hJx : surfaceArclengthSq k (adjustPhysicalZeroMean k η₀) x =
        surfaceArclengthSq k η₀ x := by
      rw [surfaceArclengthSq_def, surfaceArclengthSq_def, hξ, hd]
    rw [hJx]
    exact hJ x
  · rw [adjustPhysicalZeroMean_def, residualOp_add_const hη hJ, hR]

/-- Shifting `η⁰` by `-P₀[η⁰ (1 + ξ⁰_α)]` yields zero physical mean `P₀[η (1 + ξ_α)] = 0`. -/
theorem physicalMean_adjustPhysicalZeroMean {k : ℝ} {η₀ : Torus2 → ℝ}
    (hη : IsSmoothTorus2 η₀) :
    torusMean (fun x ↦ adjustPhysicalZeroMean k η₀ x *
      (1 + dirDeriv k (hilbertTransform k (adjustPhysicalZeroMean k η₀)) x)) = 0 := by
  have hξ : hilbertTransform k (adjustPhysicalZeroMean k η₀) = hilbertTransform k η₀ := by
    ext x
    rw [adjustPhysicalZeroMean_def, hilbertTransform_add hη (IsSmoothTorus2.const _) k x,
      hilbertTransform_const k _, Pi.zero_apply, add_zero]
  rw [hξ]
  set c := physicalMeanShift k η₀
  set ξ₀_alpha := dirDeriv k (hilbertTransform k η₀)
  have hcont1 : Continuous (fun x ↦ η₀ x * (1 + ξ₀_alpha x)) :=
    hη.continuous.mul (continuous_const.add ((hη.hilbertTransform k).dirDeriv k).continuous)
  have hcont2 : Continuous (fun x ↦ c * ξ₀_alpha x) :=
    continuous_const.mul ((hη.hilbertTransform k).dirDeriv k).continuous
  have hexpand : (fun x ↦ adjustPhysicalZeroMean k η₀ x * (1 + ξ₀_alpha x)) =
      fun x ↦ (η₀ x * (1 + ξ₀_alpha x) + c) + c * ξ₀_alpha x := by
    ext x
    simp only [adjustPhysicalZeroMean_apply, c]
    ring
  rw [hexpand]
  have h12 : Integrable (fun x ↦ η₀ x * (1 + ξ₀_alpha x) + c) haarTorus2 :=
    (hcont1.add continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3 : Integrable (fun x ↦ c * ξ₀_alpha x) haarTorus2 :=
    hcont2.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [torusMean_add h12 h3,
    torusMean_add (hcont1.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const c),
    torusMean_const, torusMean_smul]
  have hmean_deriv : torusMean ξ₀_alpha = 0 :=
    torusMean_dirDeriv_eq_zero (hη.hilbertTransform k) k
  rw [hmean_deriv, mul_zero, add_zero]
  simp only [c, physicalMeanShift_def, ξ₀_alpha]
  ring

theorem torusFourierCoeff_adjustPhysicalZeroMean (k : ℝ) (η₀ : Torus2 → ℝ) (j : ℤ × ℤ) :
    torusFourierCoeff (fun x ↦ (adjustPhysicalZeroMean k η₀ x : ℂ)) j =
      if j = (0, 0) then
        torusFourierCoeff (fun x ↦ (η₀ x : ℂ)) (0, 0) + (physicalMeanShift k η₀ : ℂ)
      else
        torusFourierCoeff (fun x ↦ (η₀ x : ℂ)) j := by
  by_cases hint : Integrable (fun x : Torus2 ↦ (η₀ x : ℂ)) haarTorus2
  · have hleft : torusFourierCoeff (fun x ↦ (adjustPhysicalZeroMean k η₀ x : ℂ)) j =
        torusFourierCoeff (fun x ↦ (η₀ x : ℂ) + (physicalMeanShift k η₀ : ℂ)) j := by
      congr 1
      ext x
      simp [adjustPhysicalZeroMean_apply]
    rw [hleft, torusFourierCoeff_add hint (integrable_const _), torusFourierCoeff_const]
    by_cases hj : j = (0, 0)
    · subst hj
      simp
    · simp [hj]
  · have h_real : ¬ Integrable η₀ haarTorus2 := fun hη_int ↦
      hint (Complex.ofRealCLM.integrable_comp hη_int)
    have hcoeff_zero : ∀ l : ℤ × ℤ, torusFourierCoeff (fun x ↦ (η₀ x : ℂ)) l = 0 := by
      intro l
      rw [torusFourierCoeff_def]
      refine integral_undef fun hm ↦ hint ?_
      have hzero : l + -l = (0, 0) := by ext <;> simp
      have hrec : (fun x : Torus2 ↦ (η₀ x : ℂ)) =
          fun x ↦ torusFourier l x * (torusFourier (-l) x * (η₀ x : ℂ)) := by
        ext x
        rw [← mul_assoc, ← torusFourier_add, hzero, torusFourier_zero, one_mul]
      rw [hrec]
      exact hm.bdd_mul (continuous_torusFourier l).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ (norm_torusFourier l x).le)
    have hξ0 : hilbertTransform k η₀ = 0 := by
      ext x
      simp [hilbertTransform_apply, hilbertTransformC_def, hcoeff_zero]
    have hd0 : dirDeriv k (hilbertTransform k η₀) = 0 := by
      rw [hξ0]
      exact dirDeriv_const k 0
    have hshift0 : physicalMeanShift k η₀ = 0 := by
      rw [physicalMeanShift_def, hd0]
      simp only [Pi.zero_apply, add_zero, mul_one, torusMean_def, integral_undef h_real, neg_zero]
    have hadj : adjustPhysicalZeroMean k η₀ = η₀ := by
      ext x
      rw [adjustPhysicalZeroMean_apply, hshift0, add_zero]
    rw [hadj, hshift0, Complex.ofReal_zero, add_zero]
    by_cases hj : j = (0, 0)
    · subst hj
      simp
    · simp [hj]

/-- Half-period shift `(α₁, α₂) ↦ (α₁ + π, α₂)`. -/
def shiftPi1 {β : Type*} (f : Torus2 → β) : Torus2 → β :=
  fun x ↦ f (x.1 + (π : Circle2Pi), x.2)

theorem shiftPi1_def {β : Type*} (f : Torus2 → β) :
    shiftPi1 f = fun x : Torus2 ↦ f (x.1 + (π : Circle2Pi), x.2) := by
  rfl

@[simp]
theorem shiftPi1_apply {β : Type*} (f : Torus2 → β) (x : Torus2) :
    shiftPi1 f x = f (x.1 + (π : Circle2Pi), x.2) := by
  rfl

/-- Half-period shift `(α₁, α₂) ↦ (α₁, α₂ + π)`. -/
def shiftPi2 {β : Type*} (f : Torus2 → β) : Torus2 → β :=
  fun x ↦ f (x.1, x.2 + (π : Circle2Pi))

theorem shiftPi2_def {β : Type*} (f : Torus2 → β) :
    shiftPi2 f = fun x : Torus2 ↦ f (x.1, x.2 + (π : Circle2Pi)) := by
  rfl

@[simp]
theorem shiftPi2_apply {β : Type*} (f : Torus2 → β) (x : Torus2) :
    shiftPi2 f x = f (x.1, x.2 + (π : Circle2Pi)) := by
  rfl

/-- Simultaneous half-period shift `(α₁, α₂) ↦ (α₁ + π, α₂ + π)`. -/
def shiftPi12 {β : Type*} (f : Torus2 → β) : Torus2 → β :=
  fun x ↦ f (x.1 + (π : Circle2Pi), x.2 + (π : Circle2Pi))

theorem shiftPi12_def {β : Type*} (f : Torus2 → β) :
    shiftPi12 f = fun x : Torus2 ↦ f (x.1 + (π : Circle2Pi), x.2 + (π : Circle2Pi)) := by
  rfl

@[simp]
theorem shiftPi12_apply {β : Type*} (f : Torus2 → β) (x : Torus2) :
    shiftPi12 f x = f (x.1 + (π : Circle2Pi), x.2 + (π : Circle2Pi)) := by
  rfl

private lemma shiftPi1_eq_translate {β : Type*} (f : Torus2 → β) :
    shiftPi1 f = fun x ↦ f (x + ((π : Circle2Pi), 0)) :=
  funext fun x ↦ congrArg f (Prod.ext rfl (add_zero x.2).symm)

private lemma shiftPi2_eq_translate {β : Type*} (f : Torus2 → β) :
    shiftPi2 f = fun x ↦ f (x + (0, (π : Circle2Pi))) :=
  funext fun x ↦ congrArg f (Prod.ext (add_zero x.1).symm rfl)

theorem torusFourierCoeff_translate (f : Torus2 → ℂ) (c : Torus2) (j : ℤ × ℤ) :
    torusFourierCoeff (fun x ↦ f (x + c)) j = torusFourier j c * torusFourierCoeff f j := by
  rw [torusFourierCoeff_def, torusFourierCoeff_def, ← integral_const_mul,
    ← integral_torus2_add_right_eq_self _ (-c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [neg_add_cancel_right, torusFourier_add_point (-j) x (-c), torusFourier_neg_point (-j) c,
    neg_neg]
  ring

theorem torusFourierCoeff_shiftPi1 (f : Torus2 → ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff (shiftPi1 f) j = (-1 : ℂ) ^ j.1 * torusFourierCoeff f j := by
  rw [shiftPi1_eq_translate, torusFourierCoeff_translate, torusFourier_apply,
    fourier_pi_circle2Pi, fourier_eval_zero, mul_one]

theorem torusFourierCoeff_shiftPi2 (f : Torus2 → ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff (shiftPi2 f) j = (-1 : ℂ) ^ j.2 * torusFourierCoeff f j := by
  rw [shiftPi2_eq_translate, torusFourierCoeff_translate, torusFourier_apply, fourier_eval_zero,
    one_mul, fourier_pi_circle2Pi]

theorem torusFourierCoeff_shiftPi12 (f : Torus2 → ℂ) (j : ℤ × ℤ) :
    torusFourierCoeff (shiftPi12 f) j = (-1 : ℂ) ^ (j.1 + j.2) * torusFourierCoeff f j := by
  have heq : shiftPi12 f = fun x ↦ f (x + ((π : Circle2Pi), (π : Circle2Pi))) := rfl
  rw [heq, torusFourierCoeff_translate, torusFourier_apply, fourier_pi_circle2Pi,
    fourier_pi_circle2Pi, ← zpow_add₀ (by norm_num)]

theorem isEvenTorus_shiftPi1 {β : Type*} {f : Torus2 → β} (hf : IsEvenTorus f) :
    IsEvenTorus (shiftPi1 f) := by
  rw [isEvenTorus_iff] at hf ⊢
  intro x
  simp only [shiftPi1_apply, Prod.fst_neg, Prod.snd_neg]
  have h1 : -x.1 + (π : Circle2Pi) = -(x.1 + (π : Circle2Pi)) := by
    rw [neg_add, neg_pi_circle2Pi]
  rw [h1, ← Prod.neg_mk, hf (x.1 + (π : Circle2Pi), x.2)]

theorem isEvenTorus_shiftPi2 {β : Type*} {f : Torus2 → β} (hf : IsEvenTorus f) :
    IsEvenTorus (shiftPi2 f) := by
  rw [isEvenTorus_iff] at hf ⊢
  intro x
  simp only [shiftPi2_apply, Prod.fst_neg, Prod.snd_neg]
  have h2 : -x.2 + (π : Circle2Pi) = -(x.2 + (π : Circle2Pi)) := by
    rw [neg_add, neg_pi_circle2Pi]
  rw [h2, ← Prod.neg_mk, hf (x.1, x.2 + (π : Circle2Pi))]

theorem isEvenTorus_shiftPi12 {β : Type*} {f : Torus2 → β} (hf : IsEvenTorus f) :
    IsEvenTorus (shiftPi12 f) :=
  isEvenTorus_shiftPi1 (isEvenTorus_shiftPi2 hf)

theorem IsSmoothTorus2.translate {f : Torus2 → ℝ} (hf : IsSmoothTorus2 f) (c : Torus2) :
    IsSmoothTorus2 (fun x ↦ f (x + c)) := by
  obtain ⟨c₁, hc1⟩ := QuotientAddGroup.mk_surjective c.1
  obtain ⟨c₂, hc2⟩ := QuotientAddGroup.mk_surjective c.2
  have hc : c = ((c₁ : Circle2Pi), (c₂ : Circle2Pi)) := Prod.ext hc1.symm hc2.symm
  rw [hc]
  have hcomp : torusLift (fun x ↦ f (x + ((c₁ : Circle2Pi), (c₂ : Circle2Pi)))) =
      (torusLift f) ∘ (fun p : ℝ × ℝ ↦ (p.1 + c₁, p.2 + c₂)) := by
    ext p
    simp [torusLift_apply]
  rw [isSmoothTorus2_def, hcomp]
  exact hf.contDiff.comp
    ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))

private lemma dirDeriv_translate (f : Torus2 → ℝ) (k : ℝ) (c x : Torus2) :
    dirDeriv k (fun y ↦ f (y + c)) x = dirDeriv k f (x + c) := by
  simp only [dirDeriv_apply, partialAlpha1_def, partialAlpha2_def]
  have h1 : (fun t : ℝ ↦ f ((x.1 + (t : Circle2Pi), x.2) + c)) =
      fun t : ℝ ↦ f ((x + c).1 + (t : Circle2Pi), (x + c).2) := by
    ext t
    congr 1
    ext <;> simp [add_assoc, add_comm]
  have h2 : (fun t : ℝ ↦ f ((x.1, x.2 + (t : Circle2Pi)) + c)) =
      fun t : ℝ ↦ f ((x + c).1, (x + c).2 + (t : Circle2Pi)) := by
    ext t
    congr 1
    ext <;> simp [add_assoc, add_comm]
  rw [h1, h2]

private lemma hilbertTransform_translate (η : Torus2 → ℝ) (k : ℝ) (c : Torus2) :
    hilbertTransform k (fun y ↦ η (y + c)) = fun x ↦ hilbertTransform k η (x + c) := by
  ext x
  simp only [hilbertTransform_apply, hilbertTransformC_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [torusFourierCoeff_translate (fun y ↦ (η y : ℂ)) c j, torusFourier_add_point j x c]
  ring

/-- Translation invariance: if `η` solves the traveling wave equations, then so does any torus
translate `x ↦ η (x + c)`. -/
theorem isTravelingWaveSol_translate {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η) (c : Torus2) :
    IsTravelingWaveSol k g τ b (fun x ↦ η (x + c)) := by
  rw [isTravelingWaveSol_iff] at hsol ⊢
  rcases hsol with ⟨hη, hJ, hR⟩
  have hηt : IsSmoothTorus2 (fun x ↦ η (x + c)) := hη.translate c
  have hξ_trans : hilbertTransform k (fun y ↦ η (y + c)) =
      fun x ↦ hilbertTransform k η (x + c) :=
    hilbertTransform_translate η k c
  have hJt : ∀ x, surfaceArclengthSq k (fun y ↦ η (y + c)) x =
      surfaceArclengthSq k η (x + c) := by
    intro x
    simp only [surfaceArclengthSq_def, hξ_trans, dirDeriv_translate]
  have hκt : ∀ x, surfaceCurvature k (fun y ↦ η (y + c)) x = surfaceCurvature k η (x + c) := by
    intro x
    have hd_eta : dirDeriv k (fun y ↦ η (y + c)) = fun y ↦ dirDeriv k η (y + c) :=
      funext (dirDeriv_translate η k c)
    have hd_xi : dirDeriv k (fun y ↦ hilbertTransform k η (y + c)) =
        fun y ↦ dirDeriv k (hilbertTransform k η) (y + c) :=
      funext (dirDeriv_translate (hilbertTransform k η) k c)
    simp only [surfaceCurvature_def, hξ_trans, hd_eta, hd_xi, dirDeriv_translate, hJt x]
  have hBt : ∀ x, bernoulliExpr k g (fun y ↦ η (y + c)) τ b x =
      bernoulliExpr k g η τ b (x + c) := by
    intro x
    simp only [bernoulliExpr_def, hJt x, hκt x]
  refine ⟨hηt, fun x ↦ ?_, ?_⟩
  · rw [hJt x]
    exact hJ _
  · ext x
    simp only [residualOp_apply, Pi.zero_apply]
    have hmean : torusMean (bernoulliExpr k g (fun y ↦ η (y + c)) τ b) =
        torusMean (bernoulliExpr k g η τ b) := by
      simp_rw [torusMean_def, hBt]
      exact integral_torus2_add_right_eq_self _ c
    rw [hBt x, hmean]
    have hRx := congrFun hR (x + c)
    simpa [residualOp_apply] using hRx

theorem isTravelingWaveSol_shiftPi1 {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η) :
    IsTravelingWaveSol k g τ b (shiftPi1 η) := by
  rw [shiftPi1_eq_translate]
  exact isTravelingWaveSol_translate hsol ((π : Circle2Pi), 0)

theorem isTravelingWaveSol_shiftPi2 {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η) :
    IsTravelingWaveSol k g τ b (shiftPi2 η) := by
  rw [shiftPi2_eq_translate]
  exact isTravelingWaveSol_translate hsol (0, (π : Circle2Pi))

theorem isTravelingWaveSol_shiftPi12 {k g τ b : ℝ} {η : Torus2 → ℝ}
    (hsol : IsTravelingWaveSol k g τ b η) :
    IsTravelingWaveSol k g τ b (shiftPi12 η) :=
  isTravelingWaveSol_translate hsol ((π : Circle2Pi), (π : Circle2Pi))

end Papers.arxiv_2208_05954

end
