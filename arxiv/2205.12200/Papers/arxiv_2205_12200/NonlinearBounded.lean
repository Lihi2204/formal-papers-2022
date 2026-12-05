module

public import Papers.arxiv_2205_12200.KawaharaMild
public import Papers.arxiv_2205_12200.SemigroupSmoothing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded Mild Solutions for the Nonlinear Boundary-Forced Kawahara System

Improper Duhamel operator `Ψ` on `X = C_b(ℝ, H²(I))`, exact equivalence between bounded mild
solutions and fixed points of `Ψ`, Banach contraction on `X_ρ` yielding Theorem 1.2 (`main2`),
and `C¹_b` shift-Lipschitz estimates (`\eqref{eq30}`–`\eqref{eq37}`) for the boundary-forced
Kawahara equation on `I = (0, 1)` (`|α| < 1`), following Roberto de A. Capistrano-Filho and
Isadora Maria de Jesus, *Massera's theorems for a higher order dispersive system*
(`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5 (2023)), proved under standard Lean
axioms.

## Main declarations

* `duhamelKernelConst`, `duhamelIntegral`, `duhamelIntegralBCF`, `norm_duhamelIntegralBCF_le`,
  `duhamelIntegral_mem_hkAlphaSubmodule`: improper Duhamel integral
  `t ↦ ∫_0^∞ S_{H²}(τ) g(t - τ) dτ` on `C_b(ℝ, L²(I))`, taking values in `C_b(ℝ, H²_α(I))`.
* `duhamelOp`, `duhamelOp_shift`, `isLiftedMildSolution_iff_duhamelOp_eq`: nonlinear Duhamel
  fixed-point operator `Ψ`, shift covariance, and exact equivalence with `IsLiftedMildSolution`.
* `kawaharaSolutionBoundConst`, `kawaharaSmallForcingEps`, `boundedLiftedSolution`,
  `boundedKawaharaSolution`, `theorem_1_2_bounded_solution`: existence and uniqueness of small
  bounded mild solutions in `X = C_b(ℝ, H²(I))` for `‖φ‖_{C¹_b(ℝ)} ≤ ε`.
* `boundedLiftedSolution_shift`, `boundedKawaharaSolution_shift`: time-translation covariance of
  the unique small bounded solution.
* `norm_boundedLiftedSolution_sub_le`, `norm_boundedKawaharaSolution_sub_le`,
  `norm_solutionShift_boundedKawaharaSolution_sub_le`: `C¹_b` Lipschitz stability and shift
  difference bounds (`\eqref{eq30}`–`\eqref{eq37}`).

## Source correspondence

* Section 1.4 & Section 2.3, Theorem 1.2 (`main.tex` L203–206,
  L436–570, `\eqref{eq12}`–`\eqref{eq26}`): `duhamelIntegralBCF`, `duhamelOp`,
  `isLiftedMildSolution_iff_duhamelOp_eq`, `boundedLiftedSolution`, `boundedKawaharaSolution`,
  `theorem_1_2_bounded_solution`.
* Section 3.3 (`main.tex` L670–740, `\eqref{eq30}`–`\eqref{eq37}`):
  `norm_boundedLiftedSolution_sub_le`, `norm_solutionShift_boundedKawaharaSolution_sub_le`.

## Formalization Notes

All estimates use the corrected stationary fifth-order boundary lift `kawaharaLift` from
`BoundaryLift.lean` and the corrected `S(t - s)` Duhamel kernel from `KawaharaMild.lean`.
All results are proved under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2205_12200

/-! ### 1. Improper Duhamel integral on `C_b(ℝ, L²(I))` -/

/-- Canonical positive constant bounding `∫_0^∞ ‖S_{H²}(τ)‖_{L² → H²} dτ`. -/
def duhamelKernelConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  kawaharaDuhamelSmoothingConst α hα *
    ((4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) + 2) *
      (1 / Real.sqrt (kawaharaDecayRate α hα) + 1 / kawaharaDecayRate α hα))

/-- Positivity of `duhamelKernelConst`. -/
theorem duhamelKernelConst_pos {α : ℝ} (hα : |α| < 1) : 0 < duhamelKernelConst α hα := by
  have h1 := kawaharaDuhamelSmoothingConst_pos hα
  have hω := kawaharaDecayRate_pos hα
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  dsimp [duhamelKernelConst]
  positivity

/-- Dominating integrable kernel `C_D M e^{-(ω/2) τ} √((1/(1-α²))(2/τ) + 1)` on `(0, ∞)`. -/
def duhamelDom (α : ℝ) (hα : |α| < 1) (M : ℝ) (τ : ℝ) : ℝ :=
  (kawaharaDuhamelSmoothingConst α hα * M) *
    (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
      Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1))

theorem duhamelDom_def (α : ℝ) (hα : |α| < 1) (M : ℝ) (τ : ℝ) :
    duhamelDom α hα M τ =
      (kawaharaDuhamelSmoothingConst α hα * M) *
        (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
          Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) := by rfl

/-- Integrability of `duhamelDom α hα M` on `(0, ∞)`. -/
theorem integrableOn_duhamelDom {α : ℝ} (hα : |α| < 1) (M : ℝ) :
    IntegrableOn (duhamelDom α hα M) (Set.Ioi 0) volume :=
  (integrableOn_duhamelKernel_Ioi (kawaharaDecayRate_pos hα) hα).const_mul _

private lemma integral_duhamelDom_le {α : ℝ} (hα : |α| < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∫ τ in Set.Ioi (0 : ℝ), duhamelDom α hα M τ ≤ duhamelKernelConst α hα * M := by
  dsimp only [duhamelDom, duhamelKernelConst]
  rw [integral_const_mul]
  have hbd := integral_duhamelKernel_Ioi_le (kawaharaDecayRate_pos hα) hα
  have hC : 0 ≤ kawaharaDuhamelSmoothingConst α hα * M :=
    mul_nonneg (kawaharaDuhamelSmoothingConst_pos hα).le hM
  calc kawaharaDuhamelSmoothingConst α hα * M *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
          Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)
      ≤ kawaharaDuhamelSmoothingConst α hα * M *
          ((4 * Real.sqrt (4 * Real.exp (-1) / (1 - α ^ 2)) + 2) *
            (1 / Real.sqrt (kawaharaDecayRate α hα) + 1 / kawaharaDecayRate α hα)) :=
        mul_le_mul_of_nonneg_left hbd hC
    _ = _ := by ring

private lemma norm_kawaharaSemigroupH2Fun_le_duhamelDom {α : ℝ} (hα : |α| < 1)
    (g : ℝ →ᵇ L2Space) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ‖kawaharaSemigroupH2Fun α hα τ (g (t - τ))‖ ≤ duhamelDom α hα ‖g‖ τ := by
  rw [kawaharaSemigroupH2Fun_of_pos hα hτ]
  have h1 := norm_kawaharaSemigroupH2_le_exp_kernel hα hτ (g (t - τ))
  have h2 : ‖g (t - τ)‖ ≤ ‖g‖ := g.norm_coe_le_norm (t - τ)
  have hker_nn : 0 ≤ kawaharaDuhamelSmoothingConst α hα *
      (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
        Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) :=
    mul_nonneg (kawaharaDuhamelSmoothingConst_pos hα).le (by positivity)
  calc ‖kawaharaSemigroupH2 α hα τ hτ (g (t - τ))‖
      ≤ kawaharaDuhamelSmoothingConst α hα *
          (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
            Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) * ‖g (t - τ)‖ := h1
    _ ≤ kawaharaDuhamelSmoothingConst α hα *
          (Real.exp (-(kawaharaDecayRate α hα / 2) * τ) *
            Real.sqrt ((1 / (1 - α ^ 2)) * (2 / τ) + 1)) * ‖g‖ :=
        mul_le_mul_of_nonneg_left h2 hker_nn
    _ = duhamelDom α hα ‖g‖ τ := by dsimp [duhamelDom]; ring

private lemma integrableOn_duhamelIntegrand {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ kawaharaSemigroupH2Fun α hα τ (g (t - τ))) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ kawaharaSemigroupH2Fun α hα τ (g (t - τ))) (Set.Ioi 0) :=
    (continuousOn_kawaharaSemigroupH2Fun hα).comp
      (continuous_id.prodMk (g.continuous.comp (continuous_const.sub continuous_id))).continuousOn
      fun τ hτ ↦ ⟨hτ, trivial⟩
  refine (integrableOn_duhamelDom hα ‖g‖).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact norm_kawaharaSemigroupH2Fun_le_duhamelDom hα g t hτ

/-- Improper Duhamel integral `∫_0^∞ S_{H²}(τ) g(t - τ) dτ` in `H²(I)` for `g ∈ C_b(ℝ, L²(I))`. -/
def duhamelIntegral (α : ℝ) (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) : HkSpace 2 :=
  ∫ τ in Set.Ioi (0 : ℝ), kawaharaSemigroupH2Fun α hα τ (g (t - τ))

theorem duhamelIntegral_def (α : ℝ) (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    duhamelIntegral α hα g t =
      ∫ τ in Set.Ioi (0 : ℝ), kawaharaSemigroupH2Fun α hα τ (g (t - τ)) := by rfl

/-- Pointwise `H²(I)` bound on `duhamelIntegral`. -/
theorem norm_duhamelIntegral_le {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    ‖duhamelIntegral α hα g t‖ ≤ duhamelKernelConst α hα * ‖g‖ := by
  have hint := integrableOn_duhamelIntegrand hα g t
  have h1 : ‖duhamelIntegral α hα g t‖ ≤
      ∫ τ in Set.Ioi (0 : ℝ), ‖kawaharaSemigroupH2Fun α hα τ (g (t - τ))‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ τ in Set.Ioi (0 : ℝ), ‖kawaharaSemigroupH2Fun α hα τ (g (t - τ))‖ ≤
      ∫ τ in Set.Ioi (0 : ℝ), duhamelDom α hα ‖g‖ τ :=
    setIntegral_mono_on hint.norm (integrableOn_duhamelDom hα ‖g‖) measurableSet_Ioi
      fun τ hτ ↦ norm_kawaharaSemigroupH2Fun_le_duhamelDom hα g t hτ
  exact (h1.trans h2).trans (integral_duhamelDom_le hα (norm_nonneg g))

/-- Continuity of `t ↦ duhamelIntegral α hα g t` from `ℝ` to `H²(I)`. -/
theorem continuous_duhamelIntegral {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) :
    Continuous (duhamelIntegral α hα g) := by
  refine continuous_of_dominated (bound := duhamelDom α hα ‖g‖)
    (fun t ↦ (integrableOn_duhamelIntegrand hα g t).aestronglyMeasurable)
    (fun t ↦ ?_) (integrableOn_duhamelDom hα ‖g‖) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact norm_kawaharaSemigroupH2Fun_le_duhamelDom hα g t hτ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact (kawaharaSemigroupH2 α hα τ hτ).continuous.comp
      (g.continuous.comp (continuous_id.sub continuous_const)) |>.congr fun t ↦
        (kawaharaSemigroupH2Fun_of_pos hα hτ (g (t - τ))).symm

/-- Every value `duhamelIntegral α hα g t` belongs to `H²_α(I)`. -/
theorem duhamelIntegral_mem_hkAlphaSubmodule {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    duhamelIntegral α hα g t ∈ hkAlphaSubmodule α 2 := by
  have htr : ∀ L : HkSpace 2 →L[ℝ] ℝ, (∀ u ∈ hkAlphaSubmodule α 2, L u = 0) →
      L (duhamelIntegral α hα g t) = 0 := fun L hL ↦ by
    rw [duhamelIntegral, ← L.integral_comp_comm (integrableOn_duhamelIntegrand hα g t)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [kawaharaSemigroupH2Fun_of_pos hα hτ]
    exact hL _ (kawaharaSemigroupH2_mem_hkAlphaSubmodule hα hτ _)
  exact mem_hkAlphaSubmodule_two_iff.mpr
    ⟨htr _ fun _ hu ↦ (mem_hkAlphaSubmodule_two_iff.mp hu).1,
      htr _ fun _ hu ↦ (mem_hkAlphaSubmodule_two_iff.mp hu).2.1,
      htr _ fun _ hu ↦ (mem_hkAlphaSubmodule_two_iff.mp hu).2.2.1,
      htr _ fun _ hu ↦ (mem_hkAlphaSubmodule_two_iff.mp hu).2.2.2⟩

/-- Subtracting two Duhamel integrals equals the Duhamel integral of the difference. -/
theorem duhamelIntegral_sub {α : ℝ} (hα : |α| < 1) (g₁ g₂ : ℝ →ᵇ L2Space) (t : ℝ) :
    duhamelIntegral α hα g₁ t - duhamelIntegral α hα g₂ t =
      duhamelIntegral α hα (g₁ - g₂) t := by
  rw [duhamelIntegral, duhamelIntegral, duhamelIntegral,
    ← integral_sub (integrableOn_duhamelIntegrand hα g₁ t)
      (integrableOn_duhamelIntegrand hα g₂ t)]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [kawaharaSemigroupH2Fun_of_pos hα hτ, kawaharaSemigroupH2Fun_of_pos hα hτ,
    kawaharaSemigroupH2Fun_of_pos hα hτ, ← (kawaharaSemigroupH2 α hα τ hτ).map_sub]
  rfl

/-- Bounded continuous Duhamel integral operator `C_b(ℝ, L²(I)) → C_b(ℝ, H²(I))`. -/
def duhamelIntegralBCF (α : ℝ) (hα : |α| < 1) (g : ℝ →ᵇ L2Space) : SolutionSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup (duhamelIntegral α hα g)
    (continuous_duhamelIntegral hα g) (duhamelKernelConst α hα * ‖g‖)
    (norm_duhamelIntegral_le hα g)

/-- Pointwise evaluation of `duhamelIntegralBCF`. -/
theorem duhamelIntegralBCF_apply {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    duhamelIntegralBCF α hα g t = duhamelIntegral α hα g t := by
  rfl

/-- `X`-norm bound on `duhamelIntegralBCF`. -/
theorem norm_duhamelIntegralBCF_le {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) :
    ‖duhamelIntegralBCF α hα g‖ ≤ duhamelKernelConst α hα * ‖g‖ :=
  norm_ofNormedAddCommGroup_le _ (mul_nonneg (duhamelKernelConst_pos hα).le (norm_nonneg g)) _

/-- Difference identity for `duhamelIntegralBCF`. -/
theorem duhamelIntegralBCF_sub {α : ℝ} (hα : |α| < 1) (g₁ g₂ : ℝ →ᵇ L2Space) :
    duhamelIntegralBCF α hα g₁ - duhamelIntegralBCF α hα g₂ =
      duhamelIntegralBCF α hα (g₁ - g₂) := by
  ext t
  exact duhamelIntegral_sub hα g₁ g₂ t

/-- `L²(I)` value of `duhamelIntegral α hα g t` equals `∫_0^∞ S(τ) g(t - τ) dτ`. -/
theorem valueHkL_duhamelIntegral {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    valueHkL 2 (duhamelIntegral α hα g t) =
      ∫ τ in Set.Ioi (0 : ℝ),
        (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator τ (g (t - τ)) := by
  rw [duhamelIntegral, ← (valueHkL 2).integral_comp_comm (integrableOn_duhamelIntegrand hα g t)]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [kawaharaSemigroupH2Fun_of_pos hα hτ, valueHkL_kawaharaSemigroupH2 hα hτ]

private lemma integrableOn_semigroup_l2_Ioi {α : ℝ} (hα : |α| < 1) (g : ℝ →ᵇ L2Space) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator τ (g (t - τ)))
      (Set.Ioi 0) volume := by
  have h1 := ((valueHkL 2).integrable_comp (integrableOn_duhamelIntegrand hα g t))
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  rw [kawaharaSemigroupH2Fun_of_pos hα hτ, valueHkL_kawaharaSemigroupH2 hα hτ]

/-! ### 2. Nonlinear Duhamel fixed-point operator `Ψ` and mild-solution equivalence -/

/-- Bounded continuous `L²(I)`-valued lifted nonlinearity `s ↦ liftedRhs α φ y s`. -/
def liftedRhsBCF (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) : ℝ →ᵇ L2Space :=
  BoundedContinuousFunction.ofNormedAddCommGroup (liftedRhs α φ y) (continuous_liftedRhs α φ y)
    (Real.sqrt 2 * ‖y‖ ^ 2 + Real.sqrt 2 * ‖liftedCoeffA α φ‖ * ‖y‖ +
      Real.sqrt 2 * ‖liftedCoeffB α φ‖ * ‖y‖ + ‖liftedForcingF α φ‖) fun s ↦ by
    have h1 := norm_liftedRhs_le α φ y s
    have hy : ‖y s‖ ≤ ‖y‖ := y.norm_coe_le_norm s
    have ha : ‖liftedCoeffA α φ s‖ ≤ ‖liftedCoeffA α φ‖ := (liftedCoeffA α φ).norm_coe_le_norm s
    have hb : ‖liftedCoeffB α φ s‖ ≤ ‖liftedCoeffB α φ‖ := (liftedCoeffB α φ).norm_coe_le_norm s
    have hf : ‖liftedForcingF α φ s‖ ≤ ‖liftedForcingF α φ‖ :=
      (liftedForcingF α φ).norm_coe_le_norm s
    have hsq : ‖y s‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have hpa : ‖liftedCoeffA α φ s‖ * ‖y s‖ ≤ ‖liftedCoeffA α φ‖ * ‖y‖ :=
      mul_le_mul ha hy (norm_nonneg _) (norm_nonneg _)
    have hpb : ‖liftedCoeffB α φ s‖ * ‖y s‖ ≤ ‖liftedCoeffB α φ‖ * ‖y‖ :=
      mul_le_mul hb hy (norm_nonneg _) (norm_nonneg _)
    have hrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h1' : Real.sqrt 2 * ‖y s‖ ^ 2 ≤ Real.sqrt 2 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hrt
    have h2' : Real.sqrt 2 * ‖liftedCoeffA α φ s‖ * ‖y s‖ ≤
        Real.sqrt 2 * ‖liftedCoeffA α φ‖ * ‖y‖ := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hpa hrt
    have h3' : Real.sqrt 2 * ‖liftedCoeffB α φ s‖ * ‖y s‖ ≤
        Real.sqrt 2 * ‖liftedCoeffB α φ‖ * ‖y‖ := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hpb hrt
    linarith

/-- Pointwise evaluation of `liftedRhsBCF`. -/
@[simp]
theorem liftedRhsBCF_apply (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) (s : ℝ) :
    liftedRhsBCF α φ y s = liftedRhs α φ y s := by
  rfl

/-- `L²`-supremum bound on `liftedRhsBCF`. -/
theorem norm_liftedRhsBCF_le (α : ℝ) (φ : ContDiffBoundedOne) (y : SolutionSpace) :
    ‖liftedRhsBCF α φ y‖ ≤
      Real.sqrt 2 * ‖y‖ ^ 2 + Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖) * ‖y‖ +
        ‖liftedForcingF α φ‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro s
  have h1 := norm_liftedRhs_le α φ y s
  have hy : ‖y s‖ ≤ ‖y‖ := y.norm_coe_le_norm s
  have ha : ‖liftedCoeffA α φ s‖ ≤ ‖liftedCoeffA α φ‖ := (liftedCoeffA α φ).norm_coe_le_norm s
  have hb : ‖liftedCoeffB α φ s‖ ≤ ‖liftedCoeffB α φ‖ := (liftedCoeffB α φ).norm_coe_le_norm s
  have hf : ‖liftedForcingF α φ s‖ ≤ ‖liftedForcingF α φ‖ :=
    (liftedForcingF α φ).norm_coe_le_norm s
  have hsq : ‖y s‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hpa : ‖liftedCoeffA α φ s‖ * ‖y s‖ ≤ ‖liftedCoeffA α φ‖ * ‖y‖ :=
    mul_le_mul ha hy (norm_nonneg _) (norm_nonneg _)
  have hpb : ‖liftedCoeffB α φ s‖ * ‖y s‖ ≤ ‖liftedCoeffB α φ‖ * ‖y‖ :=
    mul_le_mul hb hy (norm_nonneg _) (norm_nonneg _)
  have hrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1' : Real.sqrt 2 * ‖y s‖ ^ 2 ≤ Real.sqrt 2 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hrt
  have h2' : Real.sqrt 2 * ‖liftedCoeffA α φ s‖ * ‖y s‖ ≤
      Real.sqrt 2 * ‖liftedCoeffA α φ‖ * ‖y‖ := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hpa hrt
  have h3' : Real.sqrt 2 * ‖liftedCoeffB α φ s‖ * ‖y s‖ ≤
      Real.sqrt 2 * ‖liftedCoeffB α φ‖ * ‖y‖ := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hpb hrt
  change ‖liftedRhs α φ y s‖ ≤ _
  linarith

/-- Nonlinear Duhamel fixed-point operator `(Ψ y)(t) = ∫_0^∞ S_{H²}(τ) liftedRhs(y)(t - τ) dτ`
on `X = C_b(ℝ, H²(I))` (`\eqref{eq20}`). -/
def duhamelOp (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne) (y : SolutionSpace) : SolutionSpace :=
  duhamelIntegralBCF α hα (liftedRhsBCF α φ y)

theorem duhamelOp_def (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne) (y : SolutionSpace) :
    duhamelOp α hα φ y = duhamelIntegralBCF α hα (liftedRhsBCF α φ y) := by rfl

/-- Pointwise evaluation of `duhamelOp`. -/
theorem duhamelOp_apply (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne) (y : SolutionSpace)
    (t : ℝ) :
    duhamelOp α hα φ y t = duhamelIntegral α hα (liftedRhsBCF α φ y) t := by
  rfl

/-- Time-shift covariance of `duhamelOp`. -/
theorem duhamelOp_shift (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne) (y : SolutionSpace)
    (h : ℝ) :
    solutionShift h (duhamelOp α hα φ y) = duhamelOp α hα (φ.shift h) (solutionShift h y) := by
  ext t
  rw [solutionShift_apply, duhamelOp_apply, duhamelOp_apply, duhamelIntegral, duhamelIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [liftedRhsBCF_apply, liftedRhsBCF_apply, liftedRhs_shift, sub_add_eq_add_sub]

/-- Exact equivalence between `IsLiftedMildSolution α hα φ y` and the improper Duhamel fixed-point
equation `y = duhamelOp α hα φ y` for every bounded trajectory `y : SolutionSpace`. -/
theorem isLiftedMildSolution_iff_duhamelOp_eq {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (y : SolutionSpace) :
    IsLiftedMildSolution α hα φ y ↔ y = duhamelOp α hα φ y := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let g := liftedRhsBCF α φ y
  constructor
  · intro hmild
    ext t
    apply valueHkL_injective 2
    rw [duhamelOp_apply, valueHkL_duhamelIntegral hα g t]
    have hstep : ∀ n : ℕ,
        valueHkL 2 (y t) =
          S.realOperator (n : ℝ) (valueHkL 2 (y (t - (n : ℝ)))) +
            ∫ τ in Set.Ioo (0 : ℝ) (n : ℝ), S.realOperator τ (g (t - τ)) := fun n ↦ by
      have hm := (isLiftedMildSolution_iff.mp hmild).2 (t - (n : ℝ)) t
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show t - (t - (n : ℝ)) = (n : ℝ) by ring] at hm
      rw [hm]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        ← intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) n)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ S.realOperator τ (g (t - τ))) t (a := t - (n : ℝ)) (b := t)
      rw [sub_self, show t - (t - (n : ℝ)) = (n : ℝ) by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [g, S, liftedRhsBCF_apply, sub_sub_cancel]
    have htend1 : Tendsto (fun n : ℕ ↦ S.realOperator (n : ℝ) (valueHkL 2 (y (t - (n : ℝ)))))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
        (g := fun n : ℕ ↦
          kawaharaL2DecayConst α hα * Real.exp (-kawaharaDecayRate α hα * (n : ℝ)) * ‖y‖)
        (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ?_
      · exact (norm_kawaharaSemigroup_le_exp hα _ (Nat.cast_nonneg n)).trans <|
          mul_le_mul_of_nonneg_left
            ((norm_valueHkL_apply_le 2 _).trans (y.norm_coe_le_norm _))
            (mul_nonneg (kawaharaL2DecayConst_pos hα).le (Real.exp_pos _).le)
      · have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-kawaharaDecayRate α hα * (n : ℝ)))
            atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
              (neg_neg_iff_pos.mpr (kawaharaDecayRate_pos hα)))
        simpa using (hexp.const_mul (kawaharaL2DecayConst α hα)).mul_const ‖y‖
    have htend2 : Tendsto (fun n : ℕ ↦
          ∫ τ in Set.Ioo (0 : ℝ) (n : ℝ), S.realOperator τ (g (t - τ)))
        atTop (𝓝 (∫ τ in Set.Ioi (0 : ℝ), S.realOperator τ (g (t - τ)))) := by
      have hint := integrableOn_semigroup_l2_Ioi hα g t
      let F : ℝ → L2Space := fun τ ↦ S.realOperator τ (g (t - τ))
      have hdom : Integrable (fun τ : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ ‖F x‖) τ) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hint.norm
      have hpt : ∀ᵐ τ ∂volume, Tendsto (fun n : ℕ ↦ (Set.Ioo (0 : ℝ) (n : ℝ)).indicator F τ)
          atTop (𝓝 ((Set.Ioi (0 : ℝ)).indicator F τ)) := by
        refine Filter.Eventually.of_forall fun τ ↦ ?_
        by_cases hτ : 0 < τ
        · obtain ⟨N, hN⟩ := exists_nat_gt τ
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.Ici_mem_atTop N] with n hn
          have hmem : τ ∈ Set.Ioo (0 : ℝ) (n : ℝ) :=
            ⟨hτ, hN.trans_le (by exact_mod_cast hn)⟩
          rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hmem]
        · refine tendsto_const_nhds.congr fun n ↦ ?_
          have hnot1 : τ ∉ Set.Ioi (0 : ℝ) := hτ
          have hnot2 : τ ∉ Set.Ioo (0 : ℝ) (n : ℝ) := fun h ↦ hτ h.1
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun τ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ ‖F x‖) τ)
        (fun n ↦ ((integrable_indicator_iff measurableSet_Ioo).mpr
          (hint.mono_set Set.Ioo_subset_Ioi_self)).aestronglyMeasurable)
        hdom
        (fun n ↦ Filter.Eventually.of_forall fun τ ↦ by
          by_cases h : τ ∈ Set.Ioo (0 : ℝ) (n : ℝ)
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
          · rw [Set.indicator_of_notMem h, norm_zero]
            by_cases h0 : τ ∈ Set.Ioi (0 : ℝ)
            · rw [Set.indicator_of_mem h0]; exact norm_nonneg _
            · rw [Set.indicator_of_notMem h0])
        hpt
      simpa [MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.integral_indicator measurableSet_Ioi] using hlim
    have hsum : Tendsto (fun n : ℕ ↦
          S.realOperator (n : ℝ) (valueHkL 2 (y (t - (n : ℝ)))) +
            ∫ τ in Set.Ioo (0 : ℝ) (n : ℝ), S.realOperator τ (g (t - τ)))
        atTop (𝓝 (0 + ∫ τ in Set.Ioi (0 : ℝ), S.realOperator τ (g (t - τ)))) :=
      htend1.add htend2
    have hconst : Tendsto (fun _ : ℕ ↦ valueHkL 2 (y t)) atTop (𝓝 (valueHkL 2 (y t))) :=
      tendsto_const_nhds
    have hconst' : Tendsto (fun n : ℕ ↦
          S.realOperator (n : ℝ) (valueHkL 2 (y (t - (n : ℝ)))) +
            ∫ τ in Set.Ioo (0 : ℝ) (n : ℝ), S.realOperator τ (g (t - τ)))
        atTop (𝓝 (valueHkL 2 (y t))) := hconst.congr hstep
    simpa only [zero_add] using tendsto_nhds_unique hconst' hsum
  · intro heq
    rw [isLiftedMildSolution_iff]
    refine ⟨fun t ↦ ?_, fun r t hrt ↦ ?_⟩
    · rw [heq, duhamelOp_apply]
      exact duhamelIntegral_mem_hkAlphaSubmodule hα g t
    · have hy_t : valueHkL 2 (y t) = ∫ τ in Set.Ioi (0 : ℝ), S.realOperator τ (g (t - τ)) := by
        conv_lhs => rw [heq]
        exact valueHkL_duhamelIntegral hα g t
      have hy_r : valueHkL 2 (y r) = ∫ τ in Set.Ioi (0 : ℝ), S.realOperator τ (g (r - τ)) := by
        conv_lhs => rw [heq]
        exact valueHkL_duhamelIntegral hα g r
      have hint_t := integrableOn_semigroup_l2_Ioi hα g t
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (t - r) ∪ Set.Ioi (t - r) :=
        (Set.Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hrt)).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t - r)) (Set.Ioi (t - r)) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
      have hsplit : ∫ τ in Set.Ioi (0 : ℝ), S.realOperator τ (g (t - τ)) =
          (∫ τ in Set.Ioc (0 : ℝ) (t - r), S.realOperator τ (g (t - τ))) +
            ∫ τ in Set.Ioi (t - r), S.realOperator τ (g (t - τ)) := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          (hint_t.mono_set (Set.Ioc_subset_Ioi_self))
          (hint_t.mono_set (Set.Ioi_subset_Ioi (sub_nonneg.mpr hrt)))]
      have hpart1 : ∫ τ in Set.Ioc (0 : ℝ) (t - r), S.realOperator τ (g (t - τ)) =
          ∫ s in Set.Ioc r t, S.realOperator (t - s) (liftedRhs α φ y s) := by
        rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hrt),
          ← intervalIntegral.integral_of_le hrt]
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun τ ↦ S.realOperator τ (g (t - τ))) t (a := r) (b := t)
        rw [sub_self] at hsub
        rw [← hsub]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [g]
      have hpart2 : ∫ τ in Set.Ioi (t - r), S.realOperator τ (g (t - τ)) =
          S.realOperator (t - r) (valueHkL 2 (y r)) := by
        have hshift :=
          (MeasureTheory.measurePreserving_add_left volume (t - r)).setIntegral_image_emb
            (measurableEmbedding_addLeft (t - r)) (fun τ ↦ S.realOperator τ (g (t - τ)))
            (Set.Ioi (0 : ℝ))
        have him : (fun σ : ℝ ↦ (t - r) + σ) '' Set.Ioi (0 : ℝ) = Set.Ioi (t - r) := by
          ext x; constructor
          · rintro ⟨σ, hσ, rfl⟩; simp at hσ ⊢; linarith
          · intro hx; exact ⟨x - (t - r), by simp at hx ⊢; linarith, by ring⟩
        rw [him] at hshift
        rw [hshift, hy_r, ← (S.realOperator (t - r)).integral_comp_comm
          (integrableOn_semigroup_l2_Ioi hα g r)]
        refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
        rw [S.realOperator_add_apply (t - r) σ (sub_nonneg.mpr hrt) hσ.le,
          show t - (t - r + σ) = r - σ by ring]
      rw [hy_t, hsplit, hpart1, hpart2, add_comm]

/-! ### 3. Contraction on `X_ρ` and Theorem 1.2 (`main2`) -/

private def liftedForcingConst (α : ℝ) : ℝ :=
  ‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftProdDerivHk α 2‖

/-- Sum `‖A_α‖_{H²} + ‖A_α'‖_{H²}` controlling the linear coefficients `a, b`. -/
def liftedCoeffConst (α : ℝ) : ℝ :=
  ‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftDerivHk α 2‖

theorem liftedCoeffConst_def (α : ℝ) :
    liftedCoeffConst α = ‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftDerivHk α 2‖ := by rfl

theorem liftedCoeffConst_nonneg (α : ℝ) : 0 ≤ liftedCoeffConst α :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Canonical positive constant `ρ / ε` bounding the homogenized solution `y`. -/
def liftedYBoundConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  3 * duhamelKernelConst α hα * liftedForcingConst α + 1

theorem liftedYBoundConst_pos {α : ℝ} (hα : |α| < 1) : 0 < liftedYBoundConst α hα := by
  have hK := duhamelKernelConst_pos hα
  have hF : 0 ≤ liftedForcingConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
  dsimp [liftedYBoundConst]; positivity

/-- Canonical positive constant `C > 0` (independent of `ε`) in Theorem 1.2 (`main2`). -/
def kawaharaSolutionBoundConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  liftedYBoundConst α hα + ‖kawaharaLiftHk α 2‖

theorem liftedYBoundConst_le_big {α : ℝ} (hα : |α| < 1) :
    liftedYBoundConst α hα ≤ kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖ := by
  dsimp [kawaharaSolutionBoundConst]; linarith [norm_nonneg (kawaharaLiftHk α 2)]

/-- Positivity of `kawaharaSolutionBoundConst`. -/
theorem kawaharaSolutionBoundConst_pos {α : ℝ} (hα : |α| < 1) :
    0 < kawaharaSolutionBoundConst α hα := by
  have hY := liftedYBoundConst_pos hα
  dsimp [kawaharaSolutionBoundConst]
  positivity

/-- Canonical small-forcing threshold `ε > 0` for Theorem 1.2 (`main2`) and Theorems 1.3–1.5. -/
def kawaharaSmallForcingEps (α : ℝ) (hα : |α| < 1) : ℝ :=
  min 1 (min
    (1 / (6 * duhamelKernelConst α hα * Real.sqrt 2 *
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) + 1))
    (1 / (3 * duhamelKernelConst α hα * Real.sqrt 2 * liftedCoeffConst α + 1)))

/-- Positivity of `kawaharaSmallForcingEps`. -/
theorem kawaharaSmallForcingEps_pos {α : ℝ} (hα : |α| < 1) :
    0 < kawaharaSmallForcingEps α hα := by
  have hK := duhamelKernelConst_pos hα
  have hC := kawaharaSolutionBoundConst_pos hα
  have hAB := liftedCoeffConst_nonneg α
  dsimp [kawaharaSmallForcingEps]
  positivity

/-- The small-forcing threshold satisfies `kawaharaSmallForcingEps α hα ≤ 1`. -/
theorem kawaharaSmallForcingEps_le_one {α : ℝ} (hα : |α| < 1) :
    kawaharaSmallForcingEps α hα ≤ 1 :=
  min_le_left _ _

private lemma kawaharaSmallForcingEps_quad_bound {α : ℝ} (hα : |α| < 1) {ε : ℝ}
    (hε : ε ≤ kawaharaSmallForcingEps α hα) :
    2 * duhamelKernelConst α hα * Real.sqrt 2 *
        ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) ≤ 1 / 3 := by
  have hK := duhamelKernelConst_pos hα
  have hC := kawaharaSolutionBoundConst_pos hα
  have hden : 0 < 6 * duhamelKernelConst α hα * Real.sqrt 2 *
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) + 1 := by positivity
  have hε1 : ε ≤ 1 / (6 * duhamelKernelConst α hα * Real.sqrt 2 *
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) + 1) :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmul : (6 * duhamelKernelConst α hα * Real.sqrt 2 *
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) + 1) * ε ≤ 1 := by
    rwa [le_div_iff₀ hden, mul_comm] at hε1
  have hposA : 0 ≤ 6 * duhamelKernelConst α hα * Real.sqrt 2 *
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) := by positivity
  by_cases hε0 : 0 ≤ ε
  · nlinarith
  · have : 2 * duhamelKernelConst α hα * Real.sqrt 2 *
        ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) ≤ 0 := by nlinarith
    linarith

private lemma kawaharaSmallForcingEps_lin_bound {α : ℝ} (hα : |α| < 1) {ε : ℝ}
    (hε : ε ≤ kawaharaSmallForcingEps α hα) :
    duhamelKernelConst α hα * Real.sqrt 2 * (liftedCoeffConst α * ε) ≤ 1 / 3 := by
  have hK := duhamelKernelConst_pos hα
  have hAB : 0 ≤ liftedCoeffConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hden : 0 < 3 * duhamelKernelConst α hα * Real.sqrt 2 * liftedCoeffConst α + 1 := by
    positivity
  have hε1 : ε ≤ 1 / (3 * duhamelKernelConst α hα * Real.sqrt 2 * liftedCoeffConst α + 1) :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmul : (3 * duhamelKernelConst α hα * Real.sqrt 2 * liftedCoeffConst α + 1) * ε ≤ 1 := by
    rwa [le_div_iff₀ hden, mul_comm] at hε1
  by_cases hε0 : 0 ≤ ε
  · nlinarith
  · have : duhamelKernelConst α hα * Real.sqrt 2 * (liftedCoeffConst α * ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hAB (le_of_not_ge hε0))
    linarith

private lemma norm_liftedRhsBCF_sub_same_forcing {α : ℝ} (φ : ContDiffBoundedOne)
    (y z : SolutionSpace) :
    ‖liftedRhsBCF α φ y - liftedRhsBCF α φ z‖ ≤
      (Real.sqrt 2 * (‖y‖ + ‖z‖) +
        Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖)) * ‖y - z‖ := by
  have hC : 0 ≤ (Real.sqrt 2 * (‖y‖ + ‖z‖) +
      Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖)) * ‖y - z‖ := by positivity
  rw [BoundedContinuousFunction.norm_le hC]
  intro s
  have hrew : (liftedRhsBCF α φ y - liftedRhsBCF α φ z) s =
      -(burgerNonlin (y s) - burgerNonlin (z s)) -
        advectTerm (liftedCoeffA α φ s) (y s - z s) -
        reactTerm (liftedCoeffB α φ s) (y s - z s) := by
    rw [sub_apply, liftedRhsBCF_apply, liftedRhsBCF_apply, liftedRhs_apply, liftedRhs_apply,
      advectTerm_sub_right, reactTerm_sub_right]
    abel
  rw [hrew]
  have htri : ‖-(burgerNonlin (y s) - burgerNonlin (z s)) -
        advectTerm (liftedCoeffA α φ s) (y s - z s) -
        reactTerm (liftedCoeffB α φ s) (y s - z s)‖ ≤
      ‖burgerNonlin (y s) - burgerNonlin (z s)‖ +
        ‖advectTerm (liftedCoeffA α φ s) (y s - z s)‖ +
        ‖reactTerm (liftedCoeffB α φ s) (y s - z s)‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_neg]
  have h1 : ‖burgerNonlin (y s) - burgerNonlin (z s)‖ ≤
      Real.sqrt 2 * ‖y - z‖ * (‖y‖ + ‖z‖) := by
    refine (norm_burgerNonlin_sub_le (y s) (z s)).trans ?_
    have hsub : ‖y s - z s‖ ≤ ‖y - z‖ := by simpa [sub_apply] using (y - z).norm_coe_le_norm s
    have hadd : ‖y s + z s‖ ≤ ‖y‖ + ‖z‖ :=
      (norm_add_le _ _).trans (add_le_add (y.norm_coe_le_norm s) (z.norm_coe_le_norm s))
    have hprod : ‖y s - z s‖ * ‖y s + z s‖ ≤ ‖y - z‖ * (‖y‖ + ‖z‖) :=
      mul_le_mul hsub hadd (norm_nonneg _) (norm_nonneg _)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg 2)
  have h2 : ‖advectTerm (liftedCoeffA α φ s) (y s - z s)‖ ≤
      Real.sqrt 2 * ‖liftedCoeffA α φ‖ * ‖y - z‖ := by
    refine (norm_advectTerm_le _ _).trans ?_
    have ha := (liftedCoeffA α φ).norm_coe_le_norm s
    have hyz : ‖y s - z s‖ ≤ ‖y - z‖ := by simpa [sub_apply] using (y - z).norm_coe_le_norm s
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hyz (norm_nonneg _) (norm_nonneg _))
      (Real.sqrt_nonneg 2)
  have h3 : ‖reactTerm (liftedCoeffB α φ s) (y s - z s)‖ ≤
      Real.sqrt 2 * ‖liftedCoeffB α φ‖ * ‖y - z‖ := by
    refine (norm_reactTerm_le _ _).trans ?_
    have hb := (liftedCoeffB α φ).norm_coe_le_norm s
    have hyz : ‖y s - z s‖ ≤ ‖y - z‖ := by simpa [sub_apply] using (y - z).norm_coe_le_norm s
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb hyz (norm_nonneg _) (norm_nonneg _))
      (Real.sqrt_nonneg 2)
  linarith

private lemma duhamelOp_mapsTo_yBall {α : ℝ} (hα : |α| < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ kawaharaSmallForcingEps α hα)
    {φ : ContDiffBoundedOne} (hφ : ‖φ‖ ≤ ε) :
    MapsTo (duhamelOp α hα φ) (solutionBall (liftedYBoundConst α hα * ε))
      (solutionBall (liftedYBoundConst α hα * ε)) := by
  intro y hy
  rw [mem_solutionBall_iff] at hy ⊢
  have hK := duhamelKernelConst_pos hα
  have hφ1 : ‖φ‖ ≤ 1 := hφ.trans (hε.trans (kawaharaSmallForcingEps_le_one hα))
  have hAB : ‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖ ≤ liftedCoeffConst α * ε := by
    have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    have hb := (norm_liftedCoeffB_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    dsimp [liftedCoeffConst]; linarith
  have hF : ‖liftedForcingF α φ‖ ≤ liftedForcingConst α * ε :=
    (norm_liftedForcingF_le α hφ1).trans
      (mul_le_mul_of_nonneg_left hφ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  let ρ := liftedYBoundConst α hα * ε
  have hρ_nn : 0 ≤ ρ := mul_nonneg (liftedYBoundConst_pos hα).le hε0.le
  have hρ_le_big : ρ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε := by
    dsimp [ρ, kawaharaSolutionBoundConst]
    nlinarith [norm_nonneg (kawaharaLiftHk α 2), hε0]
  have hq : duhamelKernelConst α hα * Real.sqrt 2 * ρ ≤ 1 / 3 := by
    have hb := kawaharaSmallForcingEps_quad_bound hα hε
    have h1 : duhamelKernelConst α hα * Real.sqrt 2 * ρ ≤
        2 * duhamelKernelConst α hα * Real.sqrt 2 *
          ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) := by
      have hKR : 0 ≤ duhamelKernelConst α hα * Real.sqrt 2 := by positivity
      nlinarith
    exact h1.trans hb
  have hl : duhamelKernelConst α hα * Real.sqrt 2 * (liftedCoeffConst α * ε) ≤ 1 / 3 :=
    kawaharaSmallForcingEps_lin_bound hα hε
  have hterm1 : duhamelKernelConst α hα * (Real.sqrt 2 * ‖y‖ ^ 2) ≤ (1 / 3 : ℝ) * ρ := by
    have hsq : ‖y‖ ^ 2 ≤ ρ * ρ := by
      rw [sq]; exact mul_le_mul hy hy (norm_nonneg _) hρ_nn
    calc duhamelKernelConst α hα * (Real.sqrt 2 * ‖y‖ ^ 2)
        ≤ duhamelKernelConst α hα * (Real.sqrt 2 * (ρ * ρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 2)) hK.le
      _ = (duhamelKernelConst α hα * Real.sqrt 2 * ρ) * ρ := by ring
      _ ≤ (1 / 3 : ℝ) * ρ := mul_le_mul_of_nonneg_right hq hρ_nn
  have hterm2 : duhamelKernelConst α hα *
      (Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖) * ‖y‖) ≤ (1 / 3 : ℝ) * ρ := by
    have hprod : (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖) * ‖y‖ ≤
        (liftedCoeffConst α * ε) * ρ :=
      mul_le_mul hAB hy (norm_nonneg _)
        (mul_nonneg (liftedCoeffConst_nonneg α) hε0.le)
    calc duhamelKernelConst α hα *
          (Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖) * ‖y‖)
        = duhamelKernelConst α hα * Real.sqrt 2 *
            ((‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖) * ‖y‖) := by ring
      _ ≤ duhamelKernelConst α hα * Real.sqrt 2 * ((liftedCoeffConst α * ε) * ρ) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (duhamelKernelConst α hα * Real.sqrt 2 * (liftedCoeffConst α * ε)) * ρ := by ring
      _ ≤ (1 / 3 : ℝ) * ρ := mul_le_mul_of_nonneg_right hl hρ_nn
  have hterm3 : duhamelKernelConst α hα * ‖liftedForcingF α φ‖ ≤ (1 / 3 : ℝ) * ρ := by
    calc duhamelKernelConst α hα * ‖liftedForcingF α φ‖
        ≤ duhamelKernelConst α hα * (liftedForcingConst α * ε) :=
          mul_le_mul_of_nonneg_left hF hK.le
      _ ≤ (1 / 3 : ℝ) * ρ := by dsimp [ρ, liftedYBoundConst]; linarith
  have hmain := (norm_duhamelIntegralBCF_le hα (liftedRhsBCF α φ y)).trans
    (mul_le_mul_of_nonneg_left (norm_liftedRhsBCF_le α φ y) hK.le)
  change ‖duhamelOp α hα φ y‖ ≤ _ at hmain
  linarith

/-- Contraction estimate `‖Ψ y - Ψ z‖ ≤ (2 / 3) ‖y - z‖` on the ball of radius
`(kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε`. -/
theorem norm_duhamelOp_sub_le_on_bigBall {α : ℝ} (hα : |α| < 1) {ε : ℝ}
    (_hε0 : 0 < ε) (hε : ε ≤ kawaharaSmallForcingEps α hα)
    {φ : ContDiffBoundedOne} (hφ : ‖φ‖ ≤ ε) {y z : SolutionSpace}
    (hy : ‖y‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε)
    (hz : ‖z‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) :
    ‖duhamelOp α hα φ y - duhamelOp α hα φ z‖ ≤ (2 / 3 : ℝ) * ‖y - z‖ := by
  have hK := duhamelKernelConst_pos hα
  have hAB : ‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖ ≤ liftedCoeffConst α * ε := by
    have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    have hb := (norm_liftedCoeffB_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    dsimp [liftedCoeffConst]; linarith
  have hq := kawaharaSmallForcingEps_quad_bound hα hε
  have hl := kawaharaSmallForcingEps_lin_bound hα hε
  have hsum : ‖y‖ + ‖z‖ ≤ 2 * ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) := by
    linarith
  have h1 : duhamelKernelConst α hα * (Real.sqrt 2 * (‖y‖ + ‖z‖)) ≤ 1 / 3 := by
    calc duhamelKernelConst α hα * (Real.sqrt 2 * (‖y‖ + ‖z‖))
        ≤ duhamelKernelConst α hα *
            (Real.sqrt 2 * (2 * ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 2)) hK.le
      _ = 2 * duhamelKernelConst α hα * Real.sqrt 2 *
            ((kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε) := by ring
      _ ≤ 1 / 3 := hq
  have h2 : duhamelKernelConst α hα *
      (Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖)) ≤ 1 / 3 := by
    calc duhamelKernelConst α hα *
          (Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖))
        ≤ duhamelKernelConst α hα * (Real.sqrt 2 * (liftedCoeffConst α * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg 2)) hK.le
      _ = duhamelKernelConst α hα * Real.sqrt 2 * (liftedCoeffConst α * ε) := by ring
      _ ≤ 1 / 3 := hl
  have hdiff : duhamelOp α hα φ y - duhamelOp α hα φ z =
      duhamelIntegralBCF α hα (liftedRhsBCF α φ y - liftedRhsBCF α φ z) :=
    duhamelIntegralBCF_sub hα _ _
  rw [hdiff]
  calc ‖duhamelIntegralBCF α hα (liftedRhsBCF α φ y - liftedRhsBCF α φ z)‖
      ≤ duhamelKernelConst α hα * ‖liftedRhsBCF α φ y - liftedRhsBCF α φ z‖ :=
        norm_duhamelIntegralBCF_le hα _
    _ ≤ duhamelKernelConst α hα *
          ((Real.sqrt 2 * (‖y‖ + ‖z‖) +
            Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖)) * ‖y - z‖) :=
        mul_le_mul_of_nonneg_left (norm_liftedRhsBCF_sub_same_forcing φ y z) hK.le
    _ = (duhamelKernelConst α hα * (Real.sqrt 2 * (‖y‖ + ‖z‖)) +
          duhamelKernelConst α hα *
            (Real.sqrt 2 * (‖liftedCoeffA α φ‖ + ‖liftedCoeffB α φ‖))) * ‖y - z‖ := by ring
    _ ≤ (1 / 3 + 1 / 3 : ℝ) * ‖y - z‖ :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _)
    _ = (2 / 3 : ℝ) * ‖y - z‖ := by norm_num

private lemma exists_unique_lifted_fixedPoint {α : ℝ} (hα : |α| < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ kawaharaSmallForcingEps α hα)
    {φ : ContDiffBoundedOne} (hφ : ‖φ‖ ≤ ε) :
    ∃ y : SolutionSpace,
      ‖y‖ ≤ liftedYBoundConst α hα * ε ∧
      y = duhamelOp α hα φ y ∧
      ∀ z : SolutionSpace,
        ‖z‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε →
        z = duhamelOp α hα φ z → z = y := by
  let ρ := liftedYBoundConst α hα * ε
  have hρ_nn : 0 ≤ ρ := mul_nonneg (liftedYBoundConst_pos hα).le hε0.le
  have hmaps := duhamelOp_mapsTo_yBall hα hε0 hε hφ
  let K : ℝ≥0 := ⟨2 / 3, by norm_num⟩
  have hcontr : ContractingWith K
      (hmaps.restrict (duhamelOp α hα φ) (solutionBall ρ) (solutionBall ρ)) := by
    refine ⟨NNReal.coe_lt_coe.mp (show (2 / 3 : ℝ) < 1 by norm_num),
      LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    have ha : ‖a.1‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε := by
      have ha' : ‖a.1‖ ≤ ρ := mem_solutionBall_iff.mp a.2
      exact ha'.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε0.le)
    have hb : ‖b.1‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε := by
      have hb' : ‖b.1‖ ≤ ρ := mem_solutionBall_iff.mp b.2
      exact hb'.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε0.le)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_duhamelOp_sub_le_on_bigBall hα hε0 hε hφ ha hb
  have h0_mem : (0 : SolutionSpace) ∈ solutionBall ρ := by
    rw [mem_solutionBall_iff, norm_zero]; exact hρ_nn
  obtain ⟨y, hy_mem, hy_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' (isClosed_solutionBall ρ).isComplete hmaps h0_mem (edist_ne_top _ _)
  have hy_norm : ‖y‖ ≤ ρ := mem_solutionBall_iff.mp hy_mem
  refine ⟨y, hy_norm, hy_fix.symm, fun z hz_norm hz_fix ↦ ?_⟩
  have hy_big : ‖y‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε :=
    hy_norm.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε0.le)
  have hle := norm_duhamelOp_sub_le_on_bigBall hα hε0 hε hφ hz_norm hy_big
  rw [← hz_fix, ← hy_fix.symm] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - y)]))

/-- Unique small bounded mild solution `y` of the homogenized Kawahara system `\eqref{eq7}`
associated with `φ` satisfying `‖φ‖ ≤ kawaharaSmallForcingEps α hα`. -/
def boundedLiftedSolution (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) : SolutionSpace :=
  (exists_unique_lifted_fixedPoint hα (kawaharaSmallForcingEps_pos hα) le_rfl hφ).choose

/-- Norm bound `‖boundedLiftedSolution α hα φ hφ‖ ≤ liftedYBoundConst α hα * ε` for any
`ε` with `‖φ‖ ≤ ε ≤ kawaharaSmallForcingEps α hα`. -/
theorem boundedLiftedSolution_norm_le {α : ℝ} (hα : |α| < 1) {φ : ContDiffBoundedOne}
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    ‖boundedLiftedSolution α hα φ hφ‖ ≤
      liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
  (exists_unique_lifted_fixedPoint hα (kawaharaSmallForcingEps_pos hα) le_rfl hφ).choose_spec.1

/-- Fixed-point identity for `boundedLiftedSolution`. -/
theorem boundedLiftedSolution_eq_duhamelOp {α : ℝ} (hα : |α| < 1) {φ : ContDiffBoundedOne}
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    boundedLiftedSolution α hα φ hφ = duhamelOp α hα φ (boundedLiftedSolution α hα φ hφ) :=
  (exists_unique_lifted_fixedPoint hα (kawaharaSmallForcingEps_pos hα) le_rfl hφ).choose_spec.2.1

/-- `boundedLiftedSolution` is a mild solution of the homogenized system `\eqref{eq7}`. -/
theorem isLiftedMildSolution_boundedLiftedSolution {α : ℝ} (hα : |α| < 1) {φ : ContDiffBoundedOne}
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    IsLiftedMildSolution α hα φ (boundedLiftedSolution α hα φ hφ) :=
  (isLiftedMildSolution_iff_duhamelOp_eq hα φ _).mpr (boundedLiftedSolution_eq_duhamelOp hα hφ)

/-- Unique small bounded mild solution `u = y - φ A_α` of the boundary-forced Kawahara system
`\eqref{kaw}` associated with `φ` satisfying `‖φ‖ ≤ kawaharaSmallForcingEps α hα`. -/
def boundedKawaharaSolution (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) : SolutionSpace :=
  lowerFromHomogeneous α φ (boundedLiftedSolution α hα φ hφ)

theorem boundedKawaharaSolution_def (α : ℝ) (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    boundedKawaharaSolution α hα φ hφ =
      lowerFromHomogeneous α φ (boundedLiftedSolution α hα φ hφ) := by rfl

/-- `boundedKawaharaSolution` is a mild solution of the boundary-forced Kawahara system. -/
theorem isKawaharaMildSolution_boundedKawaharaSolution {α : ℝ} (hα : |α| < 1)
    {φ : ContDiffBoundedOne} (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    IsKawaharaMildSolution α hα φ (boundedKawaharaSolution α hα φ hφ) := by
  rw [isKawaharaMildSolution_iff, boundedKawaharaSolution,
    liftToHomogeneous_lowerFromHomogeneous]
  exact isLiftedMildSolution_boundedLiftedSolution hα hφ

/-- Norm bound `‖boundedKawaharaSolution α hα φ hφ‖ ≤ C * ε` for any `ε` with
`‖φ‖ ≤ ε ≤ kawaharaSmallForcingEps α hα`. -/
theorem norm_boundedKawaharaSolution_le {α : ℝ} (hα : |α| < 1) {φ : ContDiffBoundedOne}
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    ‖boundedKawaharaSolution α hα φ hφ‖ ≤
      kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα := by
  rw [boundedKawaharaSolution, lowerFromHomogeneous_def]
  have hy := boundedLiftedSolution_norm_le hα hφ
  have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  dsimp [kawaharaSolutionBoundConst]; linarith

/-- Uniqueness of small bounded mild solutions to the boundary-forced Kawahara system for any
`ε` with `‖φ‖ ≤ ε ≤ kawaharaSmallForcingEps α hα`. -/
theorem eq_boundedKawaharaSolution_of_mild {α : ℝ} (hα : |α| < 1) {φ : ContDiffBoundedOne}
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) {u : SolutionSpace}
    (hu_mild : IsKawaharaMildSolution α hα φ u)
    (hu_norm : ‖u‖ ≤ kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα) :
    u = boundedKawaharaSolution α hα φ hφ := by
  let y := liftToHomogeneous α φ u
  have hy_fix : y = duhamelOp α hα φ y :=
    (isLiftedMildSolution_iff_duhamelOp_eq hα φ y).mp (isKawaharaMildSolution_iff.mp hu_mild)
  have hy_norm : ‖y‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) *
      kawaharaSmallForcingEps α hα := by
    dsimp only [y]; rw [liftToHomogeneous_def]
    have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hy_eq : y = boundedLiftedSolution α hα φ hφ :=
    (exists_unique_lifted_fixedPoint hα (kawaharaSmallForcingEps_pos hα) le_rfl hφ).choose_spec.2.2
      y hy_norm hy_fix
  rw [boundedKawaharaSolution, ← hy_eq, lowerFromHomogeneous_liftToHomogeneous]

/-- Theorem 1.2 (`main2`): there exist `C > 0` (independent of `ε`) and `ε₀ > 0` such that for
every `0 < ε ≤ ε₀` and every `φ ∈ C¹_b(ℝ)` with `‖φ‖_{C¹_b(ℝ)} ≤ ε`, the boundary-forced Kawahara
system admits a unique bounded mild solution `u ∈ C_b(ℝ, H²(I))` satisfying `‖u‖_X ≤ C ε`. -/
theorem theorem_1_2_bounded_solution {α : ℝ} (hα : |α| < 1) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ φ : ContDiffBoundedOne, ‖φ‖ ≤ ε →
        ∃! u : SolutionSpace, IsKawaharaMildSolution α hα φ u ∧ ‖u‖ ≤ C * ε := by
  refine ⟨kawaharaSolutionBoundConst α hα, kawaharaSolutionBoundConst_pos hα,
    kawaharaSmallForcingEps α hα, kawaharaSmallForcingEps_pos hα, fun ε hε0 hε φ hφ ↦ ?_⟩
  obtain ⟨y, hy_norm, hy_fix, hy_uniq⟩ := exists_unique_lifted_fixedPoint hα hε0 hε hφ
  let u := lowerFromHomogeneous α φ y
  have hu_mild : IsKawaharaMildSolution α hα φ u := by
    rw [isKawaharaMildSolution_iff, show liftToHomogeneous α φ u = y from
      liftToHomogeneous_lowerFromHomogeneous α φ y]
    exact (isLiftedMildSolution_iff_duhamelOp_eq hα φ y).mpr hy_fix
  have hu_norm : ‖u‖ ≤ kawaharaSolutionBoundConst α hα * ε := by
    dsimp only [u]; rw [lowerFromHomogeneous_def]
    have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    dsimp [kawaharaSolutionBoundConst]; linarith
  refine ⟨u, ⟨hu_mild, hu_norm⟩, fun v ⟨hv_mild, hv_norm⟩ ↦ ?_⟩
  have hvy_fix : liftToHomogeneous α φ v = duhamelOp α hα φ (liftToHomogeneous α φ v) :=
    (isLiftedMildSolution_iff_duhamelOp_eq hα φ _).mp (isKawaharaMildSolution_iff.mp hv_mild)
  have hvy_norm : ‖liftToHomogeneous α φ v‖ ≤
      (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) * ε := by
    rw [liftToHomogeneous_def]
    have ha := (norm_liftedCoeffA_le α φ).trans (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hvy_eq : liftToHomogeneous α φ v = y := hy_uniq _ hvy_norm hvy_fix
  rw [← lowerFromHomogeneous_liftToHomogeneous α φ v, hvy_eq]

/-- Time-shift covariance of `boundedKawaharaSolution`. -/
theorem boundedKawaharaSolution_shift {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) (h : ℝ) :
    solutionShift h (boundedKawaharaSolution α hα φ hφ) =
      boundedKawaharaSolution α hα (φ.shift h) (by rwa [φ.norm_shift h]) := by
  refine eq_boundedKawaharaSolution_of_mild hα (by rwa [φ.norm_shift h]) ?_ ?_
  · exact (isKawaharaMildSolution_boundedKawaharaSolution hα hφ).shift h
  · rw [norm_solutionShift]
    exact norm_boundedKawaharaSolution_le hα hφ

/-- Time-shift covariance of `boundedLiftedSolution`. -/
theorem boundedLiftedSolution_shift {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) (h : ℝ) :
    solutionShift h (boundedLiftedSolution α hα φ hφ) =
      boundedLiftedSolution α hα (φ.shift h) (by rwa [φ.norm_shift h]) := by
  have h1 := congrArg (liftToHomogeneous α (φ.shift h)) (boundedKawaharaSolution_shift hα φ hφ h)
  rw [← solutionShift_liftToHomogeneous, boundedKawaharaSolution,
    liftToHomogeneous_lowerFromHomogeneous, boundedKawaharaSolution,
    liftToHomogeneous_lowerFromHomogeneous] at h1
  exact h1

/-! ### 4. `C¹_b` Lipschitz stability and shift bounds (`\eqref{eq30}`–`\eqref{eq37}`) -/

/-- Canonical Lipschitz constant for `φ ↦ boundedLiftedSolution α hα φ hφ` in `C¹_b(ℝ)`. -/
def liftedSolutionLipschitzConst (α : ℝ) (hα : |α| < 1) : ℝ :=
  3 * (duhamelKernelConst α hα * Real.sqrt 2 *
      (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) * liftedCoeffConst α +
    duhamelKernelConst α hα *
      (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖))

/-- Nonnegativity of `liftedSolutionLipschitzConst`. -/
theorem liftedSolutionLipschitzConst_nonneg {α : ℝ} (hα : |α| < 1) :
    0 ≤ liftedSolutionLipschitzConst α hα := by
  have hK := duhamelKernelConst_pos hα
  have hε := kawaharaSmallForcingEps_pos hα
  have hF : 0 ≤ liftedForcingConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hAB : 0 ≤ liftedCoeffConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
  dsimp [liftedSolutionLipschitzConst, liftedYBoundConst]
  positivity

/-- Two-forcing `C¹_b` Lipschitz bound for `boundedLiftedSolution` (recovering `\eqref{eq37}`
when `φ₂ = φ₁.shift σ`). -/
theorem norm_boundedLiftedSolution_sub_le {α : ℝ} (hα : |α| < 1)
    (φ₁ φ₂ : ContDiffBoundedOne)
    (hφ₁ : ‖φ₁‖ ≤ kawaharaSmallForcingEps α hα)
    (hφ₂ : ‖φ₂‖ ≤ kawaharaSmallForcingEps α hα) :
    ‖boundedLiftedSolution α hα φ₁ hφ₁ - boundedLiftedSolution α hα φ₂ hφ₂‖ ≤
      liftedSolutionLipschitzConst α hα * ‖φ₁ - φ₂‖ := by
  let y₁ := boundedLiftedSolution α hα φ₁ hφ₁
  let y₂ := boundedLiftedSolution α hα φ₂ hφ₂
  have hy₁_fix : y₁ = duhamelOp α hα φ₁ y₁ := boundedLiftedSolution_eq_duhamelOp hα hφ₁
  have hy₂_fix : y₂ = duhamelOp α hα φ₂ y₂ := boundedLiftedSolution_eq_duhamelOp hα hφ₂
  have hy₁_n : ‖y₁‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
    boundedLiftedSolution_norm_le hα hφ₁
  have hy₂_n : ‖y₂‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
    boundedLiftedSolution_norm_le hα hφ₂
  have hε := kawaharaSmallForcingEps_pos hα
  have hK := duhamelKernelConst_pos hα
  have hy₁_big : ‖y₁‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) *
      kawaharaSmallForcingEps α hα :=
    hy₁_n.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε.le)
  have hy₂_big : ‖y₂‖ ≤ (kawaharaSolutionBoundConst α hα + ‖kawaharaLiftHk α 2‖) *
      kawaharaSmallForcingEps α hα :=
    hy₂_n.trans (mul_le_mul_of_nonneg_right (liftedYBoundConst_le_big hα) hε.le)
  have hsplit : y₁ - y₂ =
      (duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂) +
        (duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂) := by
    conv_lhs => rw [hy₁_fix, hy₂_fix]
    abel
  have hpart1 : ‖duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂‖ ≤ (2 / 3 : ℝ) * ‖y₁ - y₂‖ :=
    norm_duhamelOp_sub_le_on_bigBall hα hε le_rfl hφ₁ hy₁_big hy₂_big
  have hpart2 : ‖duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂‖ ≤
      (duhamelKernelConst α hα * Real.sqrt 2 *
          (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) * liftedCoeffConst α +
        duhamelKernelConst α hα *
          (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖)) * ‖φ₁ - φ₂‖ := by
    rw [duhamelOp, duhamelOp, duhamelIntegralBCF_sub]
    refine (norm_duhamelIntegralBCF_le hα _).trans ?_
    have hrhs_le : ‖liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂‖ ≤
        (Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
            liftedCoeffConst α +
          (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖)) * ‖φ₁ - φ₂‖ := by
      have hC : 0 ≤ (Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
            liftedCoeffConst α +
          (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖)) * ‖φ₁ - φ₂‖ := by
        have : 0 ≤ liftedForcingConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
        have : 0 ≤ liftedCoeffConst α := add_nonneg (norm_nonneg _) (norm_nonneg _)
        dsimp [liftedYBoundConst]; positivity
      rw [BoundedContinuousFunction.norm_le hC]
      intro s
      have heq : (liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂) s =
          -advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s) -
            reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s) +
            valueHkL 2 ((liftedForcingF α φ₁ - liftedForcingF α φ₂) s) := by
        rw [sub_apply, liftedRhsBCF_apply, liftedRhsBCF_apply, liftedRhs_apply, liftedRhs_apply,
          sub_apply, sub_apply, sub_apply, advectTerm_sub_left, reactTerm_sub_left, map_sub]
        abel
      rw [heq]
      have htri : ‖-advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s) -
            reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s) +
            valueHkL 2 ((liftedForcingF α φ₁ - liftedForcingF α φ₂) s)‖ ≤
          ‖advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s)‖ +
            ‖reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s)‖ +
            ‖valueHkL 2 ((liftedForcingF α φ₁ - liftedForcingF α φ₂) s)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_neg]
      have hy₂s : ‖y₂ s‖ ≤ liftedYBoundConst α hα * kawaharaSmallForcingEps α hα :=
        (y₂.norm_coe_le_norm s).trans hy₂_n
      have ha : ‖advectTerm ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂) s) (y₂ s)‖ ≤
          Real.sqrt 2 * (‖kawaharaLiftHk α 2‖ * ‖φ₁ - φ₂‖) *
            (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) := by
        refine (norm_advectTerm_le _ _).trans ?_
        have h1 := ((liftedCoeffA α φ₁ - liftedCoeffA α φ₂).norm_coe_le_norm s).trans
          (norm_liftedCoeffA_sub_le α φ₁ φ₂)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hy₂s (norm_nonneg _) (by positivity))
          (Real.sqrt_nonneg 2)
      have hb : ‖reactTerm ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂) s) (y₂ s)‖ ≤
          Real.sqrt 2 * (‖kawaharaLiftDerivHk α 2‖ * ‖φ₁ - φ₂‖) *
            (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) := by
        refine (norm_reactTerm_le _ _).trans ?_
        have h1 := ((liftedCoeffB α φ₁ - liftedCoeffB α φ₂).norm_coe_le_norm s).trans
          (norm_liftedCoeffB_sub_le α φ₁ φ₂)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hy₂s (norm_nonneg _) (by positivity))
          (Real.sqrt_nonneg 2)
      have hf : ‖valueHkL 2 ((liftedForcingF α φ₁ - liftedForcingF α φ₂) s)‖ ≤
          (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ₁ - φ₂‖ := by
        have h1 := (norm_valueHkL_apply_le 2 _).trans
          (((liftedForcingF α φ₁ - liftedForcingF α φ₂).norm_coe_le_norm s).trans
            (norm_liftedForcingF_sub_le α φ₁ φ₂))
        have hsum : ‖φ₁‖ + ‖φ₂‖ ≤ 2 := by
          have h1' := hφ₁.trans (kawaharaSmallForcingEps_le_one hα)
          have h2' := hφ₂.trans (kawaharaSmallForcingEps_le_one hα)
          linarith
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (norm_nonneg _))
      dsimp [liftedCoeffConst]
      linarith
    calc duhamelKernelConst α hα * ‖liftedRhsBCF α φ₁ y₂ - liftedRhsBCF α φ₂ y₂‖
        ≤ duhamelKernelConst α hα *
            ((Real.sqrt 2 * (liftedYBoundConst α hα * kawaharaSmallForcingEps α hα) *
                liftedCoeffConst α +
              (‖kawaharaLiftHk α 2‖ + 2 * ‖kawaharaLiftProdDerivHk α 2‖)) * ‖φ₁ - φ₂‖) :=
          mul_le_mul_of_nonneg_left hrhs_le hK.le
      _ = _ := by ring
  have hnorm : ‖y₁ - y₂‖ ≤
      ‖duhamelOp α hα φ₁ y₁ - duhamelOp α hα φ₁ y₂‖ +
        ‖duhamelOp α hα φ₁ y₂ - duhamelOp α hα φ₂ y₂‖ := by
    rw [hsplit]; exact norm_add_le _ _
  dsimp [liftedSolutionLipschitzConst]
  linarith

/-- Two-forcing `C¹_b` Lipschitz bound for `boundedKawaharaSolution`. -/
theorem norm_boundedKawaharaSolution_sub_le {α : ℝ} (hα : |α| < 1)
    (φ₁ φ₂ : ContDiffBoundedOne)
    (hφ₁ : ‖φ₁‖ ≤ kawaharaSmallForcingEps α hα)
    (hφ₂ : ‖φ₂‖ ≤ kawaharaSmallForcingEps α hα) :
    ‖boundedKawaharaSolution α hα φ₁ hφ₁ - boundedKawaharaSolution α hα φ₂ hφ₂‖ ≤
      (liftedSolutionLipschitzConst α hα + ‖kawaharaLiftHk α 2‖) * ‖φ₁ - φ₂‖ := by
  have heq : boundedKawaharaSolution α hα φ₁ hφ₁ - boundedKawaharaSolution α hα φ₂ hφ₂ =
      (boundedLiftedSolution α hα φ₁ hφ₁ - boundedLiftedSolution α hα φ₂ hφ₂) +
        (liftedCoeffA α φ₁ - liftedCoeffA α φ₂) := by
    rw [boundedKawaharaSolution, boundedKawaharaSolution, lowerFromHomogeneous_def,
      lowerFromHomogeneous_def]
    abel
  rw [heq]
  have h1 := norm_boundedLiftedSolution_sub_le hα φ₁ φ₂ hφ₁ hφ₂
  have h2 := norm_liftedCoeffA_sub_le α φ₁ φ₂
  have h3 := norm_add_le (boundedLiftedSolution α hα φ₁ hφ₁ - boundedLiftedSolution α hα φ₂ hφ₂)
    (liftedCoeffA α φ₁ - liftedCoeffA α φ₂)
  linarith

/-- Shift-difference Lipschitz bound (`\eqref{eq37}`) controlling
`‖solutionShift σ u - u‖_X` by `‖φ.shift σ - φ‖_{C¹_b(ℝ)}`. -/
theorem norm_solutionShift_boundedKawaharaSolution_sub_le {α : ℝ} (hα : |α| < 1)
    (φ : ContDiffBoundedOne) (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) (σ : ℝ) :
    ‖solutionShift σ (boundedKawaharaSolution α hα φ hφ) -
        boundedKawaharaSolution α hα φ hφ‖ ≤
      (liftedSolutionLipschitzConst α hα + ‖kawaharaLiftHk α 2‖) * ‖φ.shift σ - φ‖ := by
  rw [boundedKawaharaSolution_shift hα φ hφ σ]
  exact norm_boundedKawaharaSolution_sub_le hα (φ.shift σ) φ (by rwa [φ.norm_shift σ]) hφ

end Papers.arxiv_2205_12200
