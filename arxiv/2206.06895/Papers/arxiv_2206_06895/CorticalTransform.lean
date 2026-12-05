module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Sarti, Mattia Galeotti, and
   Giovanna Citti, "The cortical V1 transform as a heterogeneous Poisson problem",
   arXiv:2206.06895 (v2), https://arxiv.org/abs/2206.06895. Original paper copyright (c) 2022-2023
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2206_06895.ReceptiveProfiles

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Feed-Forward Filtering, Heterogeneous Cortical Operator, and Green-Kernel Reconstruction

This module formalizes feed-forward convolution identities, the heterogeneous V1 cortical
differential operator, image reconstruction up to operator-harmonic functions, lightness-constancy
shift invariance, and the logarithmic Green-kernel integral representation on
`EuclideanSpace ℝ (Fin 2)` from Sections 3.1, 3.2, 4.4.1, and 6 of Alessandro Sarti, Mattia
Galeotti, and Giovanna Citti, *The cortical V1 transform as a heterogeneous Poisson problem*
(`arXiv:2206.06895v2`).

## Main declarations

* `Papers.arxiv_2206_06895.conv2D`, `Papers.arxiv_2206_06895.smoothedStimulus`,
  `Papers.arxiv_2206_06895.conv2D_mexicanHatProfile`,
  `Papers.arxiv_2206_06895.conv2D_simpleCellProfile`: planar feed-forward filter convolutions
  commuting receptive-profile differentiation onto the Gaussian-smoothed stimulus.
* `Papers.arxiv_2206_06895.corticalOperator`,
  `Papers.arxiv_2206_06895.IsUnitSelectorPartition`,
  `Papers.arxiv_2206_06895.corticalOperator_eq_iff_sub_eq_zero_on`,
  `Papers.arxiv_2206_06895.corticalOperator_add_const`: heterogeneous V1 differential operator,
  unit-selector reductions, reconstruction up to `L_Λ`-harmonic functions, and lightness-constancy
  shift invariance.
* `Papers.arxiv_2206_06895.IsGreenKernelFor`, `Papers.arxiv_2206_06895.planarRadialLog`,
  `Papers.arxiv_2206_06895.planarFundamentalKernel`,
  `Papers.arxiv_2206_06895.planarLaplacian_planarRadialLog`,
  `Papers.arxiv_2206_06895.integral_planarLaplacian_mul_inv_two_pi_planarRadialLog`,
  `Papers.arxiv_2206_06895.isGreenKernelFor_planarLaplacian_planarFundamentalKernel`: Green
  kernel representation, off-origin harmonicity of `log ‖x‖`, and distributional fundamental
  solution identity against test functions `𝓓(⊤, ℝ)`.
* `Papers.arxiv_2206_06895.corticalTransform_intended_domain_witness`: joint non-degenerate
  intended-domain benchmark witness across receptive profiles, orientation maps, feed-forward
  convolution, and Green-kernel reproduction.

## Source correspondence

* Section 3.1, Equations (3.1) and (3.2): `Papers.arxiv_2206_06895.conv2D`,
  `Papers.arxiv_2206_06895.smoothedStimulus`,
  `Papers.arxiv_2206_06895.conv2D_dirDeriv_gaussian2D`,
  `Papers.arxiv_2206_06895.conv2D_mexicanHatProfile`,
  `Papers.arxiv_2206_06895.conv2D_simpleCellProfile`.
* Section 3.1, Equation (3.3), and Section 6, Equation (6.2):
  `Papers.arxiv_2206_06895.corticalOperator`,
  `Papers.arxiv_2206_06895.IsUnitSelectorPartition`,
  `Papers.arxiv_2206_06895.corticalOperator_two_apply`.
* Section 3.2, Equation (3.4):
  `Papers.arxiv_2206_06895.corticalOperator_eq_iff_sub_eq_zero_on`,
  `Papers.arxiv_2206_06895.corticalOperator_add_const`.
* Section 4.4.1 and Section 6 radial Green kernel:
  `Papers.arxiv_2206_06895.IsGreenKernelFor`,
  `Papers.arxiv_2206_06895.IsGreenKernelFor.eq_neg_setIntegral_of_eqOn`,
  `Papers.arxiv_2206_06895.planarRadialLog`,
  `Papers.arxiv_2206_06895.planarFundamentalKernel`,
  `Papers.arxiv_2206_06895.planarLaplacian_planarRadialLog`,
  `Papers.arxiv_2206_06895.integral_planarLaplacian_mul_inv_two_pi_planarRadialLog`,
  `Papers.arxiv_2206_06895.isGreenKernelFor_planarLaplacian_planarFundamentalKernel`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_06895

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions Pointwise RealInnerProductSpace Topology

/-! ### 1. Feed-Forward Convolution Identities -/

/-- Planar spatial convolution `(P ⋆ I)(x) = ∫ P(y) I(x - y) dy` with respect to Lebesgue measure
on `EuclideanSpace ℝ (Fin 2)`. -/
def conv2D (P I : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  MeasureTheory.convolution P I (ContinuousLinearMap.mul ℝ ℝ) volume
/-- Defining formula for `conv2D`. -/
theorem conv2D_def (P I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    conv2D P I = MeasureTheory.convolution P I (ContinuousLinearMap.mul ℝ ℝ) volume := rfl
/-- Integral evaluation of `conv2D P I x`. -/
theorem conv2D_apply (P I : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    conv2D P I x = ∫ y, P y * I (x - y) := rfl

/-- Commutativity of planar scalar convolution. -/
theorem conv2D_comm (P I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    conv2D P I = conv2D I P := by
  rw [conv2D_def, conv2D_def]
  exact MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a)

/-- Gaussian-smoothed retinal stimulus `I_σ = G_σ ⋆ I`. -/
def smoothedStimulus (σ : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ := conv2D (gaussian2D σ) I
/-- Defining formula for `smoothedStimulus`. -/
theorem smoothedStimulus_def (σ : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ) :
    smoothedStimulus σ I = conv2D (gaussian2D σ) I := rfl
/-- Pointwise evaluation of `smoothedStimulus`. -/
@[simp, grind =] theorem smoothedStimulus_apply (σ : ℝ) (I : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : smoothedStimulus σ I x = conv2D (gaussian2D σ) I x := rfl

private theorem exists_cutoff_conv2D_eq_on_ball {P I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP : ContDiff ℝ ∞ P) (hI_cs : HasCompactSupport I) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ (fun z ↦ χ z * P z) ∧
      HasCompactSupport (fun z ↦ χ z * P z) ∧
      (∀ x ∈ ball x₀ 1, conv2D (fun z ↦ χ z * P z) I x = conv2D P I x) ∧
      (∀ w, conv2D (dirDeriv w (fun z ↦ χ z * P z)) I x₀ = conv2D (dirDeriv w P) I x₀) := by
  have hS : IsCompact (closedBall x₀ 1 - tsupport I) := by
    rw [sub_eq_add_neg]; exact (isCompact_closedBall x₀ 1).add hI_cs.isCompact.neg
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  set R₁ : ℝ := max R 1
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨R₁ + 1, R₁ + 2, by positivity, by linarith⟩
  have hsub : closedBall x₀ 1 - tsupport I ⊆ ball 0 (R₁ + 1) :=
    hR.trans (ball_subset_ball (by grind))
  have h_eq_nhds : ∀ z ∈ closedBall x₀ 1 - tsupport I,
      (fun u ↦ χ u * P u) =ᶠ[𝓝 z] P := fun z hz ↦ by
    filter_upwards [isOpen_ball.mem_nhds (hsub hz)] with u hu
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hu), one_mul]
  refine ⟨χ, χ.contDiff.mul hP, χ.hasCompactSupport.mul_right, fun x hx ↦ ?_, fun w ↦ ?_⟩
  · simp only [conv2D_def, MeasureTheory.convolution_mul_swap]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport I
    · have hval : χ (x - y) * P (x - y) = P (x - y) :=
        (h_eq_nhds (x - y) (sub_mem_sub (ball_subset_closedBall hx) hy)).self_of_nhds
      rw [hval]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · simp only [conv2D_def, MeasureTheory.convolution_mul_swap]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ tsupport I
    · simp only [dirDeriv_def,
        (h_eq_nhds (x₀ - y) (sub_mem_sub (mem_closedBall_self zero_le_one) hy)).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hy]

private theorem contDiff_and_dirDeriv_conv2D_left {P I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP : ContDiff ℝ ∞ P) (hI_loc : LocallyIntegrable I volume) (hI_cs : HasCompactSupport I) :
    ContDiff ℝ ∞ (conv2D P I) ∧
      ∀ w, conv2D (dirDeriv w P) I = dirDeriv w (conv2D P I) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨χ, hχP_cd, hχP_cs, hball, -⟩ := exists_cutoff_conv2D_eq_on_ball hP hI_cs x₀
    have hsm : ContDiff ℝ ∞ (conv2D (fun z ↦ χ z * P z) I) := by
      rw [conv2D_def]
      exact hχP_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hχP_cd hI_loc
    have hev : conv2D (fun z ↦ χ z * P z) I =ᶠ[𝓝 x₀] conv2D P I := by
      filter_upwards [ball_mem_nhds x₀ one_pos] with x hx using hball x hx
    exact hsm.contDiffAt.congr_of_eventuallyEq hev.symm
  · ext x₀
    obtain ⟨χ, hχP_cd, hχP_cs, hball, hderiv_eq⟩ := exists_cutoff_conv2D_eq_on_ball hP hI_cs x₀
    have hev : conv2D (fun z ↦ χ z * P z) I =ᶠ[𝓝 x₀] conv2D P I := by
      filter_upwards [ball_mem_nhds x₀ one_pos] with x hx using hball x hx
    have hflip := hχP_cs.fderiv_convolution_right_apply (ContinuousLinearMap.mul ℝ ℝ).flip
      hI_loc (hχP_cd.of_le (by simp)) x₀ w
    rw [MeasureTheory.convolution_flip, MeasureTheory.convolution_flip] at hflip
    rw [dirDeriv_def, ← hev.fderiv_eq, conv2D_def (fun z ↦ χ z * P z) I, hflip, ← conv2D_def]
    exact (hderiv_eq w).symm

/-- For a locally integrable compactly supported stimulus `I`, `smoothedStimulus σ I` is `C^∞`. -/
theorem contDiff_smoothedStimulus (σ : ℝ) {I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hI_loc : LocallyIntegrable I volume) (hI_cs : HasCompactSupport I) :
    ContDiff ℝ ∞ (smoothedStimulus σ I) := by
  rw [smoothedStimulus_def]
  exact (contDiff_and_dirDeriv_conv2D_left (contDiff_gaussian2D σ) hI_loc hI_cs).1

/-- Iterated directional derivatives of `gaussian2D σ` convolved with `I` equal the corresponding
iterated directional derivatives of `smoothedStimulus σ I`. -/
theorem conv2D_dirDeriv_gaussian2D (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    {I : EuclideanSpace ℝ (Fin 2) → ℝ} (hI_loc : LocallyIntegrable I volume)
    (hI_cs : HasCompactSupport I) :
    conv2D ((dirDeriv w)^[k] (gaussian2D σ)) I = (dirDeriv w)^[k] (smoothedStimulus σ I) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, smoothedStimulus_def]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (contDiff_and_dirDeriv_conv2D_left
      (contDiff_top_iterate_dirDeriv w k (contDiff_gaussian2D σ)) hI_loc hI_cs).2 w

/-- Mexican-hat feed-forward filtering theorem: convolving `mexicanHatProfile σ` with a locally
integrable compactly supported stimulus `I` yields `planarLaplacian (smoothedStimulus σ I)`. -/
theorem conv2D_mexicanHatProfile (σ : ℝ) {I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hI_loc : LocallyIntegrable I volume) (hI_cs : HasCompactSupport I) :
    conv2D (mexicanHatProfile σ) I = planarLaplacian (smoothedStimulus σ I) := by
  have hg : ContDiff ℝ ∞ (gaussian2D σ) := contDiff_gaussian2D σ
  have hc1 := (contDiff_top_iterate_dirDeriv (horizVec1 0) 2 hg).continuous
  have hc2 := (contDiff_top_iterate_dirDeriv (horizVec2 0) 2 hg).continuous
  have hex1 := hI_cs.convolutionExists_right_of_continuous_left (ContinuousLinearMap.mul ℝ ℝ)
    hc1 hI_loc
  have hex2 := hI_cs.convolutionExists_right_of_continuous_left (ContinuousLinearMap.mul ℝ ℝ)
    hc2 hI_loc
  have hsum : mexicanHatProfile σ =
      (dirDeriv (horizVec1 0))^[2] (gaussian2D σ) +
        (dirDeriv (horizVec2 0))^[2] (gaussian2D σ) := by
    ext x
    simp [mexicanHatProfile_def, planarLaplacian_def, partialX1_def, partialX2_def,
      dirDeriv1_def, dirDeriv2_def, Function.iterate_succ_apply']
  rw [hsum, conv2D_def, hex1.add_distrib hex2, ← conv2D_def, ← conv2D_def,
    conv2D_dirDeriv_gaussian2D σ (horizVec1 0) 2 hI_loc hI_cs,
    conv2D_dirDeriv_gaussian2D σ (horizVec2 0) 2 hI_loc hI_cs]
  ext x
  simp [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def,
    Function.iterate_succ_apply']

/-- Simple-cell feed-forward filtering theorem: convolving `-(-1)^β P_s` with a locally integrable
compactly supported stimulus `I` yields `-(-1)^β X^{2β}_{θ, 1} I_σ`. -/
theorem conv2D_simpleCellProfile (σ θ : ℝ) (β : ℕ) {I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hI_loc : LocallyIntegrable I volume) (hI_cs : HasCompactSupport I) :
    conv2D (fun x ↦ -(-1 : ℝ) ^ β * simpleCellProfile σ θ β x) I =
      fun x ↦ -(-1 : ℝ) ^ β * (dirDeriv1 θ)^[2 * β] (smoothedStimulus σ I) x := by
  change conv2D ((-(-1 : ℝ) ^ β) • simpleCellProfile σ θ β) I =
    ((-(-1 : ℝ) ^ β) • (dirDeriv1 θ)^[2 * β] (smoothedStimulus σ I))
  rw [conv2D_def, MeasureTheory.smul_convolution, ← conv2D_def, simpleCellProfile_def,
    dirDeriv1_def, conv2D_dirDeriv_gaussian2D σ (horizVec1 θ) (2 * β) hI_loc hI_cs]

/-! ### 2. Heterogeneous Cortical Operator, Image Reconstruction, and Green Kernel -/

/-- Heterogeneous V1 cortical differential operator
`L_Λ u(x) = a₁(x) Δ u(x) + a₂(x) X²_{θ(x), 1} u(x) - a₃(x) (-1)^β X^{2β}_{θ(x), 1} u(x)`. -/
def corticalOperator (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a₁ x * planarLaplacian u x +
    a₂ x * dirDeriv1 (θ x) (dirDeriv1 (θ x) u) x -
    a₃ x * (-1 : ℝ) ^ β * (dirDeriv1 (θ x))^[2 * β] u x

/-- Defining formula for `corticalOperator`. -/
theorem corticalOperator_def (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    corticalOperator a₁ a₂ a₃ θ β u x =
      a₁ x * planarLaplacian u x +
        a₂ x * dirDeriv1 (θ x) (dirDeriv1 (θ x) u) x -
        a₃ x * (-1 : ℝ) ^ β * (dirDeriv1 (θ x))^[2 * β] u x := rfl

/-- At `β = 2`, `corticalOperator` reduces to `a₁ Δ u + a₂ X²_{θ, 1} u - a₃ X⁴_{θ, 1} u`. -/
theorem corticalOperator_two_apply (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    corticalOperator a₁ a₂ a₃ θ 2 u x =
      a₁ x * planarLaplacian u x +
        a₂ x * dirDeriv1 (θ x) (dirDeriv1 (θ x) u) x -
        a₃ x * (dirDeriv1 (θ x))^[4] u x := by rw [corticalOperator_def]; norm_num

/-- Pointwise selector partition of unity `(a₁, a₂, a₃)`: at every point `x`, exactly one
coefficient equals `1` and the other two vanish. -/
def IsUnitSelectorPartition (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ x, (a₁ x = 1 ∧ a₂ x = 0 ∧ a₃ x = 0) ∨
    (a₁ x = 0 ∧ a₂ x = 1 ∧ a₃ x = 0) ∨
    (a₁ x = 0 ∧ a₂ x = 0 ∧ a₃ x = 1)

/-- Defining formula for `IsUnitSelectorPartition`. -/
theorem isUnitSelectorPartition_def (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsUnitSelectorPartition a₁ a₂ a₃ =
      ∀ x, (a₁ x = 1 ∧ a₂ x = 0 ∧ a₃ x = 0) ∨
        (a₁ x = 0 ∧ a₂ x = 1 ∧ a₃ x = 0) ∨
        (a₁ x = 0 ∧ a₂ x = 0 ∧ a₃ x = 1) := rfl

/-- Characterization of `IsUnitSelectorPartition` by pointwise `(1, 0, 0)`-type branches. -/
@[simp, grind =] theorem isUnitSelectorPartition_iff (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsUnitSelectorPartition a₁ a₂ a₃ ↔
      ∀ x, (a₁ x = 1 ∧ a₂ x = 0 ∧ a₃ x = 0) ∨
        (a₁ x = 0 ∧ a₂ x = 1 ∧ a₃ x = 0) ∨
        (a₁ x = 0 ∧ a₂ x = 0 ∧ a₃ x = 1) := Iff.rfl

/-- Every unit-selector partition sums to `1` at every point of `ℝ²`. -/
theorem IsUnitSelectorPartition.sum_eq_one {a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ha : IsUnitSelectorPartition a₁ a₂ a₃) (x : EuclideanSpace ℝ (Fin 2)) :
    a₁ x + a₂ x + a₃ x = 1 := by
  rcases ha x with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

/-- Non-degenerate three-region planar witness for `IsUnitSelectorPartition` attaining all three
selector branches on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_unitSelectorPartition :
    ∃ a₁ a₂ a₃ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsUnitSelectorPartition a₁ a₂ a₃ ∧
        (∃ x, a₁ x = 1) ∧ (∃ x, a₂ x = 1) ∧ (∃ x, a₃ x = 1) := by
  classical
  let s₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  let s₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 1 < 0}
  let s₃ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
  refine ⟨s₁.indicator 1, s₂.indicator 1, s₃.indicator 1, fun x ↦ ?_,
    ⟨-horizVec1 0, by simp [s₁]⟩, ⟨-horizVec2 0, by simp [s₂]⟩, ⟨0, by simp [s₃]⟩⟩
  rcases lt_or_ge (x 0) 0 with hx0 | hx0
  · exact Or.inl ⟨by simp [s₁, hx0], by simp [s₂, not_le.mpr hx0], by simp [s₃, not_le.mpr hx0]⟩
  · rcases lt_or_ge (x 1) 0 with hx1 | hx1
    · exact Or.inr (Or.inl ⟨by simp [s₁, not_lt.mpr hx0], by simp [s₂, hx0, hx1],
        by simp [s₃, not_le.mpr hx1]⟩)
    · exact Or.inr (Or.inr ⟨by simp [s₁, not_lt.mpr hx0], by simp [s₂, not_lt.mpr hx1],
        by simp [s₃, hx0, hx1]⟩)

/-- At points where `(a₁, a₂, a₃) = (1, 0, 0)`, `corticalOperator` reduces to `planarLaplacian`. -/
theorem corticalOperator_of_first_selector {a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {β : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : a₁ x = 1) (h2 : a₂ x = 0) (h3 : a₃ x = 0) :
    corticalOperator a₁ a₂ a₃ θ β u x = planarLaplacian u x := by
  simp [corticalOperator_def, h1, h2, h3]

/-- At points where `(a₁, a₂, a₃) = (0, 1, 0)`, `corticalOperator` reduces to `X²_{θ(x), 1}`. -/
theorem corticalOperator_of_second_selector {a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {β : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : a₁ x = 0) (h2 : a₂ x = 1) (h3 : a₃ x = 0) :
    corticalOperator a₁ a₂ a₃ θ β u x = dirDeriv1 (θ x) (dirDeriv1 (θ x) u) x := by
  simp [corticalOperator_def, h1, h2, h3]

/-- At points where `(a₁, a₂, a₃) = (0, 0, 1)`, `corticalOperator` reduces to
`-(-1)^β X^{2β}_{θ(x), 1}`. -/
theorem corticalOperator_of_third_selector {a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {β : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : a₁ x = 0) (h2 : a₂ x = 0) (h3 : a₃ x = 1) :
    corticalOperator a₁ a₂ a₃ θ β u x = -(-1 : ℝ) ^ β * (dirDeriv1 (θ x))^[2 * β] u x := by
  rw [corticalOperator_def, h1, h2, h3]; ring

/-- Negation linearity of `corticalOperator`. -/
@[simp] theorem corticalOperator_neg (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℕ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    corticalOperator a₁ a₂ a₃ θ β (-u) = -corticalOperator a₁ a₂ a₃ θ β u := by
  ext x
  have hlap : planarLaplacian (-u) x = -planarLaplacian u x := by
    rw [planarLaplacian_def, planarLaplacian_def, partialX1_def, partialX2_def,
      dirDeriv1_def, dirDeriv2_def]
    simp [dirDeriv_neg_right]; ring
  have hd2 : dirDeriv1 (θ x) (dirDeriv1 (θ x) (-u)) x =
      -dirDeriv1 (θ x) (dirDeriv1 (θ x) u) x := by rw [dirDeriv1_def]; simp [dirDeriv_neg_right]
  have hiter : (dirDeriv1 (θ x))^[2 * β] (-u) x = -(dirDeriv1 (θ x))^[2 * β] u x := by
    rw [dirDeriv1_def, iterate_dirDeriv_neg_right, Pi.neg_apply]
  rw [Pi.neg_apply, corticalOperator_def, corticalOperator_def, hlap, hd2, hiter]; ring

/-- Additivity of `corticalOperator` on `C^{max 2 (2β)}` functions. -/
theorem corticalOperator_add (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℕ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * β)) u) (hv : ContDiff ℝ (max 2 (2 * β)) v) :
    corticalOperator a₁ a₂ a₃ θ β (u + v) =
      corticalOperator a₁ a₂ a₃ θ β u + corticalOperator a₁ a₂ a₃ θ β v := by
  have hu2 : ContDiff ℝ (2 : ℕ) u := hu.of_le (le_max_left 2 (2 * (β : WithTop ℕ∞)))
  have hv2 : ContDiff ℝ (2 : ℕ) v := hv.of_le (le_max_left 2 (2 * (β : WithTop ℕ∞)))
  have hub : ContDiff ℝ ((2 * β : ℕ) : WithTop ℕ∞) u := hu.of_le (by simp)
  have hvb : ContDiff ℝ ((2 * β : ℕ) : WithTop ℕ∞) v := hv.of_le (by simp)
  ext x
  have hx1 := congrFun (iterate_dirDeriv_add (horizVec1 0) hu2 hv2) x
  have hx2 := congrFun (iterate_dirDeriv_add (horizVec2 0) hu2 hv2) x
  have hxθ := congrFun (iterate_dirDeriv_add (horizVec1 (θ x)) hu2 hv2) x
  have hxb := congrFun (iterate_dirDeriv_add (horizVec1 (θ x)) hub hvb) x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Pi.add_apply]
    at hx1 hx2 hxθ hxb
  rw [Pi.add_apply, corticalOperator_def, corticalOperator_def, corticalOperator_def,
    planarLaplacian_def, planarLaplacian_def, planarLaplacian_def]
  simp only [partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def]
  rw [hx1, hx2, hxθ, hxb]; ring

/-- Subtraction linearity of `corticalOperator` on `C^{max 2 (2β)}` functions. -/
theorem corticalOperator_sub (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : ℕ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * β)) u) (hv : ContDiff ℝ (max 2 (2 * β)) v) :
    corticalOperator a₁ a₂ a₃ θ β (u - v) =
      corticalOperator a₁ a₂ a₃ θ β u - corticalOperator a₁ a₂ a₃ θ β v := by
  have hv' : ContDiff ℝ (max 2 (2 * β)) (-v) := hv.neg
  rw [sub_eq_add_neg, corticalOperator_add a₁ a₂ a₃ θ β hu hv', corticalOperator_neg,
    ← sub_eq_add_neg]

/-- Heterogeneous Poisson reconstruction equivalence: on any cortical domain `Q`, a `C^{max 2 (2β)}`
candidate image `u` satisfies `L_Λ u = L_Λ I` on `Q` if and only if `u - I` is `L_Λ`-harmonic on `Q`
(`L_Λ (u - I) = 0` on `Q`). -/
theorem corticalOperator_eq_iff_sub_eq_zero_on (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (β : ℕ) (Q : Set (EuclideanSpace ℝ (Fin 2))) {u I : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * β)) u) (hI : ContDiff ℝ (max 2 (2 * β)) I) :
    (∀ x ∈ Q, corticalOperator a₁ a₂ a₃ θ β u x = corticalOperator a₁ a₂ a₃ θ β I x) ↔
      ∀ x ∈ Q, corticalOperator a₁ a₂ a₃ θ β (u - I) x = 0 := by
  have hsub := corticalOperator_sub a₁ a₂ a₃ θ β hu hI
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [congrFun hsub x, Pi.sub_apply, h x hx, sub_self]
  · have hx0 := h x hx; rwa [congrFun hsub x, Pi.sub_apply, sub_eq_zero] at hx0

/-- Lightness-constancy shift invariance (Retinex property): for `1 ≤ β`, adding a global
illumination constant `c` to the stimulus `I` leaves `corticalOperator` unchanged everywhere. -/
theorem corticalOperator_add_const (a₁ a₂ a₃ θ : EuclideanSpace ℝ (Fin 2) → ℝ) {β : ℕ}
    (hβ : 1 ≤ β) (I : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ) :
    corticalOperator a₁ a₂ a₃ θ β (fun x ↦ I x + c) = corticalOperator a₁ a₂ a₃ θ β I := by
  rcases β with _ | β
  · exact absurd hβ (by omega)
  · ext x
    have hiter : (dirDeriv1 (θ x))^[2 * (β + 1)] (fun y ↦ I y + c) x =
        (dirDeriv1 (θ x))^[2 * (β + 1)] I x := by
      rw [show 2 * (β + 1) = (2 * β + 1) + 1 by ring, Function.iterate_succ_apply,
        dirDeriv1_def, dirDeriv_add_const, ← Function.iterate_succ_apply]
    rw [corticalOperator_def, corticalOperator_def, hiter]
    simp only [planarLaplacian_def, partialX1_def, partialX2_def, dirDeriv1_def, dirDeriv2_def,
      dirDeriv_add_const]

/-- Predicate characterizing a Green kernel `Γ : ℝ² → ℝ² → ℝ` for an operator `L` and function
class `U` on a planar domain `Q`: `Γ` is smooth off the diagonal of `Q × Q` and reproduces every
`u ∈ U` via `u(x) = -∫_{y ∈ Q} Γ(x, y) L u(y) dy`. -/
def IsGreenKernelFor (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
    (Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry Γ)
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2} ∧
    ∀ u ∈ U, ∀ x ∈ Q,
      IntegrableOn (fun y ↦ Γ x y * L u y) Q volume ∧
        u x = -∫ y in Q, Γ x y * L u y

/-- Defining formula for `IsGreenKernelFor`. -/
theorem isGreenKernelFor_def (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
    (Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsGreenKernelFor Q L U Γ =
      (ContDiffOn ℝ ∞ (Function.uncurry Γ)
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2} ∧
        ∀ u ∈ U, ∀ x ∈ Q,
          IntegrableOn (fun y ↦ Γ x y * L u y) Q volume ∧
            u x = -∫ y in Q, Γ x y * L u y) := rfl

/-- Equivalence characterization of `IsGreenKernelFor`. -/
@[simp, grind =] theorem isGreenKernelFor_iff (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 2) → ℝ))
    (Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsGreenKernelFor Q L U Γ ↔
      ContDiffOn ℝ ∞ (Function.uncurry Γ)
          {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2} ∧
        ∀ u ∈ U, ∀ x ∈ Q,
          IntegrableOn (fun y ↦ Γ x y * L u y) Q volume ∧
            u x = -∫ y in Q, Γ x y * L u y := Iff.rfl

/-- Integral representation of solutions via a Green kernel: if `Γ` is a Green kernel for
`(Q, L, U)` on a measurable domain `Q` and `u ∈ U` solves `L u = f` on `Q`, then
`u(x) = -∫_{y ∈ Q} Γ(x, y) f(y) dy` for all `x ∈ Q`. -/
theorem IsGreenKernelFor.eq_neg_setIntegral_of_eqOn
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : MeasurableSet Q)
    {L : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2) → ℝ)}
    {Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΓ : IsGreenKernelFor Q L U Γ) {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u ∈ U) (hsol : Set.EqOn (L u) f Q) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Q) :
    IntegrableOn (fun y ↦ Γ x y * f y) Q volume ∧
      u x = -∫ y in Q, Γ x y * f y := by
  obtain ⟨hint, hrep⟩ := hΓ.2 u hu x hx
  have hcongr : Set.EqOn (fun y ↦ Γ x y * L u y) (fun y ↦ Γ x y * f y) Q :=
    fun y hy ↦ congrArg (Γ x y * ·) (hsol hy)
  exact ⟨hint.congr_fun hcongr hQ, hrep.trans (congrArg Neg.neg (setIntegral_congr_fun hQ hcongr))⟩

/-- The radial logarithmic profile `Γ(r) = log ‖x‖` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRadialLog (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.log ‖x‖
/-- Defining formula for `planarRadialLog`. -/
theorem planarRadialLog_def (x : EuclideanSpace ℝ (Fin 2)) : planarRadialLog x = Real.log ‖x‖ := rfl

/-- Normalized planar fundamental kernel `G(x, y) = -(2π)⁻¹ log ‖x - y‖` for `-Δ` on `ℝ²`. -/
def planarFundamentalKernel (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.pi)⁻¹ * planarRadialLog (x - y)
/-- Defining formula for `planarFundamentalKernel`. -/
theorem planarFundamentalKernel_def (x y : EuclideanSpace ℝ (Fin 2)) :
    planarFundamentalKernel x y = -(2 * Real.pi)⁻¹ * planarRadialLog (x - y) := rfl

private theorem planarRadialLog_eq_mul_planarNewtonianKernel (x : EuclideanSpace ℝ (Fin 2)) :
    planarRadialLog x =
      -(2 * Real.pi) *
        TauCeti.planarNewtonianKernel (Complex.orthonormalBasisOneI.repr.symm x) := by
  rw [planarRadialLog_def, TauCeti.planarNewtonianKernel_def, LinearIsometryEquiv.norm_map]
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp

/-- Away from the origin, `planarRadialLog` is `C^∞` smooth. -/
theorem contDiffAt_planarRadialLog {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ planarRadialLog x := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hex : e x ≠ 0 := e.map_ne_zero_iff.mpr hx
  have hfn : planarRadialLog = fun y ↦ -(2 * Real.pi) * TauCeti.planarNewtonianKernel (e y) :=
    funext planarRadialLog_eq_mul_planarNewtonianKernel
  rw [hfn]
  exact contDiffAt_const.mul ((TauCeti.contDiffAt_planarNewtonianKernel hex).comp x
    e.contDiff.contDiffAt)

/-- Away from the origin, `planarRadialLog` is harmonic
(`planarLaplacian planarRadialLog x = 0`). -/
theorem planarLaplacian_planarRadialLog {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    planarLaplacian planarRadialLog x = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hex : e x ≠ 0 := e.map_ne_zero_iff.mpr hx
  rw [planarLaplacian_eq_laplacian_of_contDiffAt ((contDiffAt_planarRadialLog hx).of_le (by simp))]
  have hcomp : ContDiffAt ℝ 2 (TauCeti.planarNewtonianKernel ∘ e) x :=
    ((TauCeti.contDiffAt_planarNewtonianKernel (n := 2) hex)).comp x e.contDiff.contDiffAt
  have hfn : planarRadialLog =
      (ContinuousLinearMap.lsmul ℝ ℝ (-(2 * Real.pi))) ∘ (TauCeti.planarNewtonianKernel ∘ e) :=
    funext planarRadialLog_eq_mul_planarNewtonianKernel
  rw [hfn, hcomp.laplacian_CLM_comp_left, Function.comp_apply,
    TauCeti.laplacian_comp_linearIsometryEquiv_right e, Function.comp_apply,
    TauCeti.laplacian_planarNewtonianKernel, map_zero]

/-- Distributional fundamental-solution identity on `EuclideanSpace ℝ (Fin 2)` with pole `x₀`:
for every smooth compactly supported test function `φ ∈ 𝓓(⊤, ℝ)`,
`∫ y, planarLaplacian φ y * ((2π)⁻¹ log ‖y - x₀‖) = φ x₀`. -/
theorem integral_planarLaplacian_mul_inv_two_pi_planarRadialLog_sub
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ planarLaplacian φ y * ((2 * Real.pi)⁻¹ * planarRadialLog (y - x₀)))
        volume ∧
      ∫ y, planarLaplacian φ y * ((2 * Real.pi)⁻¹ * planarRadialLog (y - x₀)) = φ x₀ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let f : ℂ → ℝ := (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ e.symm
  have hφ2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := φ.contDiff.of_le (by simp)
  have hf : ContDiff ℝ 2 f := hφ2.comp e.symm.contDiff
  have hc : HasCompactSupport f := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hme : MeasurableEmbedding e := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 2),
      planarLaplacian φ y * ((2 * Real.pi)⁻¹ * planarRadialLog (y - x₀)) =
        -(Δ f (e y) * TauCeti.planarNewtonianKernel (e y - e x₀)) := fun y ↦ by
    have hφy : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) = f ∘ e := by ext u; simp [f]
    rw [planarLaplacian_eq_laplacian hφ2, hφy,
      TauCeti.laplacian_comp_linearIsometryEquiv_right e f, Function.comp_apply,
      planarRadialLog_def, TauCeti.planarNewtonianKernel_def, ← map_sub, e.norm_map]
    ring
  have hint_c := (TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub hf hc (e x₀)).neg
  have hint_e : Integrable
      (fun y ↦ planarLaplacian φ y * ((2 * Real.pi)⁻¹ * planarRadialLog (y - x₀))) volume := by
    rw [funext hpt]; exact hme.integrable_map_iff.mp (by rwa [hmp.map_eq])
  refine ⟨hint_e, ?_⟩
  rw [funext hpt, integral_neg,
    hmp.integral_comp hme (fun z ↦ Δ f z * TauCeti.planarNewtonianKernel (z - e x₀)),
    TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hf hc (e x₀), neg_neg]
  simp [f]

/-- Distributional fundamental-solution identity for `(2π)⁻¹ log ‖x‖` against `φ ∈ 𝓓(⊤, ℝ)`:
`∫ x, planarLaplacian φ x * ((2π)⁻¹ log ‖x‖) = φ 0`. -/
theorem integral_planarLaplacian_mul_inv_two_pi_planarRadialLog
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Integrable (fun x ↦ planarLaplacian φ x * ((2 * Real.pi)⁻¹ * Real.log ‖x‖)) volume ∧
      ∫ x, planarLaplacian φ x * ((2 * Real.pi)⁻¹ * Real.log ‖x‖) = φ 0 := by
  simpa [planarRadialLog_def, sub_zero] using
    integral_planarLaplacian_mul_inv_two_pi_planarRadialLog_sub φ 0

/-- Concrete instantiation of `IsGreenKernelFor`: on every open planar domain `Q`,
`planarFundamentalKernel(x, y) = -(2π)⁻¹ log ‖x - y‖` is a Green kernel for `planarLaplacian` on
smooth functions compactly supported in `Q`. -/
theorem isGreenKernelFor_planarLaplacian_planarFundamentalKernel
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : IsOpen Q) :
    IsGreenKernelFor Q planarLaplacian
      {u | ∃ φ : 𝓓((⟨Q, hQ⟩ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ), u = φ}
      planarFundamentalKernel := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨fun p hp ↦ ContDiffAt.contDiffWithinAt ?_, ?_⟩
  · have hpne : e p.1 - e p.2 ≠ 0 := sub_ne_zero.mpr (e.injective.ne hp.2.2)
    have hdiff : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ e q.1 - e q.2) p :=
      (e.contDiff.comp contDiff_fst).contDiffAt.sub (e.contDiff.comp contDiff_snd).contDiffAt
    have hfn : Function.uncurry planarFundamentalKernel =
        fun q ↦ TauCeti.planarNewtonianKernel (e q.1 - e q.2) := by
      ext q
      simp [Function.uncurry, planarFundamentalKernel_def, planarRadialLog_def,
        TauCeti.planarNewtonianKernel_def, ← map_sub]
    rw [hfn]; exact (TauCeti.contDiffAt_planarNewtonianKernel hpne).comp p hdiff
  · rintro u ⟨φ, rfl⟩ x -
    let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    obtain ⟨hint, hval⟩ := integral_planarLaplacian_mul_inv_two_pi_planarRadialLog_sub φ_top x
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 2),
        planarFundamentalKernel x y * planarLaplacian φ y =
          -(planarLaplacian φ_top y * ((2 * Real.pi)⁻¹ * planarRadialLog (y - x))) := fun y ↦ by
      simp only [planarFundamentalKernel_def, planarRadialLog_def, ← neg_sub y x, norm_neg]
      change -(2 * Real.pi)⁻¹ * Real.log ‖y - x‖ * planarLaplacian φ y =
        -(planarLaplacian φ y * ((2 * Real.pi)⁻¹ * Real.log ‖y - x‖))
      ring
    have hint' : Integrable (fun y ↦ planarFundamentalKernel x y * planarLaplacian φ y) volume := by
      rw [funext hpt]; exact hint.neg
    have hzero_off : ∀ y ∉ Q, planarFundamentalKernel x y * planarLaplacian φ y = 0 := fun y hyQ ↦
      by
        have hy_supp : y ∉ tsupport (Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
          fun hyΔ ↦ hyQ (φ.tsupport_subset (TauCeti.tsupport_laplacian_subset _ hyΔ))
        rw [planarLaplacian_eq_laplacian (φ.contDiff.of_le (by simp)),
          image_eq_zero_of_notMem_tsupport hy_supp, mul_zero]
    refine ⟨hint'.integrableOn, ?_⟩
    have hset_eq : ∫ y in Q, planarFundamentalKernel x y * planarLaplacian φ y =
        ∫ y, planarFundamentalKernel x y * planarLaplacian φ y := by
      rw [← integral_indicator hQ.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Q <;> simp [hy, hzero_off]
    rw [hset_eq, funext hpt, integral_neg, hval, neg_neg]; rfl

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness -/

private theorem iterate_deriv_comp_smul {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (w : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (t : ℝ) :
    deriv^[k] (fun s : ℝ ↦ u (s • w)) t = (dirDeriv w)^[k] u (t • w) := by
  induction k generalizing u t with
  | zero => rfl
  | succ k ih =>
    have hstep : deriv (fun s : ℝ ↦ u (s • w)) = fun s ↦ dirDeriv w u (s • w) := by
      ext s
      have hsmul : HasDerivAt (fun r : ℝ ↦ r • w) w s := by
        simpa using (hasDerivAt_id s).smul_const w
      exact (((hu.differentiable (by simp) (s • w)).hasFDerivAt).comp_hasDerivAt s hsmul).deriv
    rw [Function.iterate_succ_apply, hstep, ih (contDiff_top_dirDeriv w hu) t,
      Function.iterate_succ_apply]

/-- Joint non-vacuity and intended-domain benchmark witness verifying center-surround sign reversal,
fourth-order simple-cell strict positivity at the origin, `4`-wave pinwheel nontriviality, and
smooth compactly supported stimulus convolution and Green-kernel integral reproduction on
`ball 0 3`. -/
theorem corticalTransform_intended_domain_witness :
    mexicanHatProfile 1 0 = -(Real.pi)⁻¹ ∧
      mexicanHatProfile 1 0 < 0 ∧
      0 < mexicanHatProfile 1 ((2 : ℝ) • horizVec1 0) ∧
      simpleCellProfile 1 (Real.pi / 4) 2 0 = 3 * (2 * Real.pi)⁻¹ ∧
      pinwheelOrientation 4 (fun _ ↦ 1) 0 = 0 ∧
      (pinwheelWave 4 (fun _ ↦ 1) 0).re = 4 ∧
      ∃ I : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ ∞ I ∧ HasCompactSupport I ∧ LocallyIntegrable I volume ∧ I 0 = 1 ∧
        conv2D (mexicanHatProfile 1) I = planarLaplacian (smoothedStimulus 1 I) ∧
        conv2D (fun x ↦ -simpleCellProfile 1 (Real.pi / 4) 2 x) I =
          (fun x ↦ -(dirDeriv1 (Real.pi / 4))^[4] (smoothedStimulus 1 I) x) ∧
        I 0 = -∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 3,
          planarFundamentalKernel 0 y * planarLaplacian I y := by
  have hmh0 : mexicanHatProfile 1 0 = -(Real.pi)⁻¹ := by
    rw [mexicanHatProfile_eq one_pos 0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      mul_one, one_pow, neg_zero, zero_div, Real.exp_zero]
    field_simp
  have hmh2 : 0 < mexicanHatProfile 1 ((2 : ℝ) • horizVec1 0) := by
    rw [mexicanHatProfile_eq one_pos, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_horizVec1, mul_one]
    have : (0 : ℝ) < (2 ^ 2 - 2 * 1) / (2 * Real.pi * 1 ^ 3) := by positivity
    positivity
  have hsc : simpleCellProfile 1 (Real.pi / 4) 2 0 = 3 * (2 * Real.pi)⁻¹ := by
    set w := horizVec1 (Real.pi / 4)
    have hray := iterate_deriv_comp_smul (contDiff_gaussian2D 1) w 4 0
    rw [zero_smul] at hray
    rw [simpleCellProfile_def, dirDeriv1_def, show 2 * 2 = 4 by rfl, ← hray]
    have hfn : (fun s : ℝ ↦ gaussian2D 1 (s • w)) =
        fun s : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-(s ^ 2 / 2)) := by
      ext s; rw [gaussian2D_def, norm_smul, Real.norm_eq_abs, norm_horizVec1, mul_one, mul_pow,
        sq_abs]; ring_nf
    let g₀ : ℝ → ℝ := fun s ↦ (2 * Real.pi)⁻¹ * Real.exp (-(s ^ 2 / 2))
    let g₁ : ℝ → ℝ := fun s ↦ -s * g₀ s
    let g₂ : ℝ → ℝ := fun s ↦ (s ^ 2 - 1) * g₀ s
    let g₃ : ℝ → ℝ := fun s ↦ (3 * s - s ^ 3) * g₀ s
    let g₄ : ℝ → ℝ := fun s ↦ (s ^ 4 - 6 * s ^ 2 + 3) * g₀ s
    have hd₀ : ∀ s, HasDerivAt g₀ (g₁ s) s := fun s ↦ by
      have hq : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-s) s :=
        (((hasDerivAt_pow 2 s).div_const 2).neg).congr_deriv (by ring)
      exact ((hq.exp).const_mul (2 * Real.pi)⁻¹).congr_deriv (by dsimp only [g₁, g₀]; ring)
    have hd₁ : ∀ s, HasDerivAt g₁ (g₂ s) s := fun s ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := (hasDerivAt_id s).neg
      exact (hp.mul (hd₀ s)).congr_deriv (by dsimp only [g₂, g₁, g₀]; ring)
    have hd₂ : ∀ s, HasDerivAt g₂ (g₃ s) s := fun s ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 1) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).sub_const 1
      exact (hp.mul (hd₀ s)).congr_deriv (by dsimp only [g₃, g₂, g₁, g₀]; ring)
    have hd₃ : ∀ s, HasDerivAt g₃ (g₄ s) s := fun s ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ 3 * r - r ^ 3) (3 - 3 * s ^ 2) s := by
        refine (((hasDerivAt_id s).const_mul 3).sub (hasDerivAt_pow 3 s)).congr_deriv ?_; ring
      exact (hp.mul (hd₀ s)).congr_deriv (by dsimp only [g₄, g₃, g₁, g₀]; ring)
    have e₁ : deriv g₀ = g₁ := funext fun s ↦ (hd₀ s).deriv
    have e₂ : deriv g₁ = g₂ := funext fun s ↦ (hd₁ s).deriv
    have e₃ : deriv g₂ = g₃ := funext fun s ↦ (hd₂ s).deriv
    have e₄ : deriv g₃ = g₄ := funext fun s ↦ (hd₃ s).deriv
    rw [hfn]; change deriv^[4] g₀ 0 = 3 * (2 * Real.pi)⁻¹
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e₁, e₂, e₃, e₄, g₄, g₀]
    norm_num
  have hpw_val : pinwheelWave 4 (fun _ ↦ 1) 0 = 4 := by rw [pinwheelWave_def]; simp
  have hpo : pinwheelOrientation 4 (fun _ ↦ 1) 0 = 0 := by
    rw [pinwheelOrientation_def, hpw_val]; exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hpre : (pinwheelWave 4 (fun _ ↦ 1) 0).re = 4 := by rw [hpw_val]; norm_num
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb_supp : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ ball 0 3 := by
    rw [b.tsupport_eq]; exact closedBall_subset_ball (by norm_num)
  let φ_ball : 𝓓((⟨ball 0 3, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, hb_supp⟩
  have hgreen := (isGreenKernelFor_planarLaplacian_planarFundamentalKernel
    (Q := ball (0 : EuclideanSpace ℝ (Fin 2)) 3) isOpen_ball).2 b ⟨φ_ball, rfl⟩ 0
    (mem_ball_self (by positivity))
  have hb_loc : LocallyIntegrable (b : EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
    b.continuous.locallyIntegrable
  have hb_sc : conv2D (fun x ↦ -simpleCellProfile 1 (Real.pi / 4) 2 x) b =
      fun x ↦ -(dirDeriv1 (Real.pi / 4))^[4] (smoothedStimulus 1 b) x := by
    simpa using conv2D_simpleCellProfile 1 (Real.pi / 4) 2 hb_loc b.hasCompactSupport
  exact ⟨hmh0, by rw [hmh0]; exact neg_lt_zero.mpr (inv_pos.mpr Real.pi_pos), hmh2, hsc, hpo, hpre,
    b, b.contDiff, b.hasCompactSupport, hb_loc,
    b.one_of_mem_closedBall (mem_closedBall_self zero_le_one),
    conv2D_mexicanHatProfile 1 hb_loc b.hasCompactSupport, hb_sc, hgreen.2⟩

end Papers.arxiv_2206_06895

end
