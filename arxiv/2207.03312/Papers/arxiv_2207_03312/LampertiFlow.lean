module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2207_03312.DiffCoeff

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lamperti Transform Regularity and Canonical Path-Space Flow

This module establishes the Lamperti transform and reduced-drift regularity estimates together with
the deterministic path-space flow and canonical diffusion law on `C(unitInterval, ℝ)` under
`Papers.«arxiv-2207.03312».IsBoundedC2Coeff`:

1. **Lamperti transform, inverse, and reduced drift regularity**:
   - Global `δ⁻¹`-Lipschitz bounds on `lampertiTransform σ x₀` and `lampertiInv σ x₀`, $C^2$
     derivative formulas for `lampertiInv σ x₀`, and the explicit zero-drift reduced drift formula
     `lampertiReducedDrift 0 σ x₀ y = -(1 / 2) * deriv σ (lampertiInv σ x₀ y)` with uniform bound
     `≤ L / 2` and global `L / (2 * δ)`-Lipschitz regularity.
2. **Path-space flow and canonical diffusion law**:
   - `Papers.«arxiv-2207.03312».unitPathExtend`, `Papers.«arxiv-2207.03312».lampertiPathFlow`
     (globally Lipschitz and continuous on `ℝ × C(unitInterval, ℝ)`), and
     `Papers.«arxiv-2207.03312».canonicalDiffLaw` (with
     `canonicalDiffLaw_const_one_zero = stdWienerMeasure`).

## Main declarations

* `Papers.«arxiv-2207.03312».lampertiInv_lampertiTransform`,
  `Papers.«arxiv-2207.03312».lampertiTransform_lampertiInv`,
  `Papers.«arxiv-2207.03312».contDiff_lampertiInv_of_isBoundedC2Coeff`,
  `Papers.«arxiv-2207.03312».hasDerivAt_lampertiInv_of_isBoundedC2Coeff`,
  `Papers.«arxiv-2207.03312».deriv_lampertiInv_of_isBoundedC2Coeff`,
  `Papers.«arxiv-2207.03312».deriv_deriv_lampertiInv_of_isBoundedC2Coeff`.
* `Papers.«arxiv-2207.03312».lampertiReducedDrift_zero_apply`,
  `Papers.«arxiv-2207.03312».hasDerivAt_lampertiReducedDrift_zero`,
  `Papers.«arxiv-2207.03312».deriv_lampertiReducedDrift_zero`,
  `Papers.«arxiv-2207.03312».abs_lampertiReducedDrift_zero_le`,
  `Papers.«arxiv-2207.03312».abs_deriv_lampertiReducedDrift_zero_le`,
  `Papers.«arxiv-2207.03312».lipschitzWith_lampertiReducedDrift_zero`.
* `Papers.«arxiv-2207.03312».unitPathExtend`, `Papers.«arxiv-2207.03312».lampertiPathFlow`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_const_one_zero`,
  `Papers.«arxiv-2207.03312».canonicalDiffLaw_map_coordProc_zero`,
  `Papers.«arxiv-2207.03312».ae_coordProc_zero_canonicalDiffLaw`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Section 1 canonical Wiener law and initial state (ll. 88–104):
    `lampertiPathFlow`, `canonicalDiffLaw`, `canonicalDiffLaw_const_one_zero`,
    `canonicalDiffLaw_map_coordProc_zero`.
  * Section 2 Lamperti reduction (`g`, `b`, l. 191): `lampertiInv_lampertiTransform`,
    `lampertiTransform_lampertiInv`, `lampertiReducedDrift_zero_apply`,
    `lipschitzWith_lampertiReducedDrift_zero`.
-/

public section

namespace Papers.arxiv_2207_03312

open ProbabilityTheory Filter MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Lamperti transform, inverse, and reduced drift regularity -/

section LampertiRegularity

/-- Anchor-shifted Lamperti transform for constant volatility `1`: `u ↦ u - x₀`. -/
@[scoped simp]
theorem lampertiTransform_const_one (x₀ x : ℝ) :
    lampertiTransform (fun _ ↦ 1) x₀ x = x - x₀ := by
  simp [lampertiTransform_const]

/-- `lampertiInv (fun _ ↦ 1) x₀ y = x₀ + y`. -/
@[scoped simp]
theorem lampertiInv_const_one (x₀ y : ℝ) :
    lampertiInv (fun _ ↦ 1) x₀ y = x₀ + y := by
  rw [lampertiInv_def]
  exact congrFun (Function.invFun_eq_of_injective_of_rightInverse
    (f := lampertiTransform (fun _ ↦ 1) x₀)
    (fun a b hab ↦ by simp only [lampertiTransform_const_one] at hab; linarith)
    (fun u ↦ by simp)) y

/-- Left-inverse cancellation `lampertiInv σ x₀ (lampertiTransform σ x₀ x) = x` for
differentiable positive `σ`. -/
theorem lampertiInv_lampertiTransform {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (hσ_pos : ∀ u : ℝ, 0 < σ u) (x₀ x : ℝ) :
    lampertiInv σ x₀ (lampertiTransform σ x₀ x) = x :=
  Function.leftInverse_invFun (strictMono_lampertiTransform hσ hσ_pos x₀).injective x

/-- Under `IsBoundedC2Coeff δ L σ`, `lampertiTransform σ x₀` is `δ⁻¹`-Lipschitz. -/
theorem lipschitzWith_lampertiTransform {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x₀ : ℝ) :
    LipschitzWith (NNReal.mk δ⁻¹ (inv_pos.mpr hσ.delta_pos).le) (lampertiTransform σ x₀) := by
  have hΛ : ContDiff ℝ 2 (lampertiTransform σ x₀) :=
    contDiff_lampertiTransform hσ.contDiff_one hσ.pos x₀
  refine lipschitzWith_of_nnNorm_deriv_le (hΛ.differentiable (by decide)) fun x ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs,
    deriv_lampertiTransform hσ.contDiff_one hσ.pos x₀ x,
    one_div, abs_of_pos (inv_pos.mpr (hσ.pos x))]
  exact inv_anti₀ hσ.delta_pos (hσ.delta_lt x).le

/-- Under `IsBoundedC2Coeff δ L σ`, `lampertiInv σ x₀` coincides with the inverse of
`lampertiOrderIsoOfBounded`. -/
theorem lampertiInv_eq_orderIso_symm_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ : ℝ) :
    lampertiInv σ x₀ =
      (lampertiOrderIsoOfBounded hσ.contDiff_one hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀).symm :=
  lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ.contDiff_one hσ.pos
    (fun u ↦ (hσ.lt_delta_inv u).le) x₀

/-- Right-inverse cancellation `lampertiTransform σ x₀ (lampertiInv σ x₀ y) = y` under
`IsBoundedC2Coeff δ L σ`. -/
theorem lampertiTransform_lampertiInv {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x₀ y : ℝ) :
    lampertiTransform σ x₀ (lampertiInv σ x₀ y) = y := by
  rw [lampertiInv_eq_orderIso_symm_of_isBoundedC2Coeff hσ x₀]
  exact self_lampertiOrderIsoOfBounded_symm_apply hσ.contDiff_one hσ.pos
    (fun u ↦ (hσ.lt_delta_inv u).le) x₀ y

/-- Global $C^2(\mathbb{R})$ regularity of `lampertiInv σ x₀` under `IsBoundedC2Coeff δ L σ`. -/
theorem contDiff_lampertiInv_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ : ℝ) :
    ContDiff ℝ 2 (lampertiInv σ x₀) :=
  contDiff_lampertiInv hσ.contDiff_one hσ.pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀)

/-- Pointwise derivative `HasDerivAt` of `lampertiInv σ x₀` under `IsBoundedC2Coeff δ L σ`:
$\Psi'(y) = \sigma(\Psi(y))$. -/
theorem hasDerivAt_lampertiInv_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    HasDerivAt (lampertiInv σ x₀) (σ (lampertiInv σ x₀ y)) y := by
  have h := hasDerivAt_lampertiOrderIso_symm hσ.contDiff_one hσ.pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀) y
  rwa [← lampertiInv_eq_lampertiOrderIso_symm] at h

/-- First derivative formula for `lampertiInv σ x₀` under `IsBoundedC2Coeff δ L σ`. -/
theorem deriv_lampertiInv_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    deriv (lampertiInv σ x₀) y = σ (lampertiInv σ x₀ y) :=
  (hasDerivAt_lampertiInv_of_isBoundedC2Coeff hσ x₀ y).deriv

/-- Second derivative formula for `lampertiInv σ x₀` under `IsBoundedC2Coeff δ L σ`. -/
theorem deriv_deriv_lampertiInv_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    deriv (deriv (lampertiInv σ x₀)) y =
      σ (lampertiInv σ x₀ y) * deriv σ (lampertiInv σ x₀ y) :=
  deriv_deriv_lampertiInv hσ.contDiff_one hσ.pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ.pos (fun u ↦ (hσ.lt_delta_inv u).le) x₀) y

/-- Under `IsBoundedC2Coeff δ L σ`, `lampertiInv σ x₀` is `δ⁻¹`-Lipschitz. -/
theorem lipschitzWith_lampertiInv_of_isBoundedC2Coeff {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ : ℝ) :
    LipschitzWith (NNReal.mk δ⁻¹ (inv_pos.mpr hσ.delta_pos).le) (lampertiInv σ x₀) := by
  have hΨ : ContDiff ℝ 2 (lampertiInv σ x₀) := contDiff_lampertiInv_of_isBoundedC2Coeff hσ x₀
  refine lipschitzWith_of_nnNorm_deriv_le (hΨ.differentiable (by decide)) fun y ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs,
    deriv_lampertiInv_of_isBoundedC2Coeff hσ x₀ y,
    abs_of_pos (hσ.pos (lampertiInv σ x₀ y))]
  exact (hσ.lt_delta_inv _).le

/-- Simplified formula for the zero-drift Lamperti reduced drift:
`lampertiReducedDrift 0 σ x₀ y = -(1 / 2) * deriv σ (lampertiInv σ x₀ y)`. -/
theorem lampertiReducedDrift_zero_apply (σ : ℝ → ℝ) (x₀ y : ℝ) :
    lampertiReducedDrift 0 σ x₀ y = -(1 / 2 : ℝ) * deriv σ (lampertiInv σ x₀ y) := by
  rw [lampertiReducedDrift_apply]
  simp only [Pi.zero_apply, zero_div, zero_sub]
  ring

/-- For constant volatility `1` and zero drift, the Lamperti reduced drift vanishes identically. -/
@[scoped simp]
theorem lampertiReducedDrift_zero_const_one (x₀ : ℝ) :
    lampertiReducedDrift 0 (fun _ ↦ 1) x₀ = 0 := by
  ext y
  simp

/-- Pointwise derivative `HasDerivAt` of `lampertiReducedDrift 0 σ x₀` under `IsBoundedC2Coeff`:
$\tilde{b}'(y) = -\frac{1}{2} \sigma''(\Psi(y)) \sigma(\Psi(y))$. -/
theorem hasDerivAt_lampertiReducedDrift_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    HasDerivAt (lampertiReducedDrift 0 σ x₀)
      (-(1 / 2 : ℝ) * (deriv (deriv σ) (lampertiInv σ x₀ y) * σ (lampertiInv σ x₀ y))) y := by
  have hbfun : lampertiReducedDrift 0 σ x₀ =
      fun z ↦ -(1 / 2 : ℝ) * deriv σ (lampertiInv σ x₀ z) :=
    funext (lampertiReducedDrift_zero_apply σ x₀)
  rw [hbfun]
  have hdσ' : HasDerivAt (deriv σ) (deriv (deriv σ) (lampertiInv σ x₀ y))
      (lampertiInv σ x₀ y) :=
    ((hσ.contDiff_two.deriv' (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hdΨ := hasDerivAt_lampertiInv_of_isBoundedC2Coeff hσ x₀ y
  exact (hdσ'.comp y hdΨ).const_mul (-(1 / 2 : ℝ))

/-- Derivative formula for `lampertiReducedDrift 0 σ x₀` under `IsBoundedC2Coeff`. -/
theorem deriv_lampertiReducedDrift_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    deriv (lampertiReducedDrift 0 σ x₀) y =
      -(1 / 2 : ℝ) * (deriv (deriv σ) (lampertiInv σ x₀ y) * σ (lampertiInv σ x₀ y)) :=
  (hasDerivAt_lampertiReducedDrift_zero hσ x₀ y).deriv

/-- Uniform bound `|lampertiReducedDrift 0 σ x₀ y| ≤ L / 2` under `IsBoundedC2Coeff`. -/
theorem abs_lampertiReducedDrift_zero_le {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    |lampertiReducedDrift 0 σ x₀ y| ≤ L / 2 := by
  rw [lampertiReducedDrift_zero_apply, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [(hσ.abs_deriv_lt (lampertiInv σ x₀ y)).le]

/-- Uniform derivative bound `|deriv (lampertiReducedDrift 0 σ x₀) y| ≤ L / (2 * δ)` under
`IsBoundedC2Coeff`. -/
theorem abs_deriv_lampertiReducedDrift_zero_le {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ y : ℝ) :
    |deriv (lampertiReducedDrift 0 σ x₀) y| ≤ L / (2 * δ) := by
  rw [deriv_lampertiReducedDrift_zero hσ x₀ y, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
    abs_of_pos (hσ.pos (lampertiInv σ x₀ y))]
  have h1 : |deriv (deriv σ) (lampertiInv σ x₀ y)| ≤ L := (hσ.abs_deriv_deriv_lt _).le
  have h2 : σ (lampertiInv σ x₀ y) ≤ δ⁻¹ := (hσ.lt_delta_inv _).le
  have hmul := mul_le_mul h1 h2 (hσ.pos _).le hσ.L_pos.le
  calc (1 / 2 : ℝ) * (|deriv (deriv σ) (lampertiInv σ x₀ y)| * σ (lampertiInv σ x₀ y))
      ≤ (1 / 2 : ℝ) * (L * δ⁻¹) := by nlinarith [hmul]
    _ = L / (2 * δ) := by ring

/-- Global `LipschitzWith` regularity of `lampertiReducedDrift 0 σ x₀` with constant `L / (2 * δ)`
under `IsBoundedC2Coeff δ L σ`. -/
theorem lipschitzWith_lampertiReducedDrift_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x₀ : ℝ) :
    LipschitzWith
      (NNReal.mk (L / (2 * δ)) (div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le))
      (lampertiReducedDrift 0 σ x₀) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun y ↦ (hasDerivAt_lampertiReducedDrift_zero hσ x₀ y).differentiableAt) fun y ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
  exact abs_deriv_lampertiReducedDrift_zero_le hσ x₀ y

end LampertiRegularity

/-! ### 2. Path-space flow and canonical diffusion law -/

section PathFlow

/-- Canonical continuous extension of a path `γ : C(unitInterval, ℝ)` to `[0, ∞)` obtained by
clamping time at `1`. -/
def unitPathExtend (γ : C(unitInterval, ℝ)) (t : ℝ≥0) : ℝ :=
  γ ⟨min (t : ℝ) 1, ⟨le_min t.coe_nonneg zero_le_one, min_le_right _ _⟩⟩

/-- Definitional expansion of `unitPathExtend`. -/
theorem unitPathExtend_def (γ : C(unitInterval, ℝ)) :
    unitPathExtend γ = fun t : ℝ≥0 ↦
      γ ⟨min (t : ℝ) 1, ⟨le_min t.coe_nonneg zero_le_one, min_le_right _ _⟩⟩ := by
  rfl

/-- Pointwise evaluation of `unitPathExtend`. -/
@[simp, grind =]
theorem unitPathExtend_apply (γ : C(unitInterval, ℝ)) (t : ℝ≥0) :
    unitPathExtend γ t =
      γ ⟨min (t : ℝ) 1, ⟨le_min t.coe_nonneg zero_le_one, min_le_right _ _⟩⟩ := by
  rfl

/-- At `t = 0`, `unitPathExtend γ 0 = γ 0`. -/
theorem unitPathExtend_zero (γ : C(unitInterval, ℝ)) : unitPathExtend γ 0 = γ 0 := by
  rw [unitPathExtend_apply]
  congr 1
  ext
  simp

/-- On `unitInterval`, `unitPathExtend γ (unitInterval.toNNReal t) = γ t`. -/
theorem unitPathExtend_of_unitInterval (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    unitPathExtend γ (unitInterval.toNNReal t) = γ t := by
  rw [unitPathExtend_apply]
  congr 1
  ext
  exact min_eq_left (unitInterval.le_one t)

/-- For `t ≤ 1`, `unitPathExtend γ t = γ ⟨t.1, ⟨t.2, ht⟩⟩`. -/
theorem unitPathExtend_of_le_one (γ : C(unitInterval, ℝ)) {t : ℝ≥0} (ht : t ≤ 1) :
    unitPathExtend γ t = γ ⟨t.1, ⟨t.2, ht⟩⟩ := by
  have hcoe : unitInterval.toNNReal (⟨(t : ℝ), ⟨t.coe_nonneg, ht⟩⟩ : unitInterval) = t := by
    ext
    rfl
  conv_lhs => rw [← hcoe]
  exact unitPathExtend_of_unitInterval γ ⟨(t : ℝ), ⟨t.coe_nonneg, ht⟩⟩

/-- Every extended path `unitPathExtend γ : ℝ≥0 → ℝ` is continuous on `ℝ≥0`. -/
@[fun_prop]
theorem continuous_unitPathExtend (γ : C(unitInterval, ℝ)) : Continuous (unitPathExtend γ) := by
  rw [unitPathExtend_def]
  exact γ.continuous.comp (Continuous.subtype_mk (NNReal.continuous_coe.min continuous_const) _)

/-- Uniform sup-norm bound on driver increment discrepancy for `unitPathExtend`. -/
theorem abs_sub_unitPathExtend_le (γ₁ γ₂ : C(unitInterval, ℝ)) (s : ℝ≥0) :
    |(unitPathExtend γ₁ s - unitPathExtend γ₁ 0) - (unitPathExtend γ₂ s - unitPathExtend γ₂ 0)| ≤
      2 * dist γ₁ γ₂ := by
  let ts : unitInterval := ⟨min (s : ℝ) 1, ⟨le_min s.coe_nonneg zero_le_one, min_le_right _ _⟩⟩
  have h1 : |unitPathExtend γ₁ s - unitPathExtend γ₂ s| ≤ dist γ₁ γ₂ := by
    simpa only [unitPathExtend_apply, Real.dist_eq] using
      (ContinuousMap.dist_apply_le_dist ts : dist (γ₁ ts) (γ₂ ts) ≤ dist γ₁ γ₂)
  have h0 : |unitPathExtend γ₁ 0 - unitPathExtend γ₂ 0| ≤ dist γ₁ γ₂ := by
    simpa only [unitPathExtend_zero, Real.dist_eq] using
      (ContinuousMap.dist_apply_le_dist 0 : dist (γ₁ 0) (γ₂ 0) ≤ dist γ₁ γ₂)
  calc |(unitPathExtend γ₁ s - unitPathExtend γ₁ 0) - (unitPathExtend γ₂ s - unitPathExtend γ₂ 0)|
      = |(unitPathExtend γ₁ s - unitPathExtend γ₂ s) -
          (unitPathExtend γ₁ 0 - unitPathExtend γ₂ 0)| := by ring_nf
    _ ≤ |unitPathExtend γ₁ s - unitPathExtend γ₂ s| +
          |unitPathExtend γ₁ 0 - unitPathExtend γ₂ 0| := abs_sub _ _
    _ ≤ dist γ₁ γ₂ + dist γ₁ γ₂ := add_le_add h1 h0
    _ = 2 * dist γ₁ γ₂ := by ring

/-- Canonical path-space solution map `lampertiPathFlow σ x γ ∈ C(unitInterval, ℝ)` mapping a
starting point `x` and a driving Brownian path `γ` to `t ↦ Ψ(Y_t)` on `[0, 1]`, defaulting to
the constant path `x` outside the regular domain. -/
noncomputable def lampertiPathFlow (σ : ℝ → ℝ) (x : ℝ) (γ : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) := by
  classical
  let raw : unitInterval → ℝ := fun t ↦
    lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
      (lampertiTransform σ 0 x) (unitPathExtend γ) (unitInterval.toNNReal t))
  exact if h : Continuous raw then ⟨raw, h⟩ else ContinuousMap.const unitInterval x

/-- Definitional expansion of `lampertiPathFlow`. -/
theorem lampertiPathFlow_def (σ : ℝ → ℝ) (x : ℝ) (γ : C(unitInterval, ℝ)) :
    lampertiPathFlow σ x γ = by
      classical
      let raw : unitInterval → ℝ := fun t ↦
        lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
          (lampertiTransform σ 0 x) (unitPathExtend γ) (unitInterval.toNNReal t))
      exact if h : Continuous raw then ⟨raw, h⟩ else ContinuousMap.const unitInterval x := by
  rfl

private lemma continuous_lampertiPathFlow_raw {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (γ : C(unitInterval, ℝ)) :
    Continuous (fun t : unitInterval ↦
      lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
        (lampertiTransform σ 0 x) (unitPathExtend γ) (unitInterval.toNNReal t))) := by
  have hY :=
    (lipschitzWith_lampertiReducedDrift_zero hσ 0)
      |>.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
        (lampertiTransform σ 0 x) (continuous_unitPathExtend γ)
  have hΨ : Continuous (lampertiInv σ 0) :=
    (contDiff_lampertiInv_of_isBoundedC2Coeff hσ 0).continuous
  exact hΨ.comp (hY.continuous.comp unitInterval.toNNReal_continuous)

/-- Under `IsBoundedC2Coeff δ L σ`, `lampertiPathFlow σ x γ t` evaluates directly to
`lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0) (lampertiTransform σ 0 x)
(unitPathExtend γ) (unitInterval.toNNReal t))`. -/
theorem lampertiPathFlow_apply {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    lampertiPathFlow σ x γ t =
      lampertiInv σ 0 (pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0)
        (lampertiTransform σ 0 x) (unitPathExtend γ) (unitInterval.toNNReal t)) := by
  classical
  rw [lampertiPathFlow_def, dite_eq_left (continuous_lampertiPathFlow_raw hσ x γ)]
  rfl

/-- At `t = 0`, `lampertiPathFlow σ x γ 0 = x` whenever `IsBoundedC2Coeff δ L σ`. -/
theorem lampertiPathFlow_apply_zero {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) (γ : C(unitInterval, ℝ)) :
    lampertiPathFlow σ x γ 0 = x := by
  rw [lampertiPathFlow_apply hσ, unitInterval.toNNReal_zero,
    pathwiseAdditiveSDESolution_apply_zero, lampertiInv_lampertiTransform hσ.contDiff_one hσ.pos]

/-- Explicit closed form of `lampertiPathFlow` for constant volatility `σ ≡ 1` when `γ 0 = 0`:
`lampertiPathFlow (fun _ ↦ 1) x γ = ContinuousMap.const unitInterval x + γ`. -/
theorem lampertiPathFlow_const_one (x : ℝ) {γ : C(unitInterval, ℝ)} (hγ0 : γ 0 = 0) :
    lampertiPathFlow (fun _ ↦ 1) x γ = ContinuousMap.const unitInterval x + γ := by
  have hσ := isBoundedC2Coeff_const_one
  have hsol : SolvesPathwiseAdditiveSDE (lampertiReducedDrift 0 (fun _ ↦ 1) 0)
      (lampertiTransform (fun _ ↦ 1) 0 x) (unitPathExtend γ)
      (fun t ↦ x + (unitPathExtend γ t - unitPathExtend γ 0)) := by
    rw [lampertiReducedDrift_zero_const_one, lampertiTransform_const_one, sub_zero,
      solvesPathwiseAdditiveSDE_zero_drift (continuous_unitPathExtend γ)]
    intro t
    rfl
  have hY := (eq_pathwiseAdditiveSDESolution_of_solvesPathwiseAdditiveSDE (K := 0) le_rfl
    (fun y₁ y₂ ↦ by simp) (continuous_unitPathExtend γ) hsol).symm
  ext t
  rw [lampertiPathFlow_apply hσ, hY, lampertiInv_const_one, zero_add]
  dsimp only
  rw [unitPathExtend_of_unitInterval, unitPathExtend_zero, hγ0, sub_zero]
  rfl

/-- Quantitative sup-norm stability of `lampertiPathFlow σ x γ` with respect to initial state `x`
and driving path `γ` under `IsBoundedC2Coeff δ L σ`. -/
theorem dist_lampertiPathFlow_le {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x₁ x₂ : ℝ) (γ₁ γ₂ : C(unitInterval, ℝ)) :
    dist (lampertiPathFlow σ x₁ γ₁) (lampertiPathFlow σ x₂ γ₂) ≤
      δ⁻¹ * Real.exp (L / (2 * δ)) * (δ⁻¹ * |x₁ - x₂| + 2 * dist γ₁ γ₂) := by
  have hδpos : 0 ≤ δ⁻¹ := (inv_pos.mpr hσ.delta_pos).le
  have hK : 0 ≤ L / (2 * δ) := div_nonneg hσ.L_pos.le (mul_pos two_pos hσ.delta_pos).le
  have hlip_b := lipschitzWith_lampertiReducedDrift_zero hσ 0
  have hb : ∀ y₁ y₂, |lampertiReducedDrift 0 σ 0 y₁ - lampertiReducedDrift 0 σ 0 y₂| ≤
      (L / (2 * δ)) * |y₁ - y₂| := fun y₁ y₂ ↦ by
    have h := hlip_b.dist_le_mul y₁ y₂
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hΛ : |lampertiTransform σ 0 x₁ - lampertiTransform σ 0 x₂| ≤ δ⁻¹ * |x₁ - x₂| := by
    have h := (lipschitzWith_lampertiTransform hσ 0).dist_le_mul x₁ x₂
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hΨ : ∀ a b, |lampertiInv σ 0 a - lampertiInv σ 0 b| ≤ δ⁻¹ * |a - b| := fun a b ↦ by
    have h := (lipschitzWith_lampertiInv_of_isBoundedC2Coeff hσ 0).dist_le_mul a b
    simpa only [Real.dist_eq, NNReal.coe_mk] using h
  have hsol₁ := hlip_b.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (lampertiTransform σ 0 x₁) (continuous_unitPathExtend γ₁)
  have hsol₂ := hlip_b.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (lampertiTransform σ 0 x₂) (continuous_unitPathExtend γ₂)
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  have ht' : unitInterval.toNNReal t ≤ 1 := NNReal.coe_le_coe.mp (unitInterval.le_one t)
  have hgron := abs_sub_le_of_solvesPathwiseAdditiveSDE_of_bound hK hb hsol₁ hsol₂
    (T := 1) (Δ := 2 * dist γ₁ γ₂) (fun s _ ↦ abs_sub_unitPathExtend_le γ₁ γ₂ s) ht'
  have hexp_le : Real.exp ((L / (2 * δ)) * (unitInterval.toNNReal t : ℝ)) ≤
      Real.exp (L / (2 * δ)) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (unitInterval.le_one t))
  have hmid :
      Real.exp ((L / (2 * δ)) * (unitInterval.toNNReal t : ℝ)) *
          (|lampertiTransform σ 0 x₁ - lampertiTransform σ 0 x₂| + 2 * dist γ₁ γ₂) ≤
        Real.exp (L / (2 * δ)) * (δ⁻¹ * |x₁ - x₂| + 2 * dist γ₁ γ₂) :=
    mul_le_mul hexp_le (add_le_add hΛ le_rfl) (by positivity) (Real.exp_nonneg _)
  rw [Real.dist_eq, lampertiPathFlow_apply hσ, lampertiPathFlow_apply hσ]
  refine (hΨ _ _).trans ?_
  calc δ⁻¹ *
        |pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0) (lampertiTransform σ 0 x₁)
            (unitPathExtend γ₁) (unitInterval.toNNReal t) -
          pathwiseAdditiveSDESolution (lampertiReducedDrift 0 σ 0) (lampertiTransform σ 0 x₂)
            (unitPathExtend γ₂) (unitInterval.toNNReal t)|
      ≤ δ⁻¹ * (Real.exp (L / (2 * δ)) * (δ⁻¹ * |x₁ - x₂| + 2 * dist γ₁ γ₂)) :=
        mul_le_mul_of_nonneg_left (hgron.trans hmid) hδpos
    _ = δ⁻¹ * Real.exp (L / (2 * δ)) * (δ⁻¹ * |x₁ - x₂| + 2 * dist γ₁ γ₂) := by ring

/-- Joint global Lipschitz regularity of `(x, γ) ↦ lampertiPathFlow σ x γ` on
`ℝ × C(unitInterval, ℝ)` under `IsBoundedC2Coeff δ L σ`. -/
theorem lipschitzWith_lampertiPathFlow_prod {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) :
    LipschitzWith
      (NNReal.mk (δ⁻¹ * Real.exp (L / (2 * δ)) * (δ⁻¹ + 2))
        (by have hδ : 0 ≤ δ⁻¹ := (inv_pos.mpr hσ.delta_pos).le; positivity))
      (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_mk]
  have hδ : 0 ≤ δ⁻¹ := (inv_pos.mpr hσ.delta_pos).le
  have hexp : 0 ≤ δ⁻¹ * Real.exp (L / (2 * δ)) := by positivity
  have hx : |p.1 - q.1| ≤ dist p q :=
    (Real.dist_eq p.1 q.1).symm ▸ le_max_left (dist p.1 q.1) (dist p.2 q.2)
  have hγ : dist p.2 q.2 ≤ dist p q := le_max_right (dist p.1 q.1) (dist p.2 q.2)
  have hsum : δ⁻¹ * |p.1 - q.1| + 2 * dist p.2 q.2 ≤ (δ⁻¹ + 2) * dist p q := by
    have h1 : δ⁻¹ * |p.1 - q.1| ≤ δ⁻¹ * dist p q := mul_le_mul_of_nonneg_left hx hδ
    linarith
  calc dist (lampertiPathFlow σ p.1 p.2) (lampertiPathFlow σ q.1 q.2)
      ≤ δ⁻¹ * Real.exp (L / (2 * δ)) * (δ⁻¹ * |p.1 - q.1| + 2 * dist p.2 q.2) :=
        dist_lampertiPathFlow_le hσ p.1 q.1 p.2 q.2
    _ ≤ δ⁻¹ * Real.exp (L / (2 * δ)) * ((δ⁻¹ + 2) * dist p q) :=
        mul_le_mul_of_nonneg_left hsum hexp
    _ = δ⁻¹ * Real.exp (L / (2 * δ)) * (δ⁻¹ + 2) * dist p q := by ring

/-- Joint continuity of `(x, γ) ↦ lampertiPathFlow σ x γ` on `ℝ × C(unitInterval, ℝ)` under
`IsBoundedC2Coeff δ L σ`. -/
theorem continuous_lampertiPathFlow_prod {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) :
    Continuous (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2) :=
  (lipschitzWith_lampertiPathFlow_prod hσ).continuous

/-- Fixed-start global Lipschitz regularity of `γ ↦ lampertiPathFlow σ x γ` under
`IsBoundedC2Coeff δ L σ`. -/
theorem lipschitzWith_lampertiPathFlow {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (x : ℝ) :
    LipschitzWith
      (NNReal.mk (δ⁻¹ * Real.exp (L / (2 * δ)) * 2)
        (by have hδ : 0 ≤ δ⁻¹ := (inv_pos.mpr hσ.delta_pos).le; positivity))
      (lampertiPathFlow σ x) := by
  refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
  rw [NNReal.coe_mk]
  have hle := dist_lampertiPathFlow_le hσ x x γ₁ γ₂
  rw [sub_self, abs_zero, mul_zero, zero_add] at hle
  exact hle.trans_eq (by ring)

/-- Continuity of `γ ↦ lampertiPathFlow σ x γ` for fixed `x : ℝ` under `IsBoundedC2Coeff`. -/
@[fun_prop]
theorem continuous_lampertiPathFlow {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    Continuous (lampertiPathFlow σ x) :=
  (lipschitzWith_lampertiPathFlow hσ x).continuous

/-- Under `IsBoundedC2Coeff δ L σ`, `(p : ℝ × C(unitInterval, ℝ)) ↦ lampertiPathFlow σ p.1 p.2 t`
is Borel measurable. -/
theorem measurable_lampertiPathFlow_eval {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ)
    (t : unitInterval) :
    Measurable (fun p : ℝ × C(unitInterval, ℝ) ↦ lampertiPathFlow σ p.1 p.2 t) :=
  ((continuous_coordProc t).comp (continuous_lampertiPathFlow_prod hσ)).measurable

/-- Canonical law on `(C(unitInterval, ℝ), ℱ)` of the martingale diffusion
$dM_t = \sigma(M_t)\,\mathrm{d}B_t$ started at $x$: the pushforward of `stdWienerMeasure` under
`lampertiPathFlow σ x`. -/
noncomputable def canonicalDiffLaw (σ : ℝ → ℝ) (x : ℝ) : Measure C(unitInterval, ℝ) :=
  (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (lampertiPathFlow σ x)

/-- Definitional expansion of `canonicalDiffLaw`. -/
theorem canonicalDiffLaw_def (σ : ℝ → ℝ) (x : ℝ) :
    canonicalDiffLaw σ x =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (lampertiPathFlow σ x) := by
  rfl

/-- `canonicalDiffLaw σ x` is always a probability measure. -/
instance instIsProbabilityMeasureCanonicalDiffLaw (σ : ℝ → ℝ) (x : ℝ) :
    IsProbabilityMeasure (canonicalDiffLaw σ x) := by
  rw [canonicalDiffLaw_def]
  infer_instance

/-- `canonicalDiffLaw` for `σ ≡ 1` starting at `0` coincides with `stdWienerMeasure`. -/
@[simp]
theorem canonicalDiffLaw_const_one_zero :
    canonicalDiffLaw (fun _ ↦ 1) 0 = (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  rw [canonicalDiffLaw_def]
  have hae : lampertiPathFlow (fun _ ↦ 1) 0 =ᵐ[(stdWienerMeasure : Measure C(unitInterval, ℝ))]
      id := by
    filter_upwards [ae_eval_zero_wienerMeasure 1] with γ hγ0
    rw [lampertiPathFlow_const_one 0 hγ0, ContinuousMap.const_zero, zero_add]
    rfl
  rw [Measure.map_congr hae, Measure.map_id]

/-- Time-0 marginal of `canonicalDiffLaw σ x` is `Measure.dirac x` under `IsBoundedC2Coeff`. -/
theorem canonicalDiffLaw_map_coordProc_zero {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    (canonicalDiffLaw σ x).map (coordProc 0) = Measure.dirac x := by
  rw [canonicalDiffLaw_def, Measure.map_map (measurable_coordProc 0)
    (continuous_lampertiPathFlow hσ x).measurable]
  have hconst : (coordProc 0 ∘ lampertiPathFlow σ x) = fun _ ↦ x := by
    ext γ
    exact lampertiPathFlow_apply_zero hσ x γ
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- Under `canonicalDiffLaw σ x`, `coordProc 0 γ = x` almost surely. -/
theorem ae_coordProc_zero_canonicalDiffLaw {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    ∀ᵐ γ ∂(canonicalDiffLaw σ x), γ 0 = x := by
  change ∀ᵐ γ ∂(canonicalDiffLaw σ x), coordProc 0 γ = x
  rw [canonicalDiffLaw_def, ae_map_iff (continuous_lampertiPathFlow hσ x).measurable.aemeasurable
    (measurableSet_eq_fun (measurable_coordProc 0) measurable_const)]
  exact .of_forall fun γ ↦ lampertiPathFlow_apply_zero hσ x γ

end PathFlow

end

end Papers.arxiv_2207_03312

end
