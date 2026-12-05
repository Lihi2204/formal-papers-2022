module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Core RBF-FD Neumann Carriers, Radial Calculus, and Block Matrices

Foundational carriers, radial Fréchet calculus, and block interpolation matrices for Radial Basis
Function-generated Finite Difference (RBF-FD) collocation with Neumann boundary conditions on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- Radial basis kernels and directional calculus: `radialBasis`, `unitDir`, `normalDeriv`,
  `revNormalDeriv`, `gaussianRBF`, `multiquadricRBF`, `invMultiquadricRBF`, `invQuadraticRBF`,
  `monomialPHSRBF`, `tpsPHSRBF`, `hasDerivAt_zero_gaussianRBF`,
  `hasDerivAt_zero_multiquadricRBF`, `hasDerivAt_zero_invMultiquadricRBF`,
  `hasDerivAt_zero_invQuadraticRBF`, `hasDerivAt_zero_monomialPHSRBF`,
  `hasDerivAt_zero_tpsPHSRBF`, `hasFDerivAt_radialBasis_self`,
  `hasFDerivAt_radialBasis_of_ne`, `normalDeriv_radialBasis_self`,
  `normalDeriv_radialBasis_of_ne`, `contDiff_one_radialBasis`,
  `normalDeriv_radialBasis_eq_neg_revNormalDeriv`.
- RBF-FD Neumann interpolation blocks: `bareInterpolant`, `polyInterpolant`, `rbfInternalBlock`,
  `rbfInternalBoundaryBlock`, `rbfBoundaryInternalBlock`, `rbfBoundaryBlock`, `rbfBCMatrix`,
  `polyInternalBlock`, `polyBoundaryValBlock`, `polyBoundaryDerivBlock`, `polyBCMatrix`,
  `polyEvalTranspose`, `interpMatrix`, `rbfSchurComplement`, `internalCardinalMatrix`.

## Source correspondence

From `arXiv:2207.06725v1`:
- `sections/RBFFD.tex`: Table `\label{tab:RBFs}` (`gaussianRBF`, `multiquadricRBF`,
  `invMultiquadricRBF`, `invQuadraticRBF`, `monomialPHSRBF`, `tpsPHSRBF`),
  `\label{eq:bareboneRBF}` (`bareInterpolant`), `\label{eq:polyRBF}` (`polyInterpolant`),
  `\label{eq:normal_der_notation}` (`normalDeriv`), `\label{eq:interpSystem}` (`interpMatrix`),
  `\label{eq:phimat}` (`rbfBCMatrix`), `\label{eq:pmat}` (`polyBCMatrix`),
  `\label{eq:ptmat}` (`polyEvalTranspose`), `\label{eq:normal_phi}`
  (`normalDeriv_radialBasis_of_ne`), `\label{eq:PhiCondition}` (`hasFDerivAt_radialBasis_self`,
  `normalDeriv_radialBasis_self`, `contDiff_one_radialBasis`).
- `sections/Neumann.tex`: `\label{eq:OneBoundaryNode_psi_at_boundary}`
  (`internalCardinalMatrix`), `\label{eq:Schur_Multiple_node}` (`rbfSchurComplement`),
  `\label{eq:normal_der_notation_reversed}` (`revNormalDeriv`),
  `\label{eq:normal_phi_reversed}` (`normalDeriv_radialBasis_eq_neg_revNormalDeriv`).

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2207_06725

open Filter Topology Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Radial Basis Kernels and Directional Calculus -/

section RadialCalculus

variable {d : ℕ}

/-- Radial basis function centered at `c` with univariate radial kernel `Φ`: `x ↦ Φ ‖x - c‖`. -/
def radialBasis (Φ : ℝ → ℝ) (c x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ ‖x - c‖

theorem radialBasis_def (Φ : ℝ → ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    radialBasis Φ c x = Φ ‖x - c‖ := by rfl

@[simp, grind =]
theorem radialBasis_apply (Φ : ℝ → ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    radialBasis Φ c x = Φ ‖x - c‖ := by rfl

/-- Symmetry `φ_i(x_j) = φ_j(x_i)` of radial basis functions. -/
theorem radialBasis_symm (Φ : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    radialBasis Φ x y = radialBasis Φ y x := by
  simp [norm_sub_rev]

/-- Unit direction vector `(‖x_k - x_i‖)⁻¹ • (x_k - x_i)` pointing from `x_i` toward `x_k`
(vanishing when `x_k = x_i`). -/
def unitDir (xi xk : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖xk - xi‖)⁻¹ • (xk - xi)

theorem unitDir_def (xi xk : EuclideanSpace ℝ (Fin d)) :
    unitDir xi xk = (‖xk - xi‖)⁻¹ • (xk - xi) := by rfl

@[simp, grind =]
theorem unitDir_self (x : EuclideanSpace ℝ (Fin d)) : unitDir x x = 0 := by
  simp [unitDir_def]

/-- Antisymmetry `unitDir x_k x_i = -unitDir x_i x_k` of inter-nodal unit directions. -/
theorem unitDir_symm (xi xk : EuclideanSpace ℝ (Fin d)) :
    unitDir xk xi = -unitDir xi xk := by
  rw [unitDir_def, unitDir_def, norm_sub_rev, ← neg_sub xk xi, smul_neg]

/-- Unit Euclidean norm of `unitDir xi xk` for distinct points `xk ≠ xi`. -/
theorem norm_unitDir_of_ne {xi xk : EuclideanSpace ℝ (Fin d)} (h : xk ≠ xi) :
    ‖unitDir xi xk‖ = 1 := by
  have hnorm : ‖xk - xi‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [unitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]

/-- Directional derivative `∂F(x_k) = DF(x_k)(n_k)` of `F` at `x_k` along normal `n_k`. -/
def normalDeriv (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xk nk : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ F xk nk

theorem normalDeriv_def (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xk nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv F xk nk = fderiv ℝ F xk nk := by rfl

@[simp, grind =]
theorem normalDeriv_neg_dir (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xk nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv F xk (-nk) = -normalDeriv F xk nk := by
  simp [normalDeriv_def]

@[simp, grind =]
theorem normalDeriv_zero_dir (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (xk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv F xk 0 = 0 := by
  simp [normalDeriv_def]

/-- Reversed normal derivative `∂* φ_k(x_i) = D(radialBasis Φ x_k)(x_i)(n_k)` of the radial
basis function centered at boundary node `x_k` evaluated at `x_i` along `n_k`. -/
def revNormalDeriv (Φ : ℝ → ℝ) (xk nk xi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalDeriv (radialBasis Φ xk) xi nk

theorem revNormalDeriv_def (Φ : ℝ → ℝ) (xk nk xi : EuclideanSpace ℝ (Fin d)) :
    revNormalDeriv Φ xk nk xi = normalDeriv (radialBasis Φ xk) xi nk := by rfl

/-- Gaussian radial kernel `r ↦ exp (-(ε * r)^2)`. -/
def gaussianRBF (ε r : ℝ) : ℝ :=
  Real.exp (-(ε * r) ^ 2)

theorem gaussianRBF_def (ε r : ℝ) : gaussianRBF ε r = Real.exp (-(ε * r) ^ 2) := by rfl

/-- Multiquadric radial kernel `r ↦ √(1 + (ε * r)^2)`, matching
`RadialBasis.unnormalizedMultiquadric 1 1 (ε * r)`. -/
def multiquadricRBF (ε r : ℝ) : ℝ :=
  Real.sqrt (1 + (ε * r) ^ 2)

theorem multiquadricRBF_def (ε r : ℝ) :
    multiquadricRBF ε r = Real.sqrt (1 + (ε * r) ^ 2) := by rfl

/-- Bridge identifying `multiquadricRBF` with `RadialBasis.unnormalizedMultiquadric 1 1`. -/
theorem multiquadricRBF_eq_unnormalizedMultiquadric (ε r : ℝ) :
    multiquadricRBF ε r = RadialBasis.unnormalizedMultiquadric 1 1 (ε * r) := by
  rw [multiquadricRBF_def, RadialBasis.unnormalizedMultiquadric_one, one_pow]

/-- Inverse multiquadric radial kernel `r ↦ (√(1 + (ε * r)^2))⁻¹`, matching
`RadialBasis.inverseMultiquadric 1 (ε * r)`. -/
def invMultiquadricRBF (ε r : ℝ) : ℝ :=
  (Real.sqrt (1 + (ε * r) ^ 2))⁻¹

theorem invMultiquadricRBF_def (ε r : ℝ) :
    invMultiquadricRBF ε r = (Real.sqrt (1 + (ε * r) ^ 2))⁻¹ := by rfl

/-- Bridge identifying `invMultiquadricRBF` with `RadialBasis.inverseMultiquadric 1`. -/
theorem invMultiquadricRBF_eq_inverseMultiquadric (ε r : ℝ) :
    invMultiquadricRBF ε r = RadialBasis.inverseMultiquadric 1 (ε * r) := by
  rw [invMultiquadricRBF_def, RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow]

/-- Inverse quadratic radial kernel `r ↦ (1 + (ε * r)^2)⁻¹`. -/
def invQuadraticRBF (ε r : ℝ) : ℝ :=
  (1 + (ε * r) ^ 2)⁻¹

theorem invQuadraticRBF_def (ε r : ℝ) :
    invQuadraticRBF ε r = (1 + (ε * r) ^ 2)⁻¹ := by rfl

/-- Odd-degree polyharmonic spline radial kernel `r ↦ |r|^(2k + 1)`. -/
def monomialPHSRBF (k : ℕ) (r : ℝ) : ℝ :=
  |r| ^ (2 * k + 1)

theorem monomialPHSRBF_def (k : ℕ) (r : ℝ) :
    monomialPHSRBF k r = |r| ^ (2 * k + 1) := by rfl

/-- Even-degree thin-plate spline radial kernel `RadialBasis.polyharmonicProfile (2 * k) |r|`. -/
def tpsPHSRBF (k : ℕ) (r : ℝ) : ℝ :=
  RadialBasis.polyharmonicProfile (2 * k) |r|

theorem tpsPHSRBF_def (k : ℕ) (r : ℝ) :
    tpsPHSRBF k r = RadialBasis.polyharmonicProfile (2 * k) |r| := by rfl

private lemma hasDerivAt_zero_eps_sq (ε : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (ε * r) ^ 2) 0 0 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ ε * r) ε 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
  convert h1.pow 2 using 1
  norm_num

/-- The Gaussian RBF satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_gaussianRBF (ε : ℝ) :
    HasDerivAt (gaussianRBF ε) 0 0 := by
  unfold gaussianRBF
  simpa using (hasDerivAt_zero_eps_sq ε).neg.exp

/-- The multiquadric RBF satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_multiquadricRBF (ε : ℝ) :
    HasDerivAt (multiquadricRBF ε) 0 0 := by
  unfold multiquadricRBF
  have hinner : HasDerivAt (fun r : ℝ ↦ 1 + (ε * r) ^ 2) 0 0 := by
    simpa using (hasDerivAt_zero_eps_sq ε).const_add 1
  simpa using hinner.sqrt (by norm_num)

/-- The inverse multiquadric RBF satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_invMultiquadricRBF (ε : ℝ) :
    HasDerivAt (invMultiquadricRBF ε) 0 0 := by
  change HasDerivAt (fun r ↦ (multiquadricRBF ε r)⁻¹) 0 0
  have h0 : multiquadricRBF ε 0 ≠ 0 := by simp [multiquadricRBF]
  convert (hasDerivAt_zero_multiquadricRBF ε).inv h0 using 1
  norm_num

/-- Exact derivative formula `(invQuadraticRBF ε)'(r) = -2 * ε^2 * r / (1 + (ε * r)^2)^2`. -/
theorem hasDerivAt_invQuadraticRBF (ε r : ℝ) :
    HasDerivAt (invQuadraticRBF ε) (-(2 * ε ^ 2 * r) / ((1 + (ε * r) ^ 2) ^ 2)) r := by
  unfold invQuadraticRBF
  have hlin : HasDerivAt (fun t : ℝ ↦ ε * t) ε r := by
    simpa using (hasDerivAt_id r).const_mul ε
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + (ε * t) ^ 2) (2 * (ε * r) * ε) r := by
    simpa using (hlin.pow 2).const_add 1
  have hpos : (1 + (ε * r) ^ 2 : ℝ) ≠ 0 := by positivity
  convert hsq.inv hpos using 1
  ring

/-- The inverse quadratic RBF satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_invQuadraticRBF (ε : ℝ) :
    HasDerivAt (invQuadraticRBF ε) 0 0 := by
  simpa using hasDerivAt_invQuadraticRBF ε 0

/-- Smoothness of `invQuadraticRBF ε` on `ℝ`. -/
theorem contDiff_invQuadraticRBF (ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (invQuadraticRBF ε) := by
  unfold invQuadraticRBF
  refine ContDiff.inv ?_ (fun r ↦ by positivity)
  fun_prop

/-- For `k ≥ 1`, the monomial polyharmonic spline `r ↦ |r|^(2k + 1)` satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_monomialPHSRBF {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (monomialPHSRBF k) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < min 1 c)] with h hh
  simp only [Metric.mem_ball, dist_zero_right] at hh
  have h1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hc' := lt_of_lt_of_le hh (min_le_right _ _)
  have hlt1 : |h| ≤ 1 := by simpa [Real.norm_eq_abs] using h1.le
  have hltc : |h| ≤ c := by simpa [Real.norm_eq_abs] using hc'.le
  simp only [monomialPHSRBF, zero_add, abs_zero, zero_pow (by omega : 2 * k + 1 ≠ 0), sub_zero,
    smul_zero, Real.norm_eq_abs, abs_pow, abs_abs]
  calc |h| ^ (2 * k + 1) = |h| ^ (2 * k) * |h| := by rw [pow_succ]
    _ ≤ |h| ^ 1 * |h| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg h) hlt1 (by omega))
          (abs_nonneg h)
    _ = |h| * |h| := by ring
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hltc (abs_nonneg h)

/-- For `k ≥ 1`, the thin-plate spline `tpsPHSRBF k` satisfies `Φ'(0) = 0`. -/
theorem hasDerivAt_zero_tpsPHSRBF {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (tpsPHSRBF k) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let g : ℝ → ℝ := fun r ↦ |r| ^ (2 * k - 2) * (|r| * Real.log |r|)
  have hg_cont : Continuous g :=
    (continuous_abs.pow (2 * k - 2)).mul (Real.continuous_mul_log.comp continuous_abs)
  have hg0 : g 0 = 0 := by simp [g]
  have hnhds : {r : ℝ | |g r| < c} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt (continuous_abs.comp hg_cont) continuous_const).mem_nhds (by simpa [hg0])
  filter_upwards [hnhds] with h hh
  have h0 : tpsPHSRBF k 0 = 0 := by simp [tpsPHSRBF]
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hfactor : tpsPHSRBF k h = |h| * g h := by
    rw [tpsPHSRBF_def, RadialBasis.polyharmonicProfile_of_even hev]
    dsimp only [g]
    have hexp : 2 * k = (2 * k - 2) + 2 := by omega
    conv_lhs => rw [hexp, pow_add, sq]
    ring
  simp only [zero_add, h0, sub_zero, smul_zero, hfactor, Real.norm_eq_abs, abs_mul, abs_abs]
  rw [mul_comm |h|]
  exact mul_le_mul_of_nonneg_right (le_of_lt hh) (abs_nonneg h)

/-- Whenever `Φ'(0) = 0`, `radialBasis Φ c` is Fréchet differentiable at its center `c`
with zero Fréchet derivative. -/
theorem hasFDerivAt_radialBasis_self {Φ : ℝ → ℝ} (hΦ : HasDerivAt Φ 0 0)
    (c : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialBasis Φ c) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) c := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hΦ' := hΦ.isLittleO
  rw [Asymptotics.isLittleO_iff] at hΦ'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hΦ' hε)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with v hv
  simp only [Metric.mem_ball, dist_zero_right] at hv
  have hv' : ‖v‖ ∈ Metric.ball (0 : ℝ) δ := by
    simp [Metric.mem_ball, dist_zero_right, hv]
  simpa [radialBasis_def] using hball hv'

/-- Off-center Fréchet derivative of `radialBasis Φ c` at `x ≠ c`:
`D(radialBasis Φ c)(x)(v) = Φ'(‖x - c‖) * ⟪unitDir c x, v⟫_ℝ`. -/
theorem hasFDerivAt_radialBasis_of_ne {Φ : ℝ → ℝ} {c x : EuclideanSpace ℝ (Fin d)}
    {dΦ : ℝ} (hne : x ≠ c) (hΦ : HasDerivAt Φ dΦ ‖x - c‖) :
    HasFDerivAt (radialBasis Φ c) (dΦ • (‖x - c‖⁻¹ • innerSL ℝ (x - c))) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const c
  have hnorm0 :=
    TauCeti.hasFDerivAt_norm_of_ne (E := EuclideanSpace ℝ (Fin d)) (sub_ne_zero.mpr hne)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖)
      (‖x - c‖⁻¹ • innerSL ℝ (x - c)) x := by
    rw [← ContinuousLinearMap.comp_id (‖x - c‖⁻¹ • innerSL ℝ (x - c))]
    exact hnorm0.comp x hsub
  convert hΦ.comp_hasFDerivAt x hnorm using 1
  ext v
  simp

/-- Vanishing diagonal normal derivative `∂φ_i(x_i) = 0` under `Φ'(0) = 0`. -/
@[simp, grind =]
theorem normalDeriv_radialBasis_self {Φ : ℝ → ℝ} (hΦ : HasDerivAt Φ 0 0)
    (c n : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (radialBasis Φ c) c n = 0 := by
  rw [normalDeriv_def, (hasFDerivAt_radialBasis_self hΦ c).fderiv]
  simp

/-- Chain-rule formula `∂φ_i(x_k) = Φ'(‖x_k - x_i‖) * ⟪unitDir x_i x_k, n_k⟫_ℝ`
for `x_k ≠ x_i`. -/
theorem normalDeriv_radialBasis_of_ne {Φ : ℝ → ℝ} {xi xk : EuclideanSpace ℝ (Fin d)}
    {dΦ : ℝ} (hne : xk ≠ xi) (hΦ : HasDerivAt Φ dΦ ‖xk - xi‖)
    (nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (radialBasis Φ xi) xk nk = dΦ * ⟪unitDir xi xk, nk⟫_ℝ := by
  rw [normalDeriv_def, (hasFDerivAt_radialBasis_of_ne hne hΦ).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, unitDir_def,
    inner_smul_left, RCLike.conj_to_real]

/-- Unified chain-rule formula `∂φ_i(x_k) = deriv Φ ‖x_k - x_i‖ * ⟪unitDir x_i x_k, n_k⟫_ℝ`
valid for all `x_i, x_k` (including `x_k = x_i`) whenever `Φ` is differentiable on `(0, ∞)`
with `HasDerivAt Φ 0 0`. -/
theorem normalDeriv_radialBasis_eq {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xi xk nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (radialBasis Φ xi) xk nk =
      deriv Φ ‖xk - xi‖ * ⟪unitDir xi xk, nk⟫_ℝ := by
  by_cases h : xk = xi
  · subst h
    simp [normalDeriv_radialBasis_self hΦ0]
  · have hr : 0 < ‖xk - xi‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    exact normalDeriv_radialBasis_of_ne h (hΦ _ hr).hasDerivAt nk

/-- Antisymmetry `∂φ_i(x_k) = -∂* φ_k(x_i)` between normal derivatives and center-reversed
normal derivatives along the same normal vector `n_k`. -/
theorem normalDeriv_radialBasis_eq_neg_revNormalDeriv {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xi xk nk : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (radialBasis Φ xi) xk nk = -revNormalDeriv Φ xk nk xi := by
  rw [revNormalDeriv_def, normalDeriv_radialBasis_eq hΦ0 hΦ,
    normalDeriv_radialBasis_eq hΦ0 hΦ, norm_sub_rev, unitDir_symm, inner_neg_left]
  ring

/-- Global `C^1` smoothness of `radialBasis Φ c` on `EuclideanSpace ℝ (Fin d)` whenever
`Φ` is `C^1` on `ℝ` and satisfies `deriv Φ 0 = 0`. -/
theorem contDiff_one_radialBasis {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : deriv Φ 0 = 0)
    (c : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (radialBasis Φ c) := by
  have hd0 : HasDerivAt Φ 0 0 := by
    simpa [hΦ0] using (hΦ.differentiable one_ne_zero 0).hasDerivAt
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x = c
    · subst hx
      exact (hasFDerivAt_radialBasis_self hd0 x).differentiableAt
    · exact (hasFDerivAt_radialBasis_of_ne hx
        (hΦ.differentiable one_ne_zero ‖x - c‖).hasDerivAt).differentiableAt
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = c
    · subst hx
      rw [ContinuousAt, (hasFDerivAt_radialBasis_self hd0 x).fderiv, Metric.tendsto_nhds]
      intro ε hε
      have hderiv_cont : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
      have hnhds : {r : ℝ | |deriv Φ r| < ε} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt (continuous_abs.comp hderiv_cont) continuous_const).mem_nhds
          (by simpa [hΦ0])
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      simp only [dist_zero_right]
      by_cases hyx : y = x
      · subst hyx
        simpa [(hasFDerivAt_radialBasis_self hd0 y).fderiv] using hε
      · rw [(hasFDerivAt_radialBasis_of_ne hyx
          (hΦ.differentiable one_ne_zero ‖y - x‖).hasDerivAt).fderiv]
        have hmem : ‖y - x‖ ∈ Metric.ball (0 : ℝ) δ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hlt : |deriv Φ ‖y - x‖| < ε := hball hmem
        have hop : ‖deriv Φ ‖y - x‖ • (‖y - x‖⁻¹ • innerSL ℝ (y - x))‖ ≤ |deriv Φ ‖y - x‖| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
          rw [abs_mul]
          have hcs : |‖y - x‖⁻¹ * ⟪y - x, v⟫_ℝ| ≤ ‖v‖ := by
            have heq : ‖y - x‖⁻¹ * ⟪y - x, v⟫_ℝ = ⟪unitDir x y, v⟫_ℝ := by
              simp [unitDir_def, inner_smul_left]
            rw [heq]
            exact (abs_real_inner_le_norm _ _).trans (by rw [norm_unitDir_of_ne hyx, one_mul])
          exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        exact lt_of_le_of_lt hop hlt
    · have hopen : {y : EuclideanSpace ℝ (Fin d) | y ≠ c} ∈ 𝓝 x :=
        isOpen_ne.mem_nhds hx
      have hcont_off : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            deriv Φ ‖y - c‖ • (‖y - c‖⁻¹ • innerSL ℝ (y - c))) x := by
        have hnorm_ne : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
        have hc1 : ContinuousAt (fun y ↦ deriv Φ ‖y - c‖) x :=
          (hΦ.continuous_deriv le_rfl).continuousAt.comp
            ((continuous_id.sub continuous_const).norm.continuousAt)
        have hc2 : ContinuousAt (fun y ↦ ‖y - c‖⁻¹) x :=
          ((continuous_id.sub continuous_const).norm.continuousAt).inv₀ hnorm_ne
        have hc3 : ContinuousAt (fun y ↦ innerSL ℝ (y - c)) x :=
          (innerSL ℝ).continuous.continuousAt.comp
            (continuous_id.sub continuous_const).continuousAt
        exact hc1.smul (hc2.smul hc3)
      refine hcont_off.congr ?_
      filter_upwards [hopen] with y hy
      exact ((hasFDerivAt_radialBasis_of_ne hy
        (hΦ.differentiable one_ne_zero ‖y - c‖).hasDerivAt).fderiv).symm

end RadialCalculus

/-! ### 2. RBF-FD Neumann Stencil Interpolants and Block Matrices -/

section StencilMatrices

variable {d : ℕ} {ιI ιB ιP : Type*}

/-- Bare RBF interpolant `u^h(x) = ∑ i, α_i φ_i(x)` on internal nodes `xI` and boundary
nodes `xB`. -/
def bareInterpolant [Fintype ιI] [Fintype ιB] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (α : ιI ⊕ ιB → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ιI ⊕ ιB, α i * radialBasis Φ (Sum.elim xI xB i) x

theorem bareInterpolant_def [Fintype ιI] [Fintype ιB] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (α : ιI ⊕ ιB → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bareInterpolant Φ xI xB α x =
      ∑ i : ιI ⊕ ιB, α i * radialBasis Φ (Sum.elim xI xB i) x := by rfl

/-- Polynomial-augmented RBF interpolant
`u^h(x) = ∑ i, α_i φ_i(x) + ∑ j, β_j p_j(x)`. -/
def polyInterpolant [Fintype ιI] [Fintype ιB] [Fintype ιP] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bareInterpolant Φ xI xB α x + ∑ j : ιP, β j * p j x

theorem polyInterpolant_def [Fintype ιI] [Fintype ιB] [Fintype ιP] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyInterpolant Φ xI xB p α β x =
      bareInterpolant Φ xI xB α x + ∑ j : ιP, β j * p j x := by rfl

@[simp, grind =]
theorem polyInterpolant_isEmpty [Fintype ιI] [Fintype ιB] [Fintype ιP] [IsEmpty ιP]
    (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ιI ⊕ ιB → ℝ) (β : ιP → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyInterpolant Φ xI xB p α β x = bareInterpolant Φ xI xB α x := by
  simp [polyInterpolant_def]

/-- Internal-internal RBF value matrix `φ_II` with `(i, j)`-entry `φ_j(xI_i)`. -/
def rbfInternalBlock (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) :
    Matrix ιI ιI ℝ :=
  Matrix.of fun i j ↦ radialBasis Φ (xI j) (xI i)

theorem rbfInternalBlock_def (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) :
    rbfInternalBlock Φ xI = Matrix.of fun i j ↦ radialBasis Φ (xI j) (xI i) := by rfl

@[simp, grind =]
theorem rbfInternalBlock_apply (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) (i j : ιI) :
    rbfInternalBlock Φ xI i j = radialBasis Φ (xI j) (xI i) := by rfl

/-- Symmetry of the internal RBF Gram matrix `φ_II`. -/
theorem isSymm_rbfInternalBlock (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) :
    (rbfInternalBlock Φ xI).IsSymm := by
  ext i j
  simp [rbfInternalBlock_apply, norm_sub_rev]

/-- Internal-boundary RBF value matrix `φ_IB` with `(i, k)`-entry `φ_{xB_k}(xI_i)`. -/
def rbfInternalBoundaryBlock (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    Matrix ιI ιB ℝ :=
  Matrix.of fun i k ↦ radialBasis Φ (xB k) (xI i)

theorem rbfInternalBoundaryBlock_def (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfInternalBoundaryBlock Φ xI xB = Matrix.of fun i k ↦ radialBasis Φ (xB k) (xI i) := by rfl

@[simp, grind =]
theorem rbfInternalBoundaryBlock_apply (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (i : ιI) (k : ιB) :
    rbfInternalBoundaryBlock Φ xI xB i k = radialBasis Φ (xB k) (xI i) := by rfl

/-- Boundary-internal normal derivative matrix `∂φ_BI` with `(k, j)`-entry `∂φ_{xI_j}(xB_k)`. -/
def rbfBoundaryInternalBlock (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) : Matrix ιB ιI ℝ :=
  Matrix.of fun k j ↦ normalDeriv (radialBasis Φ (xI j)) (xB k) (nB k)

theorem rbfBoundaryInternalBlock_def (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfBoundaryInternalBlock Φ xI xB nB =
      Matrix.of fun k j ↦ normalDeriv (radialBasis Φ (xI j)) (xB k) (nB k) := by rfl

@[simp, grind =]
theorem rbfBoundaryInternalBlock_apply (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) (j : ιI) :
    rbfBoundaryInternalBlock Φ xI xB nB k j =
      normalDeriv (radialBasis Φ (xI j)) (xB k) (nB k) := by rfl

/-- Boundary-boundary normal derivative matrix `∂φ_BB` with `(k, l)`-entry `∂φ_{xB_l}(xB_k)`. -/
def rbfBoundaryBlock (Φ : ℝ → ℝ)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) : Matrix ιB ιB ℝ :=
  Matrix.of fun k l ↦ normalDeriv (radialBasis Φ (xB l)) (xB k) (nB k)

theorem rbfBoundaryBlock_def (Φ : ℝ → ℝ)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfBoundaryBlock Φ xB nB =
      Matrix.of fun k l ↦ normalDeriv (radialBasis Φ (xB l)) (xB k) (nB k) := by rfl

@[simp, grind =]
theorem rbfBoundaryBlock_apply (Φ : ℝ → ℝ)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k l : ιB) :
    rbfBoundaryBlock Φ xB nB k l =
      normalDeriv (radialBasis Φ (xB l)) (xB k) (nB k) := by rfl

/-- Vanishing diagonal `(∂φ_BB)_{k, k} = 0` under `Φ'(0) = 0`. -/
theorem rbfBoundaryBlock_diag {Φ : ℝ → ℝ} (hΦ : HasDerivAt Φ 0 0)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) :
    rbfBoundaryBlock Φ xB nB k k = 0 := by
  simp [rbfBoundaryBlock_apply, normalDeriv_radialBasis_self hΦ]

/-- Combined `m × m` RBF-BC block matrix `φ_BC = fromBlocks φ_II φ_IB ∂φ_BI ∂φ_BB`. -/
def rbfBCMatrix (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    Matrix (ιI ⊕ ιB) (ιI ⊕ ιB) ℝ :=
  Matrix.fromBlocks (rbfInternalBlock Φ xI) (rbfInternalBoundaryBlock Φ xI xB)
    (rbfBoundaryInternalBlock Φ xI xB nB) (rbfBoundaryBlock Φ xB nB)

theorem rbfBCMatrix_def (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfBCMatrix Φ xI xB nB =
      Matrix.fromBlocks (rbfInternalBlock Φ xI) (rbfInternalBoundaryBlock Φ xI xB)
        (rbfBoundaryInternalBlock Φ xI xB nB) (rbfBoundaryBlock Φ xB nB) := by rfl

/-- Internal polynomial evaluation block `P_I` with `(i, j)`-entry `p_j(xI_i)`. -/
def polyInternalBlock (xI : ιI → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ιI ιP ℝ :=
  Matrix.of fun i j ↦ p j (xI i)

theorem polyInternalBlock_def (xI : ιI → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    polyInternalBlock xI p = Matrix.of fun i j ↦ p j (xI i) := by rfl

@[simp, grind =]
theorem polyInternalBlock_apply (xI : ιI → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) (i : ιI) (j : ιP) :
    polyInternalBlock xI p i j = p j (xI i) := by rfl

/-- Boundary polynomial evaluation block `P_B` with `(k, j)`-entry `p_j(xB_k)`. -/
def polyBoundaryValBlock (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ιB ιP ℝ :=
  Matrix.of fun k j ↦ p j (xB k)

theorem polyBoundaryValBlock_def (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    polyBoundaryValBlock xB p = Matrix.of fun k j ↦ p j (xB k) := by rfl

@[simp, grind =]
theorem polyBoundaryValBlock_apply (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) (k : ιB) (j : ιP) :
    polyBoundaryValBlock xB p k j = p j (xB k) := by rfl

/-- Boundary polynomial normal-derivative block `∂P_B` with `(k, j)`-entry `∂p_j(xB_k)`. -/
def polyBoundaryDerivBlock (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ιB ιP ℝ :=
  Matrix.of fun k j ↦ normalDeriv (p j) (xB k) (nB k)

theorem polyBoundaryDerivBlock_def (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    polyBoundaryDerivBlock xB nB p =
      Matrix.of fun k j ↦ normalDeriv (p j) (xB k) (nB k) := by rfl

@[simp, grind =]
theorem polyBoundaryDerivBlock_apply (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) (k : ιB) (j : ιP) :
    polyBoundaryDerivBlock xB nB p k j = normalDeriv (p j) (xB k) (nB k) := by rfl

/-- Combined polynomial BC block `P_BC` stacking `P_I` over `∂P_B`. -/
def polyBCMatrix (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (ιI ⊕ ιB) ιP ℝ :=
  Matrix.of (Sum.elim (polyInternalBlock xI p) (polyBoundaryDerivBlock xB nB p))

theorem polyBCMatrix_def (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    polyBCMatrix xI xB nB p =
      Matrix.of (Sum.elim (polyInternalBlock xI p) (polyBoundaryDerivBlock xB nB p)) := by rfl

/-- Transposed polynomial evaluation block `P^T` with `(j, s)`-entry `p_j(x_s)`. -/
def polyEvalTranspose (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ιP (ιI ⊕ ιB) ℝ :=
  Matrix.of fun j s ↦ p j (Sum.elim xI xB s)

theorem polyEvalTranspose_def (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    polyEvalTranspose xI xB p = Matrix.of fun j s ↦ p j (Sum.elim xI xB s) := by rfl

@[simp, grind =]
theorem polyEvalTranspose_apply (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) (j : ιP) (s : ιI ⊕ ιB) :
    polyEvalTranspose xI xB p j s = p j (Sum.elim xI xB s) := by rfl

/-- Full polynomial-augmented RBF-FD Neumann interpolation matrix
`M = fromBlocks φ_BC P_BC P^T 0`. -/
def interpMatrix (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ((ιI ⊕ ιB) ⊕ ιP) ((ιI ⊕ ιB) ⊕ ιP) ℝ :=
  Matrix.fromBlocks (rbfBCMatrix Φ xI xB nB) (polyBCMatrix xI xB nB p)
    (polyEvalTranspose xI xB p) 0

theorem interpMatrix_def (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    interpMatrix Φ xI xB nB p =
      Matrix.fromBlocks (rbfBCMatrix Φ xI xB nB) (polyBCMatrix xI xB nB p)
        (polyEvalTranspose xI xB p) 0 := by rfl

/-- Internal-only cardinal matrix `ψ̄ = φ_II⁻¹ * φ_IB` evaluated at the boundary nodes. -/
def internalCardinalMatrix [Fintype ιI] [DecidableEq ιI] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    Matrix ιI ιB ℝ :=
  (rbfInternalBlock Φ xI)⁻¹ * rbfInternalBoundaryBlock Φ xI xB

theorem internalCardinalMatrix_def [Fintype ιI] [DecidableEq ιI] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d)) :
    internalCardinalMatrix Φ xI xB =
      (rbfInternalBlock Φ xI)⁻¹ * rbfInternalBoundaryBlock Φ xI xB := by rfl

/-- Bare-RBF boundary Schur complement `S_BB = ∂φ_BB - ∂φ_BI * φ_II⁻¹ * φ_IB`. -/
def rbfSchurComplement [Fintype ιI] [DecidableEq ιI] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) : Matrix ιB ιB ℝ :=
  rbfBoundaryBlock Φ xB nB -
    rbfBoundaryInternalBlock Φ xI xB nB * (rbfInternalBlock Φ xI)⁻¹ *
      rbfInternalBoundaryBlock Φ xI xB

theorem rbfSchurComplement_def [Fintype ιI] [DecidableEq ιI] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfSchurComplement Φ xI xB nB =
      rbfBoundaryBlock Φ xB nB -
        rbfBoundaryInternalBlock Φ xI xB nB * (rbfInternalBlock Φ xI)⁻¹ *
          rbfInternalBoundaryBlock Φ xI xB := by rfl

end StencilMatrices

end Papers.arxiv_2207_06725
