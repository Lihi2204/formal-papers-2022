module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.SingularKernels
import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singularity Extraction, Asymptotic Kernel Series, and Inter-Patch Subtraction

This module formalizes the singularity-extraction and regularization framework of Section 4.1 of
`arXiv:2204.03940v1` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Imaginary normal-kernel factor**: definition of the radial factor
   `imNormalKernelFactor κ r = sin(κ r) / r - κ cos(κ r)` (extended by `0` at `r = 0`), identity
   for `(helmholtzNormalGreen κ x y ny).im`, global quadratic double-zero bound
   `|imNormalKernelFactor κ r| ≤ |κ| ^ 3 * r ^ 2 / 2`, and continuity on `ℝ`.
2. **General B-spline support integral and degree-0 partition decomposition**: definition of
   `supportKernelIntegral`, tensor-product degree-0 B-spline partition of unity on `[0, 1)^2`, and
   exact decomposition of any integrable `[0, 1]^2` integral into subrectangle integrals weighted
   by degree-0 B-spline basis functions.
3. **Exact singularity characterization and scaled minimum distance**: inverse-map criterion
   `exists_eq_on_subrect_iff_invFunOn_mem` for on-patch singularity detection, definition of
   `minScaledDist`, and attainment, nonnegativity, and zero-distance characterization on compact
   subrectangles `paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`.
4. **Singularity subtraction, asymptotic kernel series, and $m = 1$ cancellation**: integral
   splitting `singularity_subtraction_integral`, truncated series `asymKernelSeries` and $m = 1$
   approximants `singleLayerAsym1` and `doubleLayerAsym1`, uniform tangent-metric coercivity
   `exists_metricRadius_lower_bound`, Bochner integrability of the $m = 1$ approximants, uniform
   off-diagonal boundedness `exists_singleLayer_sub_asym1_bound` and
   `exists_doubleLayer_sub_asym1_bound` of the regularized $m = 1$ differences, and a curved-patch
   counterexample `fourPi_asym1_unbounded_counterexample` demonstrating unboundedness if an
   extraneous `(4 * π)⁻¹` prefactor is inserted.
5. **Inter-patch kernels and extrapolated source projection**: definitions of
   `acrossPatchSingleLayer` and `acrossPatchDoubleLayer`, existence and self-patch uniqueness of
   the extrapolated distance minimizer `exists_extrapolatedSourceMin`, and inter-patch singularity
   subtraction `acrossPatch_subtraction_integral`.

## Main declarations

* `Papers.arxiv_2204_03940.imNormalKernelFactor`,
  `Papers.arxiv_2204_03940.abs_imNormalKernelFactor_le`,
  `Papers.arxiv_2204_03940.continuous_imNormalKernelFactor`
* `Papers.arxiv_2204_03940.supportKernelIntegral`,
  `Papers.arxiv_2204_03940.sum_degZero_tensor_basis_eq_one`,
  `Papers.arxiv_2204_03940.integral_unitSquare_eq_sum_degZero_basis`
* `Papers.arxiv_2204_03940.exists_eq_on_subrect_iff_invFunOn_mem`,
  `Papers.arxiv_2204_03940.minScaledDist`,
  `Papers.arxiv_2204_03940.exists_mem_eq_minScaledDist`
* `Papers.arxiv_2204_03940.singularity_subtraction_integral`,
  `Papers.arxiv_2204_03940.asymKernelSeries`, `Papers.arxiv_2204_03940.doubleLayerPoly1`,
  `Papers.arxiv_2204_03940.singleLayerAsym1`, `Papers.arxiv_2204_03940.doubleLayerAsym1`,
  `Papers.arxiv_2204_03940.exists_metricRadius_lower_bound`,
  `Papers.arxiv_2204_03940.integrableOn_singleLayerAsym1`,
  `Papers.arxiv_2204_03940.integrableOn_doubleLayerAsym1`,
  `Papers.arxiv_2204_03940.exists_singleLayer_sub_asym1_bound`,
  `Papers.arxiv_2204_03940.exists_doubleLayer_sub_asym1_bound`,
  `Papers.arxiv_2204_03940.fourPi_asym1_unbounded_counterexample`
* `Papers.arxiv_2204_03940.acrossPatchSingleLayer`,
  `Papers.arxiv_2204_03940.acrossPatchDoubleLayer`,
  `Papers.arxiv_2204_03940.exists_extrapolatedSourceMin`,
  `Papers.arxiv_2204_03940.acrossPatch_subtraction_integral`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`), proved under standard
Lean axioms:
* Section 4.1 (, lines 412–417, Remark 1): `imNormalKernelFactor`,
  `helmholtzNormalGreen_im_eq_mul_imNormalKernelFactor`, `abs_imNormalKernelFactor_le`,
  `continuous_imNormalKernelFactor`.
* Section 4.1 (, lines 421–434, , ,
  Remark 2): `supportKernelIntegral`, `sum_degZero_tensor_basis_eq_one`,
  `integral_unitSquare_eq_sum_degZero_basis`.
* Section 4.1 (, lines 435–440, ):
  `exists_eq_on_subrect_iff_invFunOn_mem`, `minScaledDist`, `exists_mem_eq_minScaledDist`.
* Section 4.1 & Section 4.4 (, , lines 445–466,
  619–621, , ): `singularity_subtraction_integral`,
  `asymKernelSeries`, `doubleLayerPoly1`, `singleLayerAsym1`, `doubleLayerAsym1`,
  `asymKernelSeries_one_singleLayer`, `asymKernelSeries_one_doubleLayer`,
  `exists_metricRadius_lower_bound`, `integrableOn_singleLayerAsym1`,
  `integrableOn_doubleLayerAsym1`, `exists_singleLayer_sub_asym1_bound`,
  `exists_doubleLayer_sub_asym1_bound`, `fourPi_asym1_unbounded_counterexample`.
* Section 4.1 (, lines 470–484, ):
  `acrossPatchSingleLayer`, `acrossPatchDoubleLayer`, `exists_extrapolatedSourceMin`,
  `acrossPatch_subtraction_integral`.

## Formalization notes

In `Main_rev_all.tex` (`arXiv:2204.03940v1`), Section 4.1, lines 461–462, the unnumbered $m = 1$
display writes $U^1_{\mathbf{s}}(\mathbf{z}) = \frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{z})^{-1}$ for
$U_{\mathrm{SL}}$ and
$\frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{z})^{-3} P^{[1]}_{\mathbf{s},2}(\mathbf{z})$ for
$U_{\mathrm{DL}}$, whereas the kernels $U_{\mathrm{SL}}$ and $U_{\mathrm{DL}}$ in
`\eqref{eqn:kernelU}` (lines 426–428) and the general series `\eqref{eqn:kernel}` (line 454) omit
the Helmholtz fundamental-solution prefactor $\frac{1}{4\pi}$. Including $\frac{1}{4\pi}$ leaves an
uncancelled $\left(1 - \frac{1}{4\pi}\right) O(\|\mathbf{s} - \mathbf{t}\|_2^{-1})$ singularity at
$\mathbf{t} = \mathbf{s}$ (`fourPi_asym1_unbounded_counterexample`), whereas omitting
$\frac{1}{4\pi}$ yields uniform $O(1)$ boundedness (`exists_singleLayer_sub_asym1_bound` and
`exists_doubleLayer_sub_asym1_bound`), matching lines 450 and 620. See
`Papers/arxiv_2204_03940/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Imaginary Normal-Kernel Factor and Global Quadratic Double-Zero Bound -/

/-- Radial factor $\sin(\kappa r) / r - \kappa \cos(\kappa r)$ (extended continuously by $0$ at
$r = 0$) appearing in the imaginary part of
$\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}}$. -/
def imNormalKernelFactor (κ r : ℝ) : ℝ :=
  if r = 0 then 0 else Real.sin (κ * r) / r - κ * Real.cos (κ * r)

/-- Unapplied definitional expansion of `imNormalKernelFactor κ`. -/
theorem imNormalKernelFactor_def (κ : ℝ) :
    imNormalKernelFactor κ =
      fun r ↦ if r = 0 then 0 else Real.sin (κ * r) / r - κ * Real.cos (κ * r) := by rfl

/-- Evaluation of `imNormalKernelFactor κ` at the origin $r = 0$. -/
@[simp]
theorem imNormalKernelFactor_zero (κ : ℝ) : imNormalKernelFactor κ 0 = 0 := by
  simp [imNormalKernelFactor]

/-- Off-origin formula for `imNormalKernelFactor κ r` when $r \ne 0$. -/
theorem imNormalKernelFactor_of_ne (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    imNormalKernelFactor κ r = Real.sin (κ * r) / r - κ * Real.cos (κ * r) := by
  simp [imNormalKernelFactor, hr]

/-- Factorization of the imaginary part of `helmholtzNormalGreen` for $\mathbf{x} \ne \mathbf{y}$
in terms of `imNormalKernelFactor κ ‖x - y‖`. -/
theorem helmholtzNormalGreen_im_eq_mul_imNormalKernelFactor (κ : ℝ) {x y : ℝ³} (hxy : x ≠ y)
    (ny : ℝ³) :
    (helmholtzNormalGreen κ x y ny).im =
      (4 * Real.pi)⁻¹ *
        (inner ℝ (x - y) ny / ‖x - y‖ ^ 2 * imNormalKernelFactor κ ‖x - y‖) := by
  rw [(helmholtzNormalGreen_re_im κ hxy ny).2,
    imNormalKernelFactor_of_ne κ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]

private lemma abs_sin_sub_mul_cos_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - x * Real.cos x| ≤ x ^ 3 / 2 := by
  have hd_core : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin u - u * Real.cos u)
      (t * Real.sin t) t := fun t ↦ by
    have hmul := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact ((Real.hasDerivAt_sin t).sub hmul).congr_deriv (by simp)
  have h_upper : Real.sin x - x * Real.cos x ≤ x ^ 3 / 2 := by
    let g₁ : ℝ → ℝ := fun t ↦ t ^ 3 / 2 - (Real.sin t - t * Real.cos t)
    have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (3 / 2 * t ^ 2 - t * Real.sin t) t := fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 2) (3 / 2 * t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 2).congr_deriv (by push_cast; ring)
      exact hp.sub (hd_core t)
    have hmono : MonotoneOn g₁ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₁_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hg₁_deriv t).deriv]
      have habs : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
      rw [abs_of_nonneg ht0] at habs
      have hsin : Real.sin t ≤ t := (le_abs_self _).trans habs
      nlinarith
    have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
    simp only [g₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.sin_zero, zero_mul, sub_zero] at h0
    linarith
  have h_lower : -(x ^ 3 / 2) ≤ Real.sin x - x * Real.cos x := by
    let g₂ : ℝ → ℝ := fun t ↦ t ^ 3 / 2 + (Real.sin t - t * Real.cos t)
    have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (3 / 2 * t ^ 2 + t * Real.sin t) t := fun t ↦ by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 2) (3 / 2 * t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 2).congr_deriv (by push_cast; ring)
      exact hp.add (hd_core t)
    have hmono : MonotoneOn g₂ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hg₂_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₂_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      rw [(hg₂_deriv t).deriv]
      have habs : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
      rw [abs_of_nonneg ht0] at habs
      have hsin : -t ≤ Real.sin t := (abs_le.mp habs).1
      nlinarith
    have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
    simp only [g₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.sin_zero, zero_mul, sub_zero, add_zero] at h0
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

private lemma abs_sin_sub_mul_cos_le (x : ℝ) :
    |Real.sin x - x * Real.cos x| ≤ |x| ^ 3 / 2 := by
  rcases le_total 0 x with hx | hx
  · simpa [abs_of_nonneg hx] using abs_sin_sub_mul_cos_le_nonneg hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h := abs_sin_sub_mul_cos_le_nonneg hnx
    have heq : Real.sin (-x) - (-x) * Real.cos (-x) = -(Real.sin x - x * Real.cos x) := by
      rw [Real.sin_neg, Real.cos_neg]; ring
    rw [heq, abs_neg] at h
    rwa [abs_of_nonpos hx]

/-- Global quadratic double-zero bound on `imNormalKernelFactor`: for all
$\kappa, r \in \mathbb{R}$,
$|\mathrm{imNormalKernelFactor}(\kappa, r)| \le |\kappa|^3 r^2 / 2$. -/
theorem abs_imNormalKernelFactor_le (κ r : ℝ) :
    |imNormalKernelFactor κ r| ≤ |κ| ^ 3 * r ^ 2 / 2 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [imNormalKernelFactor_of_ne κ hr,
      show Real.sin (κ * r) / r - κ * Real.cos (κ * r) =
        (Real.sin (κ * r) - (κ * r) * Real.cos (κ * r)) / r by field_simp [hr],
      abs_div]
    have hr_pos : 0 < |r| := abs_pos.mpr hr
    calc
      |Real.sin (κ * r) - (κ * r) * Real.cos (κ * r)| / |r|
          ≤ (|κ * r| ^ 3 / 2) / |r| :=
            div_le_div_of_nonneg_right (abs_sin_sub_mul_cos_le (κ * r)) hr_pos.le
      _ = |κ| ^ 3 * |r| ^ 2 / 2 := by
            rw [abs_mul, mul_pow]
            field_simp [hr_pos.ne']
      _ = |κ| ^ 3 * r ^ 2 / 2 := by rw [sq_abs]

/-- The extended radial factor `imNormalKernelFactor κ` is continuous on all of $\mathbb{R}$. -/
theorem continuous_imNormalKernelFactor (κ : ℝ) : Continuous (imNormalKernelFactor κ) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [ContinuousAt, imNormalKernelFactor_zero]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |κ| ^ 3 * t ^ 2 / 2)
      (Eventually.of_forall fun t ↦ ?_) ?_
    · simpa only [Real.norm_eq_abs] using abs_imNormalKernelFactor_le κ t
    · have hc : Continuous (fun t : ℝ ↦ |κ| ^ 3 * t ^ 2 / 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sin (κ * t) / t - κ * Real.cos (κ * t)) {0}ᶜ :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_id fun _ ht ↦ ht)).sub
        (continuousOn_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).continuousOn)
    have heq : EqOn (imNormalKernelFactor κ)
        (fun t : ℝ ↦ Real.sin (κ * t) / t - κ * Real.cos (κ * t)) {0}ᶜ :=
      fun t ht ↦ imNormalKernelFactor_of_ne κ ht
    exact (hcont.congr heq).continuousAt (hopen.mem_nhds hr)

/-! ### 2. General B-Spline Support Integral and Degree-Zero Partition Decomposition -/

/-- General patch-scaled B-spline support integral
$\int_R U(\mathbf{t})\, \hat{B}(\mathbf{t})\, g(\mathbf{t})\, d\mathbf{t}$ over a parametric
subrectangle $R \subset \mathbb{R}^2$. -/
def supportKernelIntegral (U B_hat g : ℝ² → ℝ) (R : Set ℝ²) : ℝ :=
  ∫ t in R, U t * B_hat t * g t

/-- Unapplied definitional expansion of `supportKernelIntegral`. -/
theorem supportKernelIntegral_def :
    supportKernelIntegral = fun U B_hat g R ↦ ∫ t in R, U t * B_hat t * g t := by rfl

/-- Evaluation of `supportKernelIntegral` on `U`, `B_hat`, `g`, and `R`. -/
@[simp]
theorem supportKernelIntegral_apply (U B_hat g : ℝ² → ℝ) (R : Set ℝ²) :
    supportKernelIntegral U B_hat g R = ∫ t in R, U t * B_hat t * g t := by rfl

/-- Tensor-product degree-0 B-spline partition of unity on $[0, 1)^2$: for monotone knot sequences
$k_1, k_2$ spanning $[0, 1]$ at indices $m_1, m_2$, the degree-0 tensor basis sums to $1$. -/
theorem sum_degZero_tensor_basis_eq_one {k₁ k₂ : ℕ → ℝ}
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) {m₁ m₂ : ℕ}
    (hk₁0 : k₁ 0 = 0) (hk₁m : k₁ m₁ = 1) (hk₂0 : k₂ 0 = 0) (hk₂m : k₂ m₂ = 1)
    {t : ℝ²} (ht0 : t 0 ∈ Ico (0 : ℝ) 1) (ht1 : t 1 ∈ Ico (0 : ℝ) 1) :
    ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂,
        BSpline.basis k₁ 0 j₁.val (t 0) * BSpline.basis k₂ 0 j₂.val (t 1) = 1 := by
  have hm₁ : 0 < m₁ := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; linarith [hk₁0, hk₁m]
  have hm₂ : 0 < m₂ := by
    by_contra h; simp only [not_lt, Nat.le_zero] at h; subst h; linarith [hk₂0, hk₂m]
  obtain ⟨n₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁.ne'
  obtain ⟨n₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₂.ne'
  have hs₁ : ∑ j₁ : Fin (n₁ + 1), BSpline.basis k₁ 0 j₁.val (t 0) = 1 :=
    BSpline.sum_basis_fin_eq_one hk₁ (Nat.zero_le n₁) (by simpa [hk₁0, hk₁m] using ht0)
  have hs₂ : ∑ j₂ : Fin (n₂ + 1), BSpline.basis k₂ 0 j₂.val (t 1) = 1 :=
    BSpline.sum_basis_fin_eq_one hk₂ (Nat.zero_le n₂) (by simpa [hk₂0, hk₂m] using ht1)
  rw [← Finset.sum_mul_sum, hs₁, hs₂, mul_one]

private lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  have h : unitSquare = paramRect 0 0 1 1 := by
    ext p; simp [mem_unitSquare_iff, mem_paramRect_iff]
  rw [h]; exact measurableSet_paramRect 0 0 1 1

private lemma volume_unitSquare_diff_halfOpen :
    volume (unitSquare \ {t : ℝ² | t 0 ∈ Ico (0 : ℝ) 1 ∧ t 1 ∈ Ico (0 : ℝ) 1}) = 0 := by
  let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![({1} : Set ℝ), Icc 0 1]
  let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Icc 0 1, ({1} : Set ℝ)]
  have hsub : unitSquare \ {t : ℝ² | t 0 ∈ Ico (0 : ℝ) 1 ∧ t 1 ∈ Ico (0 : ℝ) 1} ⊆
      (ofLp ⁻¹' S₁) ∪ (ofLp ⁻¹' S₂) := by
    intro t ⟨htU, htN⟩
    rw [mem_unitSquare_iff] at htU
    by_cases h0 : t 0 = 1
    · left; dsimp only [S₁, mem_preimage]; intro i _; fin_cases i <;> simp [h0, htU.2]
    · right
      have h0_lt : t 0 < 1 := lt_of_le_of_ne htU.1.2 h0
      have h1 : t 1 = 1 := by
        by_contra h1ne
        exact htN ⟨⟨htU.1.1, h0_lt⟩, ⟨htU.2.1, lt_of_le_of_ne htU.2.2 h1ne⟩⟩
      dsimp only [S₂, mem_preimage]; intro i _; fin_cases i <;> simp [htU.1, h1]
  have hmp := PiLp.volume_preserving_ofLp (Fin 2)
  have hm₁ : MeasurableSet S₁ := MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp
  have hm₂ : MeasurableSet S₂ := MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp
  have hv₁ : volume (ofLp ⁻¹' S₁ : Set ℝ²) = 0 := by
    rw [hmp.measure_preimage hm₁.nullMeasurableSet, MeasureTheory.volume_pi,
      MeasureTheory.Measure.pi_pi]
    simp [Fin.prod_univ_two]
  have hv₂ : volume (ofLp ⁻¹' S₂ : Set ℝ²) = 0 := by
    rw [hmp.measure_preimage hm₂.nullMeasurableSet, MeasureTheory.volume_pi,
      MeasureTheory.Measure.pi_pi]
    simp [Fin.prod_univ_two]
  exact measure_mono_null hsub (measure_union_null hv₁ hv₂)

private lemma integrable_finset_sum_local {ι : Type*} (s : Finset ι) {μ : Measure ℝ²}
    {f : ι → ℝ² → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι) {μ : Measure ℝ²}
    {f : ι → ℝ² → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Right-hand side subrectangle decomposition via degree-0 B-splines: for monotone knot sequences
$k_1, k_2$ spanning $[0, 1]$, any integrable integrand $K$ on `unitSquare` decomposes into the sum
of subrectangle integrals weighted by the tensor-product degree-0 B-splines. -/
theorem integral_unitSquare_eq_sum_degZero_basis {k₁ k₂ : ℕ → ℝ}
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) {m₁ m₂ : ℕ}
    (hk₁0 : k₁ 0 = 0) (hk₁m : k₁ m₁ = 1) (hk₂0 : k₂ 0 = 0) (hk₂m : k₂ m₂ = 1)
    {K : ℝ² → ℝ} (hK : IntegrableOn K unitSquare volume) :
    ∫ t in unitSquare, K t =
      ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂,
        ∫ t in paramRect (k₁ j₁.val) (k₂ j₂.val)
            (k₁ (j₁.val + 1) - k₁ j₁.val) (k₂ (j₂.val + 1) - k₂ j₂.val),
          K t * (BSpline.basis k₁ 0 j₁.val (t 0) * BSpline.basis k₂ 0 j₂.val (t 1)) := by
  let B : Fin m₁ → Fin m₂ → ℝ² → ℝ := fun j₁ j₂ t ↦
    BSpline.basis k₁ 0 j₁.val (t 0) * BSpline.basis k₂ 0 j₂.val (t 1)
  have hB_meas : ∀ j₁ j₂, Measurable (B j₁ j₂) := fun j₁ j₂ ↦
    ((BSpline.measurable_basis k₁ 0 j₁.val).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.measurable).mul
      ((BSpline.measurable_basis k₂ 0 j₂.val).comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.measurable)
  have hB_bound : ∀ j₁ j₂ t, |B j₁ j₂ t| ≤ 1 := fun j₁ j₂ t ↦ by
    have h10 := BSpline.basis_nonneg hk₁ 0 j₁.val (t 0)
    have h20 := BSpline.basis_nonneg hk₂ 0 j₂.val (t 1)
    rw [abs_of_nonneg (mul_nonneg h10 h20)]
    exact (mul_le_of_le_one_right h10 (BSpline.basis_le_one hk₂ 0 j₂.val (t 1))).trans
      (BSpline.basis_le_one hk₁ 0 j₁.val (t 0))
  have hint_term : ∀ j₁ j₂, IntegrableOn (fun t ↦ K t * B j₁ j₂ t) unitSquare volume :=
    fun j₁ j₂ ↦ by
      refine hK.norm.mono'
        (hK.aestronglyMeasurable.mul (hB_meas j₁ j₂).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hB_bound j₁ j₂ t)
  have hae : ∀ᵐ t ∂volume.restrict unitSquare,
      K t = ∑ j₁ : Fin m₁, ∑ j₂ : Fin m₂, K t * B j₁ j₂ t := by
    have hcompl : ∀ᵐ t ∂volume.restrict unitSquare,
        t ∈ {t : ℝ² | t 0 ∈ Ico (0 : ℝ) 1 ∧ t 1 ∈ Ico (0 : ℝ) 1} := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_unitSquare]
      have hcomm : {a : ℝ² | a ∉ {t : ℝ² | t 0 ∈ Ico (0 : ℝ) 1 ∧ t 1 ∈ Ico (0 : ℝ) 1}} ∩
          unitSquare =
          unitSquare \ {t : ℝ² | t 0 ∈ Ico (0 : ℝ) 1 ∧ t 1 ∈ Ico (0 : ℝ) 1} := by
        ext t; simp [and_comm]
      rw [hcomm]
      exact volume_unitSquare_diff_halfOpen
    filter_upwards [hcompl] with t ⟨ht0, ht1⟩
    simp_rw [← Finset.mul_sum]
    rw [sum_degZero_tensor_basis_eq_one hk₁ hk₂ hk₁0 hk₁m hk₂0 hk₂m ht0 ht1, mul_one]
  rw [integral_congr_ae hae]
  have hint_inner : ∀ j₁ : Fin m₁,
      IntegrableOn (fun t ↦ ∑ j₂ : Fin m₂, K t * B j₁ j₂ t) unitSquare volume := fun j₁ ↦
    integrable_finset_sum_local Finset.univ fun j₂ _ ↦ hint_term j₁ j₂
  rw [integral_finset_sum_local Finset.univ (fun j₁ _ ↦ hint_inner j₁)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finset_sum_local Finset.univ (fun j₂ _ ↦ hint_term j₁ j₂)]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  let R := paramRect (k₁ j₁.val) (k₂ j₂.val)
    (k₁ (j₁.val + 1) - k₁ j₁.val) (k₂ (j₂.val + 1) - k₂ j₂.val)
  have hR_sub : R ⊆ unitSquare := by
    intro t ht
    rw [mem_paramRect_iff] at ht
    rw [mem_unitSquare_iff]
    have hk1_lo : 0 ≤ k₁ j₁.val := hk₁0 ▸ hk₁ (Nat.zero_le _)
    have hk1_hi : k₁ (j₁.val + 1) ≤ 1 := hk₁m ▸ hk₁ (Nat.succ_le_of_lt j₁.isLt)
    have hk2_lo : 0 ≤ k₂ j₂.val := hk₂0 ▸ hk₂ (Nat.zero_le _)
    have hk2_hi : k₂ (j₂.val + 1) ≤ 1 := hk₂m ▸ hk₂ (Nat.succ_le_of_lt j₂.isLt)
    exact ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩,
      ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩⟩
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_unitSquare.nullMeasurableSet hR_sub (Eventually.of_forall fun t ht ↦ ?_)
  have hzero : B j₁ j₂ t = 0 := by
    by_cases h1 : t 0 ∈ Ico (k₁ j₁.val) (k₁ (j₁.val + 1))
    · have h2 : t 1 ∉ Ico (k₂ j₂.val) (k₂ (j₂.val + 1)) := by
        intro h2m
        apply ht.2
        rw [mem_paramRect_iff]
        exact ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨h2m.1, by linarith [h2m.2]⟩⟩
      have hb2 : BSpline.basis k₂ 0 j₂.val (t 1) = 0 :=
        BSpline.basis_eq_zero_of_notMem (p := 0) (i := j₂.val) hk₂ (by simpa using h2)
      dsimp only [B]; rw [hb2, mul_zero]
    · have hb1 : BSpline.basis k₁ 0 j₁.val (t 0) = 0 :=
        BSpline.basis_eq_zero_of_notMem (p := 0) (i := j₁.val) hk₁ (by simpa using h1)
      dsimp only [B]; rw [hb1, zero_mul]
  rw [hzero, mul_zero]

/-! ### 3. Exact Singularity Characterization and Scaled Minimum Distance -/

/-- On a regular injective patch `IsRegularPatch F`, a physical point $\mathbf{x} \in \mathbb{R}^3$
lies in the image of a subrectangle $R \subseteq D$ if and only if $\mathbf{x} \in \mathbf{F}(D)$
and its unique parametric preimage `Function.invFunOn F unitSquare x` belongs to $R$. -/
theorem exists_eq_on_subrect_iff_invFunOn_mem {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {R : Set ℝ²} (hR : R ⊆ unitSquare) (x : ℝ³) :
    (∃ t ∈ R, x = F t) ↔ x ∈ F '' unitSquare ∧ Function.invFunOn F unitSquare x ∈ R := by
  have hinj : InjOn F unitSquare := ((isRegularPatch_iff F).mp hF).2.2
  constructor
  · rintro ⟨t, htR, rfl⟩
    have htD : t ∈ unitSquare := hR htR
    have hmem : F t ∈ F '' unitSquare := ⟨t, htD, rfl⟩
    have hleft : Function.invFunOn F unitSquare (F t) = t :=
      hinj (Function.invFunOn_mem hmem) htD (Function.invFunOn_eq hmem)
    exact ⟨hmem, hleft.symm ▸ htR⟩
  · rintro ⟨hx, hinv⟩
    exact ⟨Function.invFunOn F unitSquare x, hinv, (Function.invFunOn_eq hx).symm⟩

/-- Scaled minimum Euclidean distance $\tilde{r}_{\min}(\mathbf{x}) =
\inf_{\mathbf{t} \in R} \|\mathbf{x} - \mathbf{F}(\mathbf{t})\|_2$ from $\mathbf{x}$ to the image
of a parametric subset $R \subset \mathbb{R}^2$. -/
def minScaledDist (x : ℝ³) (F : ℝ² → ℝ³) (R : Set ℝ²) : ℝ :=
  sInf ((fun t ↦ ‖x - F t‖) '' R)

/-- Unapplied definitional expansion of `minScaledDist`. -/
theorem minScaledDist_def :
    minScaledDist = fun x F R ↦ sInf ((fun t ↦ ‖x - F t‖) '' R) := by rfl

/-- Evaluation of `minScaledDist` on `x`, `F`, and `R`. -/
@[simp]
theorem minScaledDist_apply (x : ℝ³) (F : ℝ² → ℝ³) (R : Set ℝ²) :
    minScaledDist x F R = sInf ((fun t ↦ ‖x - F t‖) '' R) := by rfl

private lemma isCompact_unitSquare_local : IsCompact unitSquare := by
  have hclosed : IsClosed unitSquare := by
    rw [unitSquare_def]
    have h0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have h1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun p hp ↦ ?_⟩
  rw [mem_unitSquare_iff] at hp
  rw [EuclideanSpace.norm_eq]
  have hp0 : p 0 ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
  have hp1 : p 1 ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2]
  calc
    Real.sqrt (∑ i : Fin 2, ‖p i‖ ^ 2) = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
      simp [Fin.sum_univ_two]
    _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Attainment, nonnegativity, lower-bound property, and zero-distance characterization of
`minScaledDist` on any nonempty subrectangle `paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`. -/
theorem exists_mem_eq_minScaledDist {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) (x : ℝ³) :
    ∃ t₀ ∈ paramRect a₁ a₂ H₁ H₂,
      ‖x - F t₀‖ = minScaledDist x F (paramRect a₁ a₂ H₁ H₂) ∧
        0 ≤ minScaledDist x F (paramRect a₁ a₂ H₁ H₂) ∧
        (∀ t ∈ paramRect a₁ a₂ H₁ H₂,
          minScaledDist x F (paramRect a₁ a₂ H₁ H₂) ≤ ‖x - F t‖) ∧
        (minScaledDist x F (paramRect a₁ a₂ H₁ H₂) = 0 ↔
          ∃ t ∈ paramRect a₁ a₂ H₁ H₂, x = F t) := by
  let R := paramRect a₁ a₂ H₁ H₂
  have hR_closed : IsClosed R := by
    dsimp only [R]
    rw [paramRect_def]
    have h0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have h1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  have hR_comp : IsCompact R := isCompact_unitSquare_local.of_isClosed_subset hR_closed hR
  have hR_ne : R.Nonempty := ⟨toLp 2 ![a₁, a₂], by
    dsimp only [R]
    rw [mem_paramRect_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩
  have hC2 := ((isRegularPatch_iff F).mp hF).1
  have hcont : ContinuousOn (fun t ↦ ‖x - F t‖) R :=
    (continuousOn_const.sub fun p hp ↦ (hC2 p (hR hp)).continuousAt.continuousWithinAt).norm
  obtain ⟨t₀, ht₀, ht₀_min⟩ := hR_comp.exists_isMinOn hR_ne hcont
  have hleast : IsLeast ((fun t ↦ ‖x - F t‖) '' R) ‖x - F t₀‖ :=
    ⟨⟨t₀, ht₀, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact isMinOn_iff.mp ht₀_min t ht⟩
  have hcsInf : minScaledDist x F R = ‖x - F t₀‖ := hleast.csInf_eq
  refine ⟨t₀, ht₀, hcsInf.symm, hcsInf ▸ norm_nonneg _,
    fun t ht ↦ hcsInf ▸ isMinOn_iff.mp ht₀_min t ht, ?_⟩
  rw [hcsInf, norm_eq_zero, sub_eq_zero]
  exact ⟨fun hx ↦ ⟨t₀, ht₀, hx⟩, fun ⟨t, ht, hx⟩ ↦ by
    have hle := isMinOn_iff.mp ht₀_min t ht
    rw [hx, sub_self, norm_zero] at hle
    exact hx.trans (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))))⟩

/-! ### 4. Singularity Subtraction, Asymptotic Kernel Series, and $m = 1$ Cancellation -/

/-- Singularity subtraction identity for B-spline support integrals: under integrability of both
the original kernel integrand and the asymptotic kernel integrand on $R$, the integral splits into
a regularized difference integral plus a simplified singular integral. -/
theorem singularity_subtraction_integral {U U_asym B_hat g : ℝ² → ℝ} {s : ℝ²} {R : Set ℝ²}
    (hU : IntegrableOn (fun t ↦ U t * B_hat t * g t) R volume)
    (hU_asym : IntegrableOn (fun t ↦ U_asym (s - t) * B_hat t * g t) R volume) :
    supportKernelIntegral U B_hat g R =
      supportKernelIntegral (fun t ↦ U t - U_asym (s - t)) B_hat g R +
        supportKernelIntegral (fun t ↦ U_asym (s - t)) B_hat g R := by
  simp only [supportKernelIntegral_apply]
  have heq : (fun t ↦ (U t - U_asym (s - t)) * B_hat t * g t) =
      fun t ↦ U t * B_hat t * g t - U_asym (s - t) * B_hat t * g t := by
    funext t; ring
  rw [heq, integral_sub hU hU_asym, sub_add_cancel]

/-- Truncated $m$-term asymptotic kernel series
$U_{\mathbf{s}}^m(\mathbf{z}) = \sum_{k=1}^m R_{\mathbf{s}}(\mathbf{z})^{-2(k + \gamma) + 1}\,
P^{[k]}(\mathbf{z})$ in local difference coordinates $\mathbf{z} = \mathbf{s} - \mathbf{t}$. -/
def asymKernelSeries (F : ℝ² → ℝ³) (s : ℝ²) (γ m : ℕ) (P : ℕ → ℝ² → ℝ) (z : ℝ²) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (metricRadius F s z) ^ (-(2 * ((k + γ : ℕ) : ℤ)) + 1) * P k z

/-- Unapplied definitional expansion of `asymKernelSeries`. -/
theorem asymKernelSeries_def (F : ℝ² → ℝ³) (s : ℝ²) (γ m : ℕ) (P : ℕ → ℝ² → ℝ) :
    asymKernelSeries F s γ m P = fun z ↦
      ∑ k ∈ Finset.Icc 1 m, (metricRadius F s z) ^ (-(2 * ((k + γ : ℕ) : ℤ)) + 1) * P k z := by rfl

/-- Pointwise evaluation of `asymKernelSeries`. -/
@[simp]
theorem asymKernelSeries_apply (F : ℝ² → ℝ³) (s : ℝ²) (γ m : ℕ) (P : ℕ → ℝ² → ℝ) (z : ℝ²) :
    asymKernelSeries F s γ m P z =
      ∑ k ∈ Finset.Icc 1 m, (metricRadius F s z) ^ (-(2 * ((k + γ : ℕ) : ℤ)) + 1) * P k z := by rfl

/-- Homogeneous quadratic polynomial $P^{[1]}_{\mathbf{s}, 2}(\mathbf{z}) =
\frac{1}{2}(L z_1^2 + 2 M z_1 z_2 + N z_2^2)$ for the leading double-layer asymptotic term. -/
def doubleLayerPoly1 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * secondFundQuad F s z

/-- Unapplied definitional expansion of `doubleLayerPoly1`. -/
theorem doubleLayerPoly1_def (F : ℝ² → ℝ³) (s : ℝ²) :
    doubleLayerPoly1 F s = fun z ↦ (1 / 2 : ℝ) * secondFundQuad F s z := by rfl

/-- Pointwise evaluation of `doubleLayerPoly1`. -/
@[simp]
theorem doubleLayerPoly1_apply (F : ℝ² → ℝ³) (s z : ℝ²) :
    doubleLayerPoly1 F s z = (1 / 2 : ℝ) * secondFundQuad F s z := by rfl

/-- Leading ($m = 1$, $\gamma = 0$) single-layer asymptotic kernel
$U_{\mathbf{s}}^1(\mathbf{z}) = R_{\mathbf{s}}(\mathbf{z})^{-1}$. -/
def singleLayerAsym1 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  (metricRadius F s z)⁻¹

/-- Unapplied definitional expansion of `singleLayerAsym1`. -/
theorem singleLayerAsym1_def (F : ℝ² → ℝ³) (s : ℝ²) :
    singleLayerAsym1 F s = fun z ↦ (metricRadius F s z)⁻¹ := by rfl

/-- Pointwise evaluation of `singleLayerAsym1`. -/
@[simp]
theorem singleLayerAsym1_apply (F : ℝ² → ℝ³) (s z : ℝ²) :
    singleLayerAsym1 F s z = (metricRadius F s z)⁻¹ := by rfl

/-- Leading ($m = 1$, $\gamma = 1$) double-layer asymptotic kernel
$U_{\mathbf{s}}^1(\mathbf{z}) =
P^{[1]}_{\mathbf{s}, 2}(\mathbf{z}) / R_{\mathbf{s}}(\mathbf{z})^3$. -/
def doubleLayerAsym1 (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  doubleLayerPoly1 F s z / metricRadius F s z ^ 3

/-- Unapplied definitional expansion of `doubleLayerAsym1`. -/
theorem doubleLayerAsym1_def (F : ℝ² → ℝ³) (s : ℝ²) :
    doubleLayerAsym1 F s = fun z ↦ doubleLayerPoly1 F s z / metricRadius F s z ^ 3 := by rfl

/-- Pointwise evaluation of `doubleLayerAsym1`. -/
@[simp]
theorem doubleLayerAsym1_apply (F : ℝ² → ℝ³) (s z : ℝ²) :
    doubleLayerAsym1 F s z = doubleLayerPoly1 F s z / metricRadius F s z ^ 3 := by rfl

/-- Specialization of `asymKernelSeries` at $\gamma = 0, m = 1$ with unit polynomial $P_1 \equiv 1$
to `singleLayerAsym1`. -/
theorem asymKernelSeries_one_singleLayer (F : ℝ² → ℝ³) (s z : ℝ²) :
    asymKernelSeries F s 0 1 (fun _ _ ↦ 1) z = singleLayerAsym1 F s z := by
  simp [asymKernelSeries_apply, singleLayerAsym1_apply]

/-- Specialization of `asymKernelSeries` at $\gamma = 1, m = 1$ with $P_1 = \text{doubleLayerPoly1}$
to `doubleLayerAsym1`. -/
theorem asymKernelSeries_one_doubleLayer (F : ℝ² → ℝ³) (s z : ℝ²) :
    asymKernelSeries F s 1 1 (fun _ ↦ doubleLayerPoly1 F s) z = doubleLayerAsym1 F s z := by
  rw [asymKernelSeries_apply, Finset.Icc_self, Finset.sum_singleton, doubleLayerAsym1_apply]
  have hexp : -(2 * ((1 + 1 : ℕ) : ℤ)) + 1 = (-3 : ℤ) := by norm_num
  rw [hexp, zpow_neg, zpow_ofNat, div_eq_inv_mul]

/-- Uniform coercivity of the intrinsic tangent metric radius `metricRadius F s z` across
$\mathbf{s} \in D$ and $\mathbf{z} \in \mathbb{R}^2$ on any regular patch `IsRegularPatch F`. -/
theorem exists_metricRadius_lower_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ c > 0, ∀ s ∈ unitSquare, ∀ z : ℝ², c * ‖z‖ ≤ metricRadius F s z := by
  rw [isRegularPatch_iff] at hF
  rcases hF with ⟨hC2, hreg, _⟩
  have hcont_df : ContinuousOn (fderiv ℝ F) unitSquare := fun p hp ↦
    ((hC2 p hp).continuousAt_fderiv (by simp)).continuousWithinAt
  let S := unitSquare ×ˢ sphere (0 : ℝ²) 1
  have hS_comp : IsCompact S := isCompact_unitSquare_local.prod (isCompact_sphere 0 1)
  have hS_ne : S.Nonempty := ⟨(0, unitDir 0), by simp [mem_unitSquare_iff], by simp⟩
  let φ : ℝ² × ℝ² → ℝ := fun q ↦ ‖fderiv ℝ F q.1 q.2‖
  have hφ_cont : ContinuousOn φ S :=
    ((hcont_df.comp continuousOn_fst (fun _ (hq : _ ∈ S) ↦ hq.1)).clm_apply continuousOn_snd).norm
  obtain ⟨q₀, hq₀S, hq₀min⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont
  have hc_pos : 0 < φ q₀ := by
    have hinj := (injective_fderiv_iff_normalCross_ne_zero F q₀.1).mpr (hreg q₀.1 hq₀S.1)
    have hq2_ne : q₀.2 ≠ 0 := by intro h0; have := hq₀S.2; simp [h0] at this
    exact norm_pos_iff.mpr fun h0 ↦ hq2_ne (hinj (by simpa using h0))
  refine ⟨φ q₀, hc_pos, fun s hs z ↦ ?_⟩
  rw [metricRadius_eq_norm_fderiv]
  by_cases hz : z = 0
  · simp [hz]
  · have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu_mem : ‖z‖⁻¹ • z ∈ sphere (0 : ℝ²) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hmin := isMinOn_iff.mp hq₀min (s, ‖z‖⁻¹ • z) ⟨hs, hu_mem⟩
    simp only [φ, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hmin
    exact mul_comm ‖z‖ (φ q₀) ▸ (le_inv_mul_iff₀ hn_pos).mp hmin

private lemma unitSquare_subset_ball_three_local {s : ℝ²} (hs : s ∈ unitSquare) :
    unitSquare ⊆ ball s 3 := by
  intro t ht
  rw [mem_unitSquare_iff] at hs ht
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have h0 : (t 0 - s 0) ^ 2 ≤ 1 := by nlinarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  have h1 : (t 1 - s 1) ^ 2 ≤ 1 := by nlinarith [hs.2.1, hs.2.2, ht.2.1, ht.2.2]
  calc
    Real.sqrt (∑ i : Fin 2, ‖(t - s) i‖ ^ 2)
        = Real.sqrt ((t 0 - s 0) ^ 2 + (t 1 - s 1) ^ 2) := by simp [Fin.sum_univ_two]
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    _ < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Bochner integrability of the leading single-layer asymptotic kernel
`t ↦ singleLayerAsym1 F s (s - t)` on any subrectangle `paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`. -/
theorem integrableOn_singleLayerAsym1 {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (fun t ↦ singleLayerAsym1 F s (s - t)) (paramRect a₁ a₂ H₁ H₂) volume := by
  obtain ⟨c, hc_pos, hc_low⟩ := exists_metricRadius_lower_bound hF
  have hmeas_R := measurableSet_paramRect a₁ a₂ H₁ H₂
  have hcont_mr : Continuous (fun t : ℝ² ↦ metricRadius F s (s - t)) := by
    have heq : (fun t : ℝ² ↦ metricRadius F s (s - t)) = fun t ↦ ‖fderiv ℝ F s (s - t)‖ := by
      funext t; exact metricRadius_eq_norm_fderiv F s (s - t)
    rw [heq]; fun_prop
  have haesm : AEStronglyMeasurable (fun t ↦ singleLayerAsym1 F s (s - t))
      (volume.restrict (paramRect a₁ a₂ H₁ H₂)) :=
    (hcont_mr.measurable.inv.aemeasurable).aestronglyMeasurable
  have hfin : -(Module.finrank ℝ ℝ² : ℝ) < -1 := by simp [finrank_euclideanSpace]
  have hball : IntegrableOn (fun t : ℝ² ↦ c⁻¹ * ‖s - t‖ ^ (-1 : ℝ)) (ball s 3) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin s (R := 3)).const_mul c⁻¹
  refine (hball.mono_set (hR.trans (unitSquare_subset_ball_three_local hs))).mono' haesm ?_
  have hne : ∀ᵐ t : ℝ² ∂volume, t ≠ s := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hne] with t hts
  have hn_pos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts.symm)
  have hmr_low := hc_low s hs (s - t)
  have hmr_pos : 0 < metricRadius F s (s - t) := lt_of_lt_of_le (mul_pos hc_pos hn_pos) hmr_low
  rw [singleLayerAsym1_apply, Real.norm_eq_abs, abs_inv, abs_of_pos hmr_pos, Real.rpow_neg_one,
    ← mul_inv]
  exact inv_anti₀ (mul_pos hc_pos hn_pos) hmr_low

/-- Bochner integrability of the leading double-layer asymptotic kernel
`t ↦ doubleLayerAsym1 F s (s - t)` on any subrectangle `paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare`. -/
theorem integrableOn_doubleLayerAsym1 {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {a₁ a₂ H₁ H₂ : ℝ} (hR : paramRect a₁ a₂ H₁ H₂ ⊆ unitSquare) {s : ℝ²} (hs : s ∈ unitSquare) :
    IntegrableOn (fun t ↦ doubleLayerAsym1 F s (s - t)) (paramRect a₁ a₂ H₁ H₂) volume := by
  obtain ⟨c, hc_pos, hc_low⟩ := exists_metricRadius_lower_bound hF
  have hcont_num : Continuous (fun t : ℝ² ↦ doubleLayerPoly1 F s (s - t)) := by
    have heq : (fun t : ℝ² ↦ doubleLayerPoly1 F s (s - t)) = fun t ↦
        (1 / 2 : ℝ) * (coeffL F s * (s - t) 0 ^ 2 +
          2 * coeffM F s * (s - t) 0 * (s - t) 1 + coeffN F s * (s - t) 1 ^ 2) := by
      funext t; rw [doubleLayerPoly1_apply, secondFundQuad_def]
    rw [heq]
    have hp0 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have hp1 := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous
    have hz0 : Continuous (fun t : ℝ² ↦ (s - t) 0) := hp0.comp (continuous_const.sub continuous_id)
    have hz1 : Continuous (fun t : ℝ² ↦ (s - t) 1) := hp1.comp (continuous_const.sub continuous_id)
    fun_prop
  have hcont_den : Continuous (fun t : ℝ² ↦ metricRadius F s (s - t) ^ 3) := by
    have heq : (fun t : ℝ² ↦ metricRadius F s (s - t) ^ 3) =
        fun t ↦ ‖fderiv ℝ F s (s - t)‖ ^ 3 := by
      funext t; rw [metricRadius_eq_norm_fderiv]
    rw [heq]; fun_prop
  have haesm : AEStronglyMeasurable (fun t ↦ doubleLayerAsym1 F s (s - t))
      (volume.restrict (paramRect a₁ a₂ H₁ H₂)) :=
    ((hcont_num.measurable.div hcont_den.measurable).aemeasurable).aestronglyMeasurable
  let K_num := (1 / 2 : ℝ) * (|coeffL F s| + 2 * |coeffM F s| + |coeffN F s|)
  let Q := K_num / c ^ 3
  have hfin : -(Module.finrank ℝ ℝ² : ℝ) < -1 := by simp [finrank_euclideanSpace]
  have hball : IntegrableOn (fun t : ℝ² ↦ Q * ‖s - t‖ ^ (-1 : ℝ)) (ball s 3) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hfin s (R := 3)).const_mul Q
  refine (hball.mono_set (hR.trans (unitSquare_subset_ball_three_local hs))).mono' haesm ?_
  have hne : ∀ᵐ t : ℝ² ∂volume, t ≠ s := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hne] with t hts
  let z := s - t
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts.symm)
  have hmr_low : c * ‖z‖ ≤ metricRadius F s z := hc_low s hs z
  have hmr_pos : 0 < metricRadius F s z := lt_of_lt_of_le (mul_pos hc_pos hz_pos) hmr_low
  have hz0 : |z 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 0
  have hz1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
  have hz0_sq : z 0 ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_pos hz_pos] using hz0)
  have hz1_sq : z 1 ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_pos hz_pos] using hz1)
  have hz01 : |z 0| * |z 1| ≤ ‖z‖ ^ 2 := by
    simpa [sq] using mul_le_mul hz0 hz1 (abs_nonneg _) hz_pos.le
  have hpoly_le : |doubleLayerPoly1 F s z| ≤ K_num * ‖z‖ ^ 2 := by
    rw [doubleLayerPoly1_apply, secondFundQuad_def, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htri : |coeffL F s * z 0 ^ 2 + 2 * coeffM F s * z 0 * z 1 + coeffN F s * z 1 ^ 2| ≤
        |coeffL F s| * z 0 ^ 2 + 2 * |coeffM F s| * (|z 0| * |z 1|) + |coeffN F s| * z 1 ^ 2 := by
      have h1 := abs_add_le
        (coeffL F s * z 0 ^ 2 + 2 * coeffM F s * z 0 * z 1) (coeffN F s * z 1 ^ 2)
      have h2 := abs_add_le (coeffL F s * z 0 ^ 2) (2 * coeffM F s * z 0 * z 1)
      have ha : |coeffL F s * z 0 ^ 2| = |coeffL F s| * z 0 ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (z 0))]
      have hb : |2 * coeffM F s * z 0 * z 1| = 2 * |coeffM F s| * (|z 0| * |z 1|) := by
        rw [show 2 * coeffM F s * z 0 * z 1 = 2 * (coeffM F s * (z 0 * z 1)) by ring,
          abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hc' : |coeffN F s * z 1 ^ 2| = |coeffN F s| * z 1 ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (z 1))]
      linarith
    dsimp only [K_num]
    nlinarith [abs_nonneg (coeffL F s), abs_nonneg (coeffM F s), abs_nonneg (coeffN F s)]
  have hden_low : c ^ 3 * ‖z‖ ^ 3 ≤ metricRadius F s z ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hmr_low 3
  rw [doubleLayerAsym1_apply, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hmr_pos 3),
    Real.rpow_neg_one]
  calc
    |doubleLayerPoly1 F s z| / metricRadius F s z ^ 3
        ≤ (K_num * ‖z‖ ^ 2) / (c ^ 3 * ‖z‖ ^ 3) :=
          div_le_div₀ (by positivity) hpoly_le (by positivity) hden_low
    _ = Q * ‖z‖⁻¹ := by dsimp [Q]; field_simp [hc_pos.ne', hz_pos.ne']

private lemma convex_unitSquare_local : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquare_iff] at hx hy ⊢
  exact ⟨convex_Icc 0 1 hx.1 hy.1 ha hb hab, convex_Icc 0 1 hx.2 hy.2 ha hb hab⟩

/-- Uniform off-diagonal $O(1)$ cancellation bound for the $m = 1$ single-layer subtraction: on any
regular $C^2$ injective surface patch `IsRegularPatch F`, there exists $C_3 > 0$ such that
$|U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) - U_{\mathbf{s}}^1(\mathbf{s} - \mathbf{t})| \le C_3$
for all $\mathbf{s}, \mathbf{t} \in D$ with $\mathbf{t} \ne \mathbf{s}$. -/
theorem exists_singleLayer_sub_asym1_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ C₃ > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
      |singleLayerSelfKernel F s t - singleLayerAsym1 F s (s - t)| ≤ C₃ := by
  obtain ⟨c₁, hc₁_pos, hc₁_low⟩ := exists_chordDist_lower_bound hF
  obtain ⟨c₂, hc₂_pos, hc₂_low⟩ := exists_metricRadius_lower_bound hF
  have hC2 := ((isRegularPatch_iff F).mp hF).1
  have hcont_d2 : ContinuousOn (fun p ↦ ‖iteratedFDeriv ℝ 2 F p‖) unitSquare := fun p hp ↦
    ((hC2 p hp).continuousAt_iteratedFDeriv (k := 2) le_rfl).norm.continuousWithinAt
  obtain ⟨p₂, _, hp₂_max⟩ := isCompact_unitSquare_local.exists_isMaxOn
    ⟨0, by simp [mem_unitSquare_iff]⟩ hcont_d2
  let M₂ := ‖iteratedFDeriv ℝ 2 F p₂‖
  refine ⟨((5 / 2) * M₂ + 1) / (c₁ * c₂), by positivity, fun s hs t ht hts ↦ ?_⟩
  let v := t - s
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts)
  have ha_low : c₁ * ‖v‖ ≤ ‖F t - F s‖ := by simpa [chordDist_apply] using hc₁_low s hs t ht
  have hb_low : c₂ * ‖v‖ ≤ ‖fderiv ℝ F s v‖ := by
    have h := hc₂_low s hs (s - t)
    rw [metricRadius_eq_norm_fderiv, show s - t = -v by simp [v], map_neg, norm_neg,
      norm_neg] at h
    exact h
  have ha_pos : 0 < ‖F t - F s‖ := lt_of_lt_of_le (mul_pos hc₁_pos hv_pos) ha_low
  have hb_pos : 0 < ‖fderiv ℝ F s v‖ := lt_of_lt_of_le (mul_pos hc₂_pos hv_pos) hb_low
  have hseg : segment ℝ s t ⊆ unitSquare := convex_unitSquare_local.segment_subset hs ht
  have hB_bound : ∀ w ∈ segment ℝ s t,
      ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) s‖ ≤ 2 * M₂ := fun w hw ↦ by
    rw [TauCeti.norm_fderiv_fderiv_sub]
    linarith [isMaxOn_iff.mp hp₂_max w (hseg hw), isMaxOn_iff.mp hp₂_max s hs,
      norm_sub_le (iteratedFDeriv ℝ 2 F w) (iteratedFDeriv ℝ 2 F s)]
  have hT := norm_sub_secondOrderTaylor_le (by positivity) (fun w hw ↦ hC2 w (hseg hw)) hB_bound
  have hquad_le : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) s v v‖ ≤ (1 / 2) * M₂ * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsM : ‖fderiv ℝ (fderiv ℝ F) s‖ ≤ M₂ := by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two F s,
        LinearIsometryEquiv.norm_map]
      exact isMaxOn_iff.mp hp₂_max s hs
    have h1 := (fderiv ℝ (fderiv ℝ F) s v).le_opNorm v
    have h2 := (fderiv ℝ (fderiv ℝ F) s).le_opNorm v
    have h3 : ‖fderiv ℝ (fderiv ℝ F) s v v‖ ≤ M₂ * ‖v‖ ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (by
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsM (norm_nonneg _)) (norm_nonneg _)))
    nlinarith
  have hlin_rem : ‖F t - F s - fderiv ℝ F s v‖ ≤ (5 / 2) * M₂ * ‖v‖ ^ 2 := by
    let Q₂ := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) s v v
    have hdecomp : F t - F s - fderiv ℝ F s v = (F t - F s - fderiv ℝ F s v - Q₂) + Q₂ := by
      simp [Q₂]
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)
  have hab_diff : |‖fderiv ℝ F s v‖ - ‖F t - F s‖| ≤ ((5 / 2) * M₂ + 1) * ‖v‖ ^ 2 := by
    have hrev : |‖fderiv ℝ F s v‖ - ‖F t - F s‖| ≤ ‖F t - F s - fderiv ℝ F s v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    nlinarith [sq_pos_of_pos hv_pos]
  have hmr_eq : metricRadius F s (s - t) = ‖fderiv ℝ F s v‖ := by
    rw [metricRadius_eq_norm_fderiv, show s - t = -v by simp [v], map_neg, norm_neg]
  rw [singleLayerSelfKernel_apply, norm_sub_rev (F s) (F t), singleLayerAsym1_apply, hmr_eq,
    inv_sub_inv ha_pos.ne' hb_pos.ne', abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
  have hden_low : (c₁ * c₂) * ‖v‖ ^ 2 ≤ ‖F t - F s‖ * ‖fderiv ℝ F s v‖ := by
    calc
      (c₁ * c₂) * ‖v‖ ^ 2 = (c₁ * ‖v‖) * (c₂ * ‖v‖) := by ring
      _ ≤ ‖F t - F s‖ * ‖fderiv ℝ F s v‖ :=
        mul_le_mul ha_low hb_low (by positivity) ha_pos.le
  calc
    |‖fderiv ℝ F s v‖ - ‖F t - F s‖| / (‖F t - F s‖ * ‖fderiv ℝ F s v‖)
        ≤ (((5 / 2) * M₂ + 1) * ‖v‖ ^ 2) / ((c₁ * c₂) * ‖v‖ ^ 2) :=
          div_le_div₀ (by positivity) hab_diff (by positivity) hden_low
    _ = ((5 / 2) * M₂ + 1) / (c₁ * c₂) := by field_simp [hc₁_pos.ne', hc₂_pos.ne', hv_pos.ne']

private lemma inner_fderiv_fderiv_normalCross_eq {F : ℝ² → ℝ³} {p : ℝ²}
    (hF : ContDiffAt ℝ 2 F p) (z : ℝ²) :
    inner ℝ (fderiv ℝ (fderiv ℝ F) p z z) (normalCross F p) = secondFundQuad F p z := by
  have hdec : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hself : fderiv ℝ (fderiv ℝ F) p z z =
      (z 0 ^ 2) • paramSecondDeriv F p 0 0 + (2 * z 0 * z 1) • paramSecondDeriv F p 0 1 +
        (z 1 ^ 2) • paramSecondDeriv F p 1 1 := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_smul, add_apply, smul_apply, ← paramSecondDeriv_eq_fderiv_fderiv hF]
    rw [paramSecondDeriv_comm hF 1 0]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [real_inner_comm, hself, secondFundQuad_def, coeffL_def, coeffM_def, coeffN_def]
  simp only [inner_add_right, real_inner_smul_right]; ring

private lemma norm_cross_Three (u v : ℝ³) :
    ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  have hu : ∀ i : Fin 3, |u i| ≤ ‖u‖ := fun i ↦ by simpa using PiLp.norm_apply_le u i
  have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i ↦ by simpa using PiLp.norm_apply_le v i
  have hcomp : ∀ i : Fin 3, ‖(toLp 2 (ofLp u ⨯₃ ofLp v) : ℝ³) i‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    intro i
    have hmul : ∀ j k : Fin 3, |u j * v k| ≤ ‖u‖ * ‖v‖ := fun j k ↦ by
      rw [abs_mul]
      exact mul_le_mul (hu j) (hv k) (abs_nonneg _) (norm_nonneg _)
    fin_cases i <;> simp [cross_apply]
    · linarith [abs_sub (u 1 * v 2) (u 2 * v 1), hmul 1 2, hmul 2 1]
    · linarith [abs_sub (u 2 * v 0) (u 0 * v 2), hmul 2 0, hmul 0 2]
    · linarith [abs_sub (u 0 * v 1) (u 1 * v 0), hmul 0 1, hmul 1 0]
  rw [EuclideanSpace.norm_eq]
  have hsq : ∀ i : Fin 3, ‖(toLp 2 (ofLp u ⨯₃ ofLp v) : ℝ³) i‖ ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 :=
    fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
  calc
    Real.sqrt (∑ i : Fin 3, ‖(toLp 2 (ofLp u ⨯₃ ofLp v) : ℝ³) i‖ ^ 2)
        ≤ Real.sqrt (3 * (2 * ‖u‖ * ‖v‖) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [Fin.sum_univ_three]
          linarith [hsq 0, hsq 1, hsq 2]
    _ = Real.sqrt 3 * (2 * ‖u‖ * ‖v‖) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    _ ≤ 2 * (2 * ‖u‖ * ‖v‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
    _ = 4 * ‖u‖ * ‖v‖ := by ring

private lemma fderiv_fderiv_self_eq_iterated (F : ℝ² → ℝ³) (p z : ℝ²) :
    fderiv ℝ (fderiv ℝ F) p z z = iteratedFDeriv ℝ 2 F p ![z, z] := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two F p,
    TauCeti.continuousMultilinearCurryFin2_apply]

private lemma norm_cmmap_apply_pair_le
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ²) ℝ³) (z : ℝ²) :
    ‖m ![z, z]‖ ≤ ‖m‖ * ‖z‖ ^ 2 := by
  refine (m.le_opNorm ![z, z]).trans ?_
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ← sq]

private lemma abs_div_cube_sub_div_cube_le {N₁ N₂ a b r c₁ c₂ CN K₂ dab : ℝ}
    (hr : 0 < r) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCN : 0 ≤ CN) (hK₂ : 0 ≤ K₂) (hdab : 0 ≤ dab)
    (ha_low : c₁ * r ≤ a) (hb_low : c₂ * r ≤ b)
    (hN_diff : |N₁ - N₂| ≤ CN * r ^ 3) (hN₂ : |N₂| ≤ K₂ * r ^ 2)
    (hab_cube : |b ^ 3 - a ^ 3| ≤ dab * r ^ 4) :
    |N₁ / a ^ 3 - N₂ / b ^ 3| ≤
      (CN + 1) / c₁ ^ 3 + (K₂ * dab + 1) / (c₁ ^ 3 * c₂ ^ 3) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos hc₁ hr) ha_low
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hc₂ hr) hb_low
  have ha3_low : c₁ ^ 3 * r ^ 3 ≤ a ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) ha_low 3
  have hb3_low : c₂ ^ 3 * r ^ 3 ≤ b ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hb_low 3
  have hab3_low : (c₁ ^ 3 * c₂ ^ 3) * r ^ 6 ≤ a ^ 3 * b ^ 3 := by
    calc
      (c₁ ^ 3 * c₂ ^ 3) * r ^ 6 = (c₁ ^ 3 * r ^ 3) * (c₂ ^ 3 * r ^ 3) := by ring
      _ ≤ a ^ 3 * b ^ 3 := mul_le_mul ha3_low hb3_low (by positivity) (pow_pos ha_pos 3).le
  have hfrac_eq : N₁ / a ^ 3 - N₂ / b ^ 3 =
      (N₁ - N₂) / a ^ 3 + (N₂ * (b ^ 3 - a ^ 3)) / (a ^ 3 * b ^ 3) := by
    field_simp [(pow_pos ha_pos 3).ne', (pow_pos hb_pos 3).ne']; ring
  rw [hfrac_eq]
  have ht1 : |(N₁ - N₂) / a ^ 3| ≤ (CN + 1) / c₁ ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos ha_pos 3)]
    have hnum1 : |N₁ - N₂| ≤ (CN + 1) * r ^ 3 := by nlinarith [pow_pos hr 3]
    calc
      |N₁ - N₂| / a ^ 3 ≤ ((CN + 1) * r ^ 3) / (c₁ ^ 3 * r ^ 3) :=
        div_le_div₀ (by positivity) hnum1 (by positivity) ha3_low
      _ = (CN + 1) / c₁ ^ 3 := by field_simp [hc₁.ne', hr.ne']
  have ht2 : |(N₂ * (b ^ 3 - a ^ 3)) / (a ^ 3 * b ^ 3)| ≤
      (K₂ * dab + 1) / (c₁ ^ 3 * c₂ ^ 3) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos ha_pos 3) (pow_pos hb_pos 3))]
    have hnum2 : |N₂| * |b ^ 3 - a ^ 3| ≤ (K₂ * dab + 1) * r ^ 6 := by
      have hmul := mul_le_mul hN₂ hab_cube (abs_nonneg _) (by positivity)
      nlinarith [pow_pos hr 6,
        show (K₂ * r ^ 2) * (dab * r ^ 4) = (K₂ * dab) * r ^ 6 by ring]
    calc
      (|N₂| * |b ^ 3 - a ^ 3|) / (a ^ 3 * b ^ 3)
          ≤ ((K₂ * dab + 1) * r ^ 6) / ((c₁ ^ 3 * c₂ ^ 3) * r ^ 6) :=
            div_le_div₀ (by positivity) hnum2 (by positivity) hab3_low
      _ = (K₂ * dab + 1) / (c₁ ^ 3 * c₂ ^ 3) := by field_simp [hc₁.ne', hc₂.ne', hr.ne']
  linarith [abs_add_le ((N₁ - N₂) / a ^ 3) ((N₂ * (b ^ 3 - a ^ 3)) / (a ^ 3 * b ^ 3))]

/-- Uniform off-diagonal $O(1)$ cancellation bound for the $m = 1$ double-layer subtraction: on any
regular injective surface patch `IsRegularPatch F` that is $C^3$ on `unitSquare`, there exists
$C_3 > 0$ such that
$|U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) - U_{\mathbf{s}}^1(\mathbf{s} - \mathbf{t})| \le C_3$
for all $\mathbf{s}, \mathbf{t} \in D$ with $\mathbf{t} \ne \mathbf{s}$. -/
theorem exists_doubleLayer_sub_asym1_bound {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (hC3 : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 F p) :
    ∃ C₃ > 0, ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
      |doubleLayerSelfKernel F s t - doubleLayerAsym1 F s (s - t)| ≤ C₃ := by
  obtain ⟨c₁, hc₁_pos, hc₁_low⟩ := exists_chordDist_lower_bound hF
  obtain ⟨c₂, hc₂_pos, hc₂_low⟩ := exists_metricRadius_lower_bound hF
  have hC2 := ((isRegularPatch_iff F).mp hF).1
  have hne : unitSquare.Nonempty := ⟨0, by simp [mem_unitSquare_iff]⟩
  have hc1 : ContinuousOn (fun p ↦ ‖fderiv ℝ F p‖) unitSquare := fun p hp ↦ by
    have heq : (fun q ↦ ‖fderiv ℝ F q‖) = fun q ↦ ‖iteratedFDeriv ℝ 1 F q‖ := by
      funext q; exact (norm_iteratedFDeriv_one F).symm
    rw [heq]
    exact ((hC2 p hp).continuousAt_iteratedFDeriv (k := 1) (by norm_num)).norm.continuousWithinAt
  have hc2 : ContinuousOn (fun p ↦ ‖iteratedFDeriv ℝ 2 F p‖) unitSquare := fun p hp ↦
    ((hC2 p hp).continuousAt_iteratedFDeriv (k := 2) le_rfl).norm.continuousWithinAt
  have hc3 : ContinuousOn (fun p ↦ ‖iteratedFDeriv ℝ 3 F p‖) unitSquare := fun p hp ↦
    ((hC3 p hp).continuousAt_iteratedFDeriv (k := 3) le_rfl).norm.continuousWithinAt
  have hcν : ContinuousOn (fun p ↦ ‖normalCross F p‖) unitSquare := fun p hp ↦
    (continuousAt_normalCross (hC2 p hp)).norm.continuousWithinAt
  obtain ⟨p₁, _, hp₁_max⟩ := isCompact_unitSquare_local.exists_isMaxOn hne hc1
  obtain ⟨p₂, _, hp₂_max⟩ := isCompact_unitSquare_local.exists_isMaxOn hne hc2
  obtain ⟨p₃, _, hp₃_max⟩ := isCompact_unitSquare_local.exists_isMaxOn hne hc3
  obtain ⟨pν, _, hpν_max⟩ := isCompact_unitSquare_local.exists_isMaxOn hne hcν
  let M₁ := ‖fderiv ℝ F p₁‖
  let M₂ := ‖iteratedFDeriv ℝ 2 F p₂‖
  let M₃ := ‖iteratedFDeriv ℝ 3 F p₃‖
  let Mν := ‖normalCross F pν‖
  let Kν := 8 * M₁ * M₂
  let CN := (3 / 2) * M₃ * Mν + (1 / 2) * M₂ * Kν
  let K₂ := (1 / 2) * M₂ * Mν
  let dab := ((5 / 2) * M₂) * (3 * M₁ ^ 2)
  let C_total := (CN + 1) / c₁ ^ 3 + (K₂ * dab + 1) / (c₁ ^ 3 * c₂ ^ 3)
  refine ⟨C_total, by positivity, fun s hs t ht hts ↦ ?_⟩
  let z := s - t
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hts.symm)
  have hseg_ts : segment ℝ t s ⊆ unitSquare := convex_unitSquare_local.segment_subset ht hs
  have hseg_st : segment ℝ s t ⊆ unitSquare := convex_unitSquare_local.segment_subset hs ht
  have hd2_diff : ∀ w ∈ segment ℝ t s,
      ‖iteratedFDeriv ℝ 2 F w - iteratedFDeriv ℝ 2 F t‖ ≤ M₃ * ‖z‖ := fun w hw ↦ by
    have hsub_seg : segment ℝ t w ⊆ segment ℝ t s :=
      (convex_segment t s).segment_subset (left_mem_segment ℝ t s) hw
    have hdiff_d2 : ∀ q ∈ segment ℝ t w, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) q :=
      fun q hq ↦ by
        have hc3q : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 F) q :=
          (hC3 q (hseg_ts (hsub_seg hq))).iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (i := 2)
            (by norm_num)
        exact hc3q.differentiableAt one_ne_zero
    have hbound_d3 : ∀ q ∈ segment ℝ t w, ‖fderiv ℝ (iteratedFDeriv ℝ 2 F) q‖ ≤ M₃ :=
      fun q hq ↦ by
        rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
        exact isMaxOn_iff.mp hp₃_max q (hseg_ts (hsub_seg hq))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_d2 hbound_d3
      (convex_segment t w) (left_mem_segment ℝ t w) (right_mem_segment ℝ t w)
    have hwt : ‖w - t‖ ≤ ‖z‖ := by
      rcases hw with ⟨α, β, hα, hβ, hαβ, rfl⟩
      have heq : α • t + β • s - t = β • z := by
        rw [show α • t + β • s - t = α • t + β • s - (α + β) • t by rw [hαβ, one_smul],
          add_smul]; simp only [z, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hβ]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hmvt.trans (mul_le_mul_of_nonneg_left hwt (by positivity))
  have hLip_d2 : ∀ w ∈ segment ℝ t s,
      ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) t‖ ≤ M₃ * ‖z‖ := fun w hw ↦ by
    rw [TauCeti.norm_fderiv_fderiv_sub]
    exact hd2_diff w hw
  have hRt_bound := norm_sub_secondOrderTaylor_le (by positivity)
    (fun w hw ↦ hC2 w (hseg_ts hw)) hLip_d2
  let Rt := F s - F t - fderiv ℝ F t z - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t z z
  have hRt_le : ‖Rt‖ ≤ M₃ * ‖z‖ ^ 3 := by
    simpa only [Rt, z, (by ring : M₃ * ‖s - t‖ * ‖s - t‖ ^ 2 = M₃ * ‖s - t‖ ^ 3)] using hRt_bound
  have horth : inner ℝ (fderiv ℝ F t z) (normalCross F t) = 0 :=
    ((Submodule.mem_orthogonal _ _).mp (normalCross_mem_orthogonal_range_fderiv F t)) _ ⟨z, rfl⟩
  let N₁ := inner ℝ (F s - F t) (normalCross F t)
  let N₂ := doubleLayerPoly1 F s z
  have hN₁_eq : N₁ = inner ℝ Rt (normalCross F t) +
      (1 / 2) * inner ℝ (iteratedFDeriv ℝ 2 F t ![z, z]) (normalCross F t) := by
    have hFs : F s - F t = Rt + fderiv ℝ F t z + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) t z z := by
      simp only [Rt, z]; abel
    rw [show N₁ = inner ℝ (F s - F t) (normalCross F t) from rfl, hFs,
      inner_add_left, inner_add_left, horth, real_inner_smul_left,
      fderiv_fderiv_self_eq_iterated]
    ring
  have hN₂_eq : N₂ = (1 / 2) * inner ℝ (iteratedFDeriv ℝ 2 F s ![z, z]) (normalCross F s) := by
    rw [show N₂ = doubleLayerPoly1 F s z from rfl, doubleLayerPoly1_apply,
      ← inner_fderiv_fderiv_normalCross_eq (hC2 s hs) z, fderiv_fderiv_self_eq_iterated]
  have hLip_df : ‖fderiv ℝ F t - fderiv ℝ F s‖ ≤ M₂ * ‖z‖ := by
    have hdiff_df : ∀ q ∈ segment ℝ s t, DifferentiableAt ℝ (fderiv ℝ F) q := fun q hq ↦
      ((hC2 q (hseg_st hq)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hbound_d2 : ∀ q ∈ segment ℝ s t, ‖fderiv ℝ (fderiv ℝ F) q‖ ≤ M₂ := fun q hq ↦ by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two F q,
        LinearIsometryEquiv.norm_map]
      exact isMaxOn_iff.mp hp₂_max q (hseg_st hq)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_df hbound_d2
      (convex_segment s t) (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
    simpa only [z, norm_sub_rev t s] using hmvt
  have hν_lip : ‖normalCross F t - normalCross F s‖ ≤ Kν * ‖z‖ := by
    have htan_le : ∀ p ∈ unitSquare, ∀ j : Fin 2, ‖paramTangent F p j‖ ≤ M₁ := fun p hp j ↦ by
      rw [paramTangent_def]
      have h1 := (fderiv ℝ F p).le_opNorm (EuclideanSpace.single j 1)
      have hsing : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²)‖ = 1 := by simp
      rw [hsing, mul_one] at h1
      exact h1.trans (isMaxOn_iff.mp hp₁_max p hp)
    have htan_diff : ∀ j : Fin 2, ‖paramTangent F t j - paramTangent F s j‖ ≤ M₂ * ‖z‖ :=
      fun j ↦ by
        rw [paramTangent_def, paramTangent_def, ← sub_apply]
        have h1 := (fderiv ℝ F t - fderiv ℝ F s).le_opNorm (EuclideanSpace.single j 1)
        have hsing : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²)‖ = 1 := by simp
        rw [hsing, mul_one] at h1
        exact h1.trans hLip_df
    have hdecomp : normalCross F t - normalCross F s =
        toLp 2 (ofLp (paramTangent F t 0 - paramTangent F s 0) ⨯₃ ofLp (paramTangent F t 1)) +
          toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramTangent F t 1 - paramTangent F s 1)) := by
      ext k; fin_cases k <;> simp [normalCross_def, cross_apply] <;> ring
    rw [hdecomp]
    have hc_left : ‖toLp 2 (ofLp (paramTangent F t 0 - paramTangent F s 0) ⨯₃
        ofLp (paramTangent F t 1))‖ ≤ 4 * (M₂ * ‖z‖) * M₁ :=
      (norm_cross_Three _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (htan_diff 0) (by norm_num))
        (htan_le t ht 1) (norm_nonneg _) (by positivity))
    have hc_right : ‖toLp 2 (ofLp (paramTangent F s 0) ⨯₃
        ofLp (paramTangent F t 1 - paramTangent F s 1))‖ ≤ 4 * M₁ * (M₂ * ‖z‖) :=
      (norm_cross_Three _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (htan_le s hs 0) (by norm_num))
        (htan_diff 1) (norm_nonneg _) (by positivity))
    have hsum := norm_add_le
      (toLp 2 (ofLp (paramTangent F t 0 - paramTangent F s 0) ⨯₃ ofLp (paramTangent F t 1)))
      (toLp 2 (ofLp (paramTangent F s 0) ⨯₃ ofLp (paramTangent F t 1 - paramTangent F s 1)))
    dsimp only [Kν]; linarith
  have htν : ‖normalCross F t‖ ≤ Mν := isMaxOn_iff.mp hpν_max t ht
  have hsν : ‖normalCross F s‖ ≤ Mν := isMaxOn_iff.mp hpν_max s hs
  have hs2 : ‖iteratedFDeriv ℝ 2 F s‖ ≤ M₂ := isMaxOn_iff.mp hp₂_max s hs
  have hN_diff_le : |N₁ - N₂| ≤ CN * ‖z‖ ^ 3 := by
    have hsplit : N₁ - N₂ =
        inner ℝ Rt (normalCross F t) +
          (1 / 2) * inner ℝ ((iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s) ![z, z])
            (normalCross F t) +
          (1 / 2) * inner ℝ (iteratedFDeriv ℝ 2 F s ![z, z])
            (normalCross F t - normalCross F s) := by
      rw [hN₁_eq, hN₂_eq]
      simp only [sub_apply, inner_sub_left, inner_sub_right]
      ring
    have hA : |inner ℝ Rt (normalCross F t)| ≤ M₃ * Mν * ‖z‖ ^ 3 :=
      (abs_real_inner_le_norm _ _).trans (by
        have := mul_le_mul hRt_le htν (norm_nonneg _) (by positivity)
        linarith)
    have hB_vec : ‖(iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s) ![z, z]‖ ≤
        M₃ * ‖z‖ ^ 3 := by
      have hd_ts : ‖iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s‖ ≤ M₃ * ‖z‖ := by
        rw [norm_sub_rev]
        exact hd2_diff s (right_mem_segment ℝ t s)
      exact (norm_cmmap_apply_pair_le _ z).trans (by
        have := mul_le_mul_of_nonneg_right hd_ts (sq_nonneg ‖z‖)
        linarith)
    have hB : |inner ℝ ((iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s) ![z, z])
        (normalCross F t)| ≤ M₃ * Mν * ‖z‖ ^ 3 :=
      (abs_real_inner_le_norm _ _).trans (by
        have := mul_le_mul hB_vec htν (norm_nonneg _) (by positivity)
        linarith)
    have hC_vec : ‖iteratedFDeriv ℝ 2 F s ![z, z]‖ ≤ M₂ * ‖z‖ ^ 2 :=
      (norm_cmmap_apply_pair_le _ z).trans
        (mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖z‖))
    have hC : |inner ℝ (iteratedFDeriv ℝ 2 F s ![z, z])
        (normalCross F t - normalCross F s)| ≤ M₂ * Kν * ‖z‖ ^ 3 :=
      (abs_real_inner_le_norm _ _).trans (by
        have := mul_le_mul hC_vec hν_lip (norm_nonneg _) (by positivity)
        linarith)
    rw [hsplit]
    have htri1 := abs_add_le
      (inner ℝ Rt (normalCross F t) +
        (1 / 2) * inner ℝ ((iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s) ![z, z])
          (normalCross F t))
      ((1 / 2) * inner ℝ (iteratedFDeriv ℝ 2 F s ![z, z]) (normalCross F t - normalCross F s))
    have htri2 := abs_add_le (inner ℝ Rt (normalCross F t))
      ((1 / 2) * inner ℝ ((iteratedFDeriv ℝ 2 F t - iteratedFDeriv ℝ 2 F s) ![z, z])
        (normalCross F t))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri2
    dsimp only [CN]; linarith
  have hN₂_le : |N₂| ≤ K₂ * ‖z‖ ^ 2 := by
    rw [hN₂_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := (abs_real_inner_le_norm (iteratedFDeriv ℝ 2 F s ![z, z]) (normalCross F s)).trans
      (mul_le_mul ((norm_cmmap_apply_pair_le _ z).trans
        (mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖z‖))) hsν (norm_nonneg _) (by positivity))
    dsimp only [K₂]; linarith
  let a := ‖F s - F t‖
  let b := metricRadius F s z
  have ha_low : c₁ * ‖z‖ ≤ a := by
    have h := hc₁_low s hs t ht
    simpa only [a, z, chordDist_apply, norm_sub_rev s t, norm_sub_rev (F s) (F t)] using h
  have hb_low : c₂ * ‖z‖ ≤ b := hc₂_low s hs z
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos hc₁_pos hz_pos) ha_low
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hc₂_pos hz_pos) hb_low
  have ha_up : a ≤ M₁ * ‖z‖ := by
    have hdiff_F : ∀ q ∈ segment ℝ t s, DifferentiableAt ℝ F q := fun q hq ↦
      (hC2 q (hseg_ts hq)).differentiableAt (by simp)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_F
      (fun q hq ↦ isMaxOn_iff.mp hp₁_max q (hseg_ts hq))
      (convex_segment t s) (left_mem_segment ℝ t s) (right_mem_segment ℝ t s)
  have hb_up : b ≤ M₁ * ‖z‖ := by
    rw [show b = metricRadius F s z from rfl, metricRadius_eq_norm_fderiv]
    exact ((fderiv ℝ F s).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (isMaxOn_iff.mp hp₁_max s hs) (norm_nonneg z))
  have hab_diff : |b - a| ≤ (5 / 2) * M₂ * ‖z‖ ^ 2 := by
    have hB_st : ∀ w ∈ segment ℝ s t,
        ‖fderiv ℝ (fderiv ℝ F) w - fderiv ℝ (fderiv ℝ F) s‖ ≤ 2 * M₂ := fun w hw ↦ by
      rw [TauCeti.norm_fderiv_fderiv_sub]
      linarith [isMaxOn_iff.mp hp₂_max w (hseg_st hw), hs2,
        norm_sub_le (iteratedFDeriv ℝ 2 F w) (iteratedFDeriv ℝ 2 F s)]
    have hTs := norm_sub_secondOrderTaylor_le (by positivity)
      (fun w hw ↦ hC2 w (hseg_st hw)) hB_st
    let v := t - s
    have hvz : ‖v‖ = ‖z‖ := norm_sub_rev t s
    have hquad_v : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) s v v‖ ≤ (1 / 2) * M₂ * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        fderiv_fderiv_self_eq_iterated]
      have h := (norm_cmmap_apply_pair_le _ v).trans
        (mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖v‖))
      rw [hvz] at h; linarith
    have hlin_v : ‖F t - F s - fderiv ℝ F s v‖ ≤ (5 / 2) * M₂ * ‖z‖ ^ 2 := by
      let Qv := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) s v v
      have hdec : F t - F s - fderiv ℝ F s v = (F t - F s - fderiv ℝ F s v - Qv) + Qv := by
        simp [Qv]
      have hTs' : ‖F t - F s - fderiv ℝ F s v - Qv‖ ≤ 2 * M₂ * ‖z‖ ^ 2 := by
        simpa only [Qv, v, hvz] using hTs
      rw [hdec]; exact (norm_add_le _ _).trans (by linarith)
    have hb_eq : b = ‖fderiv ℝ F s v‖ := by
      rw [show b = metricRadius F s z from rfl, metricRadius_eq_norm_fderiv,
        show z = -v by simp [z, v], map_neg, norm_neg]
    have ha_eq : a = ‖F t - F s‖ := norm_sub_rev (F s) (F t)
    rw [hb_eq, ha_eq, abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans hlin_v
  have hab_cube : |b ^ 3 - a ^ 3| ≤ dab * ‖z‖ ^ 4 := by
    have hfac : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    have hsum_sq : b ^ 2 + b * a + a ^ 2 ≤ 3 * M₁ ^ 2 * ‖z‖ ^ 2 := by
      have hb2 : b ^ 2 ≤ (M₁ * ‖z‖) ^ 2 := pow_le_pow_left₀ hb_pos.le hb_up 2
      have ha2 : a ^ 2 ≤ (M₁ * ‖z‖) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_up 2
      have hba : b * a ≤ (M₁ * ‖z‖) * (M₁ * ‖z‖) :=
        mul_le_mul hb_up ha_up ha_pos.le (by positivity)
      linarith [show (M₁ * ‖z‖) ^ 2 = M₁ ^ 2 * ‖z‖ ^ 2 by ring,
        show (M₁ * ‖z‖) * (M₁ * ‖z‖) = M₁ ^ 2 * ‖z‖ ^ 2 by ring]
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2 + b * a + a ^ 2)]
    calc
      |b - a| * (b ^ 2 + b * a + a ^ 2)
          ≤ ((5 / 2) * M₂ * ‖z‖ ^ 2) * (3 * M₁ ^ 2 * ‖z‖ ^ 2) :=
            mul_le_mul hab_diff hsum_sq (by positivity) (by positivity)
      _ = dab * ‖z‖ ^ 4 := by dsimp [dab]; ring
  rw [doubleLayerSelfKernel_apply, doubleLayerAsym1_apply]
  exact abs_div_cube_sub_div_cube_le hz_pos hc₁_pos hc₂_pos (by positivity) (by positivity)
    (by positivity) ha_low hb_low hN_diff_le hN₂_le hab_cube

/-- Curved-patch counterexample to inserting an extraneous $\frac{1}{4\pi}$ prefactor in the
$m = 1$ asymptotic kernels for $U_{\mathrm{SL}}$ and $U_{\mathrm{DL}}$: on `curvedWitnessPatch` at
the interior point $\mathbf{s} = (1/2, 1/2) \in D$, both subtracted differences blow up
unboundedly as $\mathbf{t} \to \mathbf{s}$. -/
theorem fourPi_asym1_unbounded_counterexample :
    let s : ℝ² := toLp 2 ![1 / 2, 1 / 2]
    s ∈ unitSquare ∧
      IsRegularPatch curvedWitnessPatch ∧
      (∀ p ∈ unitSquare, ContDiffAt ℝ 3 curvedWitnessPatch p) ∧
      ∀ M : ℝ, ∃ t ∈ unitSquare, t ≠ s ∧
        |singleLayerSelfKernel curvedWitnessPatch s t -
            (4 * Real.pi)⁻¹ * singleLayerAsym1 curvedWitnessPatch s (s - t)| > M ∧
        |doubleLayerSelfKernel curvedWitnessPatch s t -
            (4 * Real.pi)⁻¹ * doubleLayerAsym1 curvedWitnessPatch s (s - t)| > M := by
  intro s
  have hs : s ∈ unitSquare := by
    simp only [mem_unitSquare_iff, s, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]
    norm_num
  have hreg_cw : IsRegularPatch curvedWitnessPatch := isRegularPatch_curvedWitnessPatch
  have hC3_cw : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 curvedWitnessPatch p := fun p _ ↦
    (contDiff_curvedWitnessPatch.contDiffAt).of_le (by simp)
  refine ⟨hs, hreg_cw, hC3_cw, fun M ↦ ?_⟩
  obtain ⟨C_sl, hC_sl_pos, hC_sl⟩ := exists_singleLayer_sub_asym1_bound hreg_cw
  obtain ⟨C_dl, hC_dl_pos, hC_dl⟩ := exists_doubleLayer_sub_asym1_bound hreg_cw hC3_cw
  have hs_nc : normalCross curvedWitnessPatch s ≠ 0 :=
    ((isRegularPatch_iff curvedWitnessPatch).mp hreg_cw).2.1 s hs
  let E₀ := coeffE curvedWitnessPatch s
  have hE₀_pos : 0 < E₀ := by
    have h := firstFundQuad_unitDir_pos hs_nc 0
    simpa [E₀, Real.cos_zero, Real.sin_zero] using h
  let sE := Real.sqrt E₀
  have hsE_pos : 0 < sE := Real.sqrt_pos.mpr hE₀_pos
  let α₁ := sE⁻¹
  let α₂ := (sE ^ 3)⁻¹
  have hα_pos : 0 < min α₁ α₂ := lt_min (by positivity) (by positivity)
  let K := max M 0 + max C_sl C_dl + 1
  have hK_pos : 0 < K := by positivity
  let ρ := min (1 / 4 : ℝ) (min α₁ α₂ / (4 * K))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le_q : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_le_K : ρ ≤ min α₁ α₂ / (4 * K) := min_le_right _ _
  let t : ℝ² := s + ρ • unitDir 0
  have ht : t ∈ unitSquare := by
    rw [mem_unitSquare_iff]
    simp only [t, s, PiLp.add_apply, PiLp.smul_apply, unitDir_zero, unitDir_one,
      Real.cos_zero, Real.sin_zero, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Icc]
    constructor <;> constructor <;> linarith
  have hts : t ≠ s := by
    intro heq
    have hn : ‖t - s‖ = 0 := by simp [heq]
    rw [show t - s = ρ • unitDir 0 by simp [t], norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg hρ_pos.le] at hn
    linarith
  have hdiff : s - t = (-ρ) • unitDir 0 := by simp [t]
  have hmr : metricRadius curvedWitnessPatch s (s - t) = ρ * sE := by
    rw [hdiff, metricRadius_apply, firstFundQuad_def]
    simp only [PiLp.smul_apply, unitDir_zero, unitDir_one, Real.cos_zero, Real.sin_zero,
      smul_eq_mul, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [show coeffE curvedWitnessPatch s * (-ρ) ^ 2 = ρ ^ 2 * E₀ by dsimp [E₀]; ring,
      Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ_pos.le]
  have hasym_sl : singleLayerAsym1 curvedWitnessPatch s (s - t) = α₁ / ρ := by
    rw [singleLayerAsym1_apply, hmr]; dsimp [α₁]; field_simp [hρ_pos.ne', hsE_pos.ne']
  have hasym_dl : doubleLayerAsym1 curvedWitnessPatch s (s - t) = α₂ / ρ := by
    rw [doubleLayerAsym1_apply, doubleLayerPoly1_apply, hmr, hdiff, secondFundQuad_def]
    simp only [PiLp.smul_apply, unitDir_zero, unitDir_one, Real.cos_zero, Real.sin_zero,
      smul_eq_mul, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, coeffL_curvedWitnessPatch]
    dsimp [α₂]; field_simp [hρ_pos.ne', hsE_pos.ne']
  have hfac_half : (1 / 2 : ℝ) ≤ 1 - (4 * Real.pi)⁻¹ := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hinv : (4 * Real.pi)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hlarge1 : 2 * K ≤ (1 - (4 * Real.pi)⁻¹) * (α₁ / ρ) := by
    have h1 : 4 * K ≤ α₁ / ρ := by
      rw [le_div_iff₀ hρ_pos]
      calc
        4 * K * ρ ≤ 4 * K * (min α₁ α₂ / (4 * K)) :=
          mul_le_mul_of_nonneg_left hρ_le_K (by positivity)
        _ = min α₁ α₂ := by field_simp [hK_pos.ne']
        _ ≤ α₁ := min_le_left _ _
    nlinarith [div_pos (show 0 < α₁ by positivity) hρ_pos]
  have hlarge2 : 2 * K ≤ (1 - (4 * Real.pi)⁻¹) * (α₂ / ρ) := by
    have h2 : 4 * K ≤ α₂ / ρ := by
      rw [le_div_iff₀ hρ_pos]
      calc
        4 * K * ρ ≤ 4 * K * (min α₁ α₂ / (4 * K)) :=
          mul_le_mul_of_nonneg_left hρ_le_K (by positivity)
        _ = min α₁ α₂ := by field_simp [hK_pos.ne']
        _ ≤ α₂ := min_le_right _ _
    nlinarith [div_pos (show 0 < α₂ by positivity) hρ_pos]
  refine ⟨t, ht, hts, ?_, ?_⟩
  · have hb := hC_sl s hs t ht hts
    rw [hasym_sl] at hb ⊢
    let U₁ := singleLayerSelfKernel curvedWitnessPatch s t
    have htri := abs_sub_abs_le_abs_sub ((1 - (4 * Real.pi)⁻¹) * (α₁ / ρ)) ((α₁ / ρ) - U₁)
    have hsub : (1 - (4 * Real.pi)⁻¹) * (α₁ / ρ) - ((α₁ / ρ) - U₁) =
        U₁ - (4 * Real.pi)⁻¹ * (α₁ / ρ) := by ring
    have hposA : 0 ≤ (1 - (4 * Real.pi)⁻¹) * (α₁ / ρ) :=
      mul_nonneg (by linarith) (div_nonneg (by positivity) hρ_pos.le)
    rw [hsub, abs_sub_comm (α₁ / ρ) U₁, abs_of_nonneg hposA] at htri
    have hMC : M + C_sl < 2 * K := by
      dsimp [K]; linarith [le_max_left M 0, le_max_left C_sl C_dl]
    change |U₁ - α₁ / ρ| ≤ C_sl at hb
    change M < |U₁ - (4 * Real.pi)⁻¹ * (α₁ / ρ)|
    linarith
  · have hb := hC_dl s hs t ht hts
    rw [hasym_dl] at hb ⊢
    let U₂ := doubleLayerSelfKernel curvedWitnessPatch s t
    have htri := abs_sub_abs_le_abs_sub ((1 - (4 * Real.pi)⁻¹) * (α₂ / ρ)) ((α₂ / ρ) - U₂)
    have hsub : (1 - (4 * Real.pi)⁻¹) * (α₂ / ρ) - ((α₂ / ρ) - U₂) =
        U₂ - (4 * Real.pi)⁻¹ * (α₂ / ρ) := by ring
    have hposA : 0 ≤ (1 - (4 * Real.pi)⁻¹) * (α₂ / ρ) :=
      mul_nonneg (by linarith) (div_nonneg (by positivity) hρ_pos.le)
    rw [hsub, abs_sub_comm (α₂ / ρ) U₂, abs_of_nonneg hposA] at htri
    have hMC : M + C_dl < 2 * K := by
      dsimp [K]; linarith [le_max_left M 0, le_max_right C_sl C_dl]
    change |U₂ - α₂ / ρ| ≤ C_dl at hb
    change M < |U₂ - (4 * Real.pi)⁻¹ * (α₂ / ρ)|
    linarith

/-! ### 5. Inter-Patch Kernels and Extrapolated Source Projection -/

/-- Inter-patch single-layer parametric kernel
$U^{(\ell, k)}_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) =
1 / \|\mathbf{F}^{(\ell)}(\mathbf{s}) - \mathbf{F}^{(k)}(\mathbf{t})\|_2$. -/
def acrossPatchSingleLayer (F_src F_int : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  singleLayerParamKernel (F_src s) F_int t

/-- Unapplied definitional expansion of `acrossPatchSingleLayer`. -/
theorem acrossPatchSingleLayer_def (F_src F_int : ℝ² → ℝ³) :
    acrossPatchSingleLayer F_src F_int =
      fun s t ↦ singleLayerParamKernel (F_src s) F_int t := by rfl

/-- Pointwise evaluation of `acrossPatchSingleLayer`. -/
@[simp]
theorem acrossPatchSingleLayer_apply (F_src F_int : ℝ² → ℝ³) (s t : ℝ²) :
    acrossPatchSingleLayer F_src F_int s t = ‖F_src s - F_int t‖⁻¹ := by
  rw [acrossPatchSingleLayer, singleLayerParamKernel_apply]

/-- Reduction of `acrossPatchSingleLayer` to `singleLayerSelfKernel` when both patches coincide. -/
theorem acrossPatchSingleLayer_self (F : ℝ² → ℝ³) (s t : ℝ²) :
    acrossPatchSingleLayer F F s t = singleLayerSelfKernel F s t := by
  rw [acrossPatchSingleLayer, singleLayerSelfKernel_def]

/-- Inter-patch double-layer parametric kernel
$U^{(\ell, k)}_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) =
((\mathbf{F}^{(\ell)}(\mathbf{s}) - \mathbf{F}^{(k)}(\mathbf{t})) \cdot
\boldsymbol{\nu}^{(k)}(\mathbf{t})) /
\|\mathbf{F}^{(\ell)}(\mathbf{s}) - \mathbf{F}^{(k)}(\mathbf{t})\|_2^3$. -/
def acrossPatchDoubleLayer (F_src F_int : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  doubleLayerParamKernel (F_src s) F_int t

/-- Unapplied definitional expansion of `acrossPatchDoubleLayer`. -/
theorem acrossPatchDoubleLayer_def (F_src F_int : ℝ² → ℝ³) :
    acrossPatchDoubleLayer F_src F_int =
      fun s t ↦ doubleLayerParamKernel (F_src s) F_int t := by rfl

/-- Pointwise evaluation of `acrossPatchDoubleLayer`. -/
@[simp]
theorem acrossPatchDoubleLayer_apply (F_src F_int : ℝ² → ℝ³) (s t : ℝ²) :
    acrossPatchDoubleLayer F_src F_int s t =
      inner ℝ (F_src s - F_int t) (normalCross F_int t) / ‖F_src s - F_int t‖ ^ 3 := by
  rw [acrossPatchDoubleLayer, doubleLayerParamKernel_apply]

/-- Reduction of `acrossPatchDoubleLayer` to `doubleLayerSelfKernel` when both patches coincide. -/
theorem acrossPatchDoubleLayer_self (F : ℝ² → ℝ³) (s t : ℝ²) :
    acrossPatchDoubleLayer F F s t = doubleLayerSelfKernel F s t := by
  rw [acrossPatchDoubleLayer, doubleLayerSelfKernel_def]

/-- Existence of the extrapolated parametric source point
$\mathbf{s}_e \in \arg\min_{\mathbf{s}' \in D_k} \|\mathbf{x} - \mathbf{F}^{(k)}(\mathbf{s}')\|_2$
on any enlarged compact nonempty domain $D_k \subset \mathbb{R}^2$, together with exact recovery
and uniqueness $\mathbf{s}_e = \mathbf{s}$ when $\mathbf{x} = \mathbf{F}^{(k)}(\mathbf{s})$ on an
injective extended patch ($\ell = k$). -/
theorem exists_extrapolatedSourceMin {F_k : ℝ² → ℝ³} {D_k : Set ℝ²}
    (hcomp : IsCompact D_k) (hne : D_k.Nonempty) (hcont : ContinuousOn F_k D_k) (x : ℝ³) :
    ∃ s_e ∈ D_k,
      (∀ s' ∈ D_k, ‖x - F_k s_e‖ ≤ ‖x - F_k s'‖) ∧
        ∀ s ∈ D_k, InjOn F_k D_k → x = F_k s →
          s_e = s ∧
            ∀ s₁ ∈ D_k, (∀ s' ∈ D_k, ‖x - F_k s₁‖ ≤ ‖x - F_k s'‖) → s₁ = s := by
  have hd_cont : ContinuousOn (fun s' ↦ ‖x - F_k s'‖) D_k :=
    (continuousOn_const.sub hcont).norm
  obtain ⟨s_e, hs_e, hs_min⟩ := hcomp.exists_isMinOn hne hd_cont
  have hmin : ∀ s' ∈ D_k, ‖x - F_k s_e‖ ≤ ‖x - F_k s'‖ :=
    fun s' hs' ↦ isMinOn_iff.mp hs_min s' hs'
  have huniq : ∀ s ∈ D_k, InjOn F_k D_k → x = F_k s →
      ∀ s₁ ∈ D_k, (∀ s' ∈ D_k, ‖x - F_k s₁‖ ≤ ‖x - F_k s'‖) → s₁ = s := by
    intro s hs hinj hxs s₁ hs₁ hs₁_min
    have hle := hs₁_min s hs
    rw [hxs, sub_self, norm_zero] at hle
    have heq : F_k s = F_k s₁ :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact (hinj hs hs₁ heq).symm
  exact ⟨s_e, hs_e, hmin, fun s hs hinj hxs ↦
    ⟨huniq s hs hinj hxs s_e hs_e hmin, huniq s hs hinj hxs⟩⟩

/-- Inter-patch singularity subtraction decomposition around an extrapolated source point
$\mathbf{s}_e$: both `acrossPatchSingleLayer` and `acrossPatchDoubleLayer` support integrals split
into regularized difference integrals plus simplified asymptotic integrals centered at
$\mathbf{s}_e$. -/
theorem acrossPatch_subtraction_integral {F_src F_int : ℝ² → ℝ³}
    {U_sl_asym U_dl_asym B_hat g : ℝ² → ℝ} {s s_e : ℝ²} {R : Set ℝ²}
    (hSL : IntegrableOn (fun t ↦ acrossPatchSingleLayer F_src F_int s t * B_hat t * g t) R volume)
    (hSL_asym : IntegrableOn (fun t ↦ U_sl_asym (s_e - t) * B_hat t * g t) R volume)
    (hDL : IntegrableOn (fun t ↦ acrossPatchDoubleLayer F_src F_int s t * B_hat t * g t) R volume)
    (hDL_asym : IntegrableOn (fun t ↦ U_dl_asym (s_e - t) * B_hat t * g t) R volume) :
    supportKernelIntegral (acrossPatchSingleLayer F_src F_int s) B_hat g R =
        supportKernelIntegral
          (fun t ↦ acrossPatchSingleLayer F_src F_int s t - U_sl_asym (s_e - t)) B_hat g R +
        supportKernelIntegral (fun t ↦ U_sl_asym (s_e - t)) B_hat g R ∧
      supportKernelIntegral (acrossPatchDoubleLayer F_src F_int s) B_hat g R =
        supportKernelIntegral
          (fun t ↦ acrossPatchDoubleLayer F_src F_int s t - U_dl_asym (s_e - t)) B_hat g R +
        supportKernelIntegral (fun t ↦ U_dl_asym (s_e - t)) B_hat g R :=
  ⟨singularity_subtraction_integral hSL hSL_asym, singularity_subtraction_integral hDL hDL_asym⟩

end

end Papers.arxiv_2204_03940
