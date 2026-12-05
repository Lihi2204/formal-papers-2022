module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zewen Shen, Kirill Serkh, "Rapid evaluation
   of Newtonian potentials on planar domains", arXiv:2208.10443,
   https://arxiv.org/abs/2208.10443, DOI: https://doi.org/10.1137/22M1526666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2208_10443.PoissonGreenKernel

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Helsing–Ojala 1-D Layer Potentials, Recurrences, and Branch-Cut Geometry

Formalization of Section 2.2 together with Section 4.2 edge-integration support of
`arXiv:2208.10443v4`:
single- and double-layer potentials in the Poisson sign convention, complex logarithmic and Cauchy
contour representations, polynomial monomial recurrences, affine Vandermonde reduction on straight
line segments, and straight-segment and curved-arc branch-cut rotation geometry. The `[-1, 1]`
endpoint specializations of eqs. (9a)–(9c), winding-number branch-cut correction, and semicircle
witnesses live in `Papers/arxiv_2208_10443/HelsingOjalaUnitEndpoints.lean`. All declarations
live in `namespace Papers.arxiv_2208_10443`.

## Main declarations

* **1-D layer potentials and contour identities**: `singleLayerPot`, `doubleLayerPot`,
  `singleLayerPot_eq_re_complexLog`, `doubleLayerPot_eq_re_cauchy`, `polyCauchyContour_eq_sum`,
  `polyLogContour_eq_sum`, `polyLogContour_eq_sum_cauchy`, `helsingOjala_recurrence`,
  `helsingOjala_recurrence_of_contDiffOn`, `helsingOjala_recurrence_unitSegment_witness`,
  `singleLayerPot_unitSegment_const_one`, `doubleLayerPot_unitSegment_const_one_collinear`,
  `doubleLayerPot_unitSegment_const_one_offAxis`.
* **Affine Vandermonde reduction on straight line segments**: `affineVandermondeTransform`,
  `affineVandermondeTransform_isUpperTriangular`, `affineVandermondeTransform_diag`,
  `det_affineVandermondeTransform`, `affineVandermondeTransform_zero_one`,
  `affineVandermondeTransform_mul`, `isUnit_affineVandermondeTransform`, `vandermonde_affine_eq`,
  `vandermonde_affine_mulVec_iff`, `centeredBasis_eval_eq_monomial_eval`,
  `monomial_eval_eq_centeredBasis_eval`.
* **Branch-cut rotation geometry (Section 2.2 / Section 4.2 edge-integration support)**:
  `segment_eq_image_lineMap`, `notMem_slitPlane_sub_iff`,
  `straightSegment_slitPlane_of_notMem_ray`, `straightSegment_rotated_slitPlane_of_notMem_segment`,
  `curvedArc_rotated_slitPlane_of_re_pos`, `curvedArc_rotated_slitPlane_quarterCircle_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open MeasureTheory Set
open scoped Matrix Topology

/-! ### Section 2.2 and Section 4.2: Helsing–Ojala 1-D Layer Potentials and Reductions -/

section HelsingOjala

/-- Parametrized 1-D single-layer potential in the Poisson sign convention:
$\int_a^b G(x, \gamma(t))\,\sigma(t)\,\|\gamma'(t)\|\,dt$. -/
noncomputable def singleLayerPot
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in a..b, planarPoissonGreen x (γ t) * σ t * BoundaryElement.curveSpeed (deriv γ) t

/-- Definitional expansion of `singleLayerPot`. -/
theorem singleLayerPot_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPot γ σ a b x =
      ∫ t in a..b, planarPoissonGreen x (γ t) * σ t * BoundaryElement.curveSpeed (deriv γ) t := rfl

@[simp, grind =]
theorem singleLayerPot_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPot γ σ a b x =
      ∫ t in a..b, planarPoissonGreen x (γ t) * σ t * BoundaryElement.curveSpeed (deriv γ) t := rfl

/-- Parametrized 1-D double-layer potential in the Poisson sign convention:
$\int_a^b \partial_{n_y} G(x, \gamma(t))\,\varphi(t)\,\|\gamma'(t)\|\,dt$, where
$\partial_{n_y} G = -\mathrm{BoundaryElement.doubleLayerKernel}$. -/
noncomputable def doubleLayerPot
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in a..b,
    (-BoundaryElement.doubleLayerKernel x (γ t)
      (BoundaryElement.outerUnitNormalParam (deriv γ) t)) *
    φ t * BoundaryElement.curveSpeed (deriv γ) t

/-- Definitional expansion of `doubleLayerPot`. -/
theorem doubleLayerPot_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPot γ φ a b x =
      ∫ t in a..b,
        (-BoundaryElement.doubleLayerKernel x (γ t)
          (BoundaryElement.outerUnitNormalParam (deriv γ) t)) *
        φ t * BoundaryElement.curveSpeed (deriv γ) t := rfl

@[simp, grind =]
theorem doubleLayerPot_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPot γ φ a b x =
      ∫ t in a..b,
        (-BoundaryElement.doubleLayerKernel x (γ t)
          (BoundaryElement.outerUnitNormalParam (deriv γ) t)) *
        φ t * BoundaryElement.curveSpeed (deriv γ) t := rfl

/-- Complex logarithmic contour representation of the 1-D single-layer potential along any regular
curve (`deriv γ t ≠ 0` on `uIcc a b`):
$\int_\Gamma G(x, y)\,\sigma(y)\,d\ell_y = \frac{1}{2\pi}\Re\int_\Gamma \log(z - x)\,
  (\sigma(z)\,\frac{d\ell}{dz})\,dz$. -/
theorem singleLayerPot_eq_re_complexLog
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hγ' : ∀ t ∈ uIcc a b, deriv γ t ≠ 0)
    (hint : IntervalIntegrable
      (fun t ↦ Complex.log (BoundaryElement.toComplex (γ t) - BoundaryElement.toComplex x) *
        ((σ t * ‖deriv γ t‖ : ℝ) : ℂ))
      volume a b) :
    singleLayerPot γ σ a b x =
      (1 / (2 * Real.pi)) *
        (∫ t in a..b,
          Complex.log (BoundaryElement.toComplex (γ t) - BoundaryElement.toComplex x) *
            (((σ t * ‖deriv γ t‖ : ℝ) : ℂ) / BoundaryElement.toComplex (deriv γ t)) *
            BoundaryElement.toComplex (deriv γ t)).re := by
  have heq : singleLayerPot γ σ a b x =
      ∫ t in a..b, (-BoundaryElement.singleLayerKernel x (γ t)) * σ t * ‖deriv γ t‖ := by
    rw [singleLayerPot_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [planarPoissonGreen_eq_neg_singleLayerKernel, BoundaryElement.curveSpeed_def]
  rw [heq]; exact intervalIntegral_neg_singleLayerKernel_eq_re hγ' hint

/-- Complex Cauchy contour representation of the 1-D double-layer potential:
$\int_\Gamma \partial_{n_y} G(x, y)\,\varphi(y)\,d\ell_y =
  \Re\left(\frac{1}{2\pi i}\int_\Gamma \frac{\varphi(z)}{z - x}\,dz\right)$. -/
theorem doubleLayerPot_eq_re_cauchy
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hint : IntervalIntegrable
      (fun t ↦
        ((φ t : ℂ) / (BoundaryElement.toComplex (γ t) - BoundaryElement.toComplex x)) *
          BoundaryElement.toComplex (deriv γ t))
      volume a b) :
    doubleLayerPot γ φ a b x =
      ((1 / (2 * Real.pi * Complex.I)) *
        ∫ t in a..b,
          ((φ t : ℂ) / (BoundaryElement.toComplex (γ t) - BoundaryElement.toComplex x)) *
            BoundaryElement.toComplex (deriv γ t)).re := by
  have heq : doubleLayerPot γ φ a b x =
      -(∫ t in a..b,
        φ t * BoundaryElement.doubleLayerKernel x (γ t)
          (BoundaryElement.outerUnitNormalParam (deriv γ) t) *
          BoundaryElement.curveSpeed (deriv γ) t) := by
    rw [doubleLayerPot_def, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [heq, intervalIntegral_doubleLayerKernel_eq_neg_re hint, neg_neg]

/-- Linear expansion of the complex Cauchy contour integral of a degree-$\le n$ polynomial density
$p(z) = \sum_{k=0}^n c_k z^k$ in terms of `monomialCauchyContour`. -/
theorem polyCauchyContour_eq_sum
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (n : ℕ) (c : ℕ → ℂ)
    (hγ : ContinuousOn γ (uIcc a b)) (hint : IntervalIntegrable (deriv γ) volume a b)
    (hx : ∀ t ∈ uIcc a b, γ t ≠ x) :
    (∫ t in a..b,
        ((∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) / (γ t - x)) * deriv γ t) =
      ∑ k ∈ Finset.range (n + 1), c k * monomialCauchyContour γ a b x k := by
  have hpt : EqOn
      (fun t ↦ ((∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) / (γ t - x)) * deriv γ t)
      (fun t ↦ ∑ k ∈ Finset.range (n + 1), c k * ((γ t) ^ k / (γ t - x) * deriv γ t))
      (uIcc a b) := fun t _ ↦ by
    dsimp only; rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable (fun t ↦ c k * ((γ t) ^ k / (γ t - x) * deriv γ t)) volume a b :=
    fun k _ ↦ (hint.continuousOn_mul ((hγ.pow k).div (hγ.sub continuousOn_const)
      fun t ht ↦ sub_ne_zero.mpr (hx t ht))).const_mul (c k)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum hint_k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, monomialCauchyContour_def]

/-- Linear expansion of the complex logarithmic contour integral of a degree-$\le n$ polynomial
density $p(z) = \sum_{k=0}^n c_k z^k$ in terms of `monomialLogContour`. -/
theorem polyLogContour_eq_sum
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (n : ℕ) (c : ℕ → ℂ)
    (hγ : ContinuousOn γ (uIcc a b)) (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - x ∈ Complex.slitPlane) :
    (∫ t in a..b,
        Complex.log (γ t - x) * (∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) * deriv γ t) =
      ∑ k ∈ Finset.range (n + 1),
        c k * monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) a b k := by
  have hlog_cont : ContinuousOn (fun t ↦ Complex.log (γ t - x)) (uIcc a b) := fun t ht ↦
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun s ↦ γ s - x)
      (Complex.differentiableAt_log (hslit t ht)).continuousAt ((hγ.sub continuousOn_const) t ht)
  have hpt : EqOn
      (fun t ↦ Complex.log (γ t - x) * (∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) * deriv γ t)
      (fun t ↦ ∑ k ∈ Finset.range (n + 1), c k * ((γ t) ^ k * Complex.log (γ t - x) * deriv γ t))
      (uIcc a b) := fun t _ ↦ by
    dsimp only; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable (fun t ↦ c k * ((γ t) ^ k * Complex.log (γ t - x) * deriv γ t))
        volume a b :=
    fun k _ ↦ (hint.continuousOn_mul ((hγ.pow k).mul hlog_cont)).const_mul (c k)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum hint_k]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, monomialLogContour_def]

/-- Complete $O(1)$-per-step Helsing–Ojala recurrence system for curves continuous on `[a, b]`,
differentiable on the open interior, with interval-integrable derivative and avoiding the branch cut
$\gamma(t) - x \notin (-\infty, 0]$: combines the $k = 0$ Cauchy base case, the one-step Cauchy
recurrence, and the algebraic reduction of every logarithmic monomial integral $J_k$ to endpoint
terms and $I_{k+1}$. -/
theorem helsingOjala_recurrence
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ}
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - x ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b x 0 =
        Complex.log (γ b - x) - Complex.log (γ a - x) ∧
      (∀ k : ℕ,
        monomialCauchyContour γ a b x (k + 1) =
          x * monomialCauchyContour γ a b x k +
            ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ)) ∧
      (∀ k : ℕ,
        monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) a b k =
          (((γ b) ^ (k + 1) * Complex.log (γ b - x) -
              (γ a) ^ (k + 1) * Complex.log (γ a - x)) -
            monomialCauchyContour γ a b x (k + 1)) / (k + 1 : ℂ)) :=
  ⟨monomialCauchyContour_zero_eq_log_sub hγ hd hint hslit,
    fun k ↦ monomialCauchyContour_succ k hγ hd hint
      fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht)),
    fun k ↦ monomialLogContour_complexLog_eq k hγ hd hint hslit⟩

/-- Specialization of `helsingOjala_recurrence` to $C^1$ curves on `Set.uIcc a b`. -/
theorem helsingOjala_recurrence_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, γ t - x ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b x 0 =
        Complex.log (γ b - x) - Complex.log (γ a - x) ∧
      (∀ k : ℕ,
        monomialCauchyContour γ a b x (k + 1) =
          x * monomialCauchyContour γ a b x k +
            ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ)) ∧
      (∀ k : ℕ,
        monomialLogContour γ (fun t ↦ Complex.log (γ t - x)) a b k =
          (((γ b) ^ (k + 1) * Complex.log (γ b - x) -
              (γ a) ^ (k + 1) * Complex.log (γ a - x)) -
            monomialCauchyContour γ a b x (k + 1)) / (k + 1 : ℂ)) :=
  ⟨monomialCauchyContour_zero_eq_log_sub_of_contDiffOn hγ hslit,
    fun k ↦ monomialCauchyContour_succ_of_contDiffOn k hγ
      fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht)),
    fun k ↦ monomialLogContour_complexLog_eq_of_contDiffOn k hγ hslit⟩

/-- Reduction of a polynomial logarithmic contour integral directly to endpoint terms and the
monomial Cauchy contour integrals `monomialCauchyContour`. -/
theorem polyLogContour_eq_sum_cauchy
    {γ : ℝ → ℂ} {a b : ℝ} {x : ℂ} (n : ℕ) (c : ℕ → ℂ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - x ∈ Complex.slitPlane) :
    (∫ t in a..b,
        Complex.log (γ t - x) * (∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) * deriv γ t) =
      ∑ k ∈ Finset.range (n + 1),
        c k * ((((γ b) ^ (k + 1) * Complex.log (γ b - x) -
            (γ a) ^ (k + 1) * Complex.log (γ a - x)) -
          monomialCauchyContour γ a b x (k + 1)) / (k + 1 : ℂ)) := by
  rw [polyLogContour_eq_sum n c hγ hint hslit]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [monomialLogContour_complexLog_eq k hγ hd hint hslit]

private lemma deriv_unitSegmentCurve (t : ℝ) :
    deriv BoundaryElement.unitSegmentCurve t = !₂[(1 : ℝ), 0] := by
  have hlin : BoundaryElement.unitSegmentCurve = fun s : ℝ ↦ s • !₂[(1 : ℝ), 0] :=
    funext fun s ↦ by ext i; fin_cases i <;> simp
  rw [hlin]
  simpa using ((hasDerivAt_id t).smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).deriv

private lemma unitSegment_deriv_aux (t : ℝ) :
    ‖deriv BoundaryElement.unitSegmentCurve t‖ = 1 ∧
      BoundaryElement.toComplex (deriv BoundaryElement.unitSegmentCurve t) = 1 ∧
      BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) = (t : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_unitSegmentCurve, EuclideanSpace.norm_eq]; simp
  · rw [deriv_unitSegmentCurve]; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

private lemma re_div_two_pi_I_mul (w : ℂ) :
    ((1 / (2 * Real.pi * Complex.I)) * w).re = w.im / (2 * Real.pi) := by
  have hpiI : (1 / (2 * Real.pi * Complex.I) : ℂ) =
      ((-1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [hpi, Complex.I_ne_zero]; simp [Complex.I_sq]
  rw [hpiI, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero]
  ring

private lemma doubleLayerPot_unitSegment_const_one_eq_im (x : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) ≠ BoundaryElement.toComplex x) :
    doubleLayerPot BoundaryElement.unitSegmentCurve (fun _ ↦ 1) 0 1 x =
      (monomialCauchyContour
        (BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve) 0 1
        (BoundaryElement.toComplex x) 0).im / (2 * Real.pi) := by
  have heq : (fun t : ℝ ↦
      (((1 : ℝ) : ℂ) / (BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) -
        BoundaryElement.toComplex x)) *
        BoundaryElement.toComplex (deriv BoundaryElement.unitSegmentCurve t)) =
      fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) - BoundaryElement.toComplex x) :=
    funext fun t ↦ by
      rw [(unitSegment_deriv_aux t).2.2, (unitSegment_deriv_aux t).2.1]; simp
  have hint : IntervalIntegrable
      (fun t ↦ (((1 : ℝ) : ℂ) / (BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) -
        BoundaryElement.toComplex x)) *
        BoundaryElement.toComplex (deriv BoundaryElement.unitSegmentCurve t)) volume 0 1 := by
    rw [heq]
    exact (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.sub continuousOn_const)
      fun t ht ↦ sub_ne_zero.mpr (hx t ht)).intervalIntegrable
  rw [doubleLayerPot_eq_re_cauchy hint, re_div_two_pi_I_mul]
  congr 2; rw [monomialCauchyContour_zero]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [deriv_toComplex_comp]; simp [Function.comp_apply]

/-- Concrete unit-segment witness for the 1-D single-layer potential with constant density `1` at
$x = (-1, 0)$: $\int_0^1 \frac{1}{2\pi}\log(t + 1)\,dt = \frac{2\log 2 - 1}{2\pi}$. -/
theorem singleLayerPot_unitSegment_const_one :
    singleLayerPot BoundaryElement.unitSegmentCurve (fun _ ↦ 1) 0 1 !₂[-1, 0] =
      (2 * Real.log 2 - 1) / (2 * Real.pi) := by
  have hx_eq : BoundaryElement.toComplex !₂[(-1 : ℝ), 0] = (-1 : ℂ) := by
    apply Complex.ext <;> simp
  have hγ' : ∀ t ∈ uIcc (0 : ℝ) 1, deriv BoundaryElement.unitSegmentCurve t ≠ 0 := fun t _ h0 ↦ by
    have h1 := (unitSegment_deriv_aux t).1; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hslit : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) - (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [uIcc_of_le zero_le_one]; intro t ht; rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re]; linarith [ht.1]
  have hint : IntervalIntegrable
      (fun t ↦ Complex.log (BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) -
        BoundaryElement.toComplex !₂[-1, 0]) *
        (((1 : ℝ) * ‖deriv BoundaryElement.unitSegmentCurve t‖ : ℝ) : ℂ)) volume 0 1 := by
    have hfn_eq : (fun t : ℝ ↦
        Complex.log (BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) -
          BoundaryElement.toComplex !₂[-1, 0]) *
        (((1 : ℝ) * ‖deriv BoundaryElement.unitSegmentCurve t‖ : ℝ) : ℂ)) =
        fun t : ℝ ↦ Complex.log ((t : ℂ) - (-1 : ℂ)) :=
      funext fun t ↦ by
        rw [(unitSegment_deriv_aux t).2.2, hx_eq, (unitSegment_deriv_aux t).1]; simp
    have hcont : ContinuousOn (fun s : ℝ ↦ Complex.log ((s : ℂ) - (-1 : ℂ))) (uIcc 0 1) :=
      fun t ht ↦ ContinuousAt.comp_continuousWithinAt (g := Complex.log)
        (f := fun s : ℝ ↦ (s : ℂ) - (-1 : ℂ))
        (Complex.differentiableAt_log (hslit t ht)).continuousAt
        ((Complex.continuous_ofReal.continuousOn.sub continuousOn_const) t ht)
    rw [hfn_eq]; exact hcont.intervalIntegrable
  rw [singleLayerPot_eq_re_complexLog hγ' hint]
  have hint_eq :
      (∫ t in (0 : ℝ)..1,
        Complex.log (BoundaryElement.toComplex (BoundaryElement.unitSegmentCurve t) -
          BoundaryElement.toComplex !₂[-1, 0]) *
          ((((1 : ℝ) * ‖deriv BoundaryElement.unitSegmentCurve t‖ : ℝ) : ℂ) /
            BoundaryElement.toComplex (deriv BoundaryElement.unitSegmentCurve t)) *
          BoundaryElement.toComplex (deriv BoundaryElement.unitSegmentCurve t)) =
      monomialLogContour
        (BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve)
        (fun t ↦ Complex.log
          ((BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve) t - (-1))) 0 1 0 := by
    rw [monomialLogContour_zero]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [(unitSegment_deriv_aux t).1, (unitSegment_deriv_aux t).2.1, hx_eq,
        deriv_toComplex_comp, (unitSegment_deriv_aux t).2.1]
      simp [Function.comp_apply]
  rw [hint_eq, monomialLogContour_unitSegment_neg_one_zero]
  have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by rw [Complex.log_re]; norm_num
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.one_re, hlog2]; ring

/-- Concrete unit-segment witness for the 1-D double-layer potential with constant density `1` at
the collinear point $x = (-1, 0)$: the double-layer potential vanishes identically. -/
theorem doubleLayerPot_unitSegment_const_one_collinear :
    doubleLayerPot BoundaryElement.unitSegmentCurve (fun _ ↦ 1) 0 1 !₂[-1, 0] = 0 := by
  have hx_eq : BoundaryElement.toComplex !₂[(-1 : ℝ), 0] = (-1 : ℂ) := by
    apply Complex.ext <;> simp
  have hx : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) ≠ BoundaryElement.toComplex !₂[-1, 0] := by
    rw [uIcc_of_le zero_le_one, hx_eq]; intro t ht h0
    have hre := congrArg Complex.re h0
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre; linarith [ht.1]
  rw [doubleLayerPot_unitSegment_const_one_eq_im !₂[-1, 0] hx, hx_eq,
    monomialCauchyContour_unitSegment_neg_one_zero,
    show Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)],
    Complex.ofReal_im, zero_div]

/-- Nonzero concrete unit-segment witness for the 1-D double-layer potential with constant density
`1` at the off-axis point $x = (0, 1)$: the subtended angle $\pi / 4$ gives value `1 / 8`. -/
theorem doubleLayerPot_unitSegment_const_one_offAxis :
    doubleLayerPot BoundaryElement.unitSegmentCurve (fun _ ↦ 1) 0 1 !₂[0, 1] = 1 / 8 := by
  have hx_eq : BoundaryElement.toComplex !₂[(0 : ℝ), 1] = Complex.I := by
    apply Complex.ext <;> simp
  have hcomp : BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve = fun t : ℝ ↦ (t : ℂ) :=
    funext fun t ↦ (unitSegment_deriv_aux t).2.2
  have hslit : ∀ t ∈ uIcc (0 : ℝ) 1,
      (BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve) t - Complex.I ∈
        Complex.slitPlane := fun t _ ↦ by
    rw [hcomp, Complex.mem_slitPlane_iff]; right; simp
  have hx : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) ≠ BoundaryElement.toComplex !₂[0, 1] := fun t ht ↦ by
    rw [hx_eq]; have h := hslit t ht; rw [hcomp] at h
    exact sub_ne_zero.mp (Complex.slitPlane_ne_zero h)
  have hcd : ContDiffOn ℝ 1 (BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve)
      (uIcc 0 1) := by rw [hcomp]; exact Complex.ofRealCLM.contDiff.contDiffOn
  rw [doubleLayerPot_unitSegment_const_one_eq_im !₂[0, 1] hx, hx_eq,
    monomialCauchyContour_zero_eq_log_sub_of_contDiffOn hcd hslit, hcomp]
  have harg1 : Complex.arg ((1 : ℂ) - Complex.I) = -(Real.pi / 4) := by
    have h1 : ((1 : ℂ) - Complex.I) =
        ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
      Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr]
    constructor <;> linarith [Real.pi_pos]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_sub, Complex.sub_im, Complex.log_im,
    harg1, Complex.arg_neg_I]
  field_simp [Real.pi_ne_zero]; ring

/-! #### Affine Vandermonde Reduction on Straight Line Segments -/

/-- Upper-triangular binomial scaling-shift matrix $A(m, h) \in \mathbb{C}^{n \times n}$ with
entries $A(m, h)_{k, j} = \binom{j}{k} h^k m^{j - k}$ (vanishing for $k > j$), realizing the
change of basis from monomials $z^j$ on a straight segment $z(t) = m + h t$ to reference monomials
$t^k$ on $[-1, 1]$. -/
def affineVandermondeTransform {n : ℕ} (m h : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j ↦ ((j : ℕ).choose (k : ℕ) : ℂ) * h ^ (k : ℕ) * m ^ ((j : ℕ) - (k : ℕ))

/-- Definitional expansion of `affineVandermondeTransform`. -/
theorem affineVandermondeTransform_def {n : ℕ} (m h : ℂ) (k j : Fin n) :
    affineVandermondeTransform (n := n) m h k j =
      ((j : ℕ).choose (k : ℕ) : ℂ) * h ^ (k : ℕ) * m ^ ((j : ℕ) - (k : ℕ)) := rfl

@[simp, grind =]
theorem affineVandermondeTransform_apply {n : ℕ} (m h : ℂ) (k j : Fin n) :
    affineVandermondeTransform (n := n) m h k j =
      ((j : ℕ).choose (k : ℕ) : ℂ) * h ^ (k : ℕ) * m ^ ((j : ℕ) - (k : ℕ)) := rfl

/-- `affineVandermondeTransform m h` is upper triangular. -/
theorem affineVandermondeTransform_isUpperTriangular {n : ℕ} (m h : ℂ) :
    (affineVandermondeTransform (n := n) m h).IsUpperTriangular := by
  intro k j hjk; change (j : ℕ) < (k : ℕ) at hjk
  rw [affineVandermondeTransform_def, Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul,
    zero_mul]

/-- The diagonal entries of `affineVandermondeTransform m h` are the powers $h^j$. -/
theorem affineVandermondeTransform_diag {n : ℕ} (m h : ℂ) (j : Fin n) :
    affineVandermondeTransform (n := n) m h j j = h ^ (j : ℕ) := by simp

/-- Exact determinant of `affineVandermondeTransform m h`:
$\det A(m, h) = \prod_{j=0}^{n-1} h^j$. -/
theorem det_affineVandermondeTransform {n : ℕ} (m h : ℂ) :
    (affineVandermondeTransform (n := n) m h).det = ∏ j : Fin n, h ^ (j : ℕ) := by
  rw [Matrix.det_of_isUpperTriangular (affineVandermondeTransform_isUpperTriangular m h)]
  exact Finset.prod_congr rfl fun j _ ↦ affineVandermondeTransform_diag m h j

/-- At the identity affine map ($m = 0, h = 1$), `affineVandermondeTransform 0 1` is the identity
matrix. -/
theorem affineVandermondeTransform_zero_one {n : ℕ} :
    affineVandermondeTransform (n := n) 0 1 = 1 := by
  ext k j; rw [affineVandermondeTransform_def, Matrix.one_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [hkj, ↓reduceIte]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]

private lemma sum_pow_mul_affineVandermondeTransform {n : ℕ} (m h s : ℂ) (j : Fin n) :
    ∑ k : Fin n, s ^ (k : ℕ) * affineVandermondeTransform m h k j = (m + h * s) ^ (j : ℕ) := by
  have hsum_fin :
      (∑ k : Fin n, s ^ (k : ℕ) * affineVandermondeTransform m h k j) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ (j : ℕ)),
          s ^ (k : ℕ) * affineVandermondeTransform m h k j := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
    rw [affineVandermondeTransform_def, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul,
      zero_mul, mul_zero]
  rw [hsum_fin, add_comm m (h * s), add_pow]; symm
  refine Finset.sum_nbij' (fun k ↦ if hk : k < n then ⟨k, hk⟩ else j) (fun k ↦ (k : ℕ))
    (fun k hk ↦ by
      have hkle : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hklt : k < n := by omega
      simp only [hklt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkle)
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using hk)))
    (fun k hk ↦ by
      have hkle : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hklt : k < n := by omega
      simp only [hklt, ↓reduceDIte])
    (fun k _ ↦ by ext; simp only [k.isLt, ↓reduceDIte])
    (fun k hk ↦ by
      have hkle : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hklt : k < n := by omega
      simp only [hklt, ↓reduceDIte, affineVandermondeTransform_def, mul_pow]; ring)

private lemma vandermonde_affine_complex_eq {n : ℕ} (m h : ℂ) (t : Fin n → ℂ) :
    Matrix.vandermonde (fun i ↦ m + h * t i) =
      Matrix.vandermonde t * affineVandermondeTransform m h := by
  ext i j; rw [Matrix.vandermonde_apply, Matrix.mul_apply]
  simpa only [Matrix.vandermonde_apply] using
    (sum_pow_mul_affineVandermondeTransform m h (t i) j).symm

/-- **Affine Vandermonde factorization** on a straight line segment $z(t) = m + h t$:
the complex Vandermonde matrix at nodes $m + h t_i$ factors as the reference Vandermonde matrix at
$t_i$ multiplied on the right by the upper-triangular matrix `affineVandermondeTransform m h`. -/
theorem vandermonde_affine_eq {n : ℕ} (m h : ℂ) (t : Fin n → ℝ) :
    Matrix.vandermonde (fun i ↦ m + h * (t i : ℂ)) =
      Matrix.vandermonde (fun i ↦ (t i : ℂ)) * affineVandermondeTransform m h :=
  vandermonde_affine_complex_eq m h (fun i ↦ (t i : ℂ))

/-- Composition law of `affineVandermondeTransform`:
$A(m_1, h_1)\,A(m_2, h_2) = A(m_2 + h_2 m_1, h_2 h_1)$. -/
theorem affineVandermondeTransform_mul {n : ℕ} (m₁ h₁ m₂ h₂ : ℂ) :
    affineVandermondeTransform (n := n) m₁ h₁ * affineVandermondeTransform (n := n) m₂ h₂ =
      affineVandermondeTransform (n := n) (m₂ + h₂ * m₁) (h₂ * h₁) := by
  let t : Fin n → ℂ := fun i ↦ (i : ℂ)
  have hdet : (Matrix.vandermonde t).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (Fin.ext (Nat.cast_injective heq))
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)).mul_left_cancel
  rw [← Matrix.mul_assoc, ← vandermonde_affine_complex_eq, ← vandermonde_affine_complex_eq,
    ← vandermonde_affine_complex_eq]
  congr 1; funext i; ring

/-- Right inverse of `affineVandermondeTransform m h` when $h \ne 0$. -/
theorem affineVandermondeTransform_mul_inv {n : ℕ} {m h : ℂ} (hh : h ≠ 0) :
    affineVandermondeTransform (n := n) m h * affineVandermondeTransform (n := n) (-m / h) h⁻¹ =
      1 := by
  rw [affineVandermondeTransform_mul, inv_mul_cancel₀ hh]
  have hm : -m / h + h⁻¹ * m = 0 := by field_simp [hh]; ring
  rw [hm, affineVandermondeTransform_zero_one]

/-- Left inverse of `affineVandermondeTransform m h` when $h \ne 0$. -/
theorem affineVandermondeTransform_inv_mul {n : ℕ} {m h : ℂ} (hh : h ≠ 0) :
    affineVandermondeTransform (n := n) (-m / h) h⁻¹ * affineVandermondeTransform (n := n) m h =
      1 := by
  rw [affineVandermondeTransform_mul, mul_inv_cancel₀ hh]
  have hm : m + h * (-m / h) = 0 := by field_simp [hh]; ring
  rw [hm, affineVandermondeTransform_zero_one]

/-- Invertibility of `affineVandermondeTransform m h` whenever $h \ne 0$. -/
theorem isUnit_affineVandermondeTransform {n : ℕ} {m h : ℂ} (hh : h ≠ 0) :
    IsUnit (affineVandermondeTransform (n := n) m h) :=
  ⟨⟨affineVandermondeTransform m h, affineVandermondeTransform (-m / h) h⁻¹,
    affineVandermondeTransform_mul_inv hh, affineVandermondeTransform_inv_mul hh⟩, rfl⟩

/-- Linear-system reduction on a straight line segment: solving the Vandermonde system at
$z_i = m + h t_i$ is equivalent to solving the reference Vandermonde system at $t_i$ for
$d = A(m, h) c$ (enabling $O(n^2)$ reuse of a pre-factored reference Vandermonde matrix). -/
theorem vandermonde_affine_mulVec_iff {n : ℕ} (m h : ℂ) (t : Fin n → ℝ) (c rhs : Fin n → ℂ) :
    Matrix.vandermonde (fun i ↦ m + h * (t i : ℂ)) *ᵥ c = rhs ↔
      Matrix.vandermonde (fun i ↦ (t i : ℂ)) *ᵥ (affineVandermondeTransform m h *ᵥ c) = rhs := by
  rw [vandermonde_affine_eq, Matrix.mulVec_mulVec]

/-- Centered-basis polynomial identity: when $h \ne 0$, transforming global monomial coefficients
$c$ via $d = A(m, h)\,c$ preserves polynomial evaluation in the centered-scaled basis
$\sum_k d_k ((z - m) / h)^k = \sum_j c_j z^j$ for every $z \in \mathbb{C}$. -/
theorem centeredBasis_eval_eq_monomial_eval {n : ℕ} {m h : ℂ} (hh : h ≠ 0)
    (c : Fin n → ℂ) (z : ℂ) :
    ∑ k : Fin n, (affineVandermondeTransform m h *ᵥ c) k * ((z - m) / h) ^ (k : ℕ) =
      ∑ j : Fin n, c j * z ^ (j : ℕ) := by
  set s : ℂ := (z - m) / h
  have hz : m + h * s = z := by dsimp only [s]; field_simp [hh]; ring
  calc ∑ k : Fin n, (affineVandermondeTransform m h *ᵥ c) k * s ^ (k : ℕ)
      = ∑ k : Fin n, (∑ j : Fin n, affineVandermondeTransform m h k j * c j) * s ^ (k : ℕ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec, dotProduct]
    _ = ∑ k : Fin n, ∑ j : Fin n, c j * (s ^ (k : ℕ) * affineVandermondeTransform m h k j) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n, c j * ∑ k : Fin n, s ^ (k : ℕ) * affineVandermondeTransform m h k j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin n, c j * z ^ (j : ℕ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sum_pow_mul_affineVandermondeTransform, hz]

/-- Inverse centered-basis conversion: given centered-basis coefficients $d$ obtained from the
reference Vandermonde system on $[-1, 1]$, setting $c = A(-m / h, h^{-1})\,d$ recovers the global
monomial expansion $\sum_j c_j z^j = \sum_k d_k ((z - m) / h)^k$ for every $z \in \mathbb{C}$. -/
theorem monomial_eval_eq_centeredBasis_eval {n : ℕ} {m h : ℂ} (hh : h ≠ 0)
    (d : Fin n → ℂ) (z : ℂ) :
    ∑ j : Fin n, (affineVandermondeTransform (-m / h) h⁻¹ *ᵥ d) j * z ^ (j : ℕ) =
      ∑ k : Fin n, d k * ((z - m) / h) ^ (k : ℕ) := by
  have h := centeredBasis_eval_eq_monomial_eval (m := m) hh
    (affineVandermondeTransform (-m / h) h⁻¹ *ᵥ d) z
  rw [Matrix.mulVec_mulVec, affineVandermondeTransform_mul_inv hh, Matrix.one_mulVec] at h
  exact h.symm

/-- Joint-hypothesis non-vacuity witness for the Helsing–Ojala recurrence and polynomial contour
expansions on the unit segment $\gamma(t) = (t : \mathbb{C})$, $t \in [0, 1]$, at $x = -1$:
simultaneously verifies every hypothesis of `helsingOjala_recurrence`, `polyCauchyContour_eq_sum`,
and `polyLogContour_eq_sum_cauchy`, along with the explicit $k = 0$ values
`monomialCauchyContour = Complex.log 2` and `monomialLogContour = 2 * Complex.log 2 - 1`. -/
theorem helsingOjala_recurrence_unitSegment_witness (n : ℕ) (c : ℕ → ℂ) :
    let γ : ℝ → ℂ := BoundaryElement.toComplex ∘ BoundaryElement.unitSegmentCurve
    ContinuousOn γ (uIcc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), DifferentiableAt ℝ γ t) ∧
      IntervalIntegrable (deriv γ) volume (0 : ℝ) 1 ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, γ t - (-1 : ℂ) ∈ Complex.slitPlane) ∧
      (∀ t ∈ uIcc (0 : ℝ) 1, γ t ≠ (-1 : ℂ)) ∧
      monomialCauchyContour γ 0 1 (-1) 0 = Complex.log 2 ∧
      monomialLogContour γ (fun t ↦ Complex.log (γ t - (-1))) 0 1 0 =
        2 * Complex.log 2 - 1 ∧
      (∫ t in (0 : ℝ)..1,
          ((∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) / (γ t - (-1))) * deriv γ t) =
        ∑ k ∈ Finset.range (n + 1),
          c k * monomialCauchyContour γ 0 1 (-1) k ∧
      (∫ t in (0 : ℝ)..1,
          Complex.log (γ t - (-1)) * (∑ k ∈ Finset.range (n + 1), c k * (γ t) ^ k) *
            deriv γ t) =
        ∑ k ∈ Finset.range (n + 1),
          c k * ((((γ 1) ^ (k + 1) * Complex.log (γ 1 - (-1)) -
              (γ 0) ^ (k + 1) * Complex.log (γ 0 - (-1))) -
            monomialCauchyContour γ 0 1 (-1) (k + 1)) / (k + 1 : ℂ)) := by
  intro γ
  have hcomp : γ = fun t : ℝ ↦ (t : ℂ) := funext fun t ↦ (unitSegment_deriv_aux t).2.2
  have hcont : ContinuousOn γ (uIcc (0 : ℝ) 1) := by
    rw [hcomp]; exact Complex.continuous_ofReal.continuousOn
  have hdiff : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), DifferentiableAt ℝ γ t := by
    rw [hcomp]; intro t _; exact Complex.ofRealCLM.differentiableAt
  have hint : IntervalIntegrable (deriv γ) volume (0 : ℝ) 1 := by
    have hderiv_eq : deriv γ = fun _ : ℝ ↦ (1 : ℂ) := by
      rw [hcomp]
      funext t
      exact ((hasDerivAt_id (t : ℂ)).comp_ofReal).deriv
    rw [hderiv_eq]; exact intervalIntegrable_const
  have hslit : ∀ t ∈ uIcc (0 : ℝ) 1, γ t - (-1 : ℂ) ∈ Complex.slitPlane := by
    rw [hcomp, uIcc_of_le zero_le_one]
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re]
    linarith [ht.1]
  have hne : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ≠ (-1 : ℂ) := fun t ht ↦
    sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
  exact ⟨hcont, hdiff, hint, hslit, hne,
    monomialCauchyContour_unitSegment_neg_one_zero,
    monomialLogContour_unitSegment_neg_one_zero,
    polyCauchyContour_eq_sum n c hcont hint hne,
    polyLogContour_eq_sum_cauchy n c hcont hdiff hint hslit⟩

/-! #### Straight-Segment and Curved-Arc Branch-Cut Geometry -/

/-- Parametrization of the closed real segment `segment ℝ zₐ z_b` in $\mathbb{C}$ as the image
of `Set.uIcc (0 : ℝ) 1` under $t \mapsto (1 - t) z_a + t z_b$. -/
theorem segment_eq_image_lineMap (zₐ z_b : ℂ) :
    segment ℝ zₐ z_b = (fun t : ℝ ↦ (1 - t) * zₐ + t * z_b) '' Set.uIcc (0 : ℝ) 1 := by
  rw [_root_.segment_eq_image ℝ zₐ z_b, uIcc_of_le zero_le_one]
  refine Set.image_congr fun t _ ↦ ?_
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]

/-- Characterization of the principal complex logarithm branch cut $(-\infty, 0]$:
$z - x \notin \mathrm{slitPlane}$ if and only if $x = z + r$ for some real $r \ge 0$. -/
theorem notMem_slitPlane_sub_iff (z x : ℂ) :
    z - x ∉ Complex.slitPlane ↔ ∃ r : ℝ, 0 ≤ r ∧ x = z + (r : ℂ) := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨(x - z).re, ?_, ?_⟩
    · simp only [Complex.sub_re] at hre ⊢; linarith
    · apply Complex.ext
      · simp
      · simp only [Complex.sub_im] at him
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        linarith
  · rintro ⟨r, hr, rfl⟩
    simp [hr]

/-- If the ray $\{z(t) + r : t \in [0, 1], r \ge 0\}$ emitted in the $+1$ direction from the
straight segment $z(t) = (1 - t) z_a + t z_b$ avoids $x$, then $z(t) - x$ lies in
`Complex.slitPlane` for every $t \in [0, 1]$. -/
theorem straightSegment_slitPlane_of_notMem_ray {zₐ z_b x : ℂ}
    (hray : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r →
      x ≠ ((1 - t) * zₐ + t * z_b) + (r : ℂ)) :
    ∀ t ∈ Set.uIcc (0 : ℝ) 1, ((1 - t) * zₐ + t * z_b) - x ∈ Complex.slitPlane := by
  intro t ht
  by_contra hnot
  obtain ⟨r, hr, hxeq⟩ := (notMem_slitPlane_sub_iff _ x).mp hnot
  exact hray t ht r hr hxeq

/-- **Rotated Helsing–Ojala branch-cut theorem**: for any non-degenerate straight segment
$[z_a, z_b]$ ($z_a \ne z_b$) and any point $x \notin \mathrm{segment}\,\mathbb{R}\,z_a\,z_b$,
there exists a nonzero rotation/scaling factor $u \in \{\pm(z_b - z_a)\}$ such that the rotated
segment $((1 - t) z_a + t z_b - x) / u$ lies entirely in `Complex.slitPlane` (so the principal
branch cut aligns with the straight segment $[z_a, z_b]$ itself). -/
theorem straightSegment_rotated_slitPlane_of_notMem_segment {zₐ z_b x : ℂ}
    (hne : zₐ ≠ z_b) (hx : x ∉ segment ℝ zₐ z_b) :
    ∃ u : ℂ, u ≠ 0 ∧
      ∀ t ∈ Set.uIcc (0 : ℝ) 1, (((1 - t) * zₐ + t * z_b) - x) / u ∈ Complex.slitPlane := by
  have hd : z_b - zₐ ≠ 0 := sub_ne_zero.mpr hne.symm
  set w : ℂ := (x - zₐ) / (z_b - zₐ)
  have hnot_uIcc : w ∉ (fun t : ℝ ↦ (t : ℂ)) '' Set.uIcc (0 : ℝ) 1 := by
    rintro ⟨t, ht, hwt⟩
    apply hx
    rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    have hmul : x - zₐ = (t : ℂ) * (z_b - zₐ) := by
      have hw' : (t : ℂ) = (x - zₐ) / (z_b - zₐ) := hwt
      rw [hw', div_mul_cancel₀ _ hd]
    linear_combination -hmul
  rw [uIcc_of_le zero_le_one] at hnot_uIcc
  by_cases hre : w.re < 0
  · refine ⟨z_b - zₐ, hd, fun t ht ↦ ?_⟩
    rw [uIcc_of_le zero_le_one] at ht
    by_contra hnot
    have hnot' : (((1 - t) * zₐ + t * z_b - x) / (z_b - zₐ)) - 0 ∉ Complex.slitPlane := by
      simpa only [sub_zero] using hnot
    obtain ⟨r, hr, hdiv_zero⟩ := (notMem_slitPlane_sub_iff _ 0).mp hnot'
    have hdiv_eq : ((1 - t) * zₐ + t * z_b - x) / (z_b - zₐ) = -(r : ℂ) := by
      linear_combination -hdiv_zero
    have hdiv_pos : ((1 - t) * zₐ + t * z_b - x) / (z_b - zₐ) = (t : ℂ) - w := by
      have hnum : (1 - t) * zₐ + t * z_b - x = (t : ℂ) * (z_b - zₐ) - (x - zₐ) := by ring
      rw [hnum, sub_div, mul_div_cancel_right₀ _ hd]
    have hw_eq : w = ((t + r : ℝ) : ℂ) := by
      have hsub : (t : ℂ) - w = -(r : ℂ) := hdiv_pos ▸ hdiv_eq
      push_cast
      linear_combination -hsub
    have hre_w : w.re = t + r := by rw [hw_eq, Complex.ofReal_re]
    linarith [ht.1]
  · push Not at hre
    refine ⟨-(z_b - zₐ), neg_ne_zero.mpr hd, fun t ht ↦ ?_⟩
    rw [uIcc_of_le zero_le_one] at ht
    by_contra hnot
    have hnot' : (((1 - t) * zₐ + t * z_b - x) / (-(z_b - zₐ))) - 0 ∉ Complex.slitPlane := by
      simpa only [sub_zero] using hnot
    obtain ⟨r, hr, hdiv_zero⟩ := (notMem_slitPlane_sub_iff _ 0).mp hnot'
    have hdiv_eq : ((1 - t) * zₐ + t * z_b - x) / (-(z_b - zₐ)) = -(r : ℂ) := by
      linear_combination -hdiv_zero
    have hdiv_neg :
        ((1 - t) * zₐ + t * z_b - x) / (-(z_b - zₐ)) =
          w - (t : ℂ) := by
      have hnum : (1 - t) * zₐ + t * z_b - x = -((x - zₐ) - (t : ℂ) * (z_b - zₐ)) := by ring
      rw [hnum, neg_div_neg_eq, sub_div, mul_div_cancel_right₀ _ hd]
    have hw_eq : w = ((t - r : ℝ) : ℂ) := by
      have hsub : w - (t : ℂ) = -(r : ℂ) := hdiv_neg ▸ hdiv_eq
      push_cast
      linear_combination hsub
    have hre_w : w.re = t - r := by rw [hw_eq, Complex.ofReal_re]
    exact hnot_uIcc ⟨t - r, ⟨by linarith, by linarith [ht.2]⟩, hw_eq.symm⟩

/-- **Curved-arc branch-cut rotation criterion** (Section 2.2 / Section 4.2 edge-integration
support): if a nonzero complex rotation/scaling factor $u$ pushes the shifted curve
$(\gamma(t) - x) / u$ into the open right half-plane $\Re((\gamma(t) - x) / u) > 0$ along
`Set.uIcc a b` (pushing the principal logarithm branch cut $(-\infty, 0]$ behind the curved edge),
then $(\gamma(t) - x) / u \in \mathrm{Complex.slitPlane}$ for every $t \in [a, b]$. -/
theorem curvedArc_rotated_slitPlane_of_re_pos {γ : ℝ → ℂ} {a b : ℝ} {x u : ℂ}
    (hre : ∀ t ∈ Set.uIcc a b, 0 < ((γ t - x) / u).re) :
    ∀ t ∈ Set.uIcc a b, (γ t - x) / u ∈ Complex.slitPlane :=
  fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hre t ht))

/-- Non-vacuity witness for curved-arc branch-cut rotation (Section 2.2 / Section 4.2
edge-integration support): along the unit quarter-circle $\gamma(t) = e^{i t}$
($t \in [0, \pi/2]$) at target $x = 2$, the unrotated difference $\gamma(0) - x = -1$ lies on the
principal branch cut, whereas rotating by $u = -1$ pushes $(\gamma(t) - x) / u$ strictly into the
right half-plane and hence into `Complex.slitPlane` across the entire arc. -/
theorem curvedArc_rotated_slitPlane_quarterCircle_witness :
    let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
    let x : ℂ := 2
    γ 0 - x ∉ Complex.slitPlane ∧
      ∃ u : ℂ, u ≠ 0 ∧ ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        (γ t - x) / u ∈ Complex.slitPlane := by
  intro γ x
  refine ⟨?_, -1, neg_ne_zero.mpr one_ne_zero, curvedArc_rotated_slitPlane_of_re_pos fun t _ ↦ ?_⟩
  · dsimp only [γ, x]
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not]
    simp
  · dsimp only [γ, x]
    rw [div_neg, div_one, neg_sub, Complex.sub_re, Complex.re_ofNat, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith [Real.cos_le_one t]

end HelsingOjala

end Papers.arxiv_2208_10443
