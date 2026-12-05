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

public import Papers.arxiv_2208_10443.GreenIdentity

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Complex Layer-Potential Kernel Identities and Monomial Contour Recurrences

Complex single- and double-layer potential representations and monomial Cauchy and logarithmic
contour recurrences supporting Section 2.2 of `arXiv:2208.10443v4`
(`test225.tex`). All declarations live in
`namespace Papers.arxiv_2208_10443`.

## Main declarations

* **Complex layer-potential kernel identities**: `doubleLayerKernel_clockwiseRot2D_eq_re_div`,
  `doubleLayerKernel_mul_speed_eq_re_div`, `intervalIntegral_doubleLayerKernel_eq_neg_re`,
  `singleLayerKernel_eq_neg_re_log`, `intervalIntegral_neg_singleLayerKernel_eq_re`.
* **Monomial Cauchy and logarithmic contour recurrences**: `monomialCauchyContour`,
  `monomialCauchyContour_zero_eq_log_sub`, `monomialCauchyContour_zero_eq_log_sub_of_contDiffOn`,
  `monomialCauchyContour_succ`, `monomialCauchyContour_succ_of_contDiffOn`,
  `monomialCauchyContour_eq_binomial_sum`, `monomialLogContour`, `monomialLogContour_eq`,
  `monomialLogContour_complexLog_eq`, `monomialLogContour_complexLog_eq_of_contDiffOn`.
* **Unit-segment witnesses**: `monomialCauchyContour_unitSegment_neg_one_zero`,
  `monomialCauchyContour_unitSegment_neg_one_one`, `monomialLogContour_unitSegment_neg_one_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_10443

open BoundaryElement MeasureTheory Set
open scoped Topology

/-! ### Section 1: Complex Layer-Potential Kernel Identities -/

section ComplexLayerKernels

/-- Complex Cauchy representation of `doubleLayerKernel x y (clockwiseRot2D v)`. -/
theorem doubleLayerKernel_clockwiseRot2D_eq_re_div
    (x y v : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y (clockwiseRot2D v) =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex y - toComplex x) * toComplex v)).re := by
  rw [doubleLayerKernel_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, ← norm_toComplex_sub, norm_sub_rev, Complex.sq_norm]
  set z := toComplex y - toComplex x
  have hz_re : z.re = y 0 - x 0 := by simp [z]
  have hz_im : z.im = y 1 - x 1 := by simp [z]
  have hpiI : (1 / (2 * Real.pi * Complex.I) : ℂ) =
      -((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hpiI, one_div z, Complex.inv_def]
  simp only [PiLp.sub_apply, star_trivial, clockwiseRot2D_apply_zero, clockwiseRot2D_apply_one,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    toComplex_re, toComplex_im, hz_re, hz_im]
  ring

/-- Complex double-layer kernel identity with speed factor `‖v‖`. -/
theorem doubleLayerKernel_mul_speed_eq_re_div
    (x y v : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y (outerUnitNormalParam (fun _ ↦ v) 0) * ‖v‖ =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex y - toComplex x) * toComplex v)).re := by
  have hlhs :
      doubleLayerKernel x y (outerUnitNormalParam (fun _ ↦ v) 0) * ‖v‖ =
        doubleLayerKernel x y (clockwiseRot2D v) := by
    have hsmul := curveSpeed_smul_outerUnitNormalParam (fun _ ↦ v) 0
    rw [curveSpeed_def] at hsmul
    rw [← hsmul, doubleLayerKernel_def, doubleLayerKernel_def, inner_smul_right]
    ring
  rw [hlhs, doubleLayerKernel_clockwiseRot2D_eq_re_div]

/-- Interval-integral complex Cauchy representation of the parametrized double-layer potential. -/
theorem intervalIntegral_doubleLayerKernel_eq_neg_re
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hint : IntervalIntegrable
      (fun t ↦ ((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t))
      volume a b) :
    (∫ t in a..b,
        φ t * doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
          curveSpeed (deriv γ) t) =
      -((1 / (2 * Real.pi * Complex.I)) *
          ∫ t in a..b,
            ((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)).re := by
  have hre_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by simp
  have hpt : ∀ t : ℝ,
      φ t * doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
          curveSpeed (deriv γ) t =
        RCLike.re (-((1 / (2 * Real.pi * Complex.I)) *
          (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)))) := by
    intro t
    have hdl : doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
        curveSpeed (deriv γ) t =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex (γ t) - toComplex x) * toComplex (deriv γ t))).re := by
      rw [curveSpeed_def]
      exact doubleLayerKernel_mul_speed_eq_re_div x (γ t) (deriv γ t)
    have hmul :
        (1 / (2 * Real.pi * Complex.I)) *
            (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)) =
          (φ t : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
            (1 / (toComplex (γ t) - toComplex x) * toComplex (deriv γ t))) := by
      ring
    simp only [RCLike.re_eq_complex_re]
    rw [mul_assoc, hdl, hmul, Complex.neg_re, hre_ofReal_mul]
    ring
  simp_rw [hpt]
  have hint' : IntervalIntegrable
      (fun t ↦ -((1 / (2 * Real.pi * Complex.I)) *
        (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t))))
      volume a b := (hint.const_mul (1 / (2 * Real.pi * Complex.I))).neg
  rw [intervalIntegral.intervalIntegral_re hint', intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]
  rfl

/-- Complex logarithmic representation of `singleLayerKernel`. -/
theorem singleLayerKernel_eq_neg_re_log (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y =
      -(1 / (2 * Real.pi)) * (Complex.log (toComplex y - toComplex x)).re := by
  rw [singleLayerKernel_def, Complex.log_re, norm_sub_rev, norm_toComplex_sub]

/-- Curve-integral complex logarithmic representation of the single-layer potential. -/
theorem intervalIntegral_neg_singleLayerKernel_eq_re
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hγ' : ∀ t ∈ uIcc a b, deriv γ t ≠ 0)
    (hint : IntervalIntegrable
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) * ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ))
      volume a b) :
    (∫ t in a..b, (-singleLayerKernel x (γ t)) * ψ t * ‖deriv γ t‖) =
      (1 / (2 * Real.pi)) *
        (∫ t in a..b,
          Complex.log (toComplex (γ t) - toComplex x) *
            (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) *
            toComplex (deriv γ t)).re := by
  have heq_c : EqOn
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) *
        (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) * toComplex (deriv γ t))
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) * ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ))
      (uIcc a b) := fun t ht ↦ by
    have hne : toComplex (deriv γ t) ≠ 0 :=
      fun h0 ↦ hγ' t ht (toComplex_injective (h0.trans toComplex_zero.symm))
    dsimp only
    rw [mul_assoc, div_mul_cancel₀ _ hne]
  have hint_re :
      (∫ t in a..b,
        Complex.log (toComplex (γ t) - toComplex x) *
          (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) *
          toComplex (deriv γ t)).re =
      ∫ t in a..b,
        RCLike.re (Complex.log (toComplex (γ t) - toComplex x) *
          ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_congr heq_c]
    exact (intervalIntegral.intervalIntegral_re hint).symm
  rw [hint_re, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [RCLike.re_eq_complex_re, singleLayerKernel_eq_neg_re_log, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end ComplexLayerKernels

/-! ### Section 2: Monomial Cauchy and Logarithmic Contour Integral Recurrences -/

section MonomialContourRecurrences

/-- The monomial Cauchy contour integral
$I_k(\gamma, a, b; z) = \int_a^b \frac{\gamma(t)^k}{\gamma(t) - z}\,\gamma'(t)\,dt$. -/
noncomputable def monomialCauchyContour
    (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  ∫ t in a..b, (γ t) ^ k / (γ t - z) * deriv γ t

/-- Definitional expansion of `monomialCauchyContour`. -/
theorem monomialCauchyContour_def (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) (k : ℕ) :
    monomialCauchyContour γ a b z k =
      ∫ t in a..b, (γ t) ^ k / (γ t - z) * deriv γ t := rfl

@[simp, grind =]
theorem monomialCauchyContour_zero (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    monomialCauchyContour γ a b z 0 = ∫ t in a..b, 1 / (γ t - z) * deriv γ t := by
  simp [monomialCauchyContour_def]

/-- The monomial logarithmic contour integral
$J_k(\gamma, L, a, b) = \int_a^b \gamma(t)^k L(t)\,\gamma'(t)\,dt$. -/
noncomputable def monomialLogContour
    (γ L : ℝ → ℂ) (a b : ℝ) (k : ℕ) : ℂ :=
  ∫ t in a..b, (γ t) ^ k * L t * deriv γ t

/-- Definitional expansion of `monomialLogContour`. -/
theorem monomialLogContour_def (γ L : ℝ → ℂ) (a b : ℝ) (k : ℕ) :
    monomialLogContour γ L a b k =
      ∫ t in a..b, (γ t) ^ k * L t * deriv γ t := rfl

@[simp, grind =]
theorem monomialLogContour_zero (γ L : ℝ → ℂ) (a b : ℝ) :
    monomialLogContour γ L a b 0 = ∫ t in a..b, L t * deriv γ t := by
  simp [monomialLogContour_def]

private lemma curve_reg_of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b)) :
    ContinuousOn γ (uIcc a b) ∧
      (∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t) ∧
      IntervalIntegrable (deriv γ) volume a b := by
  refine ⟨hγ.continuousOn, fun t ht ↦ ?_, ?_⟩
  · exact ((hγ t (Ioo_subset_Icc_self ht)).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
  · rcases eq_or_ne a b with rfl | hab
    · exact IntervalIntegrable.refl
    · have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
      have hint_w : IntervalIntegrable (derivWithin γ (uIcc a b)) volume a b :=
        (hγ.continuousOn_derivWithin hu le_rfl).intervalIntegrable
      have hae : derivWithin γ (uIcc a b) =ᶠ[ae (volume.restrict (uIoc a b))] deriv γ := by
        have hne_ae : ∀ᵐ t ∂volume.restrict (uIoc a b), t ≠ max a b :=
          ae_iff.mpr (measure_mono_null (fun t ht ↦ by simpa using ht)
            (measure_singleton (max a b)))
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hne_ae] with t ht_ioc ht_ne
        exact derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioc.1 (lt_of_le_of_ne ht_ioc.2 ht_ne))
      exact hint_w.congr_ae hae

private lemma hasDerivAt_complex_pow_div {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (m : ℕ) :
    HasDerivAt (fun s ↦ (g s) ^ (m + 1) / (m + 1 : ℂ)) ((g t) ^ m * g') t := by
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (g t) ^ m) (g t) := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) (g t)
  have hC : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ((g t) ^ m) (g t) := by
    have hdiv := hpow.div_const ((m + 1 : ℕ) : ℂ)
    rwa [mul_div_cancel_left₀ _ hm_ne] at hdiv
  have hR := hasDerivAt_iff_isLittleO_nhds_zero.mp
    (hC.complexToReal_fderiv.comp_hasDerivAt t hg)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine hR.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  simp [Function.comp_apply]

private lemma intervalIntegral_pow_mul_deriv
    {γ : ℝ → ℂ} {a b : ℝ} (z : ℂ) (m : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b) :
    ∫ t in a..b, (γ t - z) ^ m * deriv γ t =
      ((γ b - z) ^ (m + 1) - (γ a - z) ^ (m + 1)) / (m + 1 : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ (γ t - z) ^ (m + 1) / (m + 1 : ℂ)
  have hF_cont : ContinuousOn F (uIcc a b) :=
    ((hγ.sub continuousOn_const).pow (m + 1)).div_const _
  have hF_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt F ((γ t - z) ^ m * deriv γ t) t :=
    fun t ht ↦ hasDerivAt_complex_pow_div ((hd t ht).hasDerivAt.sub_const z) m
  have hint_pow : IntervalIntegrable (fun t ↦ (γ t - z) ^ m * deriv γ t) volume a b :=
    hint.continuousOn_mul ((hγ.sub continuousOn_const).pow m)
  have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
    (fun t ht ↦ (hF_deriv t ht).hasDerivWithinAt) hint_pow
  simpa [F, sub_div] using hres

private lemma intervalIntegrable_monomialCauchy_integrand
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    IntervalIntegrable (fun t ↦ (γ t) ^ k / (γ t - z) * deriv γ t) volume a b :=
  hint.continuousOn_mul ((hγ.pow k).div (hγ.sub continuousOn_const)
    fun t ht ↦ sub_ne_zero.mpr (hz t ht))

/-- Base case (`k = 0`) of `monomialCauchyContour` in `Complex.slitPlane`. -/
theorem monomialCauchyContour_zero_eq_log_sub
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b z 0 = Complex.log (γ b - z) - Complex.log (γ a - z) := by
  let F : ℝ → ℂ := fun t ↦ Complex.log (γ t - z)
  have hsub : ContinuousOn (fun s ↦ γ s - z) (uIcc a b) := hγ.sub continuousOn_const
  have hF_cont : ContinuousOn F (uIcc a b) := fun t ht ↦
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun s ↦ γ s - z)
      (Complex.differentiableAt_log (hslit t ht)).continuousAt (hsub t ht)
  have hF_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt F (1 / (γ t - z) * deriv γ t) t := fun t ht ↦ by
    simpa [F, div_eq_mul_inv, mul_comm] using
      ((hd t ht).hasDerivAt.sub_const z).clog_real (hslit t (Ioo_subset_Icc_self ht))
  have hz : ∀ t ∈ uIcc a b, γ t ≠ z :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
  have hint0 := intervalIntegrable_monomialCauchy_integrand 0 hγ hint hz
  simp only [pow_zero] at hint0
  rw [monomialCauchyContour_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
    (fun t ht ↦ (hF_deriv t ht).hasDerivWithinAt) hint0

/-- Specialization of `monomialCauchyContour_zero_eq_log_sub` to `ContDiffOn ℝ 1 γ (uIcc a b)`. -/
theorem monomialCauchyContour_zero_eq_log_sub_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b z 0 = Complex.log (γ b - z) - Complex.log (γ a - z) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialCauchyContour_zero_eq_log_sub hc hd hi hslit

/-- One-step recurrence for `monomialCauchyContour` (`k ↦ k + 1`). -/
theorem monomialCauchyContour_succ
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z (k + 1) =
      z * monomialCauchyContour γ a b z k +
        ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
  have halg : EqOn
      (fun t ↦ (γ t) ^ (k + 1) / (γ t - z) * deriv γ t)
      (fun t ↦ z * ((γ t) ^ k / (γ t - z) * deriv γ t) + (γ t) ^ k * deriv γ t)
      (uIcc a b) := fun t ht ↦ by
    have hne : γ t - z ≠ 0 := sub_ne_zero.mpr (hz t ht)
    dsimp only
    field_simp [hne]
    ring
  have hint_k := intervalIntegrable_monomialCauchy_integrand k hγ hint hz
  have hint_pow : IntervalIntegrable (fun t ↦ (γ t) ^ k * deriv γ t) volume a b :=
    hint.continuousOn_mul (hγ.pow k)
  have hpow_val : ∫ t in a..b, (γ t) ^ k * deriv γ t =
      ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
    simpa only [sub_zero] using intervalIntegral_pow_mul_deriv 0 k hγ hd hint
  rw [monomialCauchyContour_def, intervalIntegral.integral_congr halg,
    intervalIntegral.integral_add (hint_k.const_mul z) hint_pow,
    intervalIntegral.integral_const_mul, ← monomialCauchyContour_def, hpow_val]

/-- Specialization of `monomialCauchyContour_succ` to `ContDiffOn ℝ 1 γ (uIcc a b)`. -/
theorem monomialCauchyContour_succ_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z (k + 1) =
      z * monomialCauchyContour γ a b z k +
        ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialCauchyContour_succ k hc hd hi hz

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℂ} {a b : ℝ} (n : ℕ)
    (hf : ∀ j ∈ Finset.range n, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ j ∈ Finset.range n, f j t) volume a b ∧
      (∫ t in a..b, ∑ j ∈ Finset.range n, f j t) =
        ∑ j ∈ Finset.range n, ∫ t in a..b, f j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hint_n, hval_n⟩ := ih fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hn := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simp_rw [Finset.sum_range_succ]
    exact ⟨hint_n.add hn, by rw [intervalIntegral.integral_add hint_n hn, hval_n]⟩

/-- Shifted binomial expansion of `monomialCauchyContour`. -/
theorem monomialCauchyContour_eq_binomial_sum
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z k =
      z ^ k * monomialCauchyContour γ a b z 0 +
        ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * z ^ (k - (j + 1)) *
            (((γ b - z) ^ (j + 1) - (γ a - z) ^ (j + 1)) / (j + 1 : ℂ)) := by
  have halg : EqOn
      (fun t ↦ (γ t) ^ k / (γ t - z) * deriv γ t)
      (fun t ↦ z ^ k * (1 / (γ t - z) * deriv γ t) +
        ∑ j ∈ Finset.range k,
          ((k.choose (j + 1) : ℂ) * z ^ (k - (j + 1))) * ((γ t - z) ^ j * deriv γ t))
      (uIcc a b) := fun t ht ↦ by
    have hne : γ t - z ≠ 0 := sub_ne_zero.mpr (hz t ht)
    dsimp only
    have hbinom : (γ t) ^ k =
        z ^ k + ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * (γ t - z) ^ (j + 1) * z ^ (k - (j + 1)) := by
      have h1 : (γ t) ^ k = ((γ t - z) + z) ^ k := by rw [sub_add_cancel]
      rw [h1, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
        add_comm]
      exact congrArg (z ^ k + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hbinom, add_div, add_mul, Finset.sum_div, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ (γ t - z) j]
      field_simp [hne]
  have hint0 := intervalIntegrable_monomialCauchy_integrand 0 hγ hint hz
  simp only [pow_zero] at hint0
  have hint_sum : ∀ j ∈ Finset.range k,
      IntervalIntegrable
        (fun t ↦ ((k.choose (j + 1) : ℂ) * z ^ (k - (j + 1))) * ((γ t - z) ^ j * deriv γ t))
        volume a b := fun j _ ↦
    (hint.continuousOn_mul ((hγ.sub continuousOn_const).pow j)).const_mul _
  obtain ⟨hint_sum_fn, hsum_int_eq⟩ := intervalIntegral_sum_range k hint_sum
  rw [monomialCauchyContour_def, intervalIntegral.integral_congr halg,
    intervalIntegral.integral_add (hint0.const_mul (z ^ k)) hint_sum_fn,
    intervalIntegral.integral_const_mul, ← monomialCauchyContour_zero, hsum_int_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_deriv z j hγ hd hint]

private lemma monomialLogContour_eq_of_interior_deriv
    {γ L : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hL_cont : ContinuousOn L (uIcc a b))
    (hL_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt L (deriv γ t / (γ t - z)) t) :
    monomialLogContour γ L a b k =
      (((γ b) ^ (k + 1) * L b - (γ a) ^ (k + 1) * L a) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  let v : ℝ → ℂ := fun t ↦ (γ t) ^ (k + 1) / (k + 1 : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (γ t) ^ k * deriv γ t
  let u' : ℝ → ℂ := fun t ↦ deriv γ t / (γ t - z)
  have hk_ne : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hv_cont : ContinuousOn v (uIcc a b) := (hγ.pow (k + 1)).div_const _
  have hv_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt v (v' t) t :=
    fun t ht ↦ hasDerivAt_complex_pow_div (hd t ht).hasDerivAt k
  have hu'_int : IntervalIntegrable u' volume a b := by
    have heq : u' = fun t ↦ (1 / (γ t - z)) * deriv γ t := funext fun _ ↦ by ring
    rw [heq]
    exact hint.continuousOn_mul
      (continuousOn_const.div (hγ.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hz t ht))
  have hv'_int : IntervalIntegrable v' volume a b := hint.continuousOn_mul (hγ.pow k)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hL_cont hv_cont hL_deriv hv_deriv hu'_int hv'_int
  have hlhs : (∫ t in a..b, L t * v' t) = monomialLogContour γ L a b k := by
    rw [monomialLogContour_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [v']; ring
  have hrhs_int : (∫ t in a..b, u' t * v t) =
      monomialCauchyContour γ a b z (k + 1) / (k + 1 : ℂ) := by
    have hpt : (fun t ↦ u' t * v t) =
        fun t ↦ (1 / (k + 1 : ℂ)) * ((γ t) ^ (k + 1) / (γ t - z) * deriv γ t) :=
      funext fun _ ↦ by dsimp only [u', v]; ring
    rw [hpt, intervalIntegral.integral_const_mul, ← monomialCauchyContour_def]
    ring
  rw [hlhs, hrhs_int] at hibp
  rw [hibp]
  dsimp only [v]
  field_simp [hk_ne]

/-- Integration-by-parts reduction for `monomialLogContour` along any continuous branch `L`. -/
theorem monomialLogContour_eq
    {γ L : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hL : ∀ t ∈ uIcc a b, HasDerivWithinAt L (deriv γ t / (γ t - z)) (uIcc a b) t) :
    monomialLogContour γ L a b k =
      (((γ b) ^ (k + 1) * L b - (γ a) ^ (k + 1) * L a) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) :=
  monomialLogContour_eq_of_interior_deriv k hγ hd hint hz
    (fun t ht ↦ (hL t ht).continuousWithinAt)
    (fun t ht ↦ (hL t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

/-- Specialization of `monomialLogContour_eq` to `Complex.log (γ t - z)` in `Complex.slitPlane`. -/
theorem monomialLogContour_complexLog_eq
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialLogContour γ (fun t ↦ Complex.log (γ t - z)) a b k =
      (((γ b) ^ (k + 1) * Complex.log (γ b - z) - (γ a) ^ (k + 1) * Complex.log (γ a - z)) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  have hz : ∀ t ∈ uIcc a b, γ t ≠ z :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
  have hsub : ContinuousOn (fun s ↦ γ s - z) (uIcc a b) := hγ.sub continuousOn_const
  have hL_cont : ContinuousOn (fun t ↦ Complex.log (γ t - z)) (uIcc a b) := fun t ht ↦
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun s ↦ γ s - z)
      (Complex.differentiableAt_log (hslit t ht)).continuousAt (hsub t ht)
  have hL_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun s ↦ Complex.log (γ s - z)) (deriv γ t / (γ t - z)) t := fun t ht ↦
    ((hd t ht).hasDerivAt.sub_const z).clog_real (hslit t (Ioo_subset_Icc_self ht))
  exact monomialLogContour_eq_of_interior_deriv k hγ hd hint hz hL_cont hL_deriv

/-- Specialization of `monomialLogContour_complexLog_eq` to `ContDiffOn ℝ 1 γ (uIcc a b)`. -/
theorem monomialLogContour_complexLog_eq_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialLogContour γ (fun t ↦ Complex.log (γ t - z)) a b k =
      (((γ b) ^ (k + 1) * Complex.log (γ b - z) - (γ a) ^ (k + 1) * Complex.log (γ a - z)) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialLogContour_complexLog_eq k hc hd hi hslit

end MonomialContourRecurrences

/-! ### Section 3: Concrete Unit-Segment Witnesses -/

section UnitSegmentWitnesses

private lemma toComplex_comp_unitSegmentCurve :
    toComplex ∘ unitSegmentCurve = fun t : ℝ ↦ (t : ℂ) := by
  funext t
  apply Complex.ext <;> simp

private lemma contDiffOn_unitSegmentCurve :
    ContDiffOn ℝ 1 (toComplex ∘ unitSegmentCurve) (uIcc 0 1) := by
  rw [toComplex_comp_unitSegmentCurve]
  exact Complex.ofRealCLM.contDiff.contDiffOn

private lemma slitPlane_unitSegmentCurve_neg_one :
    ∀ t ∈ uIcc (0 : ℝ) 1, (toComplex ∘ unitSegmentCurve) t - (-1 : ℂ) ∈ Complex.slitPlane := by
  rw [uIcc_of_le zero_le_one, toComplex_comp_unitSegmentCurve]
  intro t ht
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re]
  linarith [ht.1]

/-- Concrete straight-segment witness (`k = 0`) on `[0, 1]` at `z = -1`. -/
theorem monomialCauchyContour_unitSegment_neg_one_zero :
    monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 0 = Complex.log 2 := by
  rw [monomialCauchyContour_zero_eq_log_sub_of_contDiffOn contDiffOn_unitSegmentCurve
    slitPlane_unitSegmentCurve_neg_one, toComplex_comp_unitSegmentCurve]
  norm_num

/-- Concrete straight-segment witness (`k = 1`) on `[0, 1]` at `z = -1`. -/
theorem monomialCauchyContour_unitSegment_neg_one_one :
    monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 1 = 1 - Complex.log 2 := by
  have hz : ∀ t ∈ uIcc (0 : ℝ) 1, (toComplex ∘ unitSegmentCurve) t ≠ (-1 : ℂ) :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (slitPlane_unitSegmentCurve_neg_one t ht))
  rw [monomialCauchyContour_succ_of_contDiffOn 0 contDiffOn_unitSegmentCurve hz,
    monomialCauchyContour_unitSegment_neg_one_zero, toComplex_comp_unitSegmentCurve]
  norm_num
  ring

/-- Concrete logarithmic straight-segment witness (`k = 0`) on `[0, 1]` at `z = -1`. -/
theorem monomialLogContour_unitSegment_neg_one_zero :
    monomialLogContour (toComplex ∘ unitSegmentCurve)
        (fun t ↦ Complex.log ((toComplex ∘ unitSegmentCurve) t - (-1))) 0 1 0 =
      2 * Complex.log 2 - 1 := by
  rw [monomialLogContour_complexLog_eq_of_contDiffOn 0 contDiffOn_unitSegmentCurve
    slitPlane_unitSegmentCurve_neg_one, monomialCauchyContour_unitSegment_neg_one_one,
    toComplex_comp_unitSegmentCurve]
  norm_num
  ring

end UnitSegmentWitnesses

end Papers.arxiv_2208_10443
