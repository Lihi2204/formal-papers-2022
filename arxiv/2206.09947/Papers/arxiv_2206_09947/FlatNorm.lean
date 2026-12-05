module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.VolterraL2
public import Papers.arxiv_2206_09947.QuadraticNorm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Flat-Norm Region for Quadratic Polynomials of the Classical Volterra Operator

Formalization of ,  (`\eqref{E:flatnorm}`),
Remarks (1)–(2), and the Section 5 open-neighborhood result around $(-1, 1)$ in Thomas Ransford and
Nathan Walsh, *Norms of polynomials of the Volterra operator* (`arXiv:2206.09947v2`,
`manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.forall_quadForm_nonneg_iff`.
- `Papers.arxiv_2206_09947.norm_one_add_smul_volterraL2CLM_add_smul_sq`,
  `Papers.arxiv_2206_09947.norm_one_sub_volterraL2CLM_add_volterraL2CLM_sq`,
  `Papers.arxiv_2206_09947.norm_one_sub_smul_volterraL2CLM_add_smul_sq`,
  `Papers.arxiv_2206_09947.norm_one_sub_pi_div_two_volterraL2CLM_add_pi_sq_div_four_sq`,
  `Papers.arxiv_2206_09947.norm_one_add_smul_volterraL2CLM_real_add_smul_sq`,
  `Papers.arxiv_2206_09947.exists_polynomial_natDegree_pos_eval_zero_eq_one_norm_aeval_eq_one`,
  `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_of_flatNorm`,
  `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_neg_one_one`.
- `Papers.arxiv_2206_09947.flatNorm_interior_witness`,
  `Papers.arxiv_2206_09947.isOpen_flatNorm_strict_region`,
  `Papers.arxiv_2206_09947.exists_isOpen_mem_neg_one_one_norm_one_add_smul_volterraL2CLM_eq_one`,
  `Papers.arxiv_2206_09947.neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_eq_one`,
  `Papers.arxiv_2206_09947.neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_real_eq_one`.
- `Papers.arxiv_2206_09947.convex_eval_zero_eq_one_norm_aeval_volterraL2CLM`,
  `Papers.arxiv_2206_09947.mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM`,
  `Papers.arxiv_2206_09947.convex_and_mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM`.

## Source correspondence

- `manuscript2.tex`:
  - : `Papers.arxiv_2206_09947.forall_quadForm_nonneg_iff`.
  - , `\eqref{E:flatnorm}`, and Figure 5 cusp vertex `(-π/2, π²/4)`:
    `Papers.arxiv_2206_09947.norm_one_add_smul_volterraL2CLM_add_smul_sq`,
    `Papers.arxiv_2206_09947.norm_one_sub_volterraL2CLM_add_volterraL2CLM_sq`,
    `Papers.arxiv_2206_09947.norm_one_sub_pi_div_two_volterraL2CLM_add_pi_sq_div_four_sq`,
    `Papers.arxiv_2206_09947.norm_one_add_smul_volterraL2CLM_real_add_smul_sq`,
    `Papers.arxiv_2206_09947.flatNorm_interior_witness`,
    `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_of_flatNorm`,
    `Papers.arxiv_2206_09947.not_nonempty_pos_root_volterraQuadDet_neg_one_one`.
  - Section 3 Remarks (1)–(2) & Section 5 neighborhood statement
    (in `namespace Papers.arxiv_2206_09947`):
    `norm_one_sub_smul_volterraL2CLM_add_smul_sq`,
    `exists_polynomial_natDegree_pos_eval_zero_eq_one_norm_aeval_eq_one`,
    `isOpen_flatNorm_strict_region`,
    `exists_isOpen_mem_neg_one_one_norm_one_add_smul_volterraL2CLM_eq_one`,
    `neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_eq_one`,
    `neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_real_eq_one`,
    `convex_eval_zero_eq_one_norm_aeval_volterraL2CLM`,
    `mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM`,
    `convex_and_mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2206_09947

open MeasureTheory

section CompleteSquare

/-- A real Hermitian quadratic form $r|z|^2 + s|w|^2 + t(z\overline{w} + \overline{z}w)$ is
nonnegative for all $z, w \in \mathbb{C}$ if and only if $r \ge 0$, $s \ge 0$, and
$t^2 \le r s$. -/
theorem forall_quadForm_nonneg_iff {r s t : ℝ} :
    (∀ z w : ℂ, 0 ≤ r * ‖z‖ ^ 2 + s * ‖w‖ ^ 2 + t * (z * star w + star z * w).re) ↔
      0 ≤ r ∧ 0 ≤ s ∧ t ^ 2 ≤ r * s := by
  have hcross : ∀ a b : ℝ,
      ((a : ℂ) * star (b : ℂ) + star (a : ℂ) * (b : ℂ)).re = 2 * a * b := fun a b ↦ by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    ring
  have hnorm_ofReal : ∀ a : ℝ, ‖(a : ℂ)‖ ^ 2 = a ^ 2 := fun a ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    have hr : 0 ≤ r := by
      have h10 := h 1 0
      simpa using h10
    have hs : 0 ≤ s := by
      have h01 := h 0 1
      simpa using h01
    refine ⟨hr, hs, ?_⟩
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht := h (t : ℂ) ((-(r + 1) : ℝ) : ℂ)
      rw [hnorm_ofReal, hnorm_ofReal, hcross] at ht
      have ht' : 0 ≤ -(r + 2) * t ^ 2 := by linarith
      have hr2 : 0 < r + 2 := by linarith
      nlinarith
    · have hst := h (s : ℂ) ((-t : ℝ) : ℂ)
      rw [hnorm_ofReal, hnorm_ofReal, hcross] at hst
      have hst' : 0 ≤ s * (r * s - t ^ 2) := by linarith
      nlinarith
  · rintro ⟨hr, hs, hts⟩ z w
    rcases hr.eq_or_lt with rfl | hr_pos
    · have ht0 : t = 0 := by nlinarith
      rw [ht0]
      simp only [zero_mul, zero_add, add_zero]
      exact mul_nonneg hs (sq_nonneg _)
    · have hid : r * (r * ‖z‖ ^ 2 + s * ‖w‖ ^ 2 + t * (z * star w + star z * w).re) =
          ‖(r : ℂ) * z + (t : ℂ) * w‖ ^ 2 + (r * s - t ^ 2) * ‖w‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          zero_mul, sub_zero, add_zero]
        ring
      have hrhs : 0 ≤ ‖(r : ℂ) * z + (t : ℂ) * w‖ ^ 2 + (r * s - t ^ 2) * ‖w‖ ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hts) (sq_nonneg _))
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs hr_pos

end CompleteSquare

section FlatNorm

private theorem norm_sq_toLp_eq_intervalIntegral {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    ‖(memLp_unitIcc_of_continuousOn hφ).toLp φ‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖φ x‖ ^ 2 := by
  let u := (memLp_unitIcc_of_continuousOn hφ).toLp φ
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def]
  have hre : RCLike.re (∫ x, ⟪u x, u x⟫_ℂ ∂unitIccMeasure) =
      ∫ x, (⟪u x, u x⟫_ℂ).re ∂unitIccMeasure := by
    change (∫ x, ⟪u x, u x⟫_ℂ ∂unitIccMeasure).re =
      ∫ x, (⟪u x, u x⟫_ℂ).re ∂unitIccMeasure
    simpa only [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)).symm
  rw [hre]
  have hae : (fun x ↦ (⟪u x, u x⟫_ℂ).re) =ᵐ[unitIccMeasure] fun x ↦ ‖φ x‖ ^ 2 := by
    filter_upwards [(memLp_unitIcc_of_continuousOn hφ).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, mul_comm, RCLike.conj_mul]
    norm_cast
  rw [integral_congr_ae hae, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

private theorem sq_integral_le_integral_sq {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, φ x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  let m : ℝ := ∫ x in (0 : ℝ)..1, φ x
  have hφ_int : IntervalIntegrable φ volume 0 1 := hφ.intervalIntegrable_of_Icc zero_le_one
  have hφ2_int : IntervalIntegrable (fun x ↦ φ x ^ 2) volume 0 1 :=
    (hφ.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hexp : ∫ x in (0 : ℝ)..1, (φ x - m) ^ 2 =
      (∫ x in (0 : ℝ)..1, φ x ^ 2) - m ^ 2 := by
    have hfun : (fun x ↦ (φ x - m) ^ 2) =
        fun x ↦ φ x ^ 2 + (-(2 * m) * φ x + m ^ 2) := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add hφ2_int
      ((hφ_int.const_mul (-(2 * m))).add intervalIntegrable_const),
      intervalIntegral.integral_add (hφ_int.const_mul (-(2 * m))) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul]
    change (∫ x in (0 : ℝ)..1, φ x ^ 2) + (-(2 * m) * m + m ^ 2) = _
    ring
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (φ x - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith

private theorem hasDerivAt_norm_sq_complex {φ φ' : ℝ → ℂ} {x : ℝ}
    (hφ : HasDerivAt φ (φ' x) x) :
    HasDerivAt (fun t ↦ ‖φ t‖ ^ 2) (φ' x * star (φ x) + star (φ' x) * φ x).re x := by
  have hstar : HasDerivAt (fun t ↦ star (φ t)) (star (φ' x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hφ
  have hmul : HasDerivAt (fun t ↦ φ t * star (φ t))
      (φ' x * star (φ x) + φ x * star (φ' x)) x := hφ.mul hstar
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hmul
  have hfun : (Complex.reCLM ∘ fun t ↦ φ t * star (φ t)) = fun t ↦ ‖φ t‖ ^ 2 := by
    ext t
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, ← Complex.normSq_apply,
      Complex.normSq_eq_norm_sq]
  rw [hfun] at hre
  simpa only [Function.comp_def, Complex.reCLM_apply, mul_comm (φ x) (star (φ' x))] using hre

private theorem hasDerivAt_re_add_conj {u u' v v' : ℝ → ℂ} {x : ℝ}
    (hu : HasDerivAt u (u' x) x) (hv : HasDerivAt v (v' x) x) :
    HasDerivAt (fun t ↦ (u t * star (v t) + star (u t) * v t).re)
      ((u' x * star (v x) + star (u' x) * v x).re +
        (u x * star (v' x) + star (u x) * v' x).re) x := by
  have hu_star : HasDerivAt (fun t ↦ star (u t)) (star (u' x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hu
  have hv_star : HasDerivAt (fun t ↦ star (v t)) (star (v' x)) x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hv
  have hsum : HasDerivAt (fun t ↦ u t * star (v t) + star (u t) * v t)
      ((u' x * star (v x) + u x * star (v' x)) +
        (star (u' x) * v x + star (u x) * v' x)) x :=
    (hu.mul hv_star).add (hu_star.mul hv)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum
  convert hre using 1
  · ext t
    simp only [Function.comp_def, Complex.reCLM_apply, Complex.add_re]
  · simp only [Complex.reCLM_apply, Complex.add_re]
    ring

private theorem norm_sq_add_smul_add_smul (a b c : ℂ) (ξ η : ℝ) :
    ‖a + (ξ : ℂ) * b + (η : ℂ) * c‖ ^ 2 =
      ‖a‖ ^ 2 + ξ ^ 2 * ‖b‖ ^ 2 + η ^ 2 * ‖c‖ ^ 2 +
        ξ * (a * star b + star a * b).re +
        ξ * η * (b * star c + star b * c).re +
        η * (a * star c + star a * c).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    zero_mul, sub_zero, add_zero]
  ring

private theorem flatNorm_quad_expansion (ξ η : ℝ) (f : BoundedContinuousFunction ℝ ℂ) :
    let u₀ := BoundedContinuousFunction.toLp 2 unitIccMeasure ℂ f
    let T := (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
      (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2
    let g₁ := l2VolterraFun (f : ℝ → ℂ)
    let g := l2VolterraFun g₁
    ‖T u₀‖ ^ 2 - ‖u₀‖ ^ 2 =
      (ξ ^ 2 - 2 * η) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) +
        η ^ 2 * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) +
        ξ * ‖g₁ 1‖ ^ 2 + ξ * η * ‖g 1‖ ^ 2 +
        η * (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re := by
  intro u₀ T g₁ g
  have hf_cont : ContinuousOn (f : ℝ → ℂ) (Set.Icc 0 1) := f.continuous.continuousOn
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 1) := continuousOn_l2VolterraFun hf_cont
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_l2VolterraFun hg₁_cont
  have hcomb_cont : ContinuousOn (fun x ↦ f x + (ξ : ℂ) * g₁ x + (η : ℂ) * g x) (Set.Icc 0 1) :=
    ((hf_cont.add (continuousOn_const.mul hg₁_cont)).add (continuousOn_const.mul hg_cont))
  have hu₀_eq : u₀ = (memLp_unitIcc_of_continuousOn hf_cont).toLp f := by
    refine Lp.ext ?_
    exact (BoundedContinuousFunction.coeFn_toLp 2 unitIccMeasure ℂ f).trans
      (memLp_unitIcc_of_continuousOn hf_cont).coeFn_toLp.symm
  have hu₁_eq : volterraL2CLM ℂ u₀ = (memLp_unitIcc_of_continuousOn hg₁_cont).toLp g₁ := by
    rw [hu₀_eq, volterraL2CLM_toLp_eq hf_cont]
  have hu₂_eq : (volterraL2CLM ℂ ^ 2) u₀ = (memLp_unitIcc_of_continuousOn hg_cont).toLp g := by
    rw [pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu₁_eq,
      volterraL2CLM_toLp_eq hg₁_cont]
  have hTu₀_eq : T u₀ = (memLp_unitIcc_of_continuousOn hcomb_cont).toLp
      (fun x ↦ f x + (ξ : ℂ) * g₁ x + (η : ℂ) * g x) := by
    refine Lp.ext ?_
    have hT_eval :
        T u₀ = u₀ + (ξ : ℂ) • volterraL2CLM ℂ u₀ + (η : ℂ) • (volterraL2CLM ℂ ^ 2) u₀ :=
      rfl
    rw [hT_eval, hu₁_eq, hu₂_eq, hu₀_eq]
    filter_upwards [
      Lp.coeFn_add ((memLp_unitIcc_of_continuousOn hf_cont).toLp f +
        (ξ : ℂ) • (memLp_unitIcc_of_continuousOn hg₁_cont).toLp g₁)
        ((η : ℂ) • (memLp_unitIcc_of_continuousOn hg_cont).toLp g),
      Lp.coeFn_add ((memLp_unitIcc_of_continuousOn hf_cont).toLp f)
        ((ξ : ℂ) • (memLp_unitIcc_of_continuousOn hg₁_cont).toLp g₁),
      Lp.coeFn_smul (ξ : ℂ) ((memLp_unitIcc_of_continuousOn hg₁_cont).toLp g₁),
      Lp.coeFn_smul (η : ℂ) ((memLp_unitIcc_of_continuousOn hg_cont).toLp g),
      (memLp_unitIcc_of_continuousOn hf_cont).coeFn_toLp,
      (memLp_unitIcc_of_continuousOn hg₁_cont).coeFn_toLp,
      (memLp_unitIcc_of_continuousOn hg_cont).coeFn_toLp,
      (memLp_unitIcc_of_continuousOn hcomb_cont).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.smul_apply,
      h5, h6, h7, h8, smul_eq_mul, smul_eq_mul]
  have hnorm_u₀ : ‖u₀‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
    rw [hu₀_eq, norm_sq_toLp_eq_intervalIntegral hf_cont]
  have hnorm_Tu₀ : ‖T u₀‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, ‖f x + (ξ : ℂ) * g₁ x + (η : ℂ) * g x‖ ^ 2 := by
    rw [hTu₀_eq, norm_sq_toLp_eq_intervalIntegral hcomb_cont]
  have hI0 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
    (hf_cont.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hI1 : IntervalIntegrable (fun x ↦ ‖g₁ x‖ ^ 2) volume 0 1 :=
    (hg₁_cont.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume 0 1 :=
    (hg_cont.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h_re_cont : ∀ {u v : ℝ → ℂ}, ContinuousOn u (Set.Icc 0 1) →
      ContinuousOn v (Set.Icc 0 1) →
      IntervalIntegrable (fun x ↦ (u x * star (v x) + star (u x) * v x).re) volume 0 1 :=
    fun hu hv ↦ (Complex.continuous_re.comp_continuousOn
      ((hu.mul hv.star).add (hu.star.mul hv))).intervalIntegrable_of_Icc zero_le_one
  have hI01 := h_re_cont hf_cont hg₁_cont
  have hI12 := h_re_cont hg₁_cont hg_cont
  have hI02 := h_re_cont hf_cont hg_cont
  have hcross01 : ∫ x in (0 : ℝ)..1, (f x * star (g₁ x) + star (f x) * g₁ x).re =
      ‖g₁ 1‖ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hg₁_cont.norm.pow 2)
      (fun x hx ↦ hasDerivAt_norm_sq_complex (hasDerivAt_l2VolterraFun hf_cont hx)) hI01
    simpa [g₁, l2VolterraFun_zero] using hftc
  have hcross12 : ∫ x in (0 : ℝ)..1, (g₁ x * star (g x) + star (g₁ x) * g x).re =
      ‖g 1‖ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hg_cont.norm.pow 2)
      (fun x hx ↦ hasDerivAt_norm_sq_complex (hasDerivAt_l2VolterraFun hg₁_cont hx)) hI12
    simpa [g, l2VolterraFun_zero] using hftc
  have hcross02 : ∫ x in (0 : ℝ)..1, (f x * star (g x) + star (f x) * g x).re =
      (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re - 2 * ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 := by
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (g₁ t * star (g t) + star (g₁ t) * g t).re)
          ((f x * star (g x) + star (f x) * g x).re + 2 * ‖g₁ x‖ ^ 2) x := fun x hx ↦ by
      have hd := hasDerivAt_re_add_conj (hasDerivAt_l2VolterraFun hf_cont hx)
        (hasDerivAt_l2VolterraFun hg₁_cont hx)
      have hdiag : (g₁ x * star (g₁ x) + star (g₁ x) * g₁ x).re = 2 * ‖g₁ x‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      change HasDerivAt (fun t ↦ (g₁ t * star (g t) + star (g₁ t) * g t).re) _ x at hd
      rw [hdiag] at hd
      exact hd
    have hcont_re : ContinuousOn (fun t ↦ (g₁ t * star (g t) + star (g₁ t) * g t).re)
        (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((hg₁_cont.mul hg_cont.star).add (hg₁_cont.star.mul hg_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hcont_re hderiv (hI02.add (hI1.const_mul 2))
    have hsum : ∫ x in (0 : ℝ)..1, ((f x * star (g x) + star (f x) * g x).re + 2 * ‖g₁ x‖ ^ 2) =
        (∫ x in (0 : ℝ)..1, (f x * star (g x) + star (f x) * g x).re) +
          2 * ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 := by
      rw [intervalIntegral.integral_add hI02 (hI1.const_mul 2), intervalIntegral.integral_const_mul]
    have h0 : (g₁ 0 * star (g 0) + star (g₁ 0) * g 0).re = 0 := by
      simp [g, g₁, l2VolterraFun_zero]
    rw [hsum, h0, sub_zero] at hftc
    linarith
  have hexp : ∫ x in (0 : ℝ)..1, ‖f x + (ξ : ℂ) * g₁ x + (η : ℂ) * g x‖ ^ 2 =
      (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) +
        ξ ^ 2 * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) +
        η ^ 2 * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) +
        ξ * (∫ x in (0 : ℝ)..1, (f x * star (g₁ x) + star (f x) * g₁ x).re) +
        ξ * η * (∫ x in (0 : ℝ)..1, (g₁ x * star (g x) + star (g₁ x) * g x).re) +
        η * (∫ x in (0 : ℝ)..1, (f x * star (g x) + star (f x) * g x).re) := by
    have hfun : (fun x ↦ ‖f x + (ξ : ℂ) * g₁ x + (η : ℂ) * g x‖ ^ 2) =
        fun x ↦ ‖f x‖ ^ 2 + ξ ^ 2 * ‖g₁ x‖ ^ 2 + η ^ 2 * ‖g x‖ ^ 2 +
          ξ * (f x * star (g₁ x) + star (f x) * g₁ x).re +
          ξ * η * (g₁ x * star (g x) + star (g₁ x) * g x).re +
          η * (f x * star (g x) + star (f x) * g x).re := by
      ext x
      exact norm_sq_add_smul_add_smul (f x) (g₁ x) (g x) ξ η
    rw [hfun,
      intervalIntegral.integral_add
        (((((hI0.add (hI1.const_mul _)).add (hI2.const_mul _)).add
          (hI01.const_mul _)).add (hI12.const_mul _))) (hI02.const_mul _),
      intervalIntegral.integral_add
        ((((hI0.add (hI1.const_mul _)).add (hI2.const_mul _)).add (hI01.const_mul _)))
        (hI12.const_mul _),
      intervalIntegral.integral_add
        (((hI0.add (hI1.const_mul _)).add (hI2.const_mul _))) (hI01.const_mul _),
      intervalIntegral.integral_add (hI0.add (hI1.const_mul _)) (hI2.const_mul _),
      intervalIntegral.integral_add hI0 (hI1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hnorm_Tu₀, hnorm_u₀, hexp, hcross01, hcross12, hcross02]
  ring

private theorem norm_flat_quad_le_on_bcf {ξ η : ℝ} (hξ : ξ ≤ 0)
    (hη : 4 * η ^ 2 / Real.pi ^ 2 - 2 * η + ξ ^ 2 ≤ 0)
    (hξη : 0 ≤ (4 * ξ / Real.pi ^ 2 - 1) * η ^ 2 + (ξ ^ 2 - 2 * ξ) * η + ξ ^ 3)
    (f : BoundedContinuousFunction ℝ ℂ) :
    let u₀ := BoundedContinuousFunction.toLp 2 unitIccMeasure ℂ f
    let T := (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
      (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2
    ‖T u₀‖ ≤ ‖u₀‖ := by
  intro u₀ T
  let g₁ := l2VolterraFun (f : ℝ → ℂ)
  let g := l2VolterraFun g₁
  have hf_cont : ContinuousOn (f : ℝ → ℂ) (Set.Icc 0 1) := f.continuous.continuousOn
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 1) := continuousOn_l2VolterraFun hf_cont
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_l2VolterraFun hg₁_cont
  let v₁ := (memLp_unitIcc_of_continuousOn hg₁_cont).toLp g₁
  let v₂ := (memLp_unitIcc_of_continuousOn hg_cont).toLp g
  have hv₂_eq : v₂ = volterraL2CLM ℂ v₁ := (volterraL2CLM_toLp_eq hg₁_cont).symm
  have hv₁_norm : ‖v₁‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 :=
    norm_sq_toLp_eq_intervalIntegral hg₁_cont
  have hv₂_norm : ‖v₂‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 :=
    norm_sq_toLp_eq_intervalIntegral hg_cont
  have hhalmos : ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 ≤
      (4 / Real.pi ^ 2) * ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 := by
    rw [← hv₂_norm, ← hv₁_norm, hv₂_eq]
    have hle : ‖volterraL2CLM ℂ v₁‖ ≤ (2 / Real.pi) * ‖v₁‖ := by
      calc ‖volterraL2CLM ℂ v₁‖ ≤ ‖volterraL2CLM ℂ‖ * ‖v₁‖ := (volterraL2CLM ℂ).le_opNorm v₁
        _ = (2 / Real.pi) * ‖v₁‖ := by rw [norm_volterraL2CLM ℂ]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).2 hle
    calc ‖volterraL2CLM ℂ v₁‖ ^ 2 ≤ ((2 / Real.pi) * ‖v₁‖) ^ 2 := hsq
      _ = (4 / Real.pi ^ 2) * ‖v₁‖ ^ 2 := by ring
  have hcs : ‖g 1‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 := by
    have h1 : ‖g 1‖ ≤ ∫ x in (0 : ℝ)..1, ‖g₁ x‖ := by
      simpa [g, l2VolterraFun_apply] using
        intervalIntegral.norm_integral_le_integral_norm (f := g₁) zero_le_one
    have hsq1 : ‖g 1‖ ^ 2 ≤ (∫ x in (0 : ℝ)..1, ‖g₁ x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)).2 h1
    have hsq2 : (∫ x in (0 : ℝ)..1, ‖g₁ x‖) ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2 := by
      simpa using sq_integral_le_integral_sq hg₁_cont.norm
    exact hsq1.trans hsq2
  have hη_nonneg : 0 ≤ η := by
    have h1 : 0 ≤ 4 * η ^ 2 / Real.pi ^ 2 := by positivity
    have h2 : 0 ≤ ξ ^ 2 := sq_nonneg _
    linarith
  have hc_nonneg : 0 ≤ 2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2 := by linarith
  let r : ℝ := 2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2 - ξ * η
  let s : ℝ := -ξ
  let t : ℝ := -η
  have hr : 0 ≤ r := by
    have hξη_neg : ξ * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξ hη_nonneg
    dsimp [r]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hts : t ^ 2 ≤ r * s := by
    have hid : r * s - t ^ 2 =
        (4 * ξ / Real.pi ^ 2 - 1) * η ^ 2 + (ξ ^ 2 - 2 * ξ) * η + ξ ^ 3 := by
      dsimp [r, s, t]; ring
    linarith
  have hquad := (forall_quadForm_nonneg_iff (r := r) (s := s) (t := t)).2 ⟨hr, hs, hts⟩ (g 1) (g₁ 1)
  have hsymm : (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re =
      (g 1 * star (g₁ 1) + star (g 1) * g₁ 1).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hexp : ‖T u₀‖ ^ 2 - ‖u₀‖ ^ 2 =
      (ξ ^ 2 - 2 * η) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) +
        η ^ 2 * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) +
        ξ * ‖g₁ 1‖ ^ 2 + ξ * η * ‖g 1‖ ^ 2 +
        η * (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re :=
    flatNorm_quad_expansion ξ η f
  have h1 : η ^ 2 * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) ≤
      (4 * η ^ 2 / Real.pi ^ 2) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hhalmos (sq_nonneg η)
    simpa only [← mul_assoc, show η ^ 2 * (4 / Real.pi ^ 2) = 4 * η ^ 2 / Real.pi ^ 2 by ring]
      using hmul
  have h2 : (2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2) * ‖g 1‖ ^ 2 ≤
      (2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcs hc_nonneg
  have hrew : r * ‖g 1‖ ^ 2 + s * ‖g₁ 1‖ ^ 2 +
      t * (g 1 * star (g₁ 1) + star (g 1) * g₁ 1).re =
      (2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2) * ‖g 1‖ ^ 2 -
        ξ * η * ‖g 1‖ ^ 2 - ξ * ‖g₁ 1‖ ^ 2 -
        η * (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re := by
    dsimp only [r, s, t]
    rw [hsymm]
    ring
  have hdiff : r * ‖g 1‖ ^ 2 + s * ‖g₁ 1‖ ^ 2 + t * (g 1 * star (g₁ 1) + star (g 1) * g₁ 1).re ≤
      ‖u₀‖ ^ 2 - ‖T u₀‖ ^ 2 := by
    have hsplit : (2 * η - ξ ^ 2 - 4 * η ^ 2 / Real.pi ^ 2) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) =
        -((ξ ^ 2 - 2 * η) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2)) -
          (4 * η ^ 2 / Real.pi ^ 2) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2) := by ring
    have hexp' : ‖u₀‖ ^ 2 - ‖T u₀‖ ^ 2 =
        -((ξ ^ 2 - 2 * η) * (∫ x in (0 : ℝ)..1, ‖g₁ x‖ ^ 2)) -
          η ^ 2 * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) -
          ξ * ‖g₁ 1‖ ^ 2 - ξ * η * ‖g 1‖ ^ 2 -
          η * (g₁ 1 * star (g 1) + star (g₁ 1) * g 1).re := by
      linarith [hexp]
    linarith [hrew, h1, h2, hsplit, hexp']
  have hsq_le : ‖T u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_le

/-- **Flat-norm theorem for real-quadratic polynomials of the complex Volterra operator**:
if $\xi, \eta \in \mathbb{R}$ satisfy $\xi \le 0$, $4\eta^2/\pi^2 - 2\eta + \xi^2 \le 0$, and
$(4\xi/\pi^2 - 1)\eta^2 + (\xi^2 - 2\xi)\eta + \xi^3 \ge 0$, then
$\|I + \xi V + \eta V^2\| = 1$ on $L^2([0, 1], dx; \mathbb{C})$. -/
theorem norm_one_add_smul_volterraL2CLM_add_smul_sq {ξ η : ℝ} (hξ : ξ ≤ 0)
    (hη : 4 * η ^ 2 / Real.pi ^ 2 - 2 * η + ξ ^ 2 ≤ 0)
    (hξη : 0 ≤ (4 * ξ / Real.pi ^ 2 - 1) * η ^ 2 + (ξ ^ 2 - 2 * ξ) * η + ξ ^ 3) :
    ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
      (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  let T : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    1 + (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2
  have hlower : 1 ≤ ‖T‖ := by
    let p : Polynomial ℂ :=
      Polynomial.C 1 + Polynomial.C (ξ : ℂ) * Polynomial.X + Polynomial.C (η : ℂ) * Polynomial.X ^ 2
    have hp0 : p.eval 0 = 1 := by simp [p]
    have hTp : Polynomial.aeval (volterraL2CLM ℂ) p = T := by
      simp only [p, map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
        ← Algebra.smul_def, T]
    simpa only [hTp] using one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one p hp0
  have hupper : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun u ↦ ?_
    rw [one_mul]
    let ι : BoundedContinuousFunction ℝ ℂ →L[ℂ] Lp ℂ 2 unitIccMeasure :=
      BoundedContinuousFunction.toLp 2 unitIccMeasure ℂ
    have hclosed : IsClosed {w : Lp ℂ 2 unitIccMeasure | ‖T w‖ ≤ ‖w‖} :=
      isClosed_le T.continuous.norm continuous_norm
    have hsub : Set.range ι ⊆ {w : Lp ℂ 2 unitIccMeasure | ‖T w‖ ≤ ‖w‖} := by
      rintro _ ⟨f, rfl⟩
      exact norm_flat_quad_le_on_bcf hξ hη hξη f
    have hcl := hclosed.closure_subset_iff.2 hsub
    rw [(denseRange_boundedContinuousFunction_toLp_unitIcc ℂ).closure_range] at hcl
    exact hcl (Set.mem_univ u)
  exact le_antisymm hupper hlower

/-- Special case $(\xi, \eta) = (-1, 1)$: $\|I - V + V^2\| = 1$ on
$L^2([0, 1], dx; \mathbb{C})$. -/
theorem norm_one_sub_volterraL2CLM_add_volterraL2CLM_sq :
    ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      volterraL2CLM ℂ + (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  have hpi : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi_pos : 0 < Real.pi ^ 2 := by positivity
  have h4 : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one hpi_pos).2 hpi
  have hξ : (-1 : ℝ) ≤ 0 := by norm_num
  have hη : 4 * (1 : ℝ) ^ 2 / Real.pi ^ 2 - 2 * 1 + (-1) ^ 2 ≤ 0 := by linarith
  have hξη : 0 ≤ (4 * (-1 : ℝ) / Real.pi ^ 2 - 1) * 1 ^ 2 +
      ((-1) ^ 2 - 2 * (-1)) * 1 + (-1) ^ 3 := by
    have h4' : 4 * (-1 : ℝ) / Real.pi ^ 2 = -(4 / Real.pi ^ 2) := by ring
    linarith
  have heq : (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      volterraL2CLM ℂ + (volterraL2CLM ℂ) ^ 2 =
      1 + ((-1 : ℝ) : ℂ) • volterraL2CLM ℂ + ((1 : ℝ) : ℂ) • (volterraL2CLM ℂ) ^ 2 := by
    push_cast
    module
  rw [heq]
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ hη hξη

/-- Extension along the segment $b \in [0, 1]$: $\|I - b V + b V^2\| = 1$ on
$L^2([0, 1], dx; \mathbb{C})$ for every $b \in [0, 1]$. -/
theorem norm_one_sub_smul_volterraL2CLM_add_smul_sq {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      (b : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  have hpi : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hpi_pos : 0 < Real.pi ^ 2 := by positivity
  have h4pi : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one hpi_pos).2 hpi
  have hb0 : 0 ≤ b := hb.1
  have hb1 : b ≤ 1 := hb.2
  have hξ : -b ≤ 0 := by linarith
  have hη : 4 * b ^ 2 / Real.pi ^ 2 - 2 * b + (-b) ^ 2 ≤ 0 := by
    have hfac : 4 * b ^ 2 / Real.pi ^ 2 - 2 * b + (-b) ^ 2 =
        b * ((4 / Real.pi ^ 2 + 1) * b - 2) := by ring
    have hinner : (4 / Real.pi ^ 2 + 1) * b - 2 ≤ 0 := by nlinarith
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hb0 hinner
  have hξη : 0 ≤ (4 * (-b) / Real.pi ^ 2 - 1) * b ^ 2 +
      ((-b) ^ 2 - 2 * (-b)) * b + (-b) ^ 3 := by
    have hfac : (4 * (-b) / Real.pi ^ 2 - 1) * b ^ 2 +
        ((-b) ^ 2 - 2 * (-b)) * b + (-b) ^ 3 = b ^ 2 * (1 - 4 * b / Real.pi ^ 2) := by ring
    have h4b : 4 * b / Real.pi ^ 2 ≤ 1 := by
      have : 4 * b ≤ 4 := by linarith
      exact (div_le_one hpi_pos).2 (this.trans hpi)
    rw [hfac]
    exact mul_nonneg (sq_nonneg b) (by linarith)
  have heq : (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      (b : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ) ^ 2 =
      1 + ((-b : ℝ) : ℂ) • volterraL2CLM ℂ + (b : ℂ) • (volterraL2CLM ℂ) ^ 2 := by
    push_cast
    module
  rw [heq]
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ hη hξη

/-- Extreme cusp vertex $(\xi, \eta) = (-\pi/2, \pi^2/4)$ of the quadratic flat-norm region in
Figure 5: $\|I - (\pi/2) V + (\pi^2/4) V^2\| = 1$ on $L^2([0, 1], dx; \mathbb{C})$. -/
theorem norm_one_sub_pi_div_two_volterraL2CLM_add_pi_sq_div_four_sq :
    ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      ((Real.pi / 2 : ℝ) : ℂ) • volterraL2CLM ℂ +
      ((Real.pi ^ 2 / 4 : ℝ) : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi_pos.ne'
  have hξ : -(Real.pi / 2) ≤ 0 := by linarith
  have hη : 4 * (Real.pi ^ 2 / 4) ^ 2 / Real.pi ^ 2 -
      2 * (Real.pi ^ 2 / 4) + (-(Real.pi / 2)) ^ 2 ≤ 0 := by
    have heq : 4 * (Real.pi ^ 2 / 4) ^ 2 / Real.pi ^ 2 -
        2 * (Real.pi ^ 2 / 4) + (-(Real.pi / 2)) ^ 2 = 0 := by
      field_simp [hpi2_ne]; ring
    linarith
  have hξη : 0 ≤ (4 * (-(Real.pi / 2)) / Real.pi ^ 2 - 1) * (Real.pi ^ 2 / 4) ^ 2 +
      ((-(Real.pi / 2)) ^ 2 - 2 * (-(Real.pi / 2))) * (Real.pi ^ 2 / 4) +
      (-(Real.pi / 2)) ^ 3 := by
    have heq : (4 * (-(Real.pi / 2)) / Real.pi ^ 2 - 1) * (Real.pi ^ 2 / 4) ^ 2 +
        ((-(Real.pi / 2)) ^ 2 - 2 * (-(Real.pi / 2))) * (Real.pi ^ 2 / 4) +
        (-(Real.pi / 2)) ^ 3 = 0 := by
      field_simp [hpi2_ne]; ring
    linarith
  have hop : (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
      ((Real.pi / 2 : ℝ) : ℂ) • volterraL2CLM ℂ +
      ((Real.pi ^ 2 / 4 : ℝ) : ℂ) • (volterraL2CLM ℂ) ^ 2 =
      1 + ((-(Real.pi / 2) : ℝ) : ℂ) • volterraL2CLM ℂ +
      ((Real.pi ^ 2 / 4 : ℝ) : ℂ) • (volterraL2CLM ℂ) ^ 2 := by
    push_cast
    module
  rw [hop]
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ hη hξη

/-- Refutation of the Lyubich–Tsedenbayar conjecture (Section 3, Remark (1)): there exists a
nonconstant complex polynomial $p$ satisfying $p(0) = 1$ and $\|p(V)\| = 1$. -/
theorem exists_polynomial_natDegree_pos_eval_zero_eq_one_norm_aeval_eq_one :
    ∃ p : Polynomial ℂ, 0 < p.natDegree ∧ p.eval 0 = 1 ∧
      ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1 := by
  let p : Polynomial ℂ := 1 - Polynomial.X + Polynomial.X ^ 2
  refine ⟨p, ?_, by simp [p], ?_⟩
  · have hcoeff : p.coeff 2 ≠ 0 := by simp [p, Polynomial.coeff_one, Polynomial.coeff_X]
    exact lt_of_lt_of_le (by norm_num : 0 < 2) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  · simpa [p, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X] using
      norm_one_sub_volterraL2CLM_add_volterraL2CLM_sq

/-- Real $L^2([0, 1], dx; \mathbb{R})$ counterpart of the quadratic flat-norm theorem: if
$\xi, \eta \in \mathbb{R}$ satisfy $\xi \le 0$, $4\eta^2/\pi^2 - 2\eta + \xi^2 \le 0$, and
$(4\xi/\pi^2 - 1)\eta^2 + (\xi^2 - 2\xi)\eta + \xi^3 \ge 0$, then
$\|I + \xi V_{\mathbb{R}} + \eta V_{\mathbb{R}}^2\| = 1$. -/
theorem norm_one_add_smul_volterraL2CLM_real_add_smul_sq {ξ η : ℝ} (hξ : ξ ≤ 0)
    (hη : 4 * η ^ 2 / Real.pi ^ 2 - 2 * η + ξ ^ 2 ≤ 0)
    (hξη : 0 ≤ (4 * ξ / Real.pi ^ 2 - 1) * η ^ 2 + (ξ ^ 2 - 2 * ξ) * η + ξ ^ 3) :
    ‖(1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) +
      ξ • volterraL2CLM ℝ + η • (volterraL2CLM ℝ) ^ 2‖ = 1 := by
  let p : Polynomial ℝ :=
    Polynomial.C 1 + Polynomial.C ξ * Polynomial.X + Polynomial.C η * Polynomial.X ^ 2
  have hR : Polynomial.aeval (volterraL2CLM ℝ) p =
      1 + ξ • volterraL2CLM ℝ + η • (volterraL2CLM ℝ) ^ 2 := by
    simp only [p, map_add, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def]
  have hC : Polynomial.aeval (volterraL2CLM ℂ) (Polynomial.map (algebraMap ℝ ℂ) p) =
      1 + (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2 := by
    simp only [p, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, map_add, map_mul, map_pow,
      map_one, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, ← Algebra.smul_def]
  rw [← hR, ← norm_aeval_map_volterraL2CLM p, hC]
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ hη hξη

/-- Non-degenerate strictly interior witness $(\xi, \eta) = (-1 + 1/10, 1)$ satisfying all three
quadratic flat-norm inequalities strictly and attaining $\|I + (-9/10) V + V^2\| = 1$. -/
theorem flatNorm_interior_witness :
    (-1 + 1 / 10 : ℝ) < 0 ∧
      4 * (1 : ℝ) ^ 2 / Real.pi ^ 2 - 2 * 1 + (-1 + 1 / 10 : ℝ) ^ 2 < 0 ∧
      0 < (4 * (-1 + 1 / 10 : ℝ) / Real.pi ^ 2 - 1) * (1 : ℝ) ^ 2 +
        ((-1 + 1 / 10 : ℝ) ^ 2 - 2 * (-1 + 1 / 10 : ℝ)) * 1 + (-1 + 1 / 10 : ℝ) ^ 3 ∧
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        ((-1 + 1 / 10 : ℝ) : ℂ) • volterraL2CLM ℂ + (1 : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  have hpi9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hξ : (-1 + 1 / 10 : ℝ) < 0 := by norm_num
  have hη : 4 * (1 : ℝ) ^ 2 / Real.pi ^ 2 - 2 * 1 + (-1 + 1 / 10 : ℝ) ^ 2 < 0 := by
    have h4 : 4 / Real.pi ^ 2 < 4 / 9 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi9
    linarith
  have hξη : 0 < (4 * (-1 + 1 / 10 : ℝ) / Real.pi ^ 2 - 1) * (1 : ℝ) ^ 2 +
      ((-1 + 1 / 10 : ℝ) ^ 2 - 2 * (-1 + 1 / 10 : ℝ)) * 1 + (-1 + 1 / 10 : ℝ) ^ 3 := by
    have h4 : 4 / Real.pi ^ 2 < 4 / 9 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi9
    have hdiv : 4 * (-1 + 1 / 10 : ℝ) / Real.pi ^ 2 = -((9 / 10 : ℝ) * (4 / Real.pi ^ 2)) := by
      ring
    linarith
  exact ⟨hξ, hη, hξη, norm_one_add_smul_volterraL2CLM_add_smul_sq hξ.le hη.le hξη.le⟩

/-- The strict quadratic flat-norm inequality locus in $\mathbb{R}^2$ is open. -/
theorem isOpen_flatNorm_strict_region :
    IsOpen {p : ℝ × ℝ | p.1 < 0 ∧
      4 * p.2 ^ 2 / Real.pi ^ 2 - 2 * p.2 + p.1 ^ 2 < 0 ∧
      0 < (4 * p.1 / Real.pi ^ 2 - 1) * p.2 ^ 2 + (p.1 ^ 2 - 2 * p.1) * p.2 + p.1 ^ 3} := by
  have h1 : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | 4 * p.2 ^ 2 / Real.pi ^ 2 - 2 * p.2 + p.1 ^ 2 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {p : ℝ × ℝ |
      0 < (4 * p.1 / Real.pi ^ 2 - 1) * p.2 ^ 2 + (p.1 ^ 2 - 2 * p.1) * p.2 + p.1 ^ 3} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

private lemma neg_one_one_mem_flatNorm_strict_region :
    ((-1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 < 0 ∧
      4 * p.2 ^ 2 / Real.pi ^ 2 - 2 * p.2 + p.1 ^ 2 < 0 ∧
      0 < (4 * p.1 / Real.pi ^ 2 - 1) * p.2 ^ 2 + (p.1 ^ 2 - 2 * p.1) * p.2 + p.1 ^ 3} := by
  have hpi9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4 : 4 / Real.pi ^ 2 < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < Real.pi ^ 2)).2 (by linarith)
  refine ⟨by norm_num, ?_, ?_⟩
  · have : 4 * (1 : ℝ) ^ 2 / Real.pi ^ 2 = 4 / Real.pi ^ 2 := by ring
    linarith
  · have : 4 * (-1 : ℝ) / Real.pi ^ 2 = -(4 / Real.pi ^ 2) := by ring
    linarith

/-- **Open neighborhood around $(-1, 1)$**: there exists an open set $U \subseteq \mathbb{R}^2$
containing $(-1, 1)$ such that $\|I + \xi V + \eta V^2\| = 1$ for every $(\xi, \eta) \in U$ on
$L^2([0, 1], dx; \mathbb{C})$. -/
theorem exists_isOpen_mem_neg_one_one_norm_one_add_smul_volterraL2CLM_eq_one :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ((-1 : ℝ), (1 : ℝ)) ∈ U ∧
      ∀ p ∈ U,
        ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          (p.1 : ℂ) • volterraL2CLM ℂ + (p.2 : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1 := by
  refine ⟨_, isOpen_flatNorm_strict_region, neg_one_one_mem_flatNorm_strict_region, ?_⟩
  rintro _ ⟨hξ, hη, hξη⟩
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ.le hη.le hξη.le

/-- Topological-interior form of the open region around $(-1, 1)$: $(-1, 1)$ lies in the interior
of $\{(\xi, \eta) \in \mathbb{R}^2 : \|I + \xi V + \eta V^2\| = 1\}$ on
$L^2([0, 1], dx; \mathbb{C})$. -/
theorem neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_eq_one :
    ((-1 : ℝ), (1 : ℝ)) ∈ interior {p : ℝ × ℝ |
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
        (p.1 : ℂ) • volterraL2CLM ℂ + (p.2 : ℂ) • (volterraL2CLM ℂ) ^ 2‖ = 1} := by
  refine interior_maximal ?_ isOpen_flatNorm_strict_region neg_one_one_mem_flatNorm_strict_region
  rintro _ ⟨hξ, hη, hξη⟩
  exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ.le hη.le hξη.le

/-- Real $L^2([0, 1], dx; \mathbb{R})$ counterpart of the open neighborhood around $(-1, 1)$:
$(-1, 1)$ lies in the interior of $\{(\xi, \eta) \in \mathbb{R}^2 :
\|I + \xi V_{\mathbb{R}} + \eta V_{\mathbb{R}}^2\| = 1\}$. -/
theorem neg_one_one_mem_interior_norm_one_add_smul_volterraL2CLM_real_eq_one :
    ((-1 : ℝ), (1 : ℝ)) ∈ interior {p : ℝ × ℝ |
      ‖(1 : Lp ℝ 2 unitIccMeasure →L[ℝ] Lp ℝ 2 unitIccMeasure) +
        p.1 • volterraL2CLM ℝ + p.2 • (volterraL2CLM ℝ) ^ 2‖ = 1} := by
  refine interior_maximal ?_ isOpen_flatNorm_strict_region neg_one_one_mem_flatNorm_strict_region
  rintro _ ⟨hξ, hη, hξη⟩
  exact norm_one_add_smul_volterraL2CLM_real_add_smul_sq hξ.le hη.le hξη.le

/-- For every $(\xi, \eta)$ in the flat-norm region with $\eta > 0$, the rescaled quadratic
polynomial $V^2 + (\xi / \eta) V + (1 / \eta) I$ has no positive determinant root. -/
theorem not_nonempty_pos_root_volterraQuadDet_of_flatNorm {ξ η : ℝ} (hξ : ξ ≤ 0) (hη_pos : 0 < η)
    (hη : 4 * η ^ 2 / Real.pi ^ 2 - 2 * η + ξ ^ 2 ≤ 0)
    (hξη : 0 ≤ (4 * ξ / Real.pi ^ 2 - 1) * η ^ 2 + (ξ ^ 2 - 2 * ξ) * η + ξ ^ 3) :
    ¬ {δ : ℝ | 0 < δ ∧ volterraQuadDet (ξ / η) (1 / η) δ = 0}.Nonempty := by
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let P : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (volterraL2CLM ℂ) ^ 2 + ((ξ / η : ℝ) : ℂ) • volterraL2CLM ℂ + ((1 / η : ℝ) : ℂ) • Iop
  have hfac :
      Iop + (ξ : ℂ) • volterraL2CLM ℂ + (η : ℂ) • (volterraL2CLM ℂ) ^ 2 = (η : ℂ) • P := by
    have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
    dsimp only [P]
    rw [smul_add, smul_add, smul_smul, smul_smul]
    push_cast
    rw [mul_div_cancel₀ _ hη_ne, mul_div_cancel₀ _ hη_ne, one_smul]
    abel
  have hnorm : ‖(η : ℂ) • P‖ = 1 := by
    rw [← hfac]
    exact norm_one_add_smul_volterraL2CLM_add_smul_sq hξ hη hξη
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos] at hnorm
  have hP_norm : ‖P‖ = |1 / η| := by
    rw [abs_of_pos (one_div_pos.mpr hη_pos)]
    exact eq_one_div_of_mul_eq_one_right hnorm
  exact not_nonempty_pos_root_volterraQuadDet_of_norm_le_abs hP_norm.le

/-- Witness for the empty-root branch of the quadratic Volterra norm formula at
$(\sigma, \tau) = (-1, 1)$: `volterraQuadDet (-1) 1 δ` has no positive root $\delta > 0$. -/
theorem not_nonempty_pos_root_volterraQuadDet_neg_one_one :
    ¬ {δ : ℝ | 0 < δ ∧ volterraQuadDet (-1) 1 δ = 0}.Nonempty := by
  apply not_nonempty_pos_root_volterraQuadDet_of_norm_le_abs
  have heq : (volterraL2CLM ℂ) ^ 2 + ((-1 : ℝ) : ℂ) • volterraL2CLM ℂ +
      ((1 : ℝ) : ℂ) • (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
      (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) -
        volterraL2CLM ℂ + (volterraL2CLM ℂ) ^ 2 := by
    push_cast
    module
  rw [heq, norm_one_sub_volterraL2CLM_add_volterraL2CLM_sq, abs_one]

end FlatNorm

section ConvexSemigroup

/-- The set of complex polynomials $p$ satisfying $p(0) = 1$ and $\|p(V)\| = 1$ is convex over
$\mathbb{R}$. -/
theorem convex_eval_zero_eq_one_norm_aeval_volterraL2CLM :
    Convex ℝ {p : Polynomial ℂ | p.eval 0 = 1 ∧ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1} := by
  rw [convex_iff_add_mem]
  rintro p ⟨hp0, hpnorm⟩ q ⟨hq0, hqnorm⟩ a b ha hb hab
  have heval : (a • p + b • q).eval 0 = 1 := by
    have hsmul : ∀ (r : ℝ) (f : Polynomial ℂ), (r • f).eval 0 = (r : ℂ) * f.eval 0 := fun r f ↦ by
      rw [Algebra.smul_def]
      simp [Polynomial.algebraMap_apply]
    rw [Polynomial.eval_add, hsmul a p, hsmul b q, hp0, hq0, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine ⟨heval, le_antisymm ?_ (one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one _ heval)⟩
  have haeval : Polynomial.aeval (volterraL2CLM ℂ) (a • p + b • q) =
      a • Polynomial.aeval (volterraL2CLM ℂ) p + b • Polynomial.aeval (volterraL2CLM ℂ) q := by
    have hsmul : ∀ (r : ℝ) (f : Polynomial ℂ),
        Polynomial.aeval (volterraL2CLM ℂ) (r • f) = r • Polynomial.aeval (volterraL2CLM ℂ) f :=
      fun r f ↦ by
        rw [Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, Polynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply ℝ ℂ, ← Algebra.smul_def]
    rw [map_add, hsmul a p, hsmul b q]
  rw [haeval]
  calc ‖a • Polynomial.aeval (volterraL2CLM ℂ) p + b • Polynomial.aeval (volterraL2CLM ℂ) q‖
      ≤ ‖a • Polynomial.aeval (volterraL2CLM ℂ) p‖ +
          ‖b • Polynomial.aeval (volterraL2CLM ℂ) q‖ :=
        norm_add_le _ _
    _ = |a| * ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ +
          |b| * ‖Polynomial.aeval (volterraL2CLM ℂ) q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ = 1 := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb, hpnorm, hqnorm, mul_one, mul_one, hab]

/-- The set of complex polynomials $p$ satisfying $p(0) = 1$ and $\|p(V)\| = 1$ is closed under
multiplication. -/
theorem mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM
    {p q : Polynomial ℂ}
    (hp : p ∈ {p : Polynomial ℂ | p.eval 0 = 1 ∧ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1})
    (hq : q ∈ {p : Polynomial ℂ | p.eval 0 = 1 ∧ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1}) :
    p * q ∈ {p : Polynomial ℂ | p.eval 0 = 1 ∧ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1} := by
  rcases hp with ⟨hp0, hpnorm⟩
  rcases hq with ⟨hq0, hqnorm⟩
  have heval : (p * q).eval 0 = 1 := by simp [Polynomial.eval_mul, hp0, hq0]
  refine ⟨heval, le_antisymm ?_ (one_le_norm_aeval_volterraL2CLM_of_eval_zero_eq_one _ heval)⟩
  rw [map_mul]
  calc ‖Polynomial.aeval (volterraL2CLM ℂ) p * Polynomial.aeval (volterraL2CLM ℂ) q‖
      ≤ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ * ‖Polynomial.aeval (volterraL2CLM ℂ) q‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = 1 := by rw [hpnorm, hqnorm, mul_one]

/-- The set $\{p \in \mathbb{C}[z] : p(0) = 1 \wedge \|p(V)\| = 1\}$ is both a convex set over
$\mathbb{R}$ and a multiplicative semigroup. -/
theorem convex_and_mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM :
    let S : Set (Polynomial ℂ) :=
      {p : Polynomial ℂ | p.eval 0 = 1 ∧ ‖Polynomial.aeval (volterraL2CLM ℂ) p‖ = 1}
    Convex ℝ S ∧ ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S :=
  ⟨convex_eval_zero_eq_one_norm_aeval_volterraL2CLM,
    fun _ hp _ hq ↦ mul_mem_eval_zero_eq_one_norm_aeval_volterraL2CLM hp hq⟩

end ConvexSemigroup

end Papers.arxiv_2206_09947

end
