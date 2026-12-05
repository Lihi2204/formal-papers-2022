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

public import PaperLib.Analysis.InnerProductSpace.CompactNumericalRange
public import Papers.arxiv_2206_09947.LinearAsymptotics

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Support Function and Boundary Curves of the Volterra Numerical Range

Formalization of Lumer's support-function evaluation for `MeasureTheory.volterraL2CLM ℂ`, the
parametrization of the boundary curves and vertical segment of $W(V)$, plane-wave membership in
$W(V)$, $0 \in W(V)$, compactness and convexity of $W(V)$, and the infinite-dimensional
counterexample to the literal universal compact-operator remark on line 745 of Section 4 of
Thomas Ransford and Nathan Walsh, *Norms of polynomials of the Volterra
operator* (`arXiv:2206.09947v2`, `manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.nontrivial_lp_complex_unitIcc`,
  `Papers.arxiv_2206_09947.supRe_exp_mul_volterraL2CLM`,
  `Papers.arxiv_2206_09947.supportFun_numericalRangeConvexBody_volterraL2CLM`.
- `Papers.arxiv_2206_09947.volterraNRCurvePos`,
  `Papers.arxiv_2206_09947.volterraNRCurveNeg`,
  `Papers.arxiv_2206_09947.volterraNRBoundary`,
  `Papers.arxiv_2206_09947.isCompact_volterraNRBoundary`.
- `Papers.arxiv_2206_09947.volterraNRCurvePos_mem_numericalRange`,
  `Papers.arxiv_2206_09947.volterraNRCurveNeg_mem_numericalRange`,
  `Papers.arxiv_2206_09947.zero_mem_numericalRange_volterraL2CLM`,
  `Papers.arxiv_2206_09947.segment_mem_numericalRange_volterraL2CLM`,
  `Papers.arxiv_2206_09947.volterraNRBoundary_subset_numericalRange_volterraL2CLM`,
  `Papers.arxiv_2206_09947.isCompact_numericalRange_volterraL2CLM`,
  `Papers.arxiv_2206_09947.convex_numericalRange_volterraL2CLM`,
  `Papers.arxiv_2206_09947.not_forall_isCompact_numericalRange_of_isCompactOperator`,
  `Papers.arxiv_2206_09947.exists_isCompactOperator_not_isCompact_numericalRange_lp`,
  `Papers.arxiv_2206_09947.isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional`,
  `Papers.arxiv_2206_09947.isCompact_numericalRange_of_zero_mem`,
  `Papers.arxiv_2206_09947.isCompact_numericalRange_rankOne_lp_single`.

## Source correspondence

- `manuscript2.tex`, Section 4 (,
   and proof on lines 782–796).

## Formalization notes

None for . The passing background remark on line 745 (*"If further $T$ is a compact
operator, then $W(T)$ is compact"*) fails in infinite dimensions unless $0 \in W(T)$; see
`Papers.arxiv_2206_09947.not_forall_isCompact_numericalRange_of_isCompactOperator`,
`Papers.arxiv_2206_09947.exists_isCompactOperator_not_isCompact_numericalRange_lp`,
`Papers.arxiv_2206_09947.isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional`,
`Papers.arxiv_2206_09947.isCompact_numericalRange_of_zero_mem`,
`Papers.arxiv_2206_09947.isCompact_numericalRange_rankOne_lp_single`, and
`Papers/arxiv_2206_09947/README.md`.
-/

public section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Asymptotics

namespace Papers.arxiv_2206_09947

open MeasureTheory

section SupportFunction

/-- The complex Hilbert space `Lp ℂ 2 unitIccMeasure` is nontrivial. -/
theorem nontrivial_lp_complex_unitIcc : Nontrivial (Lp ℂ 2 unitIccMeasure) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact volterraL2CLM_ne_zero ℂ (Subsingleton.elim _ _)

attribute [local instance] nontrivial_lp_complex_unitIcc

private lemma tendsto_lumerQuotient_volterraL2CLM {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Tendsto
      (fun r : ℝ ↦
        (‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ - 1) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sinc θ / 2)) := by
  have hbig : (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ -
        (1 + r * (Real.sinc θ / 2))) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 :=
    norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq hθ
  have hzero : Tendsto (fun r : ℝ ↦
      (‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ -
        (1 + r * (Real.sinc θ / 2))) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv := (hbig.trans_isLittleO
      ((Asymptotics.isLittleO_pow_id (by norm_num : (1 : ℕ) < 2)).mono nhdsWithin_le_nhds))
      |>.tendsto_div_nhds_zero
    exact hdiv.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
      dsimp only)
  have hadd := hzero.add_const (Real.sinc θ / 2)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  field_simp [hr.ne']
  ring

/-- Lumer real-part supremum of `exp (I * θ) • volterraL2CLM ℂ` for every $\theta \in [-\pi, \pi]$:
`(exp (I * θ) • V).supRe = Real.sinc θ / 2`. -/
theorem supRe_exp_mul_volterraL2CLM {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (Complex.exp (Complex.I * (θ : ℂ)) • volterraL2CLM ℂ).supRe = Real.sinc θ / 2 := by
  exact tendsto_nhds_unique
    (ContinuousLinearMap.tendsto_lumerQuotient_exp (volterraL2CLM ℂ) θ)
    (tendsto_lumerQuotient_volterraL2CLM hθ)

/-- Support function of the closed numerical range of `volterraL2CLM ℂ` along
`reMulDual (exp (I * θ))` equals `Real.sinc θ / 2` for every $\theta \in [-\pi, \pi]$. -/
theorem supportFun_numericalRangeConvexBody_volterraL2CLM {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
      (volterraL2CLM ℂ).numericalRangeConvexBody.supportFun
        (Complex.reMulDual (Complex.exp (Complex.I * (θ : ℂ)))) =
      Real.sinc θ / 2 := by
  rw [← ContinuousLinearMap.supRe_eq_supportFun_numericalRangeConvexBody]
  exact supRe_exp_mul_volterraL2CLM hθ

end SupportFunction

section ComplexHelpers

private lemma I_div_two_pi_re : (Complex.I / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
  rw [Complex.div_ofReal_re, Complex.I_re, zero_div]

private lemma I_div_two_pi_im : (Complex.I / ((2 * Real.pi : ℝ) : ℂ)).im = (2 * Real.pi)⁻¹ := by
  rw [Complex.div_ofReal_im, Complex.I_im, one_div]

private lemma neg_I_div_two_pi_re : (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)).re = 0 := by
  rw [neg_div, Complex.neg_re, I_div_two_pi_re, neg_zero]

private lemma neg_I_div_two_pi_im :
    (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)).im = -(2 * Real.pi)⁻¹ := by
  rw [neg_div, Complex.neg_im, I_div_two_pi_im]

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]

private lemma re_exp_I_mul_mul (θ : ℝ) (z : ℂ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
  rw [exp_I_mul_ofReal]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
    mul_one]

end ComplexHelpers

section BoundaryCurves

/-- Upper boundary curve $t \mapsto \frac{1 - \cos t}{t^2} + i \frac{t - \sin t}{t^2}$ of the
numerical range of `volterraL2CLM ℂ` (continuously extended by $1/2$ at $t = 0$). -/
noncomputable def volterraNRCurvePos (t : ℝ) : ℂ :=
  ⟨Real.sinc (t / 2) ^ 2 / 2, if t = 0 then 0 else (t - Real.sin t) / t ^ 2⟩

/-- Defining formula for `volterraNRCurvePos`. -/
theorem volterraNRCurvePos_def :
    volterraNRCurvePos = fun t : ℝ ↦
      ⟨Real.sinc (t / 2) ^ 2 / 2, if t = 0 then 0 else (t - Real.sin t) / t ^ 2⟩ := by rfl

@[simp, grind =]
theorem volterraNRCurvePos_re (t : ℝ) :
    (volterraNRCurvePos t).re = Real.sinc (t / 2) ^ 2 / 2 := by rfl

@[simp, grind =]
theorem volterraNRCurvePos_im (t : ℝ) :
    (volterraNRCurvePos t).im = if t = 0 then 0 else (t - Real.sin t) / t ^ 2 := by rfl

/-- Lower boundary curve $t \mapsto \frac{1 - \cos t}{t^2} - i \frac{t - \sin t}{t^2}$ of the
numerical range of `volterraL2CLM ℂ` (complex conjugate of `volterraNRCurvePos t`). -/
noncomputable def volterraNRCurveNeg (t : ℝ) : ℂ :=
  star (volterraNRCurvePos t)

/-- Defining formula for `volterraNRCurveNeg`. -/
theorem volterraNRCurveNeg_def :
    volterraNRCurveNeg = fun t : ℝ ↦ star (volterraNRCurvePos t) := by rfl

/-- Pointwise conjugation formula for `volterraNRCurveNeg`. -/
@[grind =]
theorem volterraNRCurveNeg_apply (t : ℝ) :
    volterraNRCurveNeg t = star (volterraNRCurvePos t) := by rfl

/-- Symmetry of the upper and lower boundary curves under negation of the parameter $t$. -/
theorem volterraNRCurvePos_neg (t : ℝ) : volterraNRCurvePos (-t) = volterraNRCurveNeg t := by
  apply Complex.ext
  · simp [volterraNRCurvePos, volterraNRCurveNeg, neg_div]
  · simp only [volterraNRCurvePos, volterraNRCurveNeg, Complex.star_def, Complex.conj_im,
      neg_eq_zero, Real.sin_neg, neg_sq]
    split_ifs with ht
    · simp
    · ring

/-- Symmetry: `volterraNRCurveNeg (-t) = volterraNRCurvePos t`. -/
theorem volterraNRCurveNeg_neg (t : ℝ) : volterraNRCurveNeg (-t) = volterraNRCurvePos t := by
  simp [volterraNRCurveNeg, volterraNRCurvePos_neg]

@[simp, grind =]
theorem volterraNRCurvePos_zero : volterraNRCurvePos 0 = (1 / 2 : ℂ) := by
  apply Complex.ext <;> simp [volterraNRCurvePos]

@[simp, grind =]
theorem volterraNRCurveNeg_zero : volterraNRCurveNeg 0 = (1 / 2 : ℂ) := by
  simp [volterraNRCurveNeg]

@[simp, grind =]
theorem volterraNRCurvePos_two_pi :
    volterraNRCurvePos (2 * Real.pi) = Complex.I / ((2 * Real.pi : ℝ) : ℂ) := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  apply Complex.ext
  · simp only [volterraNRCurvePos, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      Real.sinc_pi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      I_div_two_pi_re]
  · simp only [volterraNRCurvePos, hpi, ↓reduceIte, Real.sin_two_pi, sub_zero, I_div_two_pi_im]
    field_simp [hpi]

@[simp, grind =]
theorem volterraNRCurveNeg_two_pi :
    volterraNRCurveNeg (2 * Real.pi) = -Complex.I / ((2 * Real.pi : ℝ) : ℂ) := by
  rw [volterraNRCurveNeg, volterraNRCurvePos_two_pi]
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re, I_div_two_pi_re, neg_I_div_two_pi_re]
  · rw [Complex.star_def, Complex.conj_im, I_div_two_pi_im, neg_I_div_two_pi_im]

private lemma sinc_half_sq_div_two_eq {t : ℝ} (ht : t ≠ 0) :
    Real.sinc (t / 2) ^ 2 / 2 = (1 - Real.cos t) / t ^ 2 := by
  rw [Real.sinc_of_ne_zero (div_ne_zero ht two_ne_zero), div_pow, Real.sin_sq_eq_half_sub,
    show 2 * (t / 2) = t by ring]
  field_simp [ht]

/-- Quotient representation of `volterraNRCurvePos t` for $t \ne 0$:
`((1 - cos t) / t^2) + i ((t - sin t) / t^2)`. -/
theorem volterraNRCurvePos_eq_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    volterraNRCurvePos t =
      (((1 - Real.cos t) / t ^ 2 : ℝ) : ℂ) +
        Complex.I * (((t - Real.sin t) / t ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [volterraNRCurvePos, sinc_half_sq_div_two_eq ht, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      add_zero]
  · simp only [volterraNRCurvePos, ht, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_add]

/-- Quotient representation of `volterraNRCurveNeg t` for $t \ne 0$:
`((1 - cos t) / t^2) - i ((t - sin t) / t^2)`. -/
theorem volterraNRCurveNeg_eq_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    volterraNRCurveNeg t =
      (((1 - Real.cos t) / t ^ 2 : ℝ) : ℂ) -
        Complex.I * (((t - Real.sin t) / t ^ 2 : ℝ) : ℂ) := by
  rw [volterraNRCurveNeg, volterraNRCurvePos_eq_of_ne_zero ht, Complex.star_def, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma continuous_volterraNRCurvePos_im :
    Continuous (fun t : ℝ ↦ if t = 0 then 0 else (t - Real.sin t) / t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (t - Real.sin t) / t ^ 2
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (6 * ε) 1, lt_min (by positivity) zero_lt_one, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq]
    change |g x - g 0| < ε
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero]
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [g] using hε
    · have hbd : |g x| ≤ |x| / 6 := by
        dsimp only [g]
        simp only [hx0, ↓reduceIte]
        rw [abs_div, abs_pow, sq]
        have hsin := Real.abs_sub_sin_le x
        have hdiv : |x - Real.sin x| / (|x| * |x|) ≤ (|x| ^ 3 / 6) / (|x| * |x|) :=
          div_le_div_of_nonneg_right hsin (mul_nonneg (abs_nonneg x) (abs_nonneg x))
        have hx_abs : |x| ≠ 0 := abs_ne_zero.2 hx0
        calc |x - Real.sin x| / (|x| * |x|)
            ≤ (|x| ^ 3 / 6) / (|x| * |x|) := hdiv
          _ = |x| / 6 := by field_simp [hx_abs]
      have hx_lt : |x| < 6 * ε := hx.trans_le (min_le_left _ _)
      linarith
  · have heq : g =ᶠ[𝓝 t] fun x ↦ (x - Real.sin x) / x ^ 2 := by
      filter_upwards [eventually_ne_nhds ht] with x hx
      simp [g, hx]
    have hc : ContinuousAt (fun x : ℝ ↦ (x - Real.sin x) / x ^ 2) t :=
      (continuousAt_id.sub Real.continuous_sin.continuousAt).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht)
    exact hc.congr heq.symm

/-- Continuity of `volterraNRCurvePos` everywhere on $\mathbb{R}$. -/
theorem continuous_volterraNRCurvePos : Continuous volterraNRCurvePos := by
  have hfun : volterraNRCurvePos = fun t : ℝ ↦
      ((Real.sinc (t / 2) ^ 2 / 2 : ℝ) : ℂ) +
        Complex.I * ((if t = 0 then (0 : ℝ) else (t - Real.sin t) / t ^ 2 : ℝ) : ℂ) := by
    funext t
    apply Complex.ext
    · simp only [volterraNRCurvePos, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    · simp only [volterraNRCurvePos, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_add]
  rw [hfun]
  have hre : Continuous fun t : ℝ ↦ Real.sinc (t / 2) ^ 2 / 2 :=
    ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2).div_const 2
  exact (Complex.continuous_ofReal.comp hre).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_volterraNRCurvePos_im))

/-- Continuity of `volterraNRCurveNeg` everywhere on $\mathbb{R}$. -/
theorem continuous_volterraNRCurveNeg : Continuous volterraNRCurveNeg := by
  rw [volterraNRCurveNeg_def]
  exact continuous_star.comp continuous_volterraNRCurvePos

/-- Boundary curve union of $W(V)$: the vertical segment $[-i/(2\pi), i/(2\pi)]$ together with the
two curves `volterraNRCurvePos '' [0, 2π]` and `volterraNRCurveNeg '' [0, 2π]`. -/
noncomputable def volterraNRBoundary : Set ℂ :=
  segment ℝ (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)) (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) ∪
    volterraNRCurvePos '' Set.Icc 0 (2 * Real.pi) ∪
    volterraNRCurveNeg '' Set.Icc 0 (2 * Real.pi)

/-- Defining formula for `volterraNRBoundary`. -/
theorem volterraNRBoundary_def :
    volterraNRBoundary =
      segment ℝ (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)) (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) ∪
        volterraNRCurvePos '' Set.Icc 0 (2 * Real.pi) ∪
        volterraNRCurveNeg '' Set.Icc 0 (2 * Real.pi) := by rfl

/-- Compactness of `volterraNRBoundary`. -/
theorem isCompact_volterraNRBoundary : IsCompact volterraNRBoundary := by
  have hseg : IsCompact
      (segment ℝ (-Complex.I / ((2 * Real.pi : ℝ) : ℂ))
        (Complex.I / ((2 * Real.pi : ℝ) : ℂ))) := by
    rw [segment_eq_image']
    exact (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (by fun_prop)
  rw [volterraNRBoundary_def]
  exact (hseg.union (isCompact_Icc.image continuous_volterraNRCurvePos)).union
    (isCompact_Icc.image continuous_volterraNRCurveNeg)

end BoundaryCurves

section NumericalRangeIdentification

private noncomputable def planeWaveFun (α : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (α : ℂ) * (x : ℂ))

private lemma continuous_planeWaveFun (α : ℝ) : Continuous (planeWaveFun α) := by
  unfold planeWaveFun; fun_prop

private noncomputable def planeWaveLp (α : ℝ) : Lp ℂ 2 unitIccMeasure :=
  (memLp_unitIcc_of_continuousOn (continuous_planeWaveFun α).continuousOn).toLp (planeWaveFun α)

private lemma norm_planeWaveFun (α x : ℝ) : ‖planeWaveFun α x‖ = 1 := by
  unfold planeWaveFun
  rw [mul_assoc, ← Complex.ofReal_mul]
  exact Complex.norm_exp_I_mul_ofReal (α * x)

private lemma norm_planeWaveLp (α : ℝ) : ‖planeWaveLp α‖ = 1 := by
  have hmem := memLp_unitIcc_of_continuousOn (continuous_planeWaveFun α).continuousOn
  have hsq : ‖planeWaveLp α‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hint : ∫ x, ⟪planeWaveLp α x, planeWaveLp α x⟫_ℂ ∂unitIccMeasure = (1 : ℂ) := by
      have h1 : ∫ x, ⟪planeWaveLp α x, planeWaveLp α x⟫_ℂ ∂unitIccMeasure =
          ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℂ) := by
        calc ∫ x, ⟪planeWaveLp α x, planeWaveLp α x⟫_ℂ ∂unitIccMeasure
            = ∫ _ : ℝ, (1 : ℂ) ∂unitIccMeasure := by
              refine integral_congr_ae ?_
              filter_upwards [hmem.coeFn_toLp] with x hx
              have hpx : planeWaveLp α x = planeWaveFun α x := hx
              rw [hpx, inner_self_eq_norm_sq_to_K, norm_planeWaveFun α x, RCLike.ofReal_one,
                one_pow]
          _ = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℂ) :=
              integral_Icc_eq_integral_Ioc
          _ = ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℂ) :=
              (intervalIntegral.integral_of_le zero_le_one).symm
      rw [h1, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hint]
    simp
  nlinarith [norm_nonneg (planeWaveLp α)]

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa only [mul_comm _ (Complex.exp _)] using hlin.cexp

private lemma l2VolterraFun_planeWaveFun {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    l2VolterraFun (planeWaveFun α) x =
      (Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) - 1) / (Complex.I * (α : ℂ)) := by
  let c : ℂ := Complex.I * (α : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hα)
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
      (planeWaveFun α t) t := fun t ↦ by
    convert (hasDerivAt_cexp_const_mul c t).div_const c using 1
    rw [mul_div_cancel_left₀ _ hc, planeWaveFun, mul_assoc]
  rw [l2VolterraFun_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((continuous_planeWaveFun α).intervalIntegrable 0 x)]
  simp only [c, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_assoc, sub_div]

private lemma inner_planeWaveLp_volterraL2CLM (α : ℝ) :
    ⟪planeWaveLp α, volterraL2CLM ℂ (planeWaveLp α)⟫_ℂ = volterraNRCurveNeg α := by
  have hmem := memLp_unitIcc_of_continuousOn (continuous_planeWaveFun α).continuousOn
  have hVf := continuousOn_l2VolterraFun (continuous_planeWaveFun α).continuousOn
  have hVmem := memLp_unitIcc_of_continuousOn hVf
  have hV_eq : volterraL2CLM ℂ (planeWaveLp α) = hVmem.toLp (l2VolterraFun (planeWaveFun α)) :=
    volterraL2CLM_toLp_eq (continuous_planeWaveFun α).continuousOn
  rw [L2.inner_def, hV_eq]
  have hint_eq : ∫ x, ⟪planeWaveLp α x,
        (hVmem.toLp (l2VolterraFun (planeWaveFun α))) x⟫_ℂ ∂unitIccMeasure =
      ∫ x in (0 : ℝ)..(1 : ℝ),
        starRingEnd ℂ (planeWaveFun α x) * l2VolterraFun (planeWaveFun α) x := by
    calc ∫ x, ⟪planeWaveLp α x,
            (hVmem.toLp (l2VolterraFun (planeWaveFun α))) x⟫_ℂ ∂unitIccMeasure
        = ∫ x, starRingEnd ℂ (planeWaveFun α x) *
            l2VolterraFun (planeWaveFun α) x ∂unitIccMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [hmem.coeFn_toLp, hVmem.coeFn_toLp] with x hx1 hx2
            have hx1' : planeWaveLp α x = planeWaveFun α x := hx1
            have hx2' : hVmem.toLp (l2VolterraFun (planeWaveFun α)) x =
                l2VolterraFun (planeWaveFun α) x := hx2
            rw [hx1', hx2', RCLike.inner_apply, mul_comm]
      _ = ∫ x in Set.Ioc (0 : ℝ) 1,
            starRingEnd ℂ (planeWaveFun α x) * l2VolterraFun (planeWaveFun α) x :=
            integral_Icc_eq_integral_Ioc
      _ = ∫ x in (0 : ℝ)..(1 : ℝ),
            starRingEnd ℂ (planeWaveFun α x) * l2VolterraFun (planeWaveFun α) x :=
            (intervalIntegral.integral_of_le zero_le_one).symm
  rw [hint_eq]
  rcases eq_or_ne α 0 with rfl | hα
  · have hfun : (fun x : ℝ ↦
        starRingEnd ℂ (planeWaveFun 0 x) * l2VolterraFun (planeWaveFun 0) x) =
        fun x : ℝ ↦ (x : ℂ) := by
      ext x
      simp [planeWaveFun, l2VolterraFun_apply]
    rw [hfun]
    have hcomm : ∫ x in (0 : ℝ)..(1 : ℝ), (x : ℂ) =
        ((∫ x in (0 : ℝ)..(1 : ℝ), x : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, id_eq] using
        Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume)
          (continuous_id.intervalIntegrable 0 1)
    rw [hcomm, integral_id]
    norm_num [volterraNRCurveNeg_zero]
  · have hstar : ∀ x : ℝ,
        starRingEnd ℂ (planeWaveFun α x) = Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ)) :=
      fun x ↦ by
        simp [planeWaveFun, ← Complex.exp_conj, mul_assoc]
    let c : ℂ := Complex.I * (α : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hα)
    have hintegrand : (fun x : ℝ ↦
        starRingEnd ℂ (planeWaveFun α x) * l2VolterraFun (planeWaveFun α) x) =
        fun x : ℝ ↦ (1 - Complex.exp (-c * (x : ℂ))) / c := by
      ext x
      rw [hstar x, l2VolterraFun_planeWaveFun hα x, mul_div_assoc', mul_sub, mul_one,
        ← Complex.exp_add]
      have hsum : -Complex.I * (α : ℂ) * (x : ℂ) + Complex.I * (α : ℂ) * (x : ℂ) = 0 := by ring
      rw [hsum, Complex.exp_zero]
      simp only [c, neg_mul, mul_assoc]
    rw [hintegrand, intervalIntegral.integral_div]
    have hsub_int : ∫ x in (0 : ℝ)..(1 : ℝ), (1 - Complex.exp (-c * (x : ℂ))) =
        1 - (1 - Complex.exp (-c)) / c := by
      have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume 0 1 := intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))) volume 0 1 :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, sub_zero,
        one_smul]
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Complex.exp (-c * (s : ℂ)) / c)
          (Complex.exp (-c * (t : ℂ))) t := fun t ↦ by
        convert ((hasDerivAt_cexp_const_mul (-c) t).neg).div_const c using 1
        have hnum : -(-c * Complex.exp (-c * (t : ℂ))) / c = Complex.exp (-c * (t : ℂ)) := by
          field_simp [hc]
        exact hnum.symm
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint2]
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    rw [hsub_int, volterraNRCurveNeg_eq_of_ne_zero hα]
    have hcsq : c * c = -((α : ℂ) ^ 2) := by dsimp only [c]; ring_nf; rw [Complex.I_sq]; ring
    have hexp_c : Complex.exp (-c) = (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) := by
      dsimp only [c]
      rw [show -(Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) by
          rw [Complex.ofReal_neg]; ring,
        exp_I_mul_ofReal]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [show (1 - (1 - Complex.exp (-c)) / c) / c = (c - (1 - Complex.exp (-c))) / (c * c) by
        field_simp [hc],
      hcsq, hexp_c]
    dsimp only [c]
    push_cast
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
    field_simp [hαc]
    ring

/-- Every point on `volterraNRCurveNeg t` lies in `(volterraL2CLM ℂ).numericalRange`. -/
theorem volterraNRCurveNeg_mem_numericalRange (t : ℝ) :
    volterraNRCurveNeg t ∈ (volterraL2CLM ℂ).numericalRange :=
  (volterraL2CLM ℂ).mem_numericalRange_iff.2
    ⟨planeWaveLp t, norm_planeWaveLp t, inner_planeWaveLp_volterraL2CLM t⟩

/-- Every point on `volterraNRCurvePos t` lies in `(volterraL2CLM ℂ).numericalRange`. -/
theorem volterraNRCurvePos_mem_numericalRange (t : ℝ) :
    volterraNRCurvePos t ∈ (volterraL2CLM ℂ).numericalRange := by
  rw [← volterraNRCurveNeg_neg t]
  exact volterraNRCurveNeg_mem_numericalRange (-t)

/-- The origin `0` lies in the numerical range `(volterraL2CLM ℂ).numericalRange`. -/
theorem zero_mem_numericalRange_volterraL2CLM :
    (0 : ℂ) ∈ (volterraL2CLM ℂ).numericalRange := by
  have hpos := volterraNRCurvePos_mem_numericalRange (2 * Real.pi)
  have hneg := volterraNRCurveNeg_mem_numericalRange (2 * Real.pi)
  rw [volterraNRCurvePos_two_pi] at hpos
  rw [volterraNRCurveNeg_two_pi] at hneg
  have hmid := (volterraL2CLM ℂ).convex_numericalRange hpos hneg
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) +
      (1 / 2 : ℝ) • (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)) = 0 := by
    simp only [Complex.real_smul]
    ring
  rwa [hzero] at hmid

/-- The boundary segment `[-i/(2π), i/(2π)]` is contained in `(volterraL2CLM ℂ).numericalRange`. -/
theorem segment_mem_numericalRange_volterraL2CLM :
    segment ℝ (-Complex.I / ((2 * Real.pi : ℝ) : ℂ)) (Complex.I / ((2 * Real.pi : ℝ) : ℂ)) ⊆
      (volterraL2CLM ℂ).numericalRange := by
  have hneg : -Complex.I / ((2 * Real.pi : ℝ) : ℂ) ∈ (volterraL2CLM ℂ).numericalRange := by
    simpa [volterraNRCurveNeg_two_pi] using volterraNRCurveNeg_mem_numericalRange (2 * Real.pi)
  have hpos : Complex.I / ((2 * Real.pi : ℝ) : ℂ) ∈ (volterraL2CLM ℂ).numericalRange := by
    simpa [volterraNRCurvePos_two_pi] using volterraNRCurvePos_mem_numericalRange (2 * Real.pi)
  exact (volterraL2CLM ℂ).convex_numericalRange.segment_subset hneg hpos

/-- The boundary union `volterraNRBoundary` is contained in `(volterraL2CLM ℂ).numericalRange`. -/
theorem volterraNRBoundary_subset_numericalRange_volterraL2CLM :
    volterraNRBoundary ⊆ (volterraL2CLM ℂ).numericalRange := by
  rw [volterraNRBoundary_def]
  refine Set.union_subset (Set.union_subset segment_mem_numericalRange_volterraL2CLM ?_) ?_
  · rintro _ ⟨t, _, rfl⟩; exact volterraNRCurvePos_mem_numericalRange t
  · rintro _ ⟨t, _, rfl⟩; exact volterraNRCurveNeg_mem_numericalRange t

/-- Compactness of `(volterraL2CLM ℂ).numericalRange`. -/
theorem isCompact_numericalRange_volterraL2CLM :
    IsCompact (volterraL2CLM ℂ).numericalRange :=
  ContinuousLinearMap.isCompact_numericalRange_of_zero_mem
    (isCompactOperator_volterraL2CLM ℂ) zero_mem_numericalRange_volterraL2CLM

/-- Convexity of `(volterraL2CLM ℂ).numericalRange`. -/
theorem convex_numericalRange_volterraL2CLM :
    Convex ℝ (volterraL2CLM ℂ).numericalRange :=
  (volterraL2CLM ℂ).convex_numericalRange

/-- Concrete infinite-dimensional counterexample on `ℓ²(ℕ, ℂ)` to the passing Section 4 background
remark (`manuscript2.tex`, line 745, *"If further $T$ is a compact operator, then $W(T)$ is
compact"*): `ContinuousLinearMap.invSuccDiagLp` is a compact operator whose numerical range
`(0, 1]` is not compact. -/
theorem exists_isCompactOperator_not_isCompact_numericalRange_lp :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsCompactOperator T ∧ ¬ IsCompact T.numericalRange :=
  ⟨ContinuousLinearMap.invSuccDiagLp, ContinuousLinearMap.isCompactOperator_invSuccDiagLp,
    ContinuousLinearMap.not_isCompact_numericalRange_invSuccDiagLp⟩

/-- Formal disproof of the literal universal compact-operator background remark in Section 4
(`manuscript2.tex`, line 745): it is not true that every compact operator on every complete complex
Hilbert space has compact numerical range. -/
theorem not_forall_isCompact_numericalRange_of_isCompactOperator :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H), IsCompactOperator T → IsCompact T.numericalRange := by
  intro h
  exact ContinuousLinearMap.not_isCompact_numericalRange_invSuccDiagLp (𝕜 := ℂ)
    (h (lp (fun _ : ℕ ↦ ℂ) 2) ContinuousLinearMap.invSuccDiagLp
      ContinuousLinearMap.isCompactOperator_invSuccDiagLp)

/-- Compactness dichotomy for compact operators on an infinite-dimensional complete complex Hilbert
space: `T.numericalRange` is compact if and only if `(0 : ℂ) ∈ T.numericalRange`. -/
theorem isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    IsCompact T.numericalRange ↔ (0 : ℂ) ∈ T.numericalRange :=
  ContinuousLinearMap.isCompact_numericalRange_iff_zero_mem_of_not_finiteDimensional hH hT

/-- If `T` is a compact operator on a complete complex Hilbert space and
`(0 : ℂ) ∈ T.numericalRange`, then `T.numericalRange` is compact. -/
theorem isCompact_numericalRange_of_zero_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (h0 : (0 : ℂ) ∈ T.numericalRange) : IsCompact T.numericalRange :=
  ContinuousLinearMap.isCompact_numericalRange_of_zero_mem hT h0

/-- Positive infinite-dimensional compactness witness: on `ℓ²(ℕ, ℂ)`, the compact rank-one operator
sending `e₁` to `e₀` has compact numerical range. -/
theorem isCompact_numericalRange_rankOne_lp_single :
    IsCompact (InnerProductSpace.rankOne ℂ
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).numericalRange :=
  ContinuousLinearMap.isCompact_numericalRange_rankOne_lp_single

end NumericalRangeIdentification

end Papers.arxiv_2206_09947

end
