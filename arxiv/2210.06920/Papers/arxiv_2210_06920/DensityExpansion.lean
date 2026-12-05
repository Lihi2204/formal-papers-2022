module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density and distribution function of a strictly stable law in the vicinity of
   zero", arXiv:2210.06920 (v1), https://arxiv.org/abs/2210.06920, DOI:
   https://doi.org/10.3390/math10203861. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2210_06920.Defs
public import Papers.arxiv_2210_06920.GammaStirling
public import Papers.arxiv_2210_06920.InversionAndZeroCDF

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Power-Series Expansion of the Strictly Stable Probability Density near Zero

Formalizes Theorem 1, Corollary 1, and
Remark 1 of `arXiv:2210.06920v1`:

1. **Integral representation and remainder bounds (`Theorem 1`)**: term-by-term Bateman Gamma
   integration of the half-line Fourier inversion formula (`eq:gx0_tmp1`–`eq:gx0_tmp2`), the
   repaired remainder bound with `(cos (π / 2 * α * θ))^(-(N + 1) / α)` together with the `θ = 0`
   specialization (`eq:absRN`), the accuracy threshold estimates (`eq:x_eps`), and comparison with
   Zolotarev's parameterization `"B"` remainder bound (`eq:RN_zlt`).
2. **Convergence and divergence dichotomy (`Corollary 1`)**: `O(x^N)` asymptotics as `x → 0`,
   divergence for `0 < α < 1` (`|θ| < 1`, `x ≠ 0`), vanishing at the boundary `|θ| = 1`,
   geometric convergence on `|x| < 1` and divergence on `1 ≤ |x|` for `α = 1` (`eq:gx0_a1`),
   and everywhere convergence for `1 < α ≤ 2`.
3. **Higher derivatives and Taylor expansion at `α = 1` (`Remark 1`)**: closed-form `n`-th
   derivative formula (`eq:g_n_der`) and origin derivatives (`eq:dg(0)dx`) of the asymmetric
   Cauchy density, together with direct Taylor series convergence on `|x| < 1`.

## Main declarations

* `Papers.arxiv_2210_06920.densityPartialSum_eq_integral`,
  `Papers.arxiv_2210_06920.densityRemainder_eq_integral`: half-line integral representations
  of the density partial sum and remainder (`eq:gx0_tmp1`, `eq:RNx0_tmp1`).
* `Papers.arxiv_2210_06920.densityRemainder_abs_le_repaired`,
  `Papers.arxiv_2210_06920.densityRemainder_abs_le_of_theta_zero`: repaired and `θ = 0`
  remainder bounds (`eq:absRN`).
* `Papers.arxiv_2210_06920.densityRemainder_abs_le_eps_repaired`,
  `Papers.arxiv_2210_06920.densityRemainder_abs_le_eps_of_theta_zero`: error guarantees below
  the threshold coordinates (`eq:x_eps`).
* `Papers.arxiv_2210_06920.densityRemainder_repaired_eq_zolotarev`: exact equality between
  the repaired bound and Zolotarev's parameterization `"B"` bound (`eq:RN_zlt`) for `0 < α < 1`.
* `Papers.arxiv_2210_06920.densityRemainder_isBigO_pow_zero`,
  `Papers.arxiv_2210_06920.not_tendsto_densityPartialSum_of_lt_one`,
  `Papers.arxiv_2210_06920.densityPartialSum_eq_zero_of_abs_theta_eq_one`,
  `Papers.arxiv_2210_06920.tendsto_densityPartialSum_one`,
  `Papers.arxiv_2210_06920.hasSum_densitySeries_one`,
  `Papers.arxiv_2210_06920.not_tendsto_densityPartialSum_one_of_one_le`,
  `Papers.arxiv_2210_06920.tendsto_densityPartialSum_of_one_lt_alpha`,
  `Papers.arxiv_2210_06920.hasSum_densitySeries_of_one_lt_alpha`: Corollary 1 convergence and
  divergence classification.
* `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStablePDF_one_eq_sum`,
  `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStablePDF_one_zero_sum`,
  `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStablePDF_one_zero`,
  `Papers.arxiv_2210_06920.hasSum_taylorSeries_strictlyStablePDF_one`,
  `Papers.arxiv_2210_06920.taylorSeries_strictlyStablePDF_one_term_eq`: Remark 1 higher
  derivatives and Taylor expansion at `α = 1`.

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Theorem 1 (`\label{th:gx0_expan}`, lines 101–186 & 369–381): `densityPartialSum_eq_integral`,
    `densityRemainder_eq_integral`, `densityRemainder_abs_le_repaired`,
    `densityRemainder_abs_le_of_theta_zero`, `densityRemainder_abs_le_eps_repaired`,
    `densityRemainder_abs_le_eps_of_theta_zero`.
  - Section 6 (`\label{eq:RN_zlt}`, lines 688–696): `densityRemainder_repaired_eq_zolotarev`.
  - Corollary 1 (`\label{corol:gN0_a><1}`, lines 192–279):
    `densityRemainder_isBigO_pow_zero`, `not_tendsto_densityPartialSum_of_lt_one`,
    `densityPartialSum_eq_zero_of_abs_theta_eq_one`, `tendsto_densityPartialSum_one`,
    `hasSum_densitySeries_one`, `not_tendsto_densityPartialSum_one_of_one_le`,
    `tendsto_densityPartialSum_of_one_lt_alpha`, `hasSum_densitySeries_of_one_lt_alpha`.
  - Remark 1 (`\label{rm:pdf_a1}`, lines 283–367):
    `iteratedDeriv_strictlyStablePDF_one_eq_sum`, `iteratedDeriv_strictlyStablePDF_one_zero_sum`,
    `iteratedDeriv_strictlyStablePDF_one_zero`, `hasSum_taylorSeries_strictlyStablePDF_one`,
    `taylorSeries_strictlyStablePDF_one_term_eq`.

## Formalization Notes

* In Theorem 1 and `\label{eq:x_eps}`, the factor
  `(cos (π / 2 * α * θ))^(-(N + 1) / α)` is omitted when `θ ≠ 0`; `densityRemainder_abs_le_repaired`
  and `densityRemainder_abs_le_eps_repaired` supply the corrected bound and threshold, while
  `densityRemainder_abs_le_of_theta_zero` and `densityRemainder_abs_le_eps_of_theta_zero` recover
  the exact printed expressions at `θ = 0`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2210_06920

/-! ### Integral Representations (`Theorem 1`, `eq:gx0_tmp1`, `eq:RNx0_tmp1`) -/

private lemma integrableOn_strictlyStableCF_mul_rpow {α θ r : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ strictlyStableCF t α (-θ) 1 * ((t ^ r : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  have hα : 0 < α := h.alpha_pos
  have ha : 0 < Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_pos hdeg
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-Real.cos (π / 2 * α * θ) * t ^ α))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hr hα ha
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ strictlyStableCF t α (-θ) 1 * ((t ^ r : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuous_strictlyStableCF hα (-θ) 1).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))))).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_strictlyStableCF, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le r), abs_of_pos ht, mul_neg, Real.cos_neg, one_mul]
  ring_nf
  exact le_rfl

private lemma integrableOn_strictlyStableCF_mul_term {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (n : ℕ) (x : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦
        strictlyStableCF t α (-θ) 1 *
          ((Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)))
      (Ioi (0 : ℝ)) := by
  have hr : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint := (integrableOn_strictlyStableCF_mul_rpow h hdeg hr).mul_const
    (Complex.I ^ n * (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ)))
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast]
  push_cast
  ring

private lemma integral_strictlyStableCF_mul_rpow_eq {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), strictlyStableCF t α (-θ) 1 * ((t ^ (n : ℝ) : ℝ) : ℂ)) =
      ((α⁻¹ * Real.Gamma ((n + 1 : ℝ) / α) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((π / 2 * (n + 1 : ℝ) * θ : ℝ) : ℂ)) := by
  have hα : 0 < α := h.alpha_pos
  have hαne : α ≠ 0 := h.alpha_ne_zero
  let φ : ℝ → ℝ := fun u ↦ u ^ α⁻¹
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    have hu' : (φ u) ^ α = u := Real.rpow_inv_rpow (le_of_lt hu) hαne
    have hv' : (φ v) ^ α = v := Real.rpow_inv_rpow (le_of_lt hv) hαne
    rw [← hu', ← hv', huv]
  have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (α⁻¹ * u ^ (α⁻¹ - 1)) (Ioi (0 : ℝ)) u :=
    fun u (hu : 0 < u) ↦ (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).hasDerivWithinAt
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi, φ]
    refine ⟨?_, fun ht ↦ ⟨t ^ α, Real.rpow_pos_of_pos ht α, Real.rpow_rpow_inv ht.le hαne⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact Real.rpow_pos_of_pos hu _
  let g : ℝ → ℂ := fun t ↦ strictlyStableCF t α (-θ) 1 * ((t ^ (n : ℝ) : ℝ) : ℂ)
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj g
  rw [hφ_img] at himg
  have hsubst :
      (∫ t in Ioi (0 : ℝ), g t) =
        ((α⁻¹ : ℝ) : ℂ) *
          ∫ u in Ioi (0 : ℝ),
            ((u ^ ((n + 1 : ℝ) / α - 1) : ℝ) : ℂ) *
              Complex.exp (-((1 : ℝ) : ℂ) * (u : ℂ) *
                Complex.exp (Complex.I * ((π / 2 * α * θ : ℝ) : ℂ))) := by
    rw [himg, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hφ_pos : 0 < φ u := Real.rpow_pos_of_pos hu _
    have habs : |α⁻¹ * u ^ (α⁻¹ - 1)| = α⁻¹ * u ^ (α⁻¹ - 1) :=
      abs_of_pos (mul_pos (inv_pos.mpr hα) (Real.rpow_pos_of_pos hu _))
    rw [habs, Complex.real_smul]
    dsimp only [g, φ]
    rw [strictlyStableCF_pos_t hφ_pos α (-θ) 1, Real.rpow_inv_rpow hu.le hαne,
      Complex.ofReal_mul, mul_assoc ((α⁻¹ : ℝ) : ℂ),
      ← mul_assoc ((u ^ (α⁻¹ - 1) : ℝ) : ℂ),
      mul_right_comm ((u ^ (α⁻¹ - 1) : ℝ) : ℂ), ← Complex.ofReal_mul,
      ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    have hexp_pow : α⁻¹ - 1 + α⁻¹ * (n : ℝ) = (n + 1 : ℝ) / α - 1 := by
      field_simp [hαne]
      ring
    have hexp_arg :
        Complex.exp (-Complex.I * ((π / 2 * α * -θ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((π / 2 * α * θ : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [hexp_pow, hexp_arg]
  dsimp only [g] at hsubst
  have hγ : 0 < (n + 1 : ℝ) / α := by positivity
  rw [hsubst, integral_rpow_mul_exp_neg_mul_exp_I_eq hγ zero_lt_one (h.abs_pi_half_mul_lt hdeg)]
  have hγβ : ((n + 1 : ℝ) / α) * (π / 2 * α * θ) = π / 2 * (n + 1 : ℝ) * θ := by
    field_simp [hαne]
  rw [hγβ]
  simp only [Real.one_rpow, Complex.ofReal_one, mul_one, Complex.ofReal_mul]
  ring

/-- Half-line integral representation of the `N`-th density partial sum. -/
theorem densityPartialSum_eq_integral {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) (x : ℝ) :
    densityPartialSum N x α θ =
      π⁻¹ *
        (∫ t in Ioi (0 : ℝ),
          strictlyStableCF t α (-θ) 1 *
            ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)).re := by
  have hmul_sum :
      (∫ t in Ioi (0 : ℝ),
        strictlyStableCF t α (-θ) 1 *
          ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)) =
      ∑ n ∈ Finset.range N,
        ∫ t in Ioi (0 : ℝ),
          strictlyStableCF t α (-θ) 1 *
            ((Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)) := by
    simp_rw [Finset.mul_sum]
    exact MeasureTheory.integral_finsetSum (Finset.range N)
      (fun n _ ↦ integrableOn_strictlyStableCF_mul_term h hdeg n x)
  rw [hmul_sum, Complex.re_sum, densityPartialSum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm :
      (∫ t in Ioi (0 : ℝ),
        strictlyStableCF t α (-θ) 1 *
          ((Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ))) =
      (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ n) *
        ∫ t in Ioi (0 : ℝ), strictlyStableCF t α (-θ) 1 * ((t ^ (n : ℝ) : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_natCast]
    push_cast
    ring
  rw [hterm, integral_strictlyStableCF_mul_rpow_eq h hdeg n]
  have hrearr :
      (((x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * Complex.I ^ n) *
        (((α⁻¹ * Real.Gamma ((n + 1 : ℝ) / α) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((π / 2 * (n + 1 : ℝ) * θ : ℝ) : ℂ))) =
      ((α⁻¹ * (x ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) : ℝ) : ℂ) *
        (Complex.I ^ n * Complex.exp (-Complex.I * ((π / 2 * (n + 1 : ℝ) * θ : ℝ) : ℂ))) := by
    push_cast
    ring
  rw [hrearr, Complex.re_ofReal_mul, re_I_pow_mul_exp_neg_I_mul_eq_sin, mul_inv]
  ring

/-- Half-line integral representation of the `N`-th density remainder. -/
theorem densityRemainder_eq_integral {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) (x : ℝ) :
    densityRemainder N x α θ =
      π⁻¹ *
        (∫ t in Ioi (0 : ℝ),
          strictlyStableCF t α (-θ) 1 *
            (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
              ∑ n ∈ Finset.range N,
                (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ))).re := by
  have hdeg_neg : ¬(α = 1 ∧ |(-θ)| = 1) := by simpa [abs_neg] using hdeg
  have hint1 :
      IntegrableOn
        (fun t : ℝ ↦ strictlyStableCF t α (-θ) 1 * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (Ioi (0 : ℝ)) := by
    have h1 := (integrable_exp_mul_strictlyStableCF h.neg_theta hdeg_neg (-x)).integrableOn
      (s := Ioi (0 : ℝ))
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hint2 :
      IntegrableOn
        (fun t : ℝ ↦
          strictlyStableCF t α (-θ) 1 *
            ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ))
        (Ioi (0 : ℝ)) := by
    simp_rw [Finset.mul_sum]
    exact MeasureTheory.integrable_finsetSum (Finset.range N)
      (fun n _ ↦ integrableOn_strictlyStableCF_mul_term h hdeg n x)
  have hpdf_rewrite :
      strictlyStablePDF α θ x =
        π⁻¹ *
          (∫ t in Ioi (0 : ℝ),
            strictlyStableCF t α (-θ) 1 * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re := by
    rw [strictlyStablePDF_eq_halfline_neg_theta h hdeg x]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [densityRemainder_def, hpdf_rewrite,
    densityPartialSum_eq_integral h hdeg N x, ← mul_sub, ← Complex.sub_re,
    ← MeasureTheory.integral_sub hint1 hint2]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-! ### Remainder Bounds, Thresholds, and Zolotarev Comparison (`Theorem 1`, `eq:absRN`) -/

/-- Repaired upper bound on the density series remainder, including the
`(cos (π / 2 * α * θ))^(-(N + 1) / α)` factor when `θ ≠ 0`. -/
theorem densityRemainder_abs_le_repaired {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) (x : ℝ) :
    |densityRemainder N x α θ| ≤
      (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
  have hα : 0 < α := h.alpha_pos
  have ha : 0 < Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_pos hdeg
  have hN_gt : (-1 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let g : ℝ → ℂ := fun t ↦
    strictlyStableCF t α (-θ) 1 *
      (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
        ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ))
  let maj : ℝ → ℝ := fun t ↦
    (|x| ^ N / (N.factorial : ℝ)) * (t ^ (N : ℝ) * Real.exp (-Real.cos (π / 2 * α * θ) * t ^ α))
  have hmaj_int : IntegrableOn maj (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hN_gt hα ha).const_mul _
  have hpt : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖g t‖ ≤ maj t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g, maj]
    rw [norm_mul, norm_strictlyStableCF, abs_of_pos ht, mul_neg, Real.cos_neg, one_mul]
    have hrem :
        ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
          ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)‖ ≤
          |t * x| ^ N / (N.factorial : ℝ) := by
      have h1 := norm_exp_I_mul_sub_sum_le (t * x) N
      simpa [mul_assoc, Complex.ofReal_mul] using h1
    have hrem' : |t * x| ^ N / (N.factorial : ℝ) =
        (|x| ^ N / (N.factorial : ℝ)) * t ^ (N : ℝ) := by
      rw [abs_mul, abs_of_pos ht, mul_pow, Real.rpow_natCast]
      ring
    calc
      Real.exp (-(t ^ α * Real.cos (π / 2 * α * θ))) *
          ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
            ∑ n ∈ Finset.range N, (Complex.I * (t : ℂ) * (x : ℂ)) ^ n / (n.factorial : ℂ)‖
          ≤ Real.exp (-(t ^ α * Real.cos (π / 2 * α * θ))) *
              ((|x| ^ N / (N.factorial : ℝ)) * t ^ (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrem.trans_eq hrem') (Real.exp_pos _).le
      _ = (|x| ^ N / (N.factorial : ℝ)) *
            (t ^ (N : ℝ) * Real.exp (-Real.cos (π / 2 * α * θ) * t ^ α)) := by
            ring_nf
  have hint_norm : ‖∫ t in Ioi (0 : ℝ), g t‖ ≤ ∫ t in Ioi (0 : ℝ), maj t :=
    norm_integral_le_of_norm_le hmaj_int hpt
  have hmaj_eval :
      (∫ t in Ioi (0 : ℝ), maj t) =
        (|x| ^ N / (N.factorial : ℝ)) *
          ((Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) *
            (1 / α) * Real.Gamma ((N + 1 : ℝ) / α)) := by
    dsimp only [maj]
    rw [MeasureTheory.integral_const_mul,
      _root_.integral_rpow_mul_exp_neg_mul_rpow hα hN_gt ha, neg_div]
  rw [densityRemainder_eq_integral h hdeg N x, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc
    π⁻¹ * |(∫ t in Ioi (0 : ℝ), g t).re|
        ≤ π⁻¹ * ‖∫ t in Ioi (0 : ℝ), g t‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ π⁻¹ * ∫ t in Ioi (0 : ℝ), maj t :=
          mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr Real.pi_pos.le)
    _ = (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
          (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
          rw [hmaj_eval, mul_inv, one_div]
          ring

/-- Exact remainder bound of Theorem 1 in the symmetric case `θ = 0`. -/
theorem densityRemainder_abs_le_of_theta_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (N : ℕ) (x : ℝ) :
    |densityRemainder N x α 0| ≤
      (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) := by
  have hadm : IsAdmissibleParam α 0 := by
    rw [isAdmissibleParam_iff]
    refine ⟨hα0, hα2, ?_⟩
    simp only [abs_zero, le_min_iff, zero_le_one, true_and, sub_nonneg]
    exact (le_div_iff₀ hα0).mpr (by linarith)
  have hdeg : ¬(α = 1 ∧ |(0 : ℝ)| = 1) := by simp
  have h := densityRemainder_abs_le_repaired hadm hdeg N x
  simpa using h

/-- Error guarantee `\label{eq:x_eps}` below the repaired threshold coordinate
`densityThresholdRepaired N α θ eps`. -/
theorem densityRemainder_abs_le_eps_repaired {α θ eps x : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps)
    (hx : |x| ≤ densityThresholdRepaired N α θ eps) :
    |densityRemainder N x α θ| ≤ eps := by
  have hα : 0 < α := h.alpha_pos
  have ha : 0 < Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_pos hdeg
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hGam_pos : 0 < Real.Gamma ((N + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hbase_pos : 0 < α * π * eps * (N.factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α) := by
    positivity
  have hpow : |x| ^ N ≤ (densityThresholdRepaired N α θ eps) ^ N :=
    pow_le_pow_left₀ (abs_nonneg x) hx N
  have hthr_pow :
      (densityThresholdRepaired N α θ eps) ^ N =
        (Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) *
          (α * π * eps * (N.factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)) := by
    rw [densityThresholdRepaired_def, densityThreshold_def, mul_pow,
      ← Real.rpow_natCast _ N, ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast _ N, ← Real.rpow_mul hbase_pos.le]
    have he1 : ((N + 1 : ℝ) / α) / (N : ℝ) * (N : ℝ) = (N + 1 : ℝ) / α :=
      div_mul_cancel₀ _ hNne
    have he2 : 1 / (N : ℝ) * (N : ℝ) = 1 := one_div_mul_cancel hNne
    rw [he1, he2, Real.rpow_one]
  have hcos_cancel :
      (Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  calc
    |densityRemainder N x α θ|
        ≤ (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
            (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) :=
          densityRemainder_abs_le_repaired h hdeg N x
    _ ≤ (α * π)⁻¹ * ((densityThresholdRepaired N α θ eps) ^ N / (N.factorial : ℝ)) *
          Real.Gamma ((N + 1 : ℝ) / α) *
          (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
          gcongr
    _ = eps * ((Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) *
          (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))) := by
          rw [hthr_pow]
          field_simp [hα.ne', Real.pi_ne_zero, hfac_pos.ne', hGam_pos.ne']
    _ = eps := by rw [hcos_cancel, mul_one]

/-- Error guarantee `\label{eq:x_eps}` below `densityThreshold N α eps` at `θ = 0`. -/
theorem densityRemainder_abs_le_eps_of_theta_zero {α eps x : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (heps : 0 < eps) (hx : |x| ≤ densityThreshold N α eps) :
    |densityRemainder N x α 0| ≤ eps := by
  have hadm : IsAdmissibleParam α 0 := by
    rw [isAdmissibleParam_iff]
    refine ⟨hα0, hα2, ?_⟩
    simp only [abs_zero, le_min_iff, zero_le_one, true_and, sub_nonneg]
    exact (le_div_iff₀ hα0).mpr (by linarith)
  have hdeg : ¬(α = 1 ∧ |(0 : ℝ)| = 1) := by simp
  have hthr : densityThresholdRepaired N α 0 eps = densityThreshold N α eps := by
    simp [densityThresholdRepaired_def]
  exact densityRemainder_abs_le_eps_repaired hadm hdeg hN heps (hthr ▸ hx)

/-- Exact identification of the repaired remainder bound with Zolotarev's parameterization `"B"`
bound when `0 < α < 1`, where `β = θ * K(α) / α = θ` with
`K(α) = α - 1 + sign(1 - α)`. -/
theorem densityRemainder_repaired_eq_zolotarev {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα1 : α < 1) (N : ℕ) (x : ℝ) :
    (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) =
      (π * α)⁻¹ * (Real.Gamma ((N + 1 : ℝ) / α) / (N.factorial : ℝ)) *
        (Real.cos (π / 2 * α * (θ * (α - 1 + Real.sign (1 - α)) / α))) ^
          (-((N + 1 : ℝ) / α)) * |x| ^ N := by
  have hαne : α ≠ 0 := h.alpha_ne_zero
  have hK : α - 1 + Real.sign (1 - α) = α := by
    rw [Real.sign_of_pos (sub_pos.mpr hα1)]
    ring
  have hbeta : θ * (α - 1 + Real.sign (1 - α)) / α = θ := by
    rw [hK]
    field_simp [hαne]
  rw [hbeta]
  ring

/-! ### Convergence and Divergence Classification (`Corollary 1`) -/

/-- Asymptotic remainder estimate `R_N^0(x, α, θ) = O(x^N)` as `x → 0` for any nondegenerate
admissible `(α, θ)` and fixed truncation order `N` (`Corollary 1`). -/
theorem densityRemainder_isBigO_pow_zero {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) :
    (fun x : ℝ ↦ densityRemainder N x α θ) =O[𝓝 0] fun x : ℝ ↦ x ^ N := by
  rw [isBigO_iff]
  refine ⟨(α * π)⁻¹ * (N.factorial : ℝ)⁻¹ * Real.Gamma ((N + 1 : ℝ) / α) *
    (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)), Eventually.of_forall fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact (densityRemainder_abs_le_repaired h hdeg N x).trans_eq (by ring)

/-- Divergence of the density partial sums as `N → ∞` when `0 < α < 1`, `-1 < θ < 1`, and
`x ≠ 0` (`Corollary 1`). -/
theorem not_tendsto_densityPartialSum_of_lt_one {α θ x : ℝ} (h : IsAdmissibleParam α θ)
    (hα1 : α < 1) (hθ1 : -1 < θ) (hθ2 : θ < 1) (hx : x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ densityPartialSum N x α θ) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hα0 : 0 < α := h.alpha_pos
  have hterm0 :
      Tendsto
        (fun n : ℕ ↦
          (α * π)⁻¹ *
            ((x ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
              Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))))
        atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦ densityPartialSum (n + 1) x α θ - densityPartialSum n x α θ)
        atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [densityPartialSum_succ]
    ring
  obtain ⟨c, hc_pos, hc_bound⟩ := sin_pi_half_mul_one_sub_lower_bound hθ1 hθ2
  let M : ℝ := ((α * π)⁻¹ * c)⁻¹
  have hM_pos : 0 < M := by positivity
  have hdiv :
      Tendsto (fun n : ℕ ↦ |x| ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α))
        atTop atTop :=
    tendsto_gamma_div_factorial_mul_rpow_atTop_of_lt_one hα0 hα1 (abs_pos.mpr hx)
  have hev_small := (Metric.tendsto_nhds.mp hterm0) (1 / 2) (by norm_num)
  have hev_big := hdiv.eventually (eventually_ge_atTop M)
  obtain ⟨n, ⟨hn_small, hn_small1⟩, ⟨hn_big, hn_big1⟩⟩ :=
    ((hev_small.and ((tendsto_add_atTop_nat 1).eventually hev_small)).and
      (hev_big.and ((tendsto_add_atTop_nat 1).eventually hev_big))).exists
  have hGam_n : 0 < Real.Gamma ((n + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
  have hGam_n1 : 0 < Real.Gamma ((n + 1 + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_n : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_n1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hbound_n :
      (α * π)⁻¹ * (|x| ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α)) *
        |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| < 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
      abs_of_pos (inv_pos.mpr (mul_pos hα0 Real.pi_pos)),
      abs_of_pos hfac_n, abs_of_pos hGam_n] at hn_small
    linarith
  have hbound_n1 :
      (α * π)⁻¹ * (|x| ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 + 1 : ℝ) / α)) *
        |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| < 1 / 2 := by
    push_cast at hn_small1
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
      abs_of_pos (inv_pos.mpr (mul_pos hα0 Real.pi_pos)),
      abs_of_pos hfac_n1, abs_of_pos hGam_n1] at hn_small1
    have hcast : (n : ℝ) + 1 + 1 = (n + 2 : ℝ) := by ring
    rw [hcast] at hn_small1 ⊢
    simpa [mul_assoc] using hn_small1
  have hmul_c : 1 ≤ (α * π)⁻¹ * M * c := by
    dsimp only [M]
    field_simp [hα0.ne', Real.pi_ne_zero, hc_pos.ne']
    exact le_rfl
  have hc_n := hc_bound n
  rcases le_max_iff.mp hc_n with hs0 | hs1
  · have h1 : 1 ≤ (α * π)⁻¹ * (|x| ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α)) *
        |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| :=
      hmul_c.trans (by gcongr)
    linarith
  · have hbig1 :
        M ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 + 1 : ℝ) / α) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hn_big1
    have h1 : 1 ≤ (α * π)⁻¹ *
        (|x| ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 + 1 : ℝ) / α)) *
        |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| :=
      hmul_c.trans (by gcongr)
    linarith

/-- At the boundary `|θ| = 1`, every term of `densityPartialSum N x α θ` vanishes identically. -/
theorem densityPartialSum_eq_zero_of_abs_theta_eq_one {θ : ℝ} (hθ : |θ| = 1)
    (N : ℕ) (x α : ℝ) :
    densityPartialSum N x α θ = 0 := by
  rw [densityPartialSum_def]
  have hsum :
      (∑ n ∈ Finset.range N,
        (x ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hsin : Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) = 0 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hθ with rfl | rfl
      · simp
      · have harg : π / 2 * (n + 1 : ℝ) * (1 - (-1 : ℝ)) = ((n + 1 : ℤ) : ℝ) * π := by
          push_cast
          ring
        rw [harg, Real.sin_int_mul_pi]
    rw [hsin, mul_zero]
  rw [hsum, mul_zero]

/-! ### Higher Derivatives and Taylor Expansion at `α = 1` (`Remark 1`) -/

private lemma iteratedDeriv_ofReal_inv_sub (w : ℂ) (hw : ∀ x : ℝ, (x : ℂ) ≠ w)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) x =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((x : ℂ) - w)⁻¹ ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((t : ℂ) - w)⁻¹ ^ (n + 1) :=
      Eventually.of_forall ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsub : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - w) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const w
    have hinv : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) (-(((x : ℂ) - w) ^ 2)⁻¹) x := by
      convert hsub.inv (sub_ne_zero.mpr (hw x)) using 1
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹ ^ (n + 1))
        (-((n + 1 : ℕ) : ℂ) * ((x : ℂ) - w)⁻¹ ^ (n + 2)) x := by
      convert hinv.pow (n + 1) using 1
      rw [Nat.add_sub_cancel, pow_add]
      field_simp [sub_ne_zero.mpr (hw x)]
    rw [(hpow.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))).deriv, Nat.factorial_succ]
    push_cast
    ring

private lemma strictlyStablePDF_one_eq_im_inv {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (x : ℝ) :
    strictlyStablePDF 1 θ x =
      π⁻¹ * (((x : ℂ) - Complex.exp (Complex.I * ((π / 2 * (1 - θ) : ℝ) : ℂ)))⁻¹).im := by
  rw [strictlyStablePDF_one hθ1 hθ2 x]
  set φ : ℝ := π / 2 * (1 - θ)
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    have h1 : 0 < 1 - θ := by linarith
    positivity
  have hφ_lt : φ < π := by
    dsimp only [φ]
    nlinarith [pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hcos_eq : Real.cos (π * θ / 2) = Real.sin φ := by
    have harg : π * θ / 2 = π / 2 - φ := by dsimp only [φ]; ring
    rw [harg, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin (π * θ / 2) = Real.cos φ := by
    have harg : π * θ / 2 = π / 2 - φ := by dsimp only [φ]; ring
    rw [harg, Real.sin_pi_div_two_sub]
  let D : ℝ := x ^ 2 - 2 * x * Real.cos φ + 1
  have hD_eq : D = (x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
    dsimp only [D]
    calc
      x ^ 2 - 2 * x * Real.cos φ + 1
          = (x - Real.cos φ) ^ 2 + (1 - Real.cos φ ^ 2) := by ring
      _ = (x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by rw [Real.sin_sq]
  have hD_pos : 0 < D := by
    rw [hD_eq]
    positivity
  let z : ℂ := (x : ℂ) - Complex.exp (Complex.I * (φ : ℂ))
  let u : ℂ := ((x - Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I
  have hz_eq : z = ((x - Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hzu : z * u = (D : ℂ) := by
    rw [hz_eq]
    dsimp only [u]
    calc
      (((x - Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I) *
          (((x - Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I)
          = (((x - Real.cos φ : ℝ) : ℂ)) ^ 2 - (((Real.sin φ : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2 := by
            ring
      _ = (((x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]
            push_cast
            ring
      _ = (D : ℂ) := by rw [← hD_eq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hzu
    exact Complex.ofReal_ne_zero.mpr hD_pos.ne' hzu.symm
  have hinv : z⁻¹ = u * ((D⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hz_ne
    rw [mul_inv_cancel₀ hz_ne, ← mul_assoc, hzu, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one]
  have hden_eq : x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 = D := by
    rw [hsin_eq]
  rw [hden_eq]
  change Real.cos (π * θ / 2) / (π * D) = π⁻¹ * (z⁻¹).im
  rw [hinv, Complex.mul_im]
  simp only [u, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add, hcos_eq]
  field_simp [Real.pi_ne_zero, hD_pos.ne']
  ring

private lemma im_inv_sub_exp_I_pow_eq_sum {φ : ℝ} (hφ : 0 < Real.sin φ) (n : ℕ) (x : ℝ) :
    (((x : ℂ) - Complex.exp (Complex.I * (φ : ℂ)))⁻¹ ^ (n + 1)).im =
      Real.sin φ *
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k *
            (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos φ) ^ (n - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos φ + 1) ^ (n - k + 1) := by
  let D : ℝ := x ^ 2 - 2 * x * Real.cos φ + 1
  have hD_eq : D = (x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
    dsimp only [D]
    calc
      x ^ 2 - 2 * x * Real.cos φ + 1
          = (x - Real.cos φ) ^ 2 + (1 - Real.cos φ ^ 2) := by ring
      _ = (x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by rw [Real.sin_sq]
  have hD_pos : 0 < D := by
    rw [hD_eq]
    positivity
  let z : ℂ := (x : ℂ) - Complex.exp (Complex.I * (φ : ℂ))
  let u : ℂ := ((x - Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I
  have hz_eq : z = ((x - Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hzu : z * u = (D : ℂ) := by
    rw [hz_eq]
    dsimp only [u]
    calc
      (((x - Real.cos φ : ℝ) : ℂ) - ((Real.sin φ : ℝ) : ℂ) * Complex.I) *
          (((x - Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I)
          = (((x - Real.cos φ : ℝ) : ℂ)) ^ 2 - (((Real.sin φ : ℝ) : ℂ)) ^ 2 * Complex.I ^ 2 := by
            ring
      _ = (((x - Real.cos φ) ^ 2 + Real.sin φ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]
            push_cast
            ring
      _ = (D : ℂ) := by rw [← hD_eq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hzu
    exact Complex.ofReal_ne_zero.mpr hD_pos.ne' hzu.symm
  have hinv : z⁻¹ = u * ((D⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hz_ne
    rw [mul_inv_cancel₀ hz_ne, ← mul_assoc, hzu, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hD_pos.ne', Complex.ofReal_one]
  let R : ℝ := Real.sqrt D
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hD_pos
  have hR_sq : R ^ 2 = D := Real.sq_sqrt hD_pos.le
  let c : ℝ := (x - Real.cos φ) / R
  let s : ℝ := Real.sin φ / R
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    rw [div_pow, div_pow, ← add_div, ← hD_eq, hR_sq, div_self hD_pos.ne']
  have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_le : c ≤ 1 := by nlinarith [sq_nonneg s]
  let ψ : ℝ := Real.arccos c
  have hcos_ψ : Real.cos ψ = c := Real.cos_arccos hc_ge hc_le
  have hsin_ψ : Real.sin ψ = s := by
    have hsin_nn : 0 ≤ Real.sin ψ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg c) (Real.arccos_le_pi c)
    have hs_pos : 0 < s := div_pos hφ hR_pos
    have hsq : Real.sin ψ ^ 2 = s ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq ψ
      rw [hcos_ψ] at h1
      linarith
    nlinarith
  have hu_polar : u = (R : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_ψ, hsin_ψ]
    dsimp only [u, c, s]
    push_cast
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    field_simp [hRne]
  have hu_pow_im : (u ^ (n + 1)).im = R ^ (n + 1) * Real.sin ((n + 1 : ℝ) * ψ) := by
    rw [hu_polar, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
    have harg : ((n + 1 : ℕ) : ℂ) * ((ψ : ℂ) * Complex.I) =
        (((n + 1 : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    ring
  change (z⁻¹ ^ (n + 1)).im = _
  rw [hinv, mul_pow, ← Complex.ofReal_pow, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [hu_pow_im, sin_nat_mul_eq_sum n ψ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : 2 * k ≤ n := by omega
  have hR_sin : R * Real.sin ψ = Real.sin φ := by
    rw [hsin_ψ]
    dsimp only [s]
    field_simp [hR_pos.ne']
  have h2R_cos : 2 * R * Real.cos ψ = 2 * x - 2 * Real.cos φ := by
    rw [hcos_ψ]
    dsimp only [c]
    have h1 : 2 * R * ((x - Real.cos φ) / R) = 2 * (x - Real.cos φ) := by
      field_simp [hR_pos.ne']
    linarith
  have hR_pow_split :
      R ^ (n + 1) = R * R ^ (n - 2 * k) * (R ^ 2) ^ k := by
    rw [← pow_mul, ← pow_succ', ← pow_add]
    congr 1
    omega
  have hD_pow_split :
      D ^ k * (D⁻¹) ^ (n + 1) = (D ^ (n - k + 1))⁻¹ := by
    rw [inv_pow]
    have hDn : D ^ (n + 1) = D ^ k * D ^ (n - k + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hDk_ne : D ^ k ≠ 0 := pow_ne_zero k hD_pos.ne'
    have hDnk_ne : D ^ (n - k + 1) ≠ 0 := pow_ne_zero _ hD_pos.ne'
    rw [hDn]
    field_simp [hDk_ne, hDnk_ne]
  calc
    R ^ (n + 1) *
        (Real.sin ψ *
          ((-1 : ℝ) ^ k *
            (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * Real.cos ψ) ^ (n - 2 * k))) *
        (D⁻¹) ^ (n + 1)
        = (R * Real.sin ψ) *
            ((-1 : ℝ) ^ k *
              (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)))) *
            (2 * R * Real.cos ψ) ^ (n - 2 * k) *
            ((R ^ 2) ^ k * (D⁻¹) ^ (n + 1)) := by
          rw [hR_pow_split, mul_pow]
          ring
    _ = Real.sin φ *
          ((-1 : ℝ) ^ k *
            (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos φ) ^ (n - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos φ + 1) ^ (n - k + 1)) := by
          rw [hR_sin, h2R_cos, hR_sq, hD_pow_split]
          dsimp only [D]
          ring

private lemma iteratedDeriv_im_inv_sub (w : ℂ) (hw : ∀ x : ℝ, (x : ℂ) ≠ w)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (((t : ℂ) - w)⁻¹).im) x =
      (iteratedDeriv n (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) x).im := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hev : iteratedDeriv n (fun t : ℝ ↦ (((t : ℂ) - w)⁻¹).im) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (iteratedDeriv n (fun s : ℝ ↦ ((s : ℂ) - w)⁻¹) t).im :=
      Eventually.of_forall ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hfn_eq : iteratedDeriv n (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) =
        fun t : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((t : ℂ) - w)⁻¹ ^ (n + 1) :=
      funext (iteratedDeriv_ofReal_inv_sub w hw n)
    rw [hfn_eq]
    have hsub : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - w) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const w
    have hinv : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹) (-(((x : ℂ) - w) ^ 2)⁻¹) x := by
      convert hsub.inv (sub_ne_zero.mpr (hw x)) using 1
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - w)⁻¹ ^ (n + 1))
        (-((n + 1 : ℕ) : ℂ) * ((x : ℂ) - w)⁻¹ ^ (n + 2)) x := by
      convert hinv.pow (n + 1) using 1
      rw [Nat.add_sub_cancel, pow_add]
      field_simp [sub_ne_zero.mpr (hw x)]
    have hdiff : DifferentiableAt ℝ
        (fun t : ℝ ↦ (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((t : ℂ) - w)⁻¹ ^ (n + 1)) x :=
      (hpow.const_mul _).differentiableAt
    have him_deriv :
        HasDerivAt (fun t : ℝ ↦
          ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ((t : ℂ) - w)⁻¹ ^ (n + 1)).im)
          (deriv (fun t : ℝ ↦
            (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((t : ℂ) - w)⁻¹ ^ (n + 1)) x).im x := by
      simpa [Function.comp_def, Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt
    rw [him_deriv.deriv, iteratedDeriv_succ, hfn_eq]

/-- Closed-form `n`-th derivative of the asymmetric Cauchy density at `α = 1`. -/
theorem iteratedDeriv_strictlyStablePDF_one_eq_sum {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (strictlyStablePDF 1 θ) x =
      (Real.sin (π / 2 * (1 - θ)) / π) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ (n - k) *
            ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
              ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos (π / 2 * (1 - θ)) + 1) ^ (n - k + 1) := by
  let φ : ℝ := π / 2 * (1 - θ)
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    have h1 : 0 < 1 - θ := by linarith
    positivity
  have hφ_lt : φ < π := by
    dsimp only [φ]
    nlinarith [pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  let w : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hw_ne : ∀ t : ℝ, (t : ℂ) ≠ w := by
    intro t ht
    have him := congr_arg Complex.im ht
    have hw_im : w.im = Real.sin φ := by
      dsimp only [w]
      rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [Complex.ofReal_im, hw_im] at him
    linarith
  have hfn : strictlyStablePDF 1 θ =
      fun t : ℝ ↦ π⁻¹ * (((t : ℂ) - w)⁻¹).im := by
    funext t
    rw [strictlyStablePDF_one_eq_im_inv hθ1 hθ2 t]
  rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_im_inv_sub w hw_ne n x,
    iteratedDeriv_ofReal_inv_sub w hw_ne n x]
  have hcoeff :
      π⁻¹ * ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ((x : ℂ) - w)⁻¹ ^ (n + 1)).im =
      π⁻¹ * (-1 : ℝ) ^ n * (n.factorial : ℝ) * (((x : ℂ) - w)⁻¹ ^ (n + 1)).im := by
    have hcast :
        ((-1 : ℂ) ^ n * (n.factorial : ℂ) * ((x : ℂ) - w)⁻¹ ^ (n + 1)) =
        (((-1 : ℝ) ^ n * (n.factorial : ℝ) : ℝ) : ℂ) * (((x : ℂ) - w)⁻¹ ^ (n + 1)) := by
      push_cast
      ring
    rw [hcast, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hcoeff, im_inv_sub_exp_I_pow_eq_sum hsin_pos n x, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  have hφ_def : π / 2 * (1 - θ) = φ := rfl
  simp_rw [hφ_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ n := by omega
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - k) := by
    have hneg1 : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by
      rw [← inv_pow]
      norm_num
    rw [← hneg1, ← pow_sub₀ (-1 : ℝ) (by norm_num) hk_le]
  calc
    π⁻¹ * (-1 : ℝ) ^ n * (n.factorial : ℝ) *
        (Real.sin φ *
          ((-1 : ℝ) ^ k *
            (((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos φ) ^ (n - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos φ + 1) ^ (n - k + 1)))
        = (Real.sin φ / π) *
            (((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) *
              ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
                ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
              (2 * x - 2 * Real.cos φ) ^ (n - 2 * k) /
              (x ^ 2 - 2 * x * Real.cos φ + 1) ^ (n - k + 1)) := by
          ring
    _ = (Real.sin φ / π) *
          ((-1 : ℝ) ^ (n - k) *
            ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
              ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos φ) ^ (n - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos φ + 1) ^ (n - k + 1)) := by
          rw [hsign]

/-- Finite-sum formula for the `n`-th derivative at `x = 0` of the asymmetric Cauchy density. -/
theorem iteratedDeriv_strictlyStablePDF_one_zero_sum {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (n : ℕ) :
    iteratedDeriv n (strictlyStablePDF 1 θ) 0 =
      (Real.sin (π / 2 * (1 - θ)) / π) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ k *
            ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
              ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) := by
  rw [iteratedDeriv_strictlyStablePDF_one_eq_sum hθ1 hθ2 n 0]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : 2 * k ≤ n := by omega
  have hneg :
      (0 - 2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) =
        (-1 : ℝ) ^ (n - 2 * k) * (2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) := by
    rw [show (0 : ℝ) - 2 * Real.cos (π / 2 * (1 - θ)) =
      (-1 : ℝ) * (2 * Real.cos (π / 2 * (1 - θ))) by ring, mul_pow]
  have hsign : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - 2 * k) = (-1 : ℝ) ^ k := by
    rw [← pow_add]
    have hexp : (n - k) + (n - 2 * k) = 2 * (n - 2 * k) + k := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  rw [hneg]
  calc
    (-1 : ℝ) ^ (n - k) *
        ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
        ((-1 : ℝ) ^ (n - 2 * k) * (2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k)) /
        (0 - 0 * Real.cos (π / 2 * (1 - θ)) + 1) ^ (n - k + 1)
        = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (n - 2 * k)) *
            ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
              ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
            (2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) := by ring
    _ = (-1 : ℝ) ^ k *
          ((n.factorial : ℝ) * ((n - k).factorial : ℝ) /
            ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
          (2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 2 * k) := by rw [hsign]

/-- Closed-form evaluation of the `n`-th derivative at `x = 0` of the asymmetric Cauchy density
(`Remark 1`). -/
theorem iteratedDeriv_strictlyStablePDF_one_zero {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (n : ℕ) :
    iteratedDeriv n (strictlyStablePDF 1 θ) 0 =
      (n.factorial : ℝ) / π * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
  have harg : π / 2 * (n + 1 : ℝ) * (1 - θ) = (n + 1 : ℝ) * (π / 2 * (1 - θ)) := by ring
  rw [iteratedDeriv_strictlyStablePDF_one_zero_sum hθ1 hθ2 n, harg,
    sin_nat_mul_eq_sum n (π / 2 * (1 - θ)), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Equality between the `n`-th Taylor term of `strictlyStablePDF 1 θ` at `0` and the `n`-th
term of `eq:gx0_a1`. -/
theorem taylorSeries_strictlyStablePDF_one_term_eq {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (n : ℕ) (x : ℝ) :
    (iteratedDeriv n (strictlyStablePDF 1 θ) 0 / (n.factorial : ℝ)) * x ^ n =
      π⁻¹ * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) * x ^ n := by
  rw [iteratedDeriv_strictlyStablePDF_one_zero hθ1 hθ2 n]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Direct geometric-series Taylor expansion of `strictlyStablePDF 1 θ x` on `|x| < 1`
(`Remark 1`). -/
theorem hasSum_taylorSeries_strictlyStablePDF_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n (strictlyStablePDF 1 θ) 0 / (n.factorial : ℝ)) * x ^ n)
      (strictlyStablePDF 1 θ x) := by
  let φ : ℝ := π / 2 * (1 - θ)
  let w : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hgeom_arg : ‖(x : ℂ) * w⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, hw_norm, inv_one, mul_one]
    exact hx
  have hgeom :
      HasSum (fun n : ℕ ↦ w⁻¹ * ((x : ℂ) * w⁻¹) ^ n) (w⁻¹ * (1 - (x : ℂ) * w⁻¹)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hgeom_arg).mul_left w⁻¹
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact one_ne_zero)
  have hsum_val : w⁻¹ * (1 - (x : ℂ) * w⁻¹)⁻¹ = -((x : ℂ) - w)⁻¹ := by
    rw [← mul_inv, mul_sub, mul_one, ← mul_assoc, mul_comm w (x : ℂ), mul_assoc,
      mul_inv_cancel₀ hw_ne, mul_one, ← neg_sub (x : ℂ) w, neg_inv]
  rw [hsum_val] at hgeom
  have him := (Complex.imCLM.hasSum hgeom).mul_left (-π⁻¹)
  have hpdf : (-π⁻¹) * Complex.imCLM (-((x : ℂ) - w)⁻¹) = strictlyStablePDF 1 θ x := by
    rw [strictlyStablePDF_one_eq_im_inv hθ1 hθ2 x, Complex.imCLM_apply]
    simp [w, φ]
  rw [hpdf] at him
  refine him.congr_fun fun n ↦ ?_
  rw [taylorSeries_strictlyStablePDF_one_term_eq hθ1 hθ2 n x, Complex.imCLM_apply]
  have hterm : w⁻¹ * ((x : ℂ) * w⁻¹) ^ n = ((x ^ n : ℝ) : ℂ) * (w⁻¹) ^ (n + 1) := by
    rw [mul_pow, ← Complex.ofReal_pow, pow_succ']
    ring
  rw [hterm, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hw_pow : (w⁻¹) ^ (n + 1) = Complex.exp (Complex.I * (((n + 1 : ℝ) * (-φ) : ℝ) : ℂ)) := by
    dsimp only [w]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hw_pow, mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add]
  have hsin_neg : Real.sin ((n + 1 : ℝ) * (-φ)) = -Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
    have harg : (n + 1 : ℝ) * (-φ) = -(π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
      dsimp only [φ]
      ring
    rw [harg, Real.sin_neg]
  rw [hsin_neg]
  ring

/-! ### Remaining Convergence & Divergence Results of Corollary 1 (`eq:gx0_a1`) -/

/-- Infinite series representation of the asymmetric Cauchy density at `α = 1` on `|x| < 1`
(`Corollary 1`). -/
theorem hasSum_densitySeries_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ π⁻¹ * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) * x ^ n)
      (strictlyStablePDF 1 θ x) :=
  (hasSum_taylorSeries_strictlyStablePDF_one hθ1 hθ2 hx).congr_fun
    fun n ↦ (taylorSeries_strictlyStablePDF_one_term_eq hθ1 hθ2 n x).symm

/-- Partial-sum convergence of `densityPartialSum N x 1 θ` to `strictlyStablePDF 1 θ x` on
`|x| < 1` (`Corollary 1`). -/
theorem tendsto_densityPartialSum_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (hx : |x| < 1) :
    Tendsto (fun N : ℕ ↦ densityPartialSum N x 1 θ) atTop (𝓝 (strictlyStablePDF 1 θ x)) := by
  have hnorm :
      Summable (fun n : ℕ ↦ ‖π⁻¹ * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) * x ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left π⁻¹)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_pow]
    calc
      π⁻¹ * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| * |x| ^ n
          ≤ π⁻¹ * 1 * |x| ^ n := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = π⁻¹ * |x| ^ n := by ring
  have htend := (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mp
    (hasSum_densitySeries_one hθ1 hθ2 hx)
  refine htend.congr fun N ↦ ?_
  rw [densityPartialSum_def, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hgam : Real.Gamma ((n + 1 : ℝ) / 1) = (n.factorial : ℝ) := by
    rw [div_one, ← Real.Gamma_nat_eq_factorial]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hgam]
  field_simp [hfac]

/-- Divergence of `densityPartialSum N x 1 θ` for `-1 < θ < 1` whenever `1 ≤ |x|`
(`Corollary 1`). -/
theorem not_tendsto_densityPartialSum_one_of_one_le {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : 1 ≤ |x|) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ densityPartialSum N x 1 θ) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hterm0 :
      Tendsto (fun n : ℕ ↦ π⁻¹ * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) * x ^ n)
        atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦ densityPartialSum (n + 1) x 1 θ - densityPartialSum n x 1 θ)
        atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [densityPartialSum_succ, one_mul]
    have hgam : Real.Gamma ((n + 1 : ℝ) / 1) = (n.factorial : ℝ) := by
      rw [div_one, ← Real.Gamma_nat_eq_factorial]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hgam]
    field_simp [hfac]
    ring
  obtain ⟨c, hc_pos, hc_bound⟩ := sin_pi_half_mul_one_sub_lower_bound hθ1 hθ2
  have hev := (Metric.tendsto_nhds.mp hterm0) (π⁻¹ * c) (by positivity)
  obtain ⟨n, hn0, hn1⟩ :=
    (hev.and ((tendsto_add_atTop_nat 1).eventually hev)).exists
  have hx0 : 1 ≤ |x| ^ n := one_le_pow₀ hx
  have hx1 : 1 ≤ |x| ^ (n + 1) := one_le_pow₀ hx
  have hb0 : π⁻¹ * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| < π⁻¹ * c := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos), abs_pow] at hn0
    have hle : π⁻¹ * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| * 1 ≤
        π⁻¹ * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| * |x| ^ n := by gcongr
    linarith
  have hb1 : π⁻¹ * |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| < π⁻¹ * c := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos), abs_pow] at hn1
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast] at hn1
    have hle : π⁻¹ * |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| * 1 ≤
        π⁻¹ * |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| * |x| ^ (n + 1) := by gcongr
    linarith
  have hc_n := hc_bound n
  rcases le_max_iff.mp hc_n with hs0 | hs1
  · have h1 : π⁻¹ * c ≤ π⁻¹ * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| := by gcongr
    linarith
  · have h1 : π⁻¹ * c ≤ π⁻¹ * |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| := by gcongr
    linarith

/-- Convergence of the density partial sums to `strictlyStablePDF α θ x` for `1 < α ≤ 2` and
every `x : ℝ` (`Corollary 1`). -/
theorem tendsto_densityPartialSum_of_one_lt_alpha {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα : 1 < α) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ densityPartialSum N x α θ) atTop (𝓝 (strictlyStablePDF α θ x)) := by
  have hdeg : ¬(α = 1 ∧ |θ| = 1) := fun ⟨ha1, _⟩ ↦ hα.ne' ha1
  have hcos : 0 < Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_pos hdeg
  let K : ℝ := (α * π)⁻¹ * (Real.cos (π / 2 * α * θ)) ^ (-(1 / α))
  let C : ℝ := |x| * (Real.cos (π / 2 * α * θ)) ^ (-(1 / α))
  have hlim0 :
      Tendsto (fun N : ℕ ↦ K * (C ^ N / (N.factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α)))
        atTop (𝓝 0) := by
    simpa using (tendsto_gamma_div_factorial_mul_pow_zero_of_one_lt_alpha hα (by positivity :
      0 ≤ C)).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim0
  rw [Real.norm_eq_abs, abs_sub_comm, ← densityRemainder_def]
  refine (densityRemainder_abs_le_repaired h hdeg N x).trans_eq ?_
  dsimp only [K, C]
  rw [mul_pow, ← Real.rpow_natCast ((Real.cos (π / 2 * α * θ)) ^ (-(1 / α))) N,
    ← Real.rpow_mul hcos.le]
  have hcos_pow :
      (Real.cos (π / 2 * α * θ)) ^ (-(1 / α)) *
        (Real.cos (π / 2 * α * θ)) ^ (-(1 / α) * (N : ℝ)) =
      (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
    rw [← Real.rpow_add hcos]
    congr 1
    ring
  calc
    (α * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))
        = (α * π)⁻¹ *
            ((Real.cos (π / 2 * α * θ)) ^ (-(1 / α)) *
              (Real.cos (π / 2 * α * θ)) ^ (-(1 / α) * (N : ℝ))) *
            (|x| ^ N / (N.factorial : ℝ) * Real.Gamma ((N + 1 : ℝ) / α)) := by
          rw [hcos_pow]
          ring
    _ = (α * π)⁻¹ * (Real.cos (π / 2 * α * θ)) ^ (-(1 / α)) *
          (|x| ^ N * (Real.cos (π / 2 * α * θ)) ^ (-(1 / α) * (N : ℝ)) / (N.factorial : ℝ) *
            Real.Gamma ((N + 1 : ℝ) / α)) := by
          ring

/-- Infinite power-series representation of `strictlyStablePDF α θ x` for `1 < α ≤ 2` and every
`x : ℝ` (`Corollary 1`). -/
theorem hasSum_densitySeries_of_one_lt_alpha {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα : 1 < α) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (α * π)⁻¹ *
          (x ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
            Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))))
      (strictlyStablePDF α θ x) := by
  have hα0 : 0 < α := h.alpha_pos
  have hnorm :
      Summable
        (fun n : ℕ ↦
          ‖(α * π)⁻¹ *
            (x ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
              Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))‖) := by
    have htend := tendsto_gamma_div_factorial_mul_pow_zero_of_one_lt_alpha hα
      (by positivity : 0 ≤ 2 * |x|)
    have hev := (Metric.tendsto_nhds.mp htend) 1 zero_lt_one
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (α * π)⁻¹ * ((1 / 2 : ℝ) ^ n))
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left (α * π)⁻¹) ?_
    filter_upwards [hev] with n hn
    have hGam_pos : 0 < Real.Gamma ((n + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
      abs_pow, abs_of_pos (inv_pos.mpr (mul_pos hα0 Real.pi_pos)),
      abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n)),
      abs_of_pos (a := Real.Gamma ((n + 1 : ℝ) / α)) hGam_pos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    have hhalf : |x| ^ n = (1 / 2 : ℝ) ^ n * (2 * |x|) ^ n := by
      rw [← mul_pow]
      ring_nf
    calc
      (α * π)⁻¹ * (|x| ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
          |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))|)
          ≤ (α * π)⁻¹ * (|x| ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) * 1) := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = (α * π)⁻¹ * ((1 / 2 : ℝ) ^ n *
            ((2 * |x|) ^ n / (n.factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α))) := by
            rw [hhalf]
            ring
      _ ≤ (α * π)⁻¹ * ((1 / 2 : ℝ) ^ n * 1) := by gcongr
      _ = (α * π)⁻¹ * ((1 / 2 : ℝ) ^ n) := by ring
  have htend := (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
    (by
      simpa [densityPartialSum_def, Finset.mul_sum] using
        tendsto_densityPartialSum_of_one_lt_alpha h hα x)
  exact htend

end Papers.arxiv_2210_06920
