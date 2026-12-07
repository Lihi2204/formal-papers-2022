module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10029.HighDimTheorem
public import Papers.arxiv_2210_10029.OneDimTheorem

import Mathlib.Analysis.Fourier.Inversion

/-!
# Source Statement Discrepancy Counterexamples

Compiling counterexamples on genuine carriers for the four mathematical statement discrepancies
identified in `Reconstruction_theorems_v4.tex`
(`arXiv:2210.10029v2`):

1. **Proposition 1 (`\label{first-partials}`, line 212)**: the displayed formula omits the
   prefactor `2 / π` and doubles the integration limits (`2π(t + τ)` to `2π(t + τ + 1)` instead
   of `π(t + τ)` to `π(t + τ + 1)` as derived on line 245 of the proof). Evaluated at `(t, τ) =
   (-1, 1)` (satisfying `τ > 0` from line 195), `erratum_prop1_counterexample` proves that the
   true sum of partials differs strictly from the unscaled `[0, 2π]` integral.
2. **Theorem 1 (`\label{thm1}`, line 102)**: the statement claims `lim_{τδ → ∞} C_{τ,δ} = 2` for
   the normalized prefactor `2 / ĝ_{τδ/2}(τδ/2)` in `C_{τ,δ} = (2 / ĝ_{τδ/2}(τδ/2))(τ + δ⁻¹)`.
   `erratum_thm1_prefactor_limit_counterexample` proves that this limit is `4 / (1 + ĝ_0(0)) > 2`,
   not `2`.
3. **Theorem 2 (`\label{thm2}`, line 110)**: the hypothesis is stated as `α λ < j_{d/2}(1) d^{-1/2}`
   without the factor `2π` present in the proof (lines 391, 428) and in the ball Nyquist bound
   (line 130). `erratum_thm2_missing_two_pi_counterexample` exhibits `d = 1`, `α = 1`, `lam = 3/4`,
   `N = univ`, and an explicit nonzero bandlimited function `G ∈ PW¹([-3/4, 3/4]^1)` satisfying the
   literal hypothesis while making the right-hand side strictly negative and the left-hand side
   strictly positive.
4. **Section 2 hypercube Nyquist bound (lines 131–134)**: under the paper's unitary Fourier
   transform convention `𝓕 φ(t) = ∫ φ(x) e^{-2π i x t} dx` (line 56), the 1D Donoho–Logan
   threshold (line 77) is `sin(π τ δ) / (2π τ δ)` for `τ δ < 1`, and its `d`-dimensional cube
   extension is `(1 / 2) (sin(π λ δ) / (π λ δ))^d` for `λ δ < 1`. Lines 131–134 omit the factor
   `2π` in `λ δ`, writing `λ δ < 2π` and `(1 / 2) (sin(λ δ / 2) / (λ δ / 2))^d`.
   `erratum_cube_nyquist_convention_counterexample` exhibits `d = 1`, `lam = 1 / 2`, `δ = 2π`,
   `N = freqCube 1 (9 / 10)`, `F = 0`, `Ftilde x = (sinc(π x₀ / 2)² : ℂ)`, and
   `n = N.indicator Ftilde`, satisfying `lam * δ < 2π` and the literal density threshold `< 1 / π`
   while refuting `L¹` recovery (`∫ x, ‖(F + n - Ftilde) x‖ < ∫ x, ‖(F + n - F) x‖`).

## Main declarations

* `Papers.«arxiv-2210.10029».erratum_prop1_counterexample`
* `Papers.«arxiv-2210.10029».erratum_thm1_prefactor_limit_counterexample`
* `Papers.«arxiv-2210.10029».besselJOrderZero_one_half_one`
* `Papers.«arxiv-2210.10029».erratum_thm2_missing_two_pi_counterexample`
* `Papers.«arxiv-2210.10029».erratum_cube_nyquist_convention_counterexample`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Proposition 1 (`\label{first-partials}`, line 212 vs line 245): `erratum_prop1_counterexample`.
* Theorem 1 (`\label{thm1}`, line 102): `erratum_thm1_prefactor_limit_counterexample`.
* Theorem 2 (`\label{thm2}`, line 110): `erratum_thm2_missing_two_pi_counterexample`.
* Section 2 (lines 131–134): `erratum_cube_nyquist_convention_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Convolution ENNReal FourierTransform Real RealInnerProductSpace Pointwise

namespace Papers.arxiv_2210_10029

/-! ### 1. Proposition 1 (`\label{first-partials}`, line 212) -/

/-- **Proposition 1 counterexample**: at `(t, τ) = (-1, 1)` (with `0 < τ` per line 195), the
true sum of partials `∂/∂t ĝ_τ(t) + ∂/∂τ ĝ_τ(t) = (2 / π) ∫_0^π (sin u / u)² du` is strictly
smaller than the literal statement expression `∫_0^{2π} (sin u / u)² du` on line 212. -/
theorem erratum_prop1_counterexample :
    ∃ t τ : ℝ, 0 < τ ∧
      deriv (fun s : ℝ ↦ gTauHat τ s) t + deriv (fun s : ℝ ↦ gTauHat s t) τ ≠
        ∫ u in (2 * π * (t + τ))..(2 * π * (t + τ + 1)), (Real.sin u / u) ^ 2 := by
  refine ⟨-1, 1, zero_lt_one, ?_⟩
  rw [deriv_gTauHat_t_add_tau (-1) 1]
  have hlim1 : π * ((-1 : ℝ) + 1) = 0 := by ring
  have hlim2 : π * ((-1 : ℝ) + 1 + 1) = π := by ring
  have hlim3 : 2 * π * ((-1 : ℝ) + 1) = 0 := by ring
  have hlim4 : 2 * π * ((-1 : ℝ) + 1 + 1) = 2 * π := by ring
  rw [hlim1, hlim2, hlim3, hlim4]
  have hae : ∀ a b : ℝ,
      (∫ u in a..b, Real.sin u ^ 2 / u ^ 2) = ∫ u in a..b, Real.sinc u ^ 2 := fun a b ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu _
    have hu0 : u ≠ 0 := by simpa using hu
    rw [Real.sinc_of_ne_zero hu0, div_pow]
  have hae2 : ∀ a b : ℝ,
      (∫ u in a..b, (Real.sin u / u) ^ 2) = ∫ u in a..b, Real.sinc u ^ 2 := fun a b ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with u hu _
    have hu0 : u ≠ 0 := by simpa using hu
    rw [Real.sinc_of_ne_zero hu0]
  rw [hae 0 π, hae2 0 (2 * π)]
  have hcont : Continuous (fun u : ℝ ↦ Real.sinc u ^ 2) := Real.continuous_sinc.pow 2
  have hpos_pi : 0 < ∫ u in (0 : ℝ)..π, Real.sinc u ^ 2 := by
    have hmid : π / 2 ∈ Icc (0 : ℝ) π := ⟨(half_pos Real.pi_pos).le, (half_lt_self Real.pi_pos).le⟩
    refine intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
      (fun u _ ↦ sq_nonneg _) ⟨π / 2, hmid, ?_⟩
    rw [Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne', Real.sin_pi_div_two]
    positivity
  have hnonneg_2pi : 0 ≤ ∫ u in π..(2 * π), Real.sinc u ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun u _ ↦ sq_nonneg _
  have hsplit : (∫ u in (0 : ℝ)..(2 * π), Real.sinc u ^ 2) =
      (∫ u in (0 : ℝ)..π, Real.sinc u ^ 2) + ∫ u in π..(2 * π), Real.sinc u ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (2 * π))).symm
  have hfac : 2 / π < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hlt1 : (2 / π) * ∫ u in (0 : ℝ)..π, Real.sinc u ^ 2 <
      ∫ u in (0 : ℝ)..π, Real.sinc u ^ 2 := by
    nlinarith
  linarith

/-! ### 2. Theorem 1 Normalized Prefactor Limit (`\label{thm1}`, line 102) -/

/-- **Theorem 1 limit counterexample**: the normalized prefactor `2 / ĝ_{u/2}(u/2)` converges to
`4 / (1 + ĝ_0(0)) > 2` as `u = τ δ → ∞`, and therefore does not converge to `2`. -/
theorem erratum_thm1_prefactor_limit_counterexample :
    ¬ Tendsto (fun u : ℝ ↦ 2 / gTauHat (u / 2) (u / 2)) atTop (𝓝 2) := by
  intro h2
  have heq := tendsto_nhds_unique theorem_1_prefactor_limit h2
  have hpos : 0 < 1 + gTauHat 0 0 := by linarith [gTauHat_zero_zero_gt]
  rw [div_eq_iff hpos.ne'] at heq
  linarith [gTauHat_zero_zero_lt_one]

/-! ### 3. Theorem 2 Missing `2π` Factor (`\label{thm2}`, line 110) -/

/-- The first positive zero of `J_{1/2}` is `π`. -/
theorem besselJOrderZero_one_half_one : Real.besselJOrderZero ((1 : ℝ) / 2) 1 = π := by
  have hp : (-1 : ℝ) < 1 / 2 := by norm_num
  have hjpos : 0 < Real.besselJOrderZero ((1 : ℝ) / 2) 1 :=
    Real.besselJOrderZero_pos hp le_rfl
  have hz := Real.besselJ_besselJOrderZero hp le_rfl
  rw [Real.besselJ_one_half hjpos] at hz
  have hsin0 : Real.sin (Real.besselJOrderZero ((1 : ℝ) / 2) 1) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by positivity)
  have hpi_le : π ≤ Real.besselJOrderZero ((1 : ℝ) / 2) 1 := by
    by_contra! hlt
    exact (Real.sin_pos_of_pos_of_lt_pi hjpos hlt).ne' hsin0
  have hle_pi : Real.besselJOrderZero ((1 : ℝ) / 2) 1 ≤ π := by
    by_contra! hgt
    have hpi_zero : Real.besselJ ((1 : ℝ) / 2) π = 0 := by
      rw [Real.besselJ_one_half Real.pi_pos, Real.sin_pi, mul_zero]
    have hpi_pos : 0 < Real.besselJ ((1 : ℝ) / 2) π :=
      Real.besselJ_pos_of_pos_of_lt_first_zero hp Real.pi_pos hgt
    linarith
  exact le_antisymm hle_pi hpi_le

private def sincHalfSq1D (x : ℝ) : ℝ :=
  Real.sinc (π * x / 2) ^ 2

private lemma sincHalfSq1D_nonneg (x : ℝ) : 0 ≤ sincHalfSq1D x :=
  sq_nonneg _

private lemma sincHalfSq1D_le_inv_sq {x : ℝ} (hx : x ≠ 0) :
    sincHalfSq1D x ≤ (2 / π) ^ 2 / x ^ 2 := by
  dsimp [sincHalfSq1D]
  have harg_ne : π * x / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero hx) two_ne_zero
  rw [Real.sinc_of_ne_zero harg_ne]
  have hsin : |Real.sin (π * x / 2)| ≤ 1 := Real.abs_sin_le_one _
  have habs : (Real.sin (π * x / 2) / (π * x / 2)) ^ 2 ≤ (1 / (π * x / 2)) ^ 2 := by
    have h1 : |Real.sin (π * x / 2) / (π * x / 2)| ≤ |1 / (π * x / 2)| := by
      rw [abs_div (Real.sin _), abs_div (1 : ℝ), abs_one]
      exact div_le_div_of_nonneg_right hsin (abs_nonneg _)
    simpa [sq_abs] using sq_le_sq.mpr h1
  convert habs using 1
  field_simp [Real.pi_ne_zero, hx]

private lemma integrable_sincHalfSq1D : Integrable sincHalfSq1D volume := by
  have hcont : Continuous sincHalfSq1D := (Real.continuous_sinc.comp (by fun_prop)).pow 2
  have htail : IntegrableOn sincHalfSq1D (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      ((2 / π) ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    dsimp [sincHalfSq1D]
    rw [abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by linarith), Real.rpow_two x,
      ← div_eq_mul_inv]
    exact sincHalfSq1D_le_inv_sq (by linarith)
  have htail_neg : IntegrableOn sincHalfSq1D (Iio (-1)) := by
    have hneg_set : (-Ioi (1 : ℝ)) = Iio (-1 : ℝ) := Set.neg_Ioi 1
    have hcomp : IntegrableOn (fun x : ℝ ↦ sincHalfSq1D (-x)) (Iio (-1)) volume := by
      rw [← hneg_set]
      exact htail.comp_neg
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp [sincHalfSq1D, mul_neg, neg_div, Real.sinc_neg]
  have hmid : IntegrableOn sincHalfSq1D (Icc (-1) 1) := hcont.integrableOn_Icc
  have hunion : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt x 1 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ, hunion]
  exact htail_neg.union (hmid.union htail)

private lemma fourier_boxQuarter_eq (t : ℝ) :
    𝓕 (fun u : ℝ ↦
      ((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u : ℂ)) t =
      ((1 / 2 : ℝ) * Real.sinc (π * t / 2) : ℂ) := by
  rw [Real.fourier_eq]
  have hcongr :
      (fun u : ℝ ↦ 𝐞 (-⟪u, t⟫) •
        ((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u : ℂ)) =
      (Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator
        (fun u : ℝ ↦ (Real.cos (2 * π * u * t) : ℂ) -
          (Real.sin (2 * π * u * t) : ℂ) * Complex.I) := by
    ext u
    by_cases hu : u ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)
    · simp only [indicator_of_mem hu, Complex.ofReal_one, Circle.smul_def,
        smul_eq_mul, mul_one, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      rw [show 2 * π * -(t * u) = -(2 * π * u * t) by ring, Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
      simp
  rw [hcongr, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hodd : ∫ u in (-1 / 4 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * u * t) = 0 := by
    have h0 : ∫ u in (-1 / 4 : ℝ)..(0 : ℝ), Real.sin (2 * π * u * t) =
        -(∫ u in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * u * t)) := by
      have h := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.sin (2 * π * u * t))
        (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
      rw [neg_zero] at h
      have hneg14 : (-(1 / 4 : ℝ)) = (-1 / 4 : ℝ) := by ring
      rw [hneg14] at h
      rw [← h, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show 2 * π * -u * t = -(2 * π * u * t) by ring, Real.sin_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable (-1 / 4) 0)
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 4)), h0, neg_add_cancel]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable (-1 / 4) (1 / 4))
      ((by fun_prop : Continuous _).intervalIntegrable (-1 / 4) (1 / 4)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, zero_mul, sub_zero]
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · have h2pit : 2 * π * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Real.sin (2 * π * u * t) / (2 * π * t))
      (f' := fun u : ℝ ↦ Real.cos (2 * π * u * t))
      (fun u _ ↦ (((Real.hasDerivAt_sin (2 * π * u * t)).comp u
        (((hasDerivAt_id u).const_mul (2 * π)).mul_const t)).div_const (2 * π * t)).congr_deriv
        (by field_simp [h2pit]))
      ((by fun_prop : Continuous _).intervalIntegrable (-1 / 4) (1 / 4))
    have harg_ne : π * t / 2 ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero ht0) two_ne_zero
    rw [hftc, Real.sinc_of_ne_zero harg_ne]
    have h1 : 2 * π * (1 / 4 : ℝ) * t = π * t / 2 := by ring
    have h2 : 2 * π * (-1 / 4 : ℝ) * t = -(π * t / 2) := by ring
    rw [h1, h2, Real.sin_neg]
    push_cast
    field_simp [Real.pi_ne_zero, ht0]
    ring

private def e1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma e1Equiv_preserving : MeasurePreserving e1Equiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).symm.trans (volume_preserving_funUnique (Fin 1) ℝ)

private lemma sincHalfSq1D_fourier_eq (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (sincHalfSq1D x : ℂ)) ξ =
      ((4 * max (0 : ℝ) (1 / 2 - |ξ|) : ℝ) : ℂ) := by
  let χ : ℝ → ℂ :=
    fun u ↦ ((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u : ℂ)
  have hχ_real :
      Integrable ((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
    refine (integrableOn_const (C := (1 : ℝ))
      (hs := (Metric.isBounded_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4)).measure_lt_top.ne)
      ?_).integrable_indicator measurableSet_Icc
    simp
  have hχ_int : Integrable χ volume := by
    have h : Integrable
        (fun u ↦ Complex.ofRealCLM
          ((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u)) volume :=
      Complex.ofRealCLM.integrable_comp hχ_real
    exact h.congr (Eventually.of_forall fun u ↦ by
      simp only [χ, Complex.ofRealCLM_apply, Set.indicator_apply]
      split_ifs <;> simp)
  let ψ : ℝ → ℂ := fun u ↦ (4 : ℂ) * (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) u
  have hconv_int : Integrable (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) volume :=
    MeasureTheory.Integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hχ_int hχ_int
  have hψ_int : Integrable ψ volume := MeasureTheory.Integrable.const_mul hconv_int 4
  have hconv_eq : (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) =
      fun x : ℝ ↦ ((max (0 : ℝ) (1 / 2 - |x|) : ℝ) : ℂ) := by
    ext x
    rw [convolution_def]
    have hpt : (fun y : ℝ ↦ (ContinuousLinearMap.mul ℂ ℂ) (χ y) (χ (x - y))) =
        fun y : ℝ ↦
          (((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
            Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y : ℝ) : ℂ) := by
      ext y
      dsimp [χ, ContinuousLinearMap.mul_apply']
      by_cases hy : y ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)
      · by_cases hxy : x - y ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ)
        · have hy2 : y ∈ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩ Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ) := by
            refine ⟨hy, ?_⟩
            simp only [mem_Icc] at hxy ⊢
            constructor <;> linarith
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy, Set.indicator_of_mem hy2]
          norm_num
        · have hy2 : y ∉ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
              Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ) := by
            rintro ⟨_, h1, h2⟩
            exact hxy ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hxy, Set.indicator_of_notMem hy2]
          norm_num
      · have hy2 : y ∉ Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩ Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ) :=
          fun h ↦ hy h.1
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy2]
        norm_num
    rw [hpt]
    have hreal : (∫ y : ℝ, (((Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
        Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y : ℝ) : ℂ)) =
        ((∫ y : ℝ, (Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
          Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) y : ℝ) : ℂ) := by
      simpa using _root_.integral_ofReal (𝕜 := ℂ) (μ := volume)
        (f := (Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩
          Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)))
    rw [hreal]
    congr 1
    have hinter : Icc (-1 / 4 : ℝ) (1 / 4 : ℝ) ∩ Icc (x - 1 / 4 : ℝ) (x + 1 / 4 : ℝ) =
        Icc (max (-1 / 4 : ℝ) (x - 1 / 4)) (min (1 / 4 : ℝ) (x + 1 / 4)) :=
      Icc_inter_Icc
    rw [hinter, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Icc]
    have hmax : min (1 / 4 : ℝ) (x + 1 / 4) - max (-1 / 4 : ℝ) (x - 1 / 4) = 1 / 2 - |x| := by
      rcases le_total x 0 with hx | hx
      · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [hmax, max_comm]
  have hψ_cont : Continuous ψ := by
    have hψ_eq : ψ = fun x : ℝ ↦ (4 : ℂ) * ((max (0 : ℝ) (1 / 2 - |x|) : ℝ) : ℂ) := by
      ext x; simp [ψ, hconv_eq]
    rw [hψ_eq]
    fun_prop
  have hFψ : ∀ t : ℝ, 𝓕 ψ t = (sincHalfSq1D t : ℂ) := fun t ↦ by
    dsimp [ψ, sincHalfSq1D]
    rw [Real.fourier_eq]
    have hsmul : ∫ x : ℝ, 𝐞 (-⟪x, t⟫) • ((4 : ℂ) * (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) x) =
        (4 : ℂ) * 𝓕 (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) t := by
      rw [Real.fourier_eq, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Circle.smul_def, smul_eq_mul, mul_left_comm]
    rw [hsmul, Real.fourier_mul_convolution_eq (R := ℂ) hχ_int hχ_int, fourier_boxQuarter_eq]
    push_cast; ring
  have hF_eq : 𝓕 ψ = fun t : ℝ ↦ (sincHalfSq1D t : ℂ) := funext hFψ
  have hF_int : Integrable (𝓕 ψ) volume := by
    rw [hF_eq]
    exact Complex.ofRealCLM.integrable_comp integrable_sincHalfSq1D
  have hinv_eq : 𝓕⁻ (𝓕 ψ) = ψ := hψ_cont.fourierInv_fourier_eq hψ_int hF_int
  rw [Real.fourierInv_eq_fourier_comp_neg] at hinv_eq
  have hF_neg : 𝓕 (𝓕 ψ) (-ξ) = ψ ξ := by
    have h := congrFun hinv_eq ξ
    have h1 : 𝓕 (fun x ↦ 𝓕 ψ (-x)) ξ = ψ ξ := h
    rw [Real.fourier_eq] at h1 ⊢
    have hcov := integral_neg_eq_self (μ := volume)
      (fun x : ℝ ↦ 𝐞 (-⟪x, ξ⟫) • 𝓕 ψ (-x))
    rw [← hcov] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) h1
    simp [RCLike.inner_apply, mul_neg, neg_mul]
  have hF_even : 𝓕 (fun x : ℝ ↦ (sincHalfSq1D x : ℂ)) ξ = 𝓕 (𝓕 ψ) (-ξ) := by
    rw [hF_eq, Real.fourier_eq, Real.fourier_eq]
    have hcov := integral_neg_eq_self (μ := volume)
      (fun x : ℝ ↦ 𝐞 (-⟪x, ξ⟫) • (sincHalfSq1D x : ℂ))
    rw [← hcov]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hs : sincHalfSq1D (-x) = sincHalfSq1D x := by
      simp [sincHalfSq1D, mul_neg, neg_div, Real.sinc_neg]
    simp [hs, RCLike.inner_apply, mul_neg, neg_mul]
  rw [hF_even, hF_neg]
  change (4 : ℂ) * (χ ⋆[ContinuousLinearMap.mul ℂ ℂ] χ) ξ = _
  rw [hconv_eq]
  push_cast
  rfl

private lemma isPaleyWienerOne_sincHalfSq1D :
    IsPaleyWienerOne (freqInterval (1 / 2)) (fun x : ℝ ↦ (sincHalfSq1D x : ℂ)) := by
  refine isPaleyWienerOne_iff.mpr
    ⟨Complex.ofRealCLM.integrable_comp integrable_sincHalfSq1D,
      Eventually.of_forall fun ξ hnot ↦ ?_⟩
  rw [sincHalfSq1D_fourier_eq]
  have hle0 : 1 / 2 - |ξ| ≤ 0 := by
    by_contra! hgt
    apply hnot
    rw [mem_freqInterval_iff]
    exact abs_le.mp (by linarith)
  rw [max_eq_left hle0]
  simp

private lemma isPaleyWienerOne_sincHalfSq1D_cube {lam : ℝ} (hlam : 1 / 2 ≤ lam) :
    IsPaleyWienerOne (freqCube 1 lam)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (sincHalfSq1D (e1Equiv x) : ℂ)) := by
  let G : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (sincHalfSq1D (e1Equiv x) : ℂ)
  have hG_int : Integrable G volume :=
    (e1Equiv_preserving.integrable_comp_emb e1Equiv.measurableEmbedding).mpr
      integrable_sincHalfSq1D.ofReal
  refine isPaleyWienerOne_iff.mpr ⟨hG_int, ?_⟩
  have hF_eq : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      𝓕 G ξ = 𝓕 (fun x : ℝ ↦ (sincHalfSq1D x : ℂ)) (e1Equiv ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq,
      ← e1Equiv_preserving.integral_comp'
        (fun y : ℝ ↦ 𝐞 (-⟪y, e1Equiv ξ⟫) • (sincHalfSq1D y : ℂ))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hinner : ⟪x, ξ⟫ = e1Equiv x * e1Equiv ξ := by
      simp [e1Equiv, PiLp.inner_apply, mul_comm]
    simp [G, hinner, mul_comm]
  filter_upwards [(e1Equiv_preserving.quasiMeasurePreserving.ae
    isPaleyWienerOne_sincHalfSq1D.fourier_eq_zero_ae)] with ξ hξ hnot
  rw [hF_eq ξ]
  refine hξ fun hmem ↦ hnot fun i ↦ ?_
  rw [Fin.eq_zero i]
  have h0 : e1Equiv ξ = ξ.ofLp 0 := rfl
  rw [mem_freqInterval_iff, h0] at hmem
  exact ⟨by linarith, by linarith⟩

private lemma integral_sincHalfSq1D : ∫ x : ℝ, sincHalfSq1D x = 2 := by
  have h0 := sincHalfSq1D_fourier_eq 0
  rw [Real.fourier_eq] at h0
  have h1 : ∫ x : ℝ, 𝐞 (-⟪x, (0 : ℝ)⟫) • (sincHalfSq1D x : ℂ) =
      ((∫ x : ℝ, sincHalfSq1D x : ℝ) : ℂ) := by
    have hfn : (fun x : ℝ ↦ 𝐞 (-⟪x, (0 : ℝ)⟫) • (sincHalfSq1D x : ℂ)) =
        fun x : ℝ ↦ (sincHalfSq1D x : ℂ) := by
      ext x
      simp [RCLike.inner_apply]
    rw [hfn]
    exact _root_.integral_ofReal
  rw [h1, abs_zero, sub_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h0
  have h2 : ((∫ x : ℝ, sincHalfSq1D x : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    rw [h0]
    norm_num
  exact Complex.ofReal_inj.mp h2

/-- **Theorem 2 counterexample** (`\label{thm2}`, line 110): with `d = 1`, `α = 1`, `lam = 3 / 4`,
`N = Set.univ`, and `G x = (sinc(π x₀ / 2)² : ℂ) ∈ PW¹([-3/4, 3/4]^1)`, the literal hypothesis
`α * lam < j_{1/2}(1) * 1^(-1/2)` holds (`3 / 4 < π`), yet `2π √1 α lam = 3π / 2 ∈ (π, 2π)` makes
`J_{1/2}(2π √1 α lam) < 0` and refutes the displayed inequality. -/
theorem erratum_thm2_missing_two_pi_counterexample :
    ∃ (d : ℕ) (α lam : ℝ) (N : Set (EuclideanSpace ℝ (Fin d)))
      (G : EuclideanSpace ℝ (Fin d) → ℂ),
      1 ≤ d ∧ 0 < α ∧ 0 < lam ∧
      α * lam < Real.besselJOrderZero ((d : ℝ) / 2) 1 * (d : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      MeasurableSet N ∧ IsPaleyWienerOne (freqCube d lam) G ∧
      ¬ (∫ x in N, ‖G x‖ ≤
        ((√(d : ℝ) * lam) ^ ((d : ℝ) / 2) /
          (α ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) (2 * π * √(d : ℝ) * α * lam))) *
          (⨆ x : EuclideanSpace ℝ (Fin d), volume.real (N ∩ Metric.ball x α)) *
          ∫ x, ‖G x‖) := by
  let G : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (sincHalfSq1D (e1Equiv x) : ℂ)
  have hG_pw : IsPaleyWienerOne (freqCube 1 (3 / 4)) G :=
    isPaleyWienerOne_sincHalfSq1D_cube (by norm_num)
  have hG_norm_pos : 0 < ∫ x, ‖G x‖ := by
    have hcomp_norm : (∫ x, ‖G x‖) = ∫ y : ℝ, ‖(sincHalfSq1D y : ℂ)‖ :=
      e1Equiv_preserving.integral_comp' (fun y : ℝ ↦ ‖(sincHalfSq1D y : ℂ)‖)
    have hnorm : (fun y : ℝ ↦ ‖(sincHalfSq1D y : ℂ)‖) = sincHalfSq1D := by
      ext y; rw [Complex.norm_real, Real.norm_of_nonneg (sincHalfSq1D_nonneg y)]
    rw [hcomp_norm, hnorm, integral_sincHalfSq1D]
    norm_num
  have hJ_neg : Real.besselJ ((1 : ℝ) / 2) (2 * π * √(1 : ℝ) * 1 * (3 / 4)) < 0 := by
    rw [show 2 * π * √(1 : ℝ) * 1 * (3 / 4) = 3 * π / 2 by simp; ring,
      Real.besselJ_one_half (by positivity)]
    have hsin : Real.sin (3 * π / 2) = -1 := by
      rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hsin]
    have hsqrt_pos : 0 < √(2 / (π * (3 * π / 2))) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    linarith
  refine ⟨1, 1, 3 / 4, univ, G, le_rfl, zero_lt_one, by norm_num, ?_, MeasurableSet.univ,
    hG_pw, ?_⟩
  · simp only [Nat.cast_one]
    rw [besselJOrderZero_one_half_one]
    norm_num
    linarith [Real.pi_gt_three]
  · intro hle
    rw [setIntegral_univ] at hle
    have hpref_neg :
        ((√(1 : ℝ) * (3 / 4 : ℝ)) ^ ((1 : ℝ) / 2) /
          ((1 : ℝ) ^ ((1 : ℝ) / 2) *
            Real.besselJ ((1 : ℝ) / 2) (2 * π * √(1 : ℝ) * 1 * (3 / 4)))) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hJ_neg)
    have hsup_nn : 0 ≤ ⨆ x : EuclideanSpace ℝ (Fin 1),
        volume.real ((univ : Set (EuclideanSpace ℝ (Fin 1))) ∩ Metric.ball x 1) :=
      Real.iSup_nonneg fun _ ↦ measureReal_nonneg
    have hrhs_nonpos :
        ((√(1 : ℝ) * (3 / 4 : ℝ)) ^ ((1 : ℝ) / 2) /
          ((1 : ℝ) ^ ((1 : ℝ) / 2) *
            Real.besselJ ((1 : ℝ) / 2) (2 * π * √(1 : ℝ) * 1 * (3 / 4)))) *
          (⨆ x : EuclideanSpace ℝ (Fin 1),
            volume.real ((univ : Set (EuclideanSpace ℝ (Fin 1))) ∩ Metric.ball x 1)) *
          ∫ x, ‖G x‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hpref_neg.le hsup_nn)
        hG_norm_pos.le
    linarith

/-! ### 4. Section 2 Hypercube Nyquist Bound Convention Mismatch (lines 131–134) -/

/-- **Hypercube Nyquist recovery counterexample** (lines 131–134): with `d = 1`, `lam = 1 / 2`,
`δ = 2π` (so `lam * δ = π < 2π`), `N = freqCube 1 (9 / 10)`, `F = 0`,
`Ftilde x = (sinc(π x₀ / 2)² : ℂ) ∈ PW¹([-1/2, 1/2])`, and `n = N.indicator Ftilde`, the
literal Nyquist density inequality `ρ(N, [-δ/2, δ/2]^d) < (1/2) (sin(lam*δ/2)/(lam*δ/2))^d` holds
(`≤ 9 / (10π) < 1 / π`), yet `Ftilde` is strictly closer in `L¹` to `F + n` than `F` is, refuting
exact `L¹` recovery under the paper's unitary Fourier convention. -/
theorem erratum_cube_nyquist_convention_counterexample :
    ∃ (d : ℕ) (lam δ : ℝ) (N : Set (EuclideanSpace ℝ (Fin d)))
      (F n Ftilde : EuclideanSpace ℝ (Fin d) → ℂ),
      1 ≤ d ∧ 0 < lam ∧ 0 < δ ∧ lam * δ < 2 * π ∧
      MeasurableSet N ∧
      nyquistDensity N (freqCube d (δ / 2)) <
        (1 / 2 : ℝ) * (Real.sin (lam * δ / 2) / (lam * δ / 2)) ^ d ∧
      IsPaleyWienerOne (freqCube d lam) F ∧
      Integrable n volume ∧ (∀ᵐ x ∂volume, x ∉ N → n x = 0) ∧
      IsPaleyWienerOne (freqCube d lam) Ftilde ∧
      ¬ (Ftilde =ᵐ[volume] F) ∧
      ∫ x, ‖(F + n - Ftilde) x‖ < ∫ x, ‖(F + n - F) x‖ := by
  let N : Set (EuclideanSpace ℝ (Fin 1)) := freqCube 1 (9 / 10)
  let F : EuclideanSpace ℝ (Fin 1) → ℂ := 0
  let Ftilde : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (sincHalfSq1D (e1Equiv x) : ℂ)
  let n : EuclideanSpace ℝ (Fin 1) → ℂ := N.indicator Ftilde
  have hN_meas : MeasurableSet N := measurableSet_freqCube 1 (9 / 10)
  have hN_pre : N = e1Equiv ⁻¹' Icc (-(9 / 10 : ℝ)) (9 / 10) := by
    ext x
    simp [N, e1Equiv, mem_freqCube_iff, Fin.forall_fin_one]
  have hK_pre : freqCube 1 (2 * π / 2) = e1Equiv ⁻¹' Icc (-π) π := by
    ext x
    rw [show (2 * π / 2 : ℝ) = π by ring]
    simp [e1Equiv, mem_freqCube_iff, Fin.forall_fin_one]
  have hN_vol : volume N = ENNReal.ofReal (9 / 5) := by
    rw [hN_pre, e1Equiv_preserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    norm_num
  have hK_vol : volume (freqCube 1 (2 * π / 2)) = ENNReal.ofReal (2 * π) := by
    rw [hK_pre, e1Equiv_preserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    congr 1; ring
  have hN_fin : volume N ≠ ⊤ := by rw [hN_vol]; exact ENNReal.ofReal_ne_top
  have hN_real : volume.real N = 9 / 5 := by
    rw [Measure.real, hN_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hK_real : volume.real (freqCube 1 (2 * π / 2)) = 2 * π := by
    rw [Measure.real, hK_vol, ENNReal.toReal_ofReal (by positivity [Real.pi_pos])]
  have hsup_le : (⨆ u : EuclideanSpace ℝ (Fin 1),
      volume.real (N ∩ (u +ᵥ freqCube 1 (2 * π / 2)))) ≤ 9 / 5 := by
    refine ciSup_le fun u ↦ ?_
    calc volume.real (N ∩ (u +ᵥ freqCube 1 (2 * π / 2)))
        ≤ volume.real N := measureReal_mono inter_subset_left hN_fin
      _ = 9 / 5 := hN_real
  have hdens : nyquistDensity N (freqCube 1 (2 * π / 2)) <
      (1 / 2 : ℝ) * (Real.sin ((1 / 2 : ℝ) * (2 * π) / 2) / ((1 / 2 : ℝ) * (2 * π) / 2)) ^ 1 := by
    rw [nyquistDensity_def, hK_real]
    have harg : (1 / 2 : ℝ) * (2 * π) / 2 = π / 2 := by ring
    rw [harg, Real.sin_pi_div_two, pow_one]
    have hrhs : (1 / 2 : ℝ) * (1 / (π / 2)) = π⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [hrhs]
    calc (2 * π)⁻¹ * ⨆ u, volume.real (N ∩ (u +ᵥ freqCube 1 (2 * π / 2)))
        ≤ (2 * π)⁻¹ * (9 / 5) :=
          mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr (by positivity [Real.pi_pos]))
      _ < π⁻¹ := by
          rw [show (2 * π)⁻¹ * (9 / 5 : ℝ) = (9 / 10) * π⁻¹ by ring]
          exact mul_lt_of_lt_one_left (inv_pos.mpr Real.pi_pos) (by norm_num)
  have hFtilde_pw : IsPaleyWienerOne (freqCube 1 (1 / 2)) Ftilde :=
    isPaleyWienerOne_sincHalfSq1D_cube le_rfl
  have hFtilde_int : Integrable Ftilde volume := hFtilde_pw.integrable
  have hFtilde_norm : ∫ x, ‖Ftilde x‖ = 2 := by
    have hcomp : (∫ x, ‖Ftilde x‖) = ∫ y : ℝ, ‖(sincHalfSq1D y : ℂ)‖ :=
      e1Equiv_preserving.integral_comp' (fun y : ℝ ↦ ‖(sincHalfSq1D y : ℂ)‖)
    have hnorm : (fun y : ℝ ↦ ‖(sincHalfSq1D y : ℂ)‖) = sincHalfSq1D := by
      ext y; rw [Complex.norm_real, Real.norm_of_nonneg (sincHalfSq1D_nonneg y)]
    rw [hcomp, hnorm, integral_sincHalfSq1D]
  have hFtilde_ne : ¬ (Ftilde =ᵐ[volume] F) := by
    intro hae
    have hzero : ∫ x, ‖Ftilde x‖ = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [F, hx])
    linarith [hFtilde_norm]
  have hcompl_eq : ∫ x in Nᶜ, ‖Ftilde x‖ =
      ∫ y in (Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ, sincHalfSq1D y := by
    rw [← MeasureTheory.integral_indicator hN_meas.compl,
      ← MeasureTheory.integral_indicator measurableSet_Icc.compl]
    have hmem_iff (x : EuclideanSpace ℝ (Fin 1)) :
        x ∈ Nᶜ ↔ e1Equiv x ∈ (Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ := by
      rw [mem_compl_iff, mem_compl_iff, hN_pre]; rfl
    have hcomp := e1Equiv_preserving.integral_comp'
      ((Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ.indicator sincHalfSq1D)
    rw [← hcomp]
    congr 1
    ext x
    by_cases hx : x ∈ Nᶜ
    · have hx' : e1Equiv x ∈ (Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ := (hmem_iff x).mp hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Complex.norm_real,
        Real.norm_of_nonneg (sincHalfSq1D_nonneg _)]
    · have hx' : e1Equiv x ∉ (Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ :=
        fun h ↦ hx ((hmem_iff x).mpr h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hIio_eq : (∫ y in Iio (-(9 / 10 : ℝ)), sincHalfSq1D y) =
      ∫ y in Ioi (9 / 10 : ℝ), sincHalfSq1D y := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    congr 1
    ext y
    have hsym : sincHalfSq1D (-y) = sincHalfSq1D y := by
      simp [sincHalfSq1D, mul_neg, neg_div, Real.sinc_neg]
    by_cases hy : y ∈ Ioi (9 / 10 : ℝ)
    · have hy' : -y ∈ Iio (-(9 / 10 : ℝ)) := by simp only [mem_Ioi, mem_Iio] at hy ⊢; linarith
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, hsym]
    · have hy' : -y ∉ Iio (-(9 / 10 : ℝ)) := by
        simp only [mem_Ioi, mem_Iio, not_lt] at hy ⊢; linarith
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
  have hIoi_le : (∫ y in Ioi (9 / 10 : ℝ), sincHalfSq1D y) ≤ (2 / π) ^ 2 * (10 / 9) := by
    have hdom : IntegrableOn (fun y : ℝ ↦ (2 / π) ^ 2 * y ^ (-2 : ℝ)) (Ioi (9 / 10 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 9 / 10)).const_mul _
    calc (∫ y in Ioi (9 / 10 : ℝ), sincHalfSq1D y)
        ≤ ∫ y in Ioi (9 / 10 : ℝ), (2 / π) ^ 2 * y ^ (-2 : ℝ) := by
          refine setIntegral_mono_on integrable_sincHalfSq1D.integrableOn hdom measurableSet_Ioi
            fun y (hy : 9 / 10 < y) ↦ ?_
          rw [Real.rpow_neg (by linarith), Real.rpow_two y, ← div_eq_mul_inv]
          exact sincHalfSq1D_le_inv_sq (by linarith)
      _ = (2 / π) ^ 2 * ∫ y in Ioi (9 / 10 : ℝ), y ^ (-2 : ℝ) := integral_const_mul _ _
      _ = (2 / π) ^ 2 * (10 / 9) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
            (by norm_num : (0 : ℝ) < 9 / 10)]
          norm_num
  have hcompl_lt : ∫ x in Nᶜ, ‖Ftilde x‖ < 1 := by
    have hunion : (Icc (-(9 / 10 : ℝ)) (9 / 10))ᶜ =
        Iio (-(9 / 10 : ℝ)) ∪ Ioi (9 / 10 : ℝ) := by
      ext y
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
      constructor <;> intro h
      · rcases not_and_or.mp h with h1 | h2
        · exact Or.inl (lt_of_not_ge h1)
        · exact Or.inr (lt_of_not_ge h2)
      · rcases h with h1 | h2 <;> intro ⟨a, b⟩ <;> linarith
    have hdisj : Disjoint (Iio (-(9 / 10 : ℝ))) (Ioi (9 / 10 : ℝ)) :=
      disjoint_left.2 fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
    rw [hcompl_eq, hunion, setIntegral_union hdisj measurableSet_Ioi
      integrable_sincHalfSq1D.integrableOn integrable_sincHalfSq1D.integrableOn, hIio_eq]
    have hpi_sq : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hlt_one : 2 * ((2 / π) ^ 2 * (10 / 9)) < 1 := by
      rw [show 2 * ((2 / π) ^ 2 * (10 / 9)) = 80 / (9 * π ^ 2) by ring]
      rw [div_lt_one (by positivity [Real.pi_pos])]
      linarith
    linarith
  have hsplit : (∫ x in N, ‖Ftilde x‖) + ∫ x in Nᶜ, ‖Ftilde x‖ = 2 := by
    rw [← hFtilde_norm]
    exact integral_add_compl hN_meas hFtilde_int.norm
  have hleft_eq : ∫ x, ‖(F + n - Ftilde) x‖ = ∫ x in Nᶜ, ‖Ftilde x‖ := by
    rw [← MeasureTheory.integral_indicator hN_meas.compl]
    congr 1
    ext x
    by_cases hx : x ∈ N
    · simp [F, n, hx]
    · simp [F, n, hx]
  have hright_eq : ∫ x, ‖(F + n - F) x‖ = ∫ x in N, ‖Ftilde x‖ := by
    rw [← MeasureTheory.integral_indicator hN_meas]
    congr 1
    ext x
    by_cases hx : x ∈ N
    · simp [F, n, hx]
    · simp [F, n, hx]
  refine ⟨1, 1 / 2, 2 * π, N, F, n, Ftilde, le_rfl, by norm_num, by positivity [Real.pi_pos],
    by linarith [Real.pi_pos], hN_meas, hdens, isPaleyWienerOne_zero _,
    hFtilde_int.indicator hN_meas,
    Eventually.of_forall (fun x hx ↦ Set.indicator_of_notMem hx _), hFtilde_pw, hFtilde_ne, ?_⟩
  rw [hleft_eq, hright_eq]
  linarith

end Papers.arxiv_2210_10029

end
