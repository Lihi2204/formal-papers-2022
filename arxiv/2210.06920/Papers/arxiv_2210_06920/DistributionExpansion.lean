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
public import Papers.arxiv_2210_06920.DensityExpansion
public import Papers.arxiv_2210_06920.GammaStirling
public import Papers.arxiv_2210_06920.InversionAndZeroCDF

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power Series and Asymptotic Expansions of the Strictly Stable CDF near Zero

Formalizes Theorem 2, Corollary 2, Remark 2, and the threshold coordinate analysis of
`arXiv:2210.06920v1` for the cumulative distribution function
`G(x, α, θ)` of a standard strictly stable law in Zolotarev's parameterization "C".

## Main declarations

* `Papers.arxiv_2210_06920.cdfPartialSum_eq_integral`,
  `Papers.arxiv_2210_06920.cdfRemainder_eq_integral`: term-by-term and remainder integral
  representations relating `cdfPartialSum` and `cdfRemainder` to `densityPartialSum` and
  `densityRemainder`.
* `Papers.arxiv_2210_06920.cdfRemainder_abs_le_repaired`,
  `Papers.arxiv_2210_06920.cdfRemainder_abs_le_of_theta_zero`: repaired remainder bound
  including the `(cos (π / 2 * α * θ)) ^ (-((N + 1) / α))` factor and the `θ = 0` specialization
  matching `\label{eq:RGN0}`.
* `Papers.arxiv_2210_06920.cdfRemainder_abs_le_eps_repaired`,
  `Papers.arxiv_2210_06920.cdfRemainder_abs_le_eps_of_theta_zero`,
  `tendsto_cdfThreshold_one`: threshold coordinate error guarantees and the `α = 1` limit
  `lim_{N → ∞} x_ε^N = 1`.
* `Papers.arxiv_2210_06920.cdfRemainder_isBigO_pow_zero`,
  `Papers.arxiv_2210_06920.not_tendsto_cdfPartialSum_of_lt_one`,
  `Papers.arxiv_2210_06920.tendsto_cdfPartialSum_one`,
  `Papers.arxiv_2210_06920.hasSum_cdfSeries_one`,
  `Papers.arxiv_2210_06920.not_tendsto_cdfPartialSum_one_of_one_lt`,
  `Papers.arxiv_2210_06920.tendsto_cdfPartialSum_one_of_abs_eq_one`,
  `Papers.arxiv_2210_06920.tendsto_cdfPartialSum_of_one_lt_alpha`,
  `Papers.arxiv_2210_06920.hasSum_cdfSeries_of_one_lt_alpha`: asymptoticity for `α < 1`,
  convergence on `|x| ≤ 1` and divergence for `|x| > 1` at `α = 1`, and entire convergence for
  `α > 1`.
* `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStableCDF_one_eq_succ`,
  `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStableCDF_one_eq_sum`,
  `Papers.arxiv_2210_06920.iteratedDeriv_strictlyStableCDF_one_zero`,
  `Papers.arxiv_2210_06920.hasSum_taylorSeries_strictlyStableCDF_one`: higher-order
  derivatives and Maclaurin series of the asymmetric Cauchy CDF at `α = 1`.

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Theorem `\label{th:Gx0_expan}`:
    `cdfPartialSum_eq_integral`, `cdfRemainder_eq_integral`, `cdfRemainder_abs_le_repaired`,
    `cdfRemainder_abs_le_of_theta_zero`.
  - Corollary `\label{corol:GN0_a><1}`: `cdfRemainder_isBigO_pow_zero`,
    `not_tendsto_cdfPartialSum_of_lt_one`, `cdfPartialSum_eq_zero_of_abs_theta_eq_one`,
    `cdfPartialSum_zero_x`, `tendsto_cdfPartialSum_one`, `hasSum_cdfSeries_one`,
    `not_tendsto_cdfPartialSum_one_of_one_lt`, `tendsto_cdfPartialSum_one_of_abs_eq_one`,
    `tendsto_cdfPartialSum_of_one_lt_alpha`, `hasSum_cdfSeries_of_one_lt_alpha`.
  - Remark `\label{rm:cdf_a1}`: `iteratedDeriv_strictlyStableCDF_one_eq_succ`,
    `iteratedDeriv_strictlyStableCDF_one_eq_sum`, `iteratedDeriv_strictlyStableCDF_one_zero`,
    `hasSum_taylorSeries_strictlyStableCDF_one`.
  - Eqs. `\label{eq:x_eps_cdf}`, `\label{eq_x_eps_cond}` and p. 11 limit:
    `cdfRemainder_abs_le_eps_repaired`, `cdfRemainder_abs_le_eps_of_theta_zero`,
    `tendsto_cdfThreshold_one`.

## Formalization Notes

* When `θ ≠ 0`, the CDF remainder bound `\label{eq:RGN0}` and threshold `\label{eq:x_eps_cdf}`
  require the factor `(cos (π / 2 * α * θ)) ^ (-((N + 1) / α))` (respectively
  `(cos (π / 2 * α * θ)) ^ (1 / α)`); `cdfRemainder_abs_le_repaired` and
  `cdfRemainder_abs_le_eps_repaired` include this factor while `cdfRemainder_abs_le_of_theta_zero`
  and `cdfRemainder_abs_le_eps_of_theta_zero` record the exact `θ = 0` bound.
* In Corollary `\label{corol:GN0_a><1}`, divergence for `α < 1` requires `θ ≠ ±1` and `x ≠ 0`
  (when `|θ| = 1` or `x = 0`, `cdfPartialSum N x α θ = 0` for all `N`), and at `α = 1` with
  `-1 < θ < 1`, the series converges on the boundary `|x| = 1` as well as on `|x| < 1`, diverging
  only for `1 < |x|`.
* On p. 11, the specialization of `\label{eq:x_eps_cdf}` at `α = 1` omits the factor `π` inside the
  parentheses (`(π * ε * (N + 1))^(1 / (N + 1))`), though the limit `lim_{N → ∞} x_ε^N = 1` still
  holds (`tendsto_cdfThreshold_one`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2210_06920

/-! ### Integral Representations and Remainder Bounds (Theorem 2) -/

/-- Term-by-term integration of the density partial sum yields the CDF partial sum:
`G_N^0(x, α, θ) = ∫ ξ in 0..x, g_N^0(ξ, α, θ)`. -/
theorem cdfPartialSum_eq_integral (N : ℕ) (x α θ : ℝ) :
    cdfPartialSum N x α θ = ∫ ξ in (0 : ℝ)..x, densityPartialSum N ξ α θ := by
  simp_rw [densityPartialSum_def, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [cdfPartialSum_def, mul_comm π α]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero]
    have hfac : (((n + 1).factorial : ℝ)) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, Nat.cast_add_one, ← div_div]
  · intro n _
    exact (((continuous_pow n).div_const _).mul_const _ |>.mul_const _).intervalIntegrable 0 x

private lemma intervalIntegrable_densityPartialSum (N : ℕ) (α θ x : ℝ) :
    IntervalIntegrable (fun ξ : ℝ ↦ densityPartialSum N ξ α θ) volume 0 x := by
  have hcont : Continuous (fun ξ : ℝ ↦ densityPartialSum N ξ α θ) := by
    simp_rw [densityPartialSum_def]
    fun_prop
  exact hcont.intervalIntegrable 0 x

/-- Integral representation of the CDF remainder `\label{eq:RGN0_tmp0}`:
`ℛ_N^0(x, α, θ) = ∫ ξ in 0..x, R_N^0(ξ, α, θ)`. -/
theorem cdfRemainder_eq_integral {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) (x : ℝ) :
    cdfRemainder N x α θ = ∫ ξ in (0 : ℝ)..x, densityRemainder N ξ α θ := by
  have hint_g : IntervalIntegrable (strictlyStablePDF α θ) volume 0 x :=
    (continuous_strictlyStablePDF α θ).intervalIntegrable 0 x
  have hint_p : IntervalIntegrable (fun ξ : ℝ ↦ densityPartialSum N ξ α θ) volume 0 x :=
    intervalIntegrable_densityPartialSum N α θ x
  rw [cdfRemainder_def, ← strictlyStableCDF_zero h,
    strictlyStableCDF_sub_zero_eq_integral h hdeg x, cdfPartialSum_eq_integral,
    ← intervalIntegral.integral_sub hint_g hint_p]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [densityRemainder_def]

/-- Repaired remainder bound in Theorem 2:
for any nondegenerate admissible `(α, θ)`, `N : ℕ`, and `x : ℝ`,
`|ℛ_N^0(x, α, θ)| ≤ |x|^(N + 1) / (α π (N + 1)!) * Γ((N + 1) / α) *
(cos (π / 2 * α * θ))^(-((N + 1) / α))`. -/
theorem cdfRemainder_abs_le_repaired {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) (x : ℝ) :
    |cdfRemainder N x α θ| ≤
      |x| ^ (N + 1) / (α * π * ((N + 1).factorial : ℝ)) *
        Real.Gamma ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
  have hα := h.alpha_pos
  have hαne := h.alpha_ne_zero
  have hc := h.cos_pi_half_mul_pos hdeg
  let C : ℝ :=
    (α * π)⁻¹ * (N.factorial : ℝ)⁻¹ * Real.Gamma ((N + 1 : ℝ) / α) *
      (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hgam : 0 ≤ Real.Gamma ((N + 1 : ℝ) / α) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hcos : 0 ≤ (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) :=
      Real.rpow_nonneg hc.le _
    positivity
  have hpt : ∀ ξ : ℝ, |densityRemainder N ξ α θ| ≤ C * |ξ| ^ N := fun ξ ↦ by
    refine (densityRemainder_abs_le_repaired h hdeg N ξ).trans_eq ?_
    dsimp only [C]
    ring
  rw [cdfRemainder_eq_integral h hdeg N x]
  have hfac : (((N + 1).factorial : ℝ)) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1_ne : (((N + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  rcases le_total 0 x with hx | hx
  · have hint : IntervalIntegrable (fun ξ : ℝ ↦ C * ξ ^ N) volume 0 x :=
      ((continuous_pow N).const_mul C).intervalIntegrable 0 x
    have hle : |∫ ξ in (0 : ℝ)..x, densityRemainder N ξ α θ| ≤ ∫ ξ in (0 : ℝ)..x, C * ξ ^ N := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ hint
      filter_upwards with ξ hξ
      rw [Real.norm_eq_abs]
      exact (hpt ξ).trans_eq (by rw [abs_of_nonneg hξ.1.le])
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N),
      sub_zero] at hle
    rw [abs_of_nonneg hx]
    refine hle.trans_eq ?_
    dsimp only [C]
    rw [hfac]
    field_simp [hαne, hpi_ne, hfac_ne, hN1_ne]
    push_cast
    ring
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ C * (-ξ) ^ N) volume x 0 :=
      (((continuous_neg.pow N).const_mul C)).intervalIntegrable x 0
    have hle : |∫ ξ in x..(0 : ℝ), densityRemainder N ξ α θ| ≤ ∫ ξ in x..(0 : ℝ), C * (-ξ) ^ N := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ hint
      filter_upwards with ξ hξ
      rw [Real.norm_eq_abs]
      exact (hpt ξ).trans_eq (by rw [abs_of_nonpos hξ.2])
    have heval : ∫ ξ in x..(0 : ℝ), C * (-ξ) ^ N = C * ((-x) ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ u ^ N) (a := x) (b := (0 : ℝ))
      simp only [neg_zero] at hsub
      rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero, Nat.cast_add_one]
    rw [heval] at hle
    rw [abs_of_nonpos hx]
    refine hle.trans_eq ?_
    dsimp only [C]
    rw [hfac]
    field_simp [hαne, hpi_ne, hfac_ne, hN1_ne]

/-- Exact remainder bound in Theorem 2 in the symmetric case `θ = 0`:
`|ℛ_N^0(x, α, 0)| ≤ |x|^(N + 1) / (α π (N + 1)!) * Γ((N + 1) / α)`. -/
theorem cdfRemainder_abs_le_of_theta_zero {α : ℝ} (h : IsAdmissibleParam α 0)
    (N : ℕ) (x : ℝ) :
    |cdfRemainder N x α 0| ≤
      |x| ^ (N + 1) / (α * π * ((N + 1).factorial : ℝ)) *
        Real.Gamma ((N + 1 : ℝ) / α) := by
  have hdeg : ¬(α = 1 ∧ |(0 : ℝ)| = 1) := by norm_num
  have hbound := cdfRemainder_abs_le_repaired h hdeg N x
  simp only [mul_zero, Real.cos_zero, Real.one_rpow, mul_one] at hbound
  exact hbound

/-- Repaired error-threshold guarantee:
for `0 < ε`, `|x| ≤ cdfThresholdRepaired N α θ ε` implies `|ℛ_N^0(x, α, θ)| ≤ ε`. -/
theorem cdfRemainder_abs_le_eps_repaired {α θ eps : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (heps : 0 < eps) (N : ℕ) {x : ℝ}
    (hx : |x| ≤ cdfThresholdRepaired N α θ eps) :
    |cdfRemainder N x α θ| ≤ eps := by
  have hα := h.alpha_pos
  have hαne := h.alpha_ne_zero
  have hc := h.cos_pi_half_mul_pos hdeg
  have hgam : 0 < Real.Gamma ((N + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : 0 < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  let K : ℝ := π * eps * α * ((N + 1).factorial : ℝ) / Real.Gamma ((N + 1 : ℝ) / α)
  have hK : 0 < K := by positivity
  have hx_pow : |x| ^ (N + 1) ≤ (cdfThresholdRepaired N α θ eps) ^ (N + 1) :=
    pow_le_pow_left₀ (abs_nonneg x) hx (N + 1)
  have hthr_pow :
      (cdfThresholdRepaired N α θ eps) ^ (N + 1) =
        (Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) * K := by
    rw [cdfThresholdRepaired_def, cdfThreshold_def, mul_pow]
    have h1 : ((Real.cos (π / 2 * α * θ)) ^ α⁻¹) ^ (N + 1) =
        (Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) := by
      rw [← Real.rpow_natCast ((Real.cos _) ^ α⁻¹) (N + 1), ← Real.rpow_mul hc.le]
      congr 1
      push_cast
      ring
    have h2 : (K ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) = K := by
      rw [← Real.rpow_natCast (K ^ _) (N + 1), ← Real.rpow_mul hK.le,
        one_div_mul_cancel hN1_pos.ne', Real.rpow_one]
    change ((Real.cos _) ^ α⁻¹) ^ (N + 1) * (K ^ (1 / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) = _
    rw [h1, h2]
  have hden_pos : 0 < α * π * ((N + 1).factorial : ℝ) := by positivity
  have hcos_rpow_pos : 0 < (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) :=
    Real.rpow_pos_of_pos hc _
  refine (cdfRemainder_abs_le_repaired h hdeg N x).trans ?_
  calc
    |x| ^ (N + 1) / (α * π * ((N + 1).factorial : ℝ)) *
        Real.Gamma ((N + 1 : ℝ) / α) *
        (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))
      ≤ ((Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) * K) /
          (α * π * ((N + 1).factorial : ℝ)) *
          Real.Gamma ((N + 1 : ℝ) / α) *
          (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
        rw [← hthr_pow]
        gcongr
    _ = ((Real.cos (π / 2 * α * θ)) ^ ((N + 1 : ℝ) / α) *
          (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))) *
          (K / (α * π * ((N + 1).factorial : ℝ)) * Real.Gamma ((N + 1 : ℝ) / α)) := by ring
    _ = 1 * eps := by
        rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
        dsimp only [K]
        field_simp [hαne, Real.pi_ne_zero, hfac.ne', hgam.ne']
    _ = eps := one_mul eps

/-- Error-threshold guarantee at `θ = 0`:
for `0 < ε`, `|x| ≤ cdfThreshold N α ε` implies `|ℛ_N^0(x, α, 0)| ≤ ε`. -/
theorem cdfRemainder_abs_le_eps_of_theta_zero {α eps : ℝ} (h : IsAdmissibleParam α 0)
    (heps : 0 < eps) (N : ℕ) {x : ℝ} (hx : |x| ≤ cdfThreshold N α eps) :
    |cdfRemainder N x α 0| ≤ eps := by
  have hdeg : ¬(α = 1 ∧ |(0 : ℝ)| = 1) := by norm_num
  have hthr : cdfThresholdRepaired N α 0 eps = cdfThreshold N α eps := by
    simp [cdfThresholdRepaired_def]
  exact cdfRemainder_abs_le_eps_repaired h hdeg heps N (hthr ▸ hx)

/-- Limit of the CDF threshold coordinate at `α = 1` (p. 11):
for every `0 < ε`, `lim_{N → ∞} x_ε^N = 1`. -/
theorem tendsto_cdfThreshold_one {eps : ℝ} (heps : 0 < eps) :
    Tendsto (fun N : ℕ ↦ cdfThreshold N 1 eps) atTop (𝓝 1) := by
  have heq :
      (fun N : ℕ ↦ cdfThreshold N 1 eps) =
        fun N : ℕ ↦ Real.exp (Real.log (π * eps * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) := by
    funext N
    rw [cdfThreshold_def, mul_one, div_one, Real.Gamma_nat_eq_factorial, Nat.factorial_succ,
      Nat.cast_mul]
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hdiv :
        π * eps * (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) / (N.factorial : ℝ) =
          π * eps * ((N : ℝ) + 1) := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hfac_ne]
      push_cast
      ring
    have hpos : 0 < π * eps * ((N : ℝ) + 1) := by positivity
    rw [hdiv, Real.rpow_def_of_pos hpos, one_div]
    congr 1
    push_cast
    ring
  rw [heq]
  have hlog :
      Tendsto (fun N : ℕ ↦ Real.log (π * eps * ((N : ℝ) + 1)) / ((N : ℝ) + 1))
        atTop (𝓝 0) := by
    have hmul :
        (fun N : ℕ ↦ Real.log (π * eps * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) =
          fun N : ℕ ↦
            Real.log (π * eps) / ((N : ℝ) + 1) +
              Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) := by
      funext N
      have h1 : 0 < π * eps := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [Real.log_mul h1.ne' h2.ne', add_div]
    rw [hmul, ← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ ?_
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · have hlog1 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact hlog1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog

/-! ### Asymptoticity and Convergence Regimes (Corollary 2) -/

/-- Asymptotic expansion order as `x → 0`: for every nondegenerate
admissible `(α, θ)` and every `N : ℕ`, `ℛ_N^0(x, α, θ) = O(x^(N + 1))` as `x → 0`. -/
theorem cdfRemainder_isBigO_pow_zero {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) (N : ℕ) :
    (fun x : ℝ ↦ cdfRemainder N x α θ) =O[𝓝 0] fun x : ℝ ↦ x ^ (N + 1) := by
  have hα := h.alpha_pos
  have hc := h.cos_pi_half_mul_pos hdeg
  let C : ℝ :=
    (α * π * ((N + 1).factorial : ℝ))⁻¹ * Real.Gamma ((N + 1 : ℝ) / α) *
      (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α))
  refine IsBigO.of_bound C (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  refine (cdfRemainder_abs_le_repaired h hdeg N x).trans_eq ?_
  dsimp only [C]
  ring

/-- Vanishing of the CDF partial sum when `|θ| = 1` (degenerate boundary excluded in
Corollary 2). -/
theorem cdfPartialSum_eq_zero_of_abs_theta_eq_one {θ : ℝ} (hθ : |θ| = 1)
    (N : ℕ) (x α : ℝ) :
    cdfPartialSum N x α θ = 0 := by
  rw [cdfPartialSum_def]
  have hsum :
      (∑ n ∈ Finset.range N,
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hsin : Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) = 0 := by
      rcases abs_eq zero_le_one |>.mp hθ with rfl | rfl
      · simp
      · have harg : π / 2 * (n + 1 : ℝ) * (1 - (-1)) = ((n + 1 : ℕ) : ℝ) * π := by
          push_cast
          ring
        rw [harg, Real.sin_nat_mul_pi]
    rw [hsin, mul_zero]
  rw [hsum, mul_zero]

/-- Vanishing of the CDF partial sum at `x = 0`. -/
@[simp]
theorem cdfPartialSum_zero_x (N : ℕ) (α θ : ℝ) :
    cdfPartialSum N 0 α θ = 0 := by
  rw [cdfPartialSum_def]
  have hsum :
      (∑ n ∈ Finset.range N,
        ((0 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero n)]
  rw [hsum, mul_zero]

/-- Divergence of `G_N^0(x, α, θ)` as `N → ∞` when `0 < α < 1`, `-1 < θ < 1`, and `x ≠ 0`. -/
theorem not_tendsto_cdfPartialSum_of_lt_one {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα1 : α < 1) (hθ1 : -1 < θ) (hθ2 : θ < 1) {x : ℝ} (hx : x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ cdfPartialSum N x α θ) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hα0 := h.alpha_pos
  have hαne := h.alpha_ne_zero
  let a : ℕ → ℝ := fun n ↦
    (π * α)⁻¹ * ((x ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / α) *
      Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hdiff : Tendsto (fun N : ℕ ↦ cdfPartialSum (N + 1) x α θ - cdfPartialSum N x α θ)
        atTop (𝓝 (L - L)) := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [cdfPartialSum_succ, add_sub_cancel_left]
  obtain ⟨c, hc_pos, hc_bound⟩ := sin_pi_half_mul_one_sub_lower_bound hθ1 hθ2
  let b : ℕ → ℝ := fun n ↦
    |x| ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α)
  have hb_tend : Tendsto b atTop atTop :=
    tendsto_gamma_div_factorial_succ_mul_pow_atTop_of_lt_one hα0 hα1 (abs_pos.mpr hx)
  have hpref_pos : 0 < (π * α)⁻¹ * c := by positivity
  have hmax_tend : Tendsto (fun n : ℕ ↦ max |a n| |a (n + 1)|) atTop (𝓝 0) := by
    simpa [abs_zero] using ha_tend.abs.max (ha_tend.comp (tendsto_add_atTop_nat 1)).abs
  have hev_small : ∀ᶠ n : ℕ in atTop, max |a n| |a (n + 1)| < 1 :=
    hmax_tend.eventually (Iio_mem_nhds zero_lt_one)
  have hev_big : ∀ᶠ n : ℕ in atTop, 1 ≤ (π * α)⁻¹ * c * min (b n) (b (n + 1)) := by
    have h1 := hb_tend.eventually (eventually_ge_atTop (((π * α)⁻¹ * c)⁻¹))
    have h2 := (tendsto_add_atTop_nat 1).eventually h1
    filter_upwards [h1, h2] with n hn1 hn2
    have hmin : ((π * α)⁻¹ * c)⁻¹ ≤ min (b n) (b (n + 1)) := le_min hn1 hn2
    calc
      (1 : ℝ) = (π * α)⁻¹ * c * ((π * α)⁻¹ * c)⁻¹ := by field_simp [hpref_pos.ne']
      _ ≤ (π * α)⁻¹ * c * min (b n) (b (n + 1)) :=
        mul_le_mul_of_nonneg_left hmin hpref_pos.le
  obtain ⟨n, hsmall, hbig⟩ := (hev_small.and hev_big).exists
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by
    dsimp only [b]
    have hgam : 0 ≤ Real.Gamma ((m + 1 : ℝ) / α) := (Real.Gamma_pos_of_pos (by positivity)).le
    positivity
  have habs_a : ∀ m : ℕ, |a m| = (π * α)⁻¹ * b m * |Real.sin (π / 2 * (m + 1 : ℝ) * (1 - θ))| :=
    fun m ↦ by
      dsimp only [a, b]
      have hgam : 0 ≤ Real.Gamma ((m + 1 : ℝ) / α) := (Real.Gamma_pos_of_pos (by positivity)).le
      have hfac : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos hα0)),
        abs_div, abs_pow, abs_of_pos hfac, abs_of_nonneg hgam]
      ring
  have hlower : (π * α)⁻¹ * c * min (b n) (b (n + 1)) ≤ max |a n| |a (n + 1)| := by
    have hc_n := hc_bound n
    rcases le_total |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))|
        |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| with hsin | hsin
    · rw [max_eq_right hsin] at hc_n
      have harg : π / 2 * ((n + 1 : ℕ) + 1 : ℝ) * (1 - θ) = π / 2 * (n + 2 : ℝ) * (1 - θ) := by
        push_cast
        ring
      have hsin_n1 : c ≤ |Real.sin (π / 2 * ((n + 1 : ℕ) + 1 : ℝ) * (1 - θ))| := by
        rwa [harg]
      calc
        (π * α)⁻¹ * c * min (b n) (b (n + 1))
            ≤ (π * α)⁻¹ * c * b (n + 1) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (π * α)⁻¹ * b (n + 1) * c := by ring
        _ ≤ (π * α)⁻¹ * b (n + 1) *
              |Real.sin (π / 2 * ((n + 1 : ℕ) + 1 : ℝ) * (1 - θ))| :=
            mul_le_mul_of_nonneg_left hsin_n1 (mul_nonneg (by positivity) (hb_nn _))
        _ = |a (n + 1)| := (habs_a (n + 1)).symm
        _ ≤ max |a n| |a (n + 1)| := le_max_right _ _
    · rw [max_eq_left hsin] at hc_n
      calc
        (π * α)⁻¹ * c * min (b n) (b (n + 1))
            ≤ (π * α)⁻¹ * c * b n :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (π * α)⁻¹ * b n * c := by ring
        _ ≤ (π * α)⁻¹ * b n * |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| :=
            mul_le_mul_of_nonneg_left hc_n (mul_nonneg (by positivity) (hb_nn _))
        _ = |a n| := (habs_a n).symm
        _ ≤ max |a n| |a (n + 1)| := le_max_left _ _
  linarith

private lemma isAdmissibleParam_one_of_lt {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) :
    IsAdmissibleParam 1 θ := by
  rw [isAdmissibleParam_iff]
  refine ⟨zero_lt_one, one_le_two, ?_⟩
  norm_num [abs_le]
  exact ⟨hθ1.le, hθ2.le⟩

private lemma nondeg_one_of_lt {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) :
    ¬((1 : ℝ) = 1 ∧ |θ| = 1) := by
  rintro ⟨_, habs⟩
  rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> linarith

private lemma cdfPartialSum_one_term_eq (n : ℕ) (x θ : ℝ) :
    (π * 1)⁻¹ *
        ((x ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / 1) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))) =
      π⁻¹ * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) := by
  rw [mul_one, div_one, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac_ne]

private lemma norm_densityPartialSum_one_sub_pdf_le {θ x ξ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : |x| < 1) (hξ : |ξ| ≤ |x|) (N : ℕ) :
    |densityPartialSum N ξ 1 θ - strictlyStablePDF 1 θ ξ| ≤
      (π * (1 - |x|))⁻¹ * |x| ^ N := by
  have hξ_lt : |ξ| < 1 := lt_of_le_of_lt hξ hx
  have hsum := hasSum_densitySeries_one hθ1 hθ2 hξ_lt
  have htsum_eq :
      strictlyStablePDF 1 θ ξ - densityPartialSum N ξ 1 θ =
        ∑' k : ℕ, π⁻¹ * Real.sin (π / 2 * (k + N + 1 : ℝ) * (1 - θ)) * ξ ^ (k + N) := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N, densityPartialSum_def, one_mul,
      Finset.mul_sum]
    have hfin :
        (∑ n ∈ Finset.range N,
          π⁻¹ * ((ξ ^ n / (n.factorial : ℝ)) * Real.Gamma ((n + 1 : ℝ) / 1) *
            Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))) =
        ∑ n ∈ Finset.range N,
          π⁻¹ * Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)) * ξ ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hgam : Real.Gamma ((n + 1 : ℝ) / 1) = (n.factorial : ℝ) := by
        rw [div_one, ← Real.Gamma_nat_eq_factorial]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hgam]
      field_simp [hfac]
    rw [hfin, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  have hgeom :
      Summable (fun k : ℕ ↦ (π⁻¹ * |x| ^ N) * |x| ^ k) :=
    (hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left (π⁻¹ * |x| ^ N)
  have hpt_le : ∀ k : ℕ,
      ‖π⁻¹ * Real.sin (π / 2 * (k + N + 1 : ℝ) * (1 - θ)) * ξ ^ (k + N)‖ ≤
        (π⁻¹ * |x| ^ N) * |x| ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_pow]
    have hpow : |ξ| ^ (k + N) ≤ |x| ^ (k + N) := pow_le_pow_left₀ (abs_nonneg ξ) hξ (k + N)
    calc
      π⁻¹ * |Real.sin (π / 2 * (k + N + 1 : ℝ) * (1 - θ))| * |ξ| ^ (k + N)
          ≤ π⁻¹ * 1 * |x| ^ (k + N) := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = (π⁻¹ * |x| ^ N) * |x| ^ k := by
            rw [pow_add]
            ring
  have hsumm_norm :
      Summable (fun k : ℕ ↦
        ‖π⁻¹ * Real.sin (π / 2 * (k + N + 1 : ℝ) * (1 - θ)) * ξ ^ (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le hgeom
  have hbound :
      ‖∑' k : ℕ, π⁻¹ * Real.sin (π / 2 * (k + N + 1 : ℝ) * (1 - θ)) * ξ ^ (k + N)‖ ≤
        ∑' k : ℕ, (π⁻¹ * |x| ^ N) * |x| ^ k :=
    (norm_tsum_le_tsum_norm hsumm_norm).trans (Summable.tsum_le_tsum hpt_le hsumm_norm hgeom)
  have hgeom_val :
      (∑' k : ℕ, (π⁻¹ * |x| ^ N) * |x| ^ k) = (π * (1 - |x|))⁻¹ * |x| ^ N := by
    rw [tsum_mul_left, (hasSum_geometric_of_lt_one (abs_nonneg x) hx).tsum_eq, mul_inv]
    ring
  rw [abs_sub_comm, ← Real.norm_eq_abs, htsum_eq]
  exact hbound.trans_eq hgeom_val

/-- Partial-sum convergence of `(1 - θ) / 2 + cdfPartialSum N x 1 θ` to `strictlyStableCDF 1 θ x`
on `|x| < 1`. -/
theorem tendsto_cdfPartialSum_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (hx : |x| < 1) :
    Tendsto (fun N : ℕ ↦ (1 - θ) / 2 + cdfPartialSum N x 1 θ) atTop
      (𝓝 (strictlyStableCDF 1 θ x)) := by
  have hadm := isAdmissibleParam_one_of_lt hθ1 hθ2
  have hdeg := nondeg_one_of_lt hθ1 hθ2
  have h1mx : 0 < 1 - |x| := sub_pos.mpr hx
  let C : ℝ := (π * (1 - |x|))⁻¹ * |x|
  have hlim0 : Tendsto (fun N : ℕ ↦ C * |x| ^ N) atTop (𝓝 0) := by
    simpa [C] using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim0
  have hdiff :
      (1 - θ) / 2 + cdfPartialSum N x 1 θ - strictlyStableCDF 1 θ x =
        ∫ ξ in (0 : ℝ)..x, (densityPartialSum N ξ 1 θ - strictlyStablePDF 1 θ ξ) := by
    have hint_p : IntervalIntegrable (fun ξ : ℝ ↦ densityPartialSum N ξ 1 θ) volume 0 x :=
      intervalIntegrable_densityPartialSum N 1 θ x
    have hint_g : IntervalIntegrable (strictlyStablePDF 1 θ) volume 0 x :=
      (continuous_strictlyStablePDF 1 θ).intervalIntegrable 0 x
    rw [cdfPartialSum_eq_integral, intervalIntegral.integral_sub hint_p hint_g,
      ← strictlyStableCDF_sub_zero_eq_integral hadm hdeg x, strictlyStableCDF_zero hadm]
    ring
  rw [Real.norm_eq_abs, hdiff, ← Real.norm_eq_abs]
  have hbound :
      ‖∫ ξ in (0 : ℝ)..x, (densityPartialSum N ξ 1 θ - strictlyStablePDF 1 θ ξ)‖ ≤
        (π * (1 - |x|))⁻¹ * |x| ^ N * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    rw [Real.norm_eq_abs]
    have hξ' : ξ ∈ Set.uIcc 0 x := Set.uIoc_subset_uIcc hξ
    have hξ_le : |ξ| ≤ |x| := by
      rw [Set.mem_uIcc] at hξ'
      rcases hξ' with ⟨h0, hle⟩ | ⟨hle, h0⟩
      · rw [abs_of_nonneg h0]
        exact hle.trans (le_abs_self x)
      · rw [abs_of_nonpos h0]
        linarith [neg_le_abs x]
    exact norm_densityPartialSum_one_sub_pdf_le hθ1 hθ2 hx hξ_le N
  refine hbound.trans_eq ?_
  dsimp only [C]
  rw [sub_zero]
  ring

/-- Infinite series representation of `strictlyStableCDF 1 θ x - (1 - θ) / 2` on `|x| < 1`. -/
theorem hasSum_cdfSeries_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ π⁻¹ * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))
      (strictlyStableCDF 1 θ x - (1 - θ) / 2) := by
  have hnorm :
      Summable
        (fun n : ℕ ↦ ‖π⁻¹ * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left (π⁻¹ * |x|))
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
      abs_div, abs_pow, abs_of_pos hn1_pos]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hdiv : |x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ |x| ^ (n + 1) :=
      div_le_self (pow_nonneg (abs_nonneg x) _) hn1
    calc
      π⁻¹ * (|x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))|
          ≤ π⁻¹ * |x| ^ (n + 1) * 1 := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = π⁻¹ * |x| * |x| ^ n := by
            rw [pow_succ']
            ring
  refine (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr ?_
  have htend := (tendsto_cdfPartialSum_one hθ1 hθ2 hx).sub_const ((1 - θ) / 2)
  simp only [add_sub_cancel_left] at htend
  refine htend.congr fun N ↦ ?_
  rw [cdfPartialSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [cdfPartialSum_one_term_eq]

private lemma tendsto_pow_succ_div_succ_atTop {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop atTop := by
  let δ : ℝ := r - 1
  have hδ : 0 < δ := sub_pos.mpr hr
  have hr_eq : r = 1 + δ := by simp [δ]
  refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ) * (δ ^ 2 / 2)) ?_
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < δ ^ 2 / 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbinom : ((Nat.choose (n + 1) 2 : ℕ) : ℝ) * δ ^ 2 ≤ r ^ (n + 1) := by
    rw [hr_eq, add_pow]
    have hsingle := Finset.single_le_sum
      (f := fun k : ℕ ↦ (1 : ℝ) ^ k * δ ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℝ))
      (fun k _ ↦ by positivity) (show n + 1 - 2 ∈ Finset.range (n + 2) from
        Finset.mem_range.mpr (by omega))
    have hsub : n + 1 - (n + 1 - 2) = 2 := by omega
    have hch : Nat.choose (n + 1) (n + 1 - 2) = Nat.choose (n + 1) 2 :=
      Nat.choose_symm (by omega)
    rw [hsub, hch] at hsingle
    simpa [mul_comm] using hsingle
  have hchoose : ((Nat.choose (n + 1) 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heven : Even ((n + 1) * n) := Nat.even_mul_pred_self (n + 1)
    obtain ⟨k, hk⟩ := heven
    have hk' : (n + 1) * n / 2 = k := by omega
    rw [hk']
    have hcast : ((n + 1 : ℕ) : ℝ) * (n : ℝ) = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [hchoose] at hbinom
  rw [le_div_iff₀ hpos]
  linarith

/-- Divergence of `cdfPartialSum N x 1 θ` for `-1 < θ < 1` whenever `1 < |x|`. -/
theorem not_tendsto_cdfPartialSum_one_of_one_lt {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : 1 < |x|) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ cdfPartialSum N x 1 θ) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hterm0 :
      Tendsto
        (fun n : ℕ ↦ π⁻¹ * (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))
        atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦ cdfPartialSum (n + 1) x 1 θ - cdfPartialSum n x 1 θ)
        atTop (𝓝 (L - L)) :=
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [cdfPartialSum_succ, cdfPartialSum_one_term_eq, add_sub_cancel_left]
  obtain ⟨c, hc_pos, hc_bound⟩ := sin_pi_half_mul_one_sub_lower_bound hθ1 hθ2
  let M : ℝ := (π⁻¹ * c)⁻¹
  have hdiv : Tendsto (fun n : ℕ ↦ |x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_pow_succ_div_succ_atTop hx
  have hev_small := (Metric.tendsto_nhds.mp hterm0) (1 / 2) (by norm_num)
  have hev_big := hdiv.eventually (eventually_ge_atTop M)
  obtain ⟨n, ⟨hn0, hn1⟩, ⟨hb0, hb1⟩⟩ :=
    ((hev_small.and ((tendsto_add_atTop_nat 1).eventually hev_small)).and
      (hev_big.and ((tendsto_add_atTop_nat 1).eventually hev_big))).exists
  have hmul_c : 1 ≤ π⁻¹ * M * c := by
    dsimp only [M]
    field_simp [Real.pi_ne_zero, hc_pos.ne']
    exact le_rfl
  have hn0' :
      π⁻¹ * (|x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| < 1 / 2 := by
    have hpos0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
      abs_div, abs_pow, abs_of_pos hpos0] at hn0
    exact hn0
  have hn1' :
      π⁻¹ * (|x| ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) *
        |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| < 1 / 2 := by
    have hpos1 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
      abs_div, abs_pow, abs_of_pos hpos1] at hn1
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
    have hcast2 : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hcast2] at hn1
    exact hn1
  rcases le_max_iff.mp (hc_bound n) with hs0 | hs1
  · have h1 :
        1 ≤ π⁻¹ * (|x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))| :=
      hmul_c.trans (by gcongr)
    linarith
  · have h1 :
        1 ≤ π⁻¹ * (|x| ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) *
          |Real.sin (π / 2 * (n + 2 : ℝ) * (1 - θ))| :=
      hmul_c.trans (by gcongr)
    linarith

private lemma geom_rpow_avg_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (1 - r ^ (n + 2)) / ((n + 2 : ℕ) : ℝ) ≤ (1 - r ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
  have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
  rw [div_le_div_iff₀ hpos2 hpos1]
  have hsum_id : (1 - r) * (∑ k ∈ Finset.range (n + 1), r ^ k) = 1 - r ^ (n + 1) := by
    have h1 := geom_sum_mul_neg r (n + 1)
    linarith
  have hsum_id2 : (1 - r) * (∑ k ∈ Finset.range (n + 2), r ^ k) = 1 - r ^ (n + 2) := by
    have h1 := geom_sum_mul_neg r (n + 2)
    linarith
  have hle_sum :
      ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := by
    have hconst :
        ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) = ∑ _k ∈ Finset.range (n + 1), r ^ (n + 1) := by
      simp
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact pow_le_pow_of_le_one hr0 hr1 (by omega)
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [← hsum_id, ← hsum_id2, Finset.sum_range_succ, hcast]
  nlinarith

private lemma abel_sum_bound {u : ℂ} (hu_norm : ‖u‖ = 1) (hu_ne : u ≠ 1)
    {a : ℕ → ℝ} (ha_nn : ∀ n : ℕ, 0 ≤ a n) (ha_anti : ∀ n : ℕ, a (n + 1) ≤ a n) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, (a n : ℂ) * u ^ (n + 1)‖ ≤
      a 0 * (2 / ‖1 - u‖) := by
  let S : ℕ → ℂ := fun k ↦ ∑ n ∈ Finset.range k, u ^ (n + 1)
  let M : ℝ := 2 / ‖1 - u‖
  have h1u : ‖1 - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu_ne.symm)
  have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne.symm)
  have hS_bound : ∀ k : ℕ, ‖S k‖ ≤ M := fun k ↦ by
    dsimp only [S, M]
    have hmul : (1 - u) * ∑ n ∈ Finset.range k, u ^ (n + 1) = u * (1 - u ^ k) := by
      have hgeom : (∑ n ∈ Finset.range k, u ^ (n + 1)) =
          u * ∑ n ∈ Finset.range k, u ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ']
      rw [hgeom, ← mul_assoc, mul_comm (1 - u) u, mul_assoc, mul_comm (1 - u),
        geom_sum_mul_neg]
    have hnorm_mul : ‖1 - u‖ * ‖∑ n ∈ Finset.range k, u ^ (n + 1)‖ ≤ 2 := by
      rw [← norm_mul, hmul, norm_mul, hu_norm, one_mul]
      calc
        ‖1 - u ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖u ^ k‖ := norm_sub_le _ _
        _ = 1 + ‖u‖ ^ k := by simp [norm_pow]
        _ = 2 := by rw [hu_norm, one_pow]; norm_num
    rw [le_div_iff₀ h1u_pos]
    linarith
  rcases N with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    exact mul_nonneg (ha_nn 0) (div_nonneg (by norm_num) h1u_pos.le)
  · have htel :
        (∑ n ∈ Finset.range (m + 1), (a n : ℂ) * u ^ (n + 1)) =
          (a m : ℂ) * S (m + 1) +
            ∑ n ∈ Finset.range m, ((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1) := by
      induction m with
      | zero => simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        have hS_succ : S (k + 2) = S (k + 1) + u ^ (k + 2) := by
          simp [S, Finset.sum_range_succ]
        rw [hS_succ]
        push_cast
        ring
    rw [htel]
    have hsum_norm :
        ‖∑ n ∈ Finset.range m, ((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1)‖ ≤
          (a 0 - a m) * M := by
      calc
        ‖∑ n ∈ Finset.range m, ((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1)‖
            ≤ ∑ n ∈ Finset.range m, ‖((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range m, (a n - a (n + 1)) * M := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (ha_anti n))]
              exact mul_le_mul_of_nonneg_left (hS_bound (n + 1)) (sub_nonneg.mpr (ha_anti n))
        _ = (∑ n ∈ Finset.range m, (a n - a (n + 1))) * M := by rw [Finset.sum_mul]
        _ = (a 0 - a m) * M := by
              rw [Finset.sum_range_sub' a m]
    calc
      ‖(a m : ℂ) * S (m + 1) +
          ∑ n ∈ Finset.range m, ((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1)‖
          ≤ ‖(a m : ℂ) * S (m + 1)‖ +
              ‖∑ n ∈ Finset.range m, ((a n - a (n + 1) : ℝ) : ℂ) * S (n + 1)‖ :=
            norm_add_le _ _
      _ ≤ a m * M + (a 0 - a m) * M := by
            have h1 : ‖(a m : ℂ) * S (m + 1)‖ ≤ a m * M := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn m)]
              exact mul_le_mul_of_nonneg_left (hS_bound (m + 1)) (ha_nn m)
            linarith
      _ = a 0 * M := by ring

/-- Boundary convergence of `(1 - θ) / 2 + cdfPartialSum N x 1 θ` to `strictlyStableCDF 1 θ x`
when `|x| = 1` and `-1 < θ < 1` (extending `\label{corol:GN0_a><1}`). -/
theorem tendsto_cdfPartialSum_one_of_abs_eq_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : |x| = 1) :
    Tendsto (fun N : ℕ ↦ (1 - θ) / 2 + cdfPartialSum N x 1 θ) atTop
      (𝓝 (strictlyStableCDF 1 θ x)) := by
  let φ : ℝ := π / 2 * (1 - θ)
  have hφ_pos : 0 < φ := by
    dsimp only [φ]
    have h1 : 0 < 1 - θ := by linarith
    positivity
  have hφ_lt : φ < π := by
    dsimp only [φ]
    nlinarith [pi_pos]
  let w : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]
  let u : ℂ := (x : ℂ) * w⁻¹
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hx, norm_inv, hw_norm, inv_one, mul_one]
  have hu_ne : u ≠ 1 := by
    intro heq
    rcases abs_eq zero_le_one |>.mp hx with rfl | rfl
    · have hw1 : w = 1 := by
        have h1 : w⁻¹ = 1 := by simpa [u] using heq
        simpa using congr_arg Inv.inv h1
      have him := congr_arg Complex.im hw1
      have hw_im : w.im = Real.sin φ := by
        dsimp only [w]
        rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      rw [Complex.one_im, hw_im] at him
      exact (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt).ne' him
    · have hw_neg1 : w = -1 := by
        have h1 : -w⁻¹ = 1 := by simpa [u] using heq
        have h2 : w⁻¹ = -1 := by linear_combination -h1
        simpa using congr_arg Inv.inv h2
      have hre := congr_arg Complex.re hw_neg1
      have hw_re : w.re = Real.cos φ := by
        dsimp only [w]
        rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
      rw [Complex.neg_re, Complex.one_re, hw_re] at hre
      have hcos_gt : -1 < Real.cos φ := by
        rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ_pos.le le_rfl hφ_lt
      linarith
  let M : ℝ := 2 / ‖1 - u‖
  have hM_pos : 0 < M :=
    div_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne.symm))
  have hdiff_bound : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ N : ℕ,
      |cdfPartialSum N x 1 θ - cdfPartialSum N (r * x) 1 θ| ≤ π⁻¹ * (1 - r) * M := by
    intro r hr0 hr1 N
    let a : ℕ → ℝ := fun n ↦ (1 - r ^ (n + 1)) / ((n + 1 : ℕ) : ℝ)
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)) (Nat.cast_nonneg _)
    have ha_anti : ∀ n : ℕ, a (n + 1) ≤ a n := geom_rpow_avg_antitone hr0 hr1
    have hsum_eq :
        cdfPartialSum N x 1 θ - cdfPartialSum N (r * x) 1 θ =
          -π⁻¹ * (∑ n ∈ Finset.range N, (a n : ℂ) * u ^ (n + 1)).im := by
      rw [cdfPartialSum_def, cdfPartialSum_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [cdfPartialSum_one_term_eq, cdfPartialSum_one_term_eq]
      have hu_pow : u ^ (n + 1) =
          ((x ^ (n + 1) : ℝ) : ℂ) *
            (((Real.cos ((n + 1 : ℝ) * φ) : ℝ) : ℂ) -
              ((Real.sin ((n + 1 : ℝ) * φ) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [u, w]
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        have harg : ((n + 1 : ℕ) : ℂ) * -(Complex.I * (φ : ℂ)) =
            ((-((n + 1 : ℝ) * φ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      rw [hu_pow, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
      have harg2 : (n + 1 : ℝ) * φ = π / 2 * (n + 1 : ℝ) * (1 - θ) := by
        dsimp only [φ]
        ring
      rw [harg2]
      dsimp only [a]
      rw [mul_pow]
      ring
    rw [hsum_eq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    have hab := (Complex.abs_im_le_norm _).trans (abel_sum_bound hu_norm hu_ne ha_nn ha_anti N)
    have ha0 : a 0 = 1 - r := by simp [a]
    rw [ha0] at hab
    calc
      π⁻¹ * |(∑ n ∈ Finset.range N, (a n : ℂ) * u ^ (n + 1)).im|
          ≤ π⁻¹ * ((1 - r) * M) :=
            mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr Real.pi_pos.le)
      _ = π⁻¹ * (1 - r) * M := by ring
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hcont_cdf : Continuous (strictlyStableCDF 1 θ) := by
    have heq : strictlyStableCDF 1 θ =
        fun y : ℝ ↦ 1 / 2 + π⁻¹ * Real.arctan ((y - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)) :=
      funext (strictlyStableCDF_one hθ1 hθ2)
    rw [heq]
    fun_prop
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htend_r :
      Tendsto (fun r : ℝ ↦ strictlyStableCDF 1 θ (r * x)) (𝓝[<] (1 : ℝ))
        (𝓝 (strictlyStableCDF 1 θ x)) := by
    have hmul : Tendsto (fun r : ℝ ↦ r * x) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
      simpa [one_mul] using hid.mul_const x
    exact (hcont_cdf.tendsto x).comp hmul
  have hev1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  have hev2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), π⁻¹ * (1 - r) * M < eps / 3 := by
    have hlim : Tendsto (fun r : ℝ ↦ π⁻¹ * (1 - r) * M) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
      simpa using (h1.const_mul π⁻¹).mul_const M
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      |strictlyStableCDF 1 θ (r * x) - strictlyStableCDF 1 θ x| < eps / 3 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp htend_r).eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, ⟨hr0, hr1⟩, hr_err, hr_cdf⟩ := (hev1.and (hev2.and hev3)).exists
  have hrx_lt : |r * x| < 1 := by
    rw [abs_mul, abs_of_pos hr0, hx, mul_one]
    exact hr1
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp (tendsto_cdfPartialSum_one hθ1 hθ2 hrx_lt) (eps / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 :
      |(1 - θ) / 2 + cdfPartialSum N (r * x) 1 θ - strictlyStableCDF 1 θ (r * x)| <
        eps / 3 := by
    simpa [Real.dist_eq] using hN₀ N hN
  have h2 : |cdfPartialSum N x 1 θ - cdfPartialSum N (r * x) 1 θ| ≤ π⁻¹ * (1 - r) * M :=
    hdiff_bound r hr0.le hr1.le N
  calc
    |(1 - θ) / 2 + cdfPartialSum N x 1 θ - strictlyStableCDF 1 θ x|
        = |(cdfPartialSum N x 1 θ - cdfPartialSum N (r * x) 1 θ) +
            ((1 - θ) / 2 + cdfPartialSum N (r * x) 1 θ - strictlyStableCDF 1 θ (r * x)) +
            (strictlyStableCDF 1 θ (r * x) - strictlyStableCDF 1 θ x)| := by ring_nf
    _ ≤ |cdfPartialSum N x 1 θ - cdfPartialSum N (r * x) 1 θ| +
          |(1 - θ) / 2 + cdfPartialSum N (r * x) 1 θ - strictlyStableCDF 1 θ (r * x)| +
          |strictlyStableCDF 1 θ (r * x) - strictlyStableCDF 1 θ x| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < eps / 3 + eps / 3 + eps / 3 := by linarith
    _ = eps := by ring

/-- Convergence of the CDF partial sums `(1 - θ) / 2 + cdfPartialSum N x α θ` to
`strictlyStableCDF α θ x` for `1 < α ≤ 2` and every `x : ℝ`. -/
theorem tendsto_cdfPartialSum_of_one_lt_alpha {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα : 1 < α) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - θ) / 2 + cdfPartialSum N x α θ) atTop
      (𝓝 (strictlyStableCDF α θ x)) := by
  have hdeg : ¬(α = 1 ∧ |θ| = 1) := fun ⟨ha1, _⟩ ↦ hα.ne' ha1
  have hcos : 0 < Real.cos (π / 2 * α * θ) := h.cos_pi_half_mul_pos hdeg
  let K : ℝ := (α * π)⁻¹
  let C : ℝ := |x| * (Real.cos (π / 2 * α * θ)) ^ (-(1 / α))
  have hlim0 :
      Tendsto (fun N : ℕ ↦ K * (C ^ (N + 1) / ((N + 1).factorial : ℝ) *
        Real.Gamma ((N + 1 : ℝ) / α))) atTop (𝓝 0) := by
    simpa using (tendsto_gamma_div_factorial_mul_rpow_zero_of_one_lt_alpha hα
      (by positivity : 0 ≤ C)).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim0
  rw [Real.norm_eq_abs, abs_sub_comm]
  have hrem_eq :
      strictlyStableCDF α θ x - ((1 - θ) / 2 + cdfPartialSum N x α θ) = cdfRemainder N x α θ := by
    rw [cdfRemainder_def]
    ring
  rw [hrem_eq]
  refine (cdfRemainder_abs_le_repaired h hdeg N x).trans_eq ?_
  dsimp only [K, C]
  rw [mul_pow, ← Real.rpow_natCast ((Real.cos (π / 2 * α * θ)) ^ (-(1 / α))) (N + 1),
    ← Real.rpow_mul hcos.le]
  have hcos_pow :
      (Real.cos (π / 2 * α * θ)) ^ (-(1 / α) * ((N + 1 : ℕ) : ℝ)) =
      (Real.cos (π / 2 * α * θ)) ^ (-((N + 1 : ℝ) / α)) := by
    congr 1
    push_cast
    ring
  rw [hcos_pow]
  ring

/-- Infinite power-series representation of `strictlyStableCDF α θ x - (1 - θ) / 2` for
`1 < α ≤ 2` and every `x : ℝ`. -/
theorem hasSum_cdfSeries_of_one_lt_alpha {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hα : 1 < α) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (π * α)⁻¹ *
          (x ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
            Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))))
      (strictlyStableCDF α θ x - (1 - θ) / 2) := by
  have hα0 : 0 < α := h.alpha_pos
  have hnorm :
      Summable
        (fun n : ℕ ↦
          ‖(π * α)⁻¹ *
            (x ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
              Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ)))‖) := by
    have htend := tendsto_gamma_div_factorial_mul_rpow_zero_of_one_lt_alpha hα
      (by positivity : 0 ≤ 2 * |x|)
    have hev := (Metric.tendsto_nhds.mp htend) 1 zero_lt_one
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun n : ℕ ↦ (π * α)⁻¹ * ((1 / 2 : ℝ) ^ (n + 1)))
      (((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).summable.comp_injective
        (add_left_injective 1)).mul_left (π * α)⁻¹) ?_
    filter_upwards [hev] with n hn
    have hGam_pos : 0 < Real.Gamma ((n + 1 : ℝ) / α) := Real.Gamma_pos_of_pos (by positivity)
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
      abs_pow, abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos hα0)),
      abs_of_pos (a := ((n + 1).factorial : ℝ)) hfac_pos,
      abs_of_pos (a := Real.Gamma ((n + 1 : ℝ) / α)) hGam_pos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    have hhalf : |x| ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * (2 * |x|) ^ (n + 1) := by
      rw [← mul_pow]
      ring_nf
    calc
      (π * α)⁻¹ * (|x| ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α) *
          |Real.sin (π / 2 * (n + 1 : ℝ) * (1 - θ))|)
          ≤ (π * α)⁻¹ * (|x| ^ (n + 1) / ((n + 1).factorial : ℝ) *
              Real.Gamma ((n + 1 : ℝ) / α) * 1) := by
            gcongr
            exact Real.abs_sin_le_one _
      _ = (π * α)⁻¹ * ((1 / 2 : ℝ) ^ (n + 1) *
            ((2 * |x|) ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.Gamma ((n + 1 : ℝ) / α))) := by
            rw [hhalf]
            ring
      _ ≤ (π * α)⁻¹ * ((1 / 2 : ℝ) ^ (n + 1) * 1) := by gcongr
      _ = (π * α)⁻¹ * ((1 / 2 : ℝ) ^ (n + 1)) := by ring
  refine (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr ?_
  have htend := (tendsto_cdfPartialSum_of_one_lt_alpha h hα x).sub_const ((1 - θ) / 2)
  simp only [add_sub_cancel_left] at htend
  refine htend.congr fun N ↦ ?_
  rw [cdfPartialSum_def, Finset.mul_sum]

/-! ### Higher Derivatives and Maclaurin Series at `α = 1` (Remark 2) -/

/-- Derivative reduction `\label{eq:G_der}`: for `-1 < θ < 1` and `1 ≤ n`, the `n`-th derivative
of the asymmetric Cauchy CDF equals the `(n - 1)`-st derivative of its density. -/
theorem iteratedDeriv_strictlyStableCDF_one_eq_succ {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (strictlyStableCDF 1 θ) x =
      iteratedDeriv (n - 1) (strictlyStablePDF 1 θ) x := by
  have hadm := isAdmissibleParam_one_of_lt hθ1 hθ2
  have hdeg := nondeg_one_of_lt hθ1 hθ2
  have hderiv : deriv (strictlyStableCDF 1 θ) = strictlyStablePDF 1 θ :=
    funext fun y ↦ (hasDerivAt_strictlyStableCDF hadm hdeg y).deriv
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iteratedDeriv_succ', hderiv, Nat.add_sub_cancel]

/-- Closed-form `n`-th derivative of the asymmetric Cauchy CDF at `α = 1`. -/
theorem iteratedDeriv_strictlyStableCDF_one_eq_sum {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (strictlyStableCDF 1 θ) x =
      (Real.sin (π / 2 * (1 - θ)) / π) *
        ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℝ) ^ (n - 1 - k) *
            (((n - 1).factorial : ℝ) * ((n - 1 - k).factorial : ℝ) /
              ((k.factorial : ℝ) * ((n - 1 - 2 * k).factorial : ℝ))) *
            (2 * x - 2 * Real.cos (π / 2 * (1 - θ))) ^ (n - 1 - 2 * k) /
            (x ^ 2 - 2 * x * Real.cos (π / 2 * (1 - θ)) + 1) ^ (n - 1 - k + 1) := by
  rw [iteratedDeriv_strictlyStableCDF_one_eq_succ hθ1 hθ2 hn x,
    iteratedDeriv_strictlyStablePDF_one_eq_sum hθ1 hθ2 (n - 1) x]

/-- Closed-form evaluation of the `n`-th derivative at `x = 0` of the asymmetric Cauchy CDF:
`(d^n G(x, 1, θ) / dx^n)|_{x = 0} = ((n - 1)! / π) sin((π / 2) n (1 - θ))`
for `1 ≤ n`. -/
theorem iteratedDeriv_strictlyStableCDF_one_zero {θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (strictlyStableCDF 1 θ) 0 =
      ((n - 1).factorial : ℝ) / π * Real.sin (π / 2 * (n : ℝ) * (1 - θ)) := by
  rw [iteratedDeriv_strictlyStableCDF_one_eq_succ hθ1 hθ2 hn 0,
    iteratedDeriv_strictlyStablePDF_one_zero hθ1 hθ2 (n - 1)]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hn
  rw [hcast]

/-- Maclaurin series representation of the asymmetric Cauchy CDF on `|x| < 1`. -/
theorem hasSum_taylorSeries_strictlyStableCDF_one {θ x : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1)
    (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (iteratedDeriv n (strictlyStableCDF 1 θ) 0 / (n.factorial : ℝ)) * x ^ n)
      (strictlyStableCDF 1 θ x) := by
  have hadm := isAdmissibleParam_one_of_lt hθ1 hθ2
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one]
  have h0 :
      (iteratedDeriv 0 (strictlyStableCDF 1 θ) 0 / ((0 : ℕ).factorial : ℝ)) * x ^ 0 =
        (1 - θ) / 2 := by
    simp [strictlyStableCDF_zero hadm]
  rw [h0]
  refine (hasSum_cdfSeries_one hθ1 hθ2 hx).congr_fun fun k ↦ ?_
  rw [iteratedDeriv_strictlyStableCDF_one_zero hθ1 hθ2 (Nat.succ_pos k), Nat.succ_sub_one,
    Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast
  field_simp [hfac_ne, hk1_ne, Real.pi_ne_zero]

end Papers.arxiv_2210_06920
