module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.LargeDeviations.Cramer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Analytic, Probabilistic, and Matrix Preliminaries

This module formalizes all background definitions, facts, lemmas, and theorems in Section 8
(`\label{sec:prelim}`) of `arXiv:2211.04406` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms, together with the asymptotic log-volume of `Bⁿ(√(n * r))`
needed in later sections.

## Main declarations

- `Papers.«arxiv-2211.04406».gamma_eq_integral`: integral representation of the Gamma function
  (`\label{def:gamma-fn}`).
- `Papers.«arxiv-2211.04406».stirling_gamma_asymp`: Stirling's approximation for `Γ(x + 1)`
  (`\label{thm:stirling}`).
- `Papers.«arxiv-2211.04406».volume_real_closedBall_eq`, `unitBallVolume_asymp`,
  `tendsto_log_closedBall_volume`: exact volume and high-dimensional asymptotics of Euclidean
  balls (Fact: Volume of the unit ball).
- `Papers.«arxiv-2211.04406».markov_ineq`, `chebyshev_power_ineq`: Markov's and power Chebyshev's
  inequalities (`\label{lem:markov}`, `\label{lem:cheb}`).
- `Papers.«arxiv-2211.04406».cramer_ldp_closed`, `cramer_ldp_open`: Cramér's large deviation
  upper and lower bounds (`\label{thm:cramer-ldp}`).
- `Papers.«arxiv-2211.04406».gaussian_integral_posDef`: multivariate Gaussian integral for
  positive-definite matrices (`\label{lem:gauss-int}`).
- `Papers.«arxiv-2211.04406».matrix_det_add_vecMulVec`: rank-one matrix determinant lemma
  (`\label{lem:sherman-morrison}`).

## Source correspondence

Corresponds to Section 8 (`\label{sec:prelim}`: `\label{def:gamma-fn}`, unit ball volume fact,
`\label{lem:markov}`, `\label{lem:cheb}`, `\label{thm:cramer-ldp}`, `\label{thm:stirling}`,
`\label{lem:gauss-int}`, `\label{lem:sherman-morrison}`) of `arXiv:2211.04406`.

## Formalization notes

None in this module.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Matrix

public section

/-! ### Gamma Function (`\label{def:gamma-fn}`) and Stirling (`\label{thm:stirling}`) -/

/-- Integral representation of the Gamma function for `0 < z.re` (`\label{def:gamma-fn}`). -/
theorem gamma_eq_integral {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (t : ℂ) ^ (z - 1) :=
  Complex.Gamma_eq_integral hz

/-- Quantitative logarithmic Stirling bound for `Γ(x + 1)` on `(0, ∞)`:
`|log (Γ(x + 1) / (√(2πx) (x / e)^x))| ≤ 2 / x`. -/
theorem abs_log_gamma_add_one_div_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma (x + 1) /
      (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x))| ≤ 2 / x := by
  have hs0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hs0
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hx)] at hst
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGp1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x := by positivity
  have hlog_eq :
      Real.log (Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x)) =
        Real.log (Real.Gamma x) -
          ((x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2) := by
    rw [hGp1, Real.log_div (mul_pos hx hGpos).ne' hden_pos.ne', Real.log_mul hx.ne' hGpos.ne',
      Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) hx.ne',
      Real.log_rpow (by positivity), Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog_eq]
  exact hst

/-- Stirling's approximation for `Γ(x + 1)` as `x → ∞` (`\label{thm:stirling}`):
`Γ(x + 1) / (√(2πx) (x / e)^x) → 1`. -/
theorem stirling_gamma_asymp :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x))
      Filter.atTop (nhds 1) := by
  have hlog_zero :
      Filter.Tendsto
        (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1) /
          (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x)))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simpa [Real.norm_eq_abs] using abs_log_gamma_add_one_div_stirling_le hx
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog_zero
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hpos : 0 < Real.Gamma (x + 1) / (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (by positivity)
  exact Real.exp_log hpos

/-! ### Volume of Euclidean Balls (Section 8 Fact) -/

/-- Exact Lebesgue volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin n)`:
`vol(Bⁿ(r)) = r ^ n * Metric.unitBallVolume n`. -/
theorem volume_real_closedBall_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin n)) :
    (volume (closedBall c r)).toReal = r ^ n * Metric.unitBallVolume n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : closedBall c r = Set.univ := by
      ext x
      simp only [mem_closedBall, Set.mem_univ, iff_true, dist_eq_norm]
      have h0 : x - c = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact hr
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ, volume_pi,
        show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp,
        Measure.pi_pi]
      simp
    rw [huniv, hvol, ENNReal.toReal_one, pow_zero, one_mul, Metric.unitBallVolume_zero]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, Metric.unitBallVolume_def,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by positivity)]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring

/-- High-dimensional asymptotics of the unit-ball volume (`Fact: Volume of the unit ball`):
`V_n / ((1 / √(π n)) (2πe / n)^{n/2}) → 1` as `n → ∞`. -/
theorem unitBallVolume_asymp :
    Filter.Tendsto
      (fun n : ℕ ↦ Metric.unitBallVolume n /
        ((1 / Real.sqrt (Real.pi * (n : ℝ))) *
          (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2)))
      Filter.atTop (nhds 1) := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop
  have hst := stirling_gamma_asymp.comp hhalf
  have hinv := hst.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  simp only [Function.comp_apply, inv_div, Metric.unitBallVolume_def]
  have hsqrt : Real.sqrt (2 * Real.pi * ((n : ℝ) / 2)) = Real.sqrt (Real.pi * (n : ℝ)) := by
    congr 1; ring
  have hbase : 2 * Real.pi * Real.exp 1 / (n : ℝ) = Real.pi / (((n : ℝ) / 2) / Real.exp 1) := by
    field_simp [hn_pos.ne', he_pos.ne']
  rw [hsqrt, hbase, Real.div_rpow hpi_pos.le (by positivity)]
  field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne', (Real.sqrt_pos.2 (by positivity)).ne',
    (Real.rpow_pos_of_pos hpi_pos _).ne', (Real.rpow_pos_of_pos (by positivity) _).ne']

/-- Asymptotic normalized log-volume of a closed ball of radius `√(n * r)` (`r > 0`):
`n⁻¹ * log vol(Bⁿ(√(n * r))) → (1 / 2) * log (2πe r)` as `n → ∞`. -/
theorem tendsto_log_closedBall_volume {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt ((n : ℝ) * r)))).toReal)
      Filter.atTop (nhds ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * r))) := by
  have hratio_log :
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Metric.unitBallVolume n /
          ((1 / Real.sqrt (Real.pi * (n : ℝ))) *
            (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2))))
        Filter.atTop (nhds 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp unitBallVolume_asymp
    rw [Real.log_one] at hlog
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog
  have hsqrt_term :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Real.sqrt (Real.pi * (n : ℝ))))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h
      exact h.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log Real.pi / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (h2.add h1).const_mul (1 / 2 : ℝ)
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    rw [Real.log_sqrt (by positivity), Real.log_mul Real.pi_pos.ne' hn_pos.ne']
    ring
  have htotal :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * r)) +
            (n : ℝ)⁻¹ * Real.log (Metric.unitBallVolume n /
              ((1 / Real.sqrt (Real.pi * (n : ℝ))) *
                (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2))) -
            (n : ℝ)⁻¹ * Real.log (Real.sqrt (Real.pi * (n : ℝ))))
        Filter.atTop (nhds ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * r))) := by
    simpa using (tendsto_const_nhds.add hratio_log).sub hsqrt_term
  refine htotal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [volume_real_closedBall_eq n (Real.sqrt_nonneg _) 0]
  have hpow : (Real.sqrt ((n : ℝ) * r)) ^ n = ((n : ℝ) * r) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hpow]
  have hVpos : 0 < Metric.unitBallVolume n := Metric.unitBallVolume_pos n
  have hden_pos : 0 < (1 / Real.sqrt (Real.pi * (n : ℝ))) *
      (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) := by positivity
  rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' hVpos.ne',
    Real.log_div hVpos.ne' hden_pos.ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_div one_ne_zero (Real.sqrt_pos.2 (by positivity)).ne', Real.log_one, zero_sub,
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul hn_pos.ne' hr.ne', Real.log_div (by positivity) hn_pos.ne',
    Real.log_mul (by positivity) hr.ne']
  field_simp [hn_pos.ne']
  ring

/-! ### Markov, Chebyshev, and Cramér Large Deviation Bounds -/

/-- Markov's inequality (`\label{lem:markov}`): for a nonnegative integrable random variable `X`
and `a > 0`, `μ.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂μ) / a`. -/
theorem markov_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[μ] X) (hX_int : Integrable X μ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂μ) / a := by
  rw [le_div_iff₀' ha]
  exact mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a

/-- Power Chebyshev's inequality (`\label{lem:cheb}`): for a nonnegative random variable `X`,
`a > 0`, and `k > 0`, `μ.real {ω | a ≤ X ω} ≤ (∫ ω, (X ω) ^ k ∂μ) / a ^ k`. -/
theorem chebyshev_power_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) {k : ℝ} (hk : 0 < k)
    (hXk_int : Integrable (fun ω ↦ (X ω) ^ k) μ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ X ω} ≤ (∫ ω, (X ω) ^ k ∂μ) / a ^ k := by
  have hset : {ω | a ≤ X ω} ⊆ {ω | a ^ k ≤ (X ω) ^ k} := fun ω hω ↦
    Real.rpow_le_rpow ha.le hω hk.le
  calc μ.real {ω | a ≤ X ω}
      ≤ μ.real {ω | a ^ k ≤ (X ω) ^ k} := measureReal_mono hset
    _ ≤ (∫ ω, (X ω) ^ k ∂μ) / a ^ k :=
        markov_ineq (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hX_nonneg ω) k)
          hXk_int (Real.rpow_pos_of_pos ha k)

/-- Cramér's large deviation closed-set upper bound (`\label{thm:cramer-ldp}`). -/
theorem cramer_ldp_closed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX0 : Integrable (X 0) μ) {F : Set ℝ} (hF : IsClosed F) :
    Filter.limsup
      (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((μ.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) F))
      Filter.atTop ≤ -((sInf (cramerRate (X 0) μ '' F) : ℝ≥0∞) : EReal) :=
  limsup_empiricalMean_isClosed_le hindep hident hX0 hF

/-- Cramér's large deviation open-set lower bound (`\label{thm:cramer-ldp}`). -/
theorem cramer_ldp_open {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {G : Set ℝ} (hG : IsOpen G) :
    -((sInf (cramerRate (X 0) μ '' G) : ℝ≥0∞) : EReal) ≤
      Filter.liminf
        (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((μ.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) G))
        Filter.atTop :=
  le_liminf_empiricalMean_isOpen hindep hident hG

/-! ### Gaussian Integral and Matrix Determinant Lemma -/

/-- Multivariate Gaussian integral (`\label{lem:gauss-int}`): for any positive-definite real
matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`∫ x : EuclideanSpace ℝ (Fin n), exp (-⟪x, A x⟫) = √(πⁿ / det A)`. -/
theorem gaussian_integral_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-⟪x, A.toEuclideanLin x⟫) =
      Real.sqrt (Real.pi ^ n / A.det) := by
  let S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • A⁻¹
  have hS : S.PosDef := hA.inv.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hSinv : S⁻¹ = (2 : ℝ) • A := by
    have hdetA : IsUnit A.det := isUnit_iff_ne_zero.2 hA.det_pos.ne'
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_smul,
      Matrix.nonsing_inv_mul A hdetA]
  have hSdet : S.det = (1 / 2 : ℝ) ^ n * A.det⁻¹ := by
    dsimp [S]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hdetA_pos : 0 < A.det := hA.det_pos
  have hSdet_pos : 0 < S.det := hS.det_pos
  have hpdf_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x =
        (Real.sqrt (Real.pi ^ n / A.det))⁻¹ * Real.exp (-⟪x, A.toEuclideanLin x⟫) := by
    intro x
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, sub_zero,
      hSinv]
    have hinner : -⟪x, ((2 : ℝ) • A).toEuclideanLin x⟫ / 2 = -⟪x, A.toEuclideanLin x⟫ := by
      have hlin : ((2 : ℝ) • A).toEuclideanLin x = (2 : ℝ) • A.toEuclideanLin x := by
        rw [map_smul, LinearMap.smul_apply]
      rw [hlin, inner_smul_right]
      ring
    rw [hinner]
    congr 1
    have hconst : (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
        (Real.sqrt (Real.pi ^ n / A.det))⁻¹ := by
      have h1 : S.det ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) * A.det ^ ((1 : ℝ) / 2) := by
        rw [hSdet, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          one_div, Real.inv_rpow zero_le_two, Real.inv_rpow hdetA_pos.le,
          ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hdetA_pos.le]
        congr 1 <;> congr 1 <;> ring
      have h2 : (2 * Real.pi) ^ (-(n : ℝ) / 2) =
          ((2 : ℝ) ^ ((n : ℝ) / 2))⁻¹ * (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
        rw [Real.mul_rpow zero_le_two Real.pi_pos.le, neg_div,
          Real.rpow_neg zero_le_two, Real.rpow_neg Real.pi_pos.le]
      rw [h1, h2]
      have hsq : Real.sqrt (Real.pi ^ n / A.det) =
          Real.pi ^ ((n : ℝ) / 2) / A.det ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast Real.pi n, ← Real.rpow_mul Real.pi_pos.le]
        congr 1
        congr 1
        ring
      rw [hsq, inv_div]
      field_simp [(Real.rpow_pos_of_pos zero_lt_two _).ne',
        (Real.rpow_pos_of_pos Real.pi_pos _).ne', (Real.rpow_pos_of_pos hdetA_pos _).ne']
    exact hconst
  have hprob := TauCeti.Probability.multivariateGaussian_eq_withDensity hS
    (0 : EuclideanSpace ℝ (Fin n))
  have hlint : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDF 0 S x ∂volume = 1 := by
    have h1 : (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
        Set.univ = 1 := measure_univ
    rw [hprob, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hint_pdf : ∫ x : EuclideanSpace ℝ (Fin n),
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x = 1 := by
    have hmeas : AEStronglyMeasurable
        (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S)
        volume := by
      have hcont : Continuous
          (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S) := by
        have hfun : TauCeti.Probability.multivariateGaussianPDFReal
            (0 : EuclideanSpace ℝ (Fin n)) S =
            fun x ↦ (Real.sqrt (Real.pi ^ n / A.det))⁻¹ *
              Real.exp (-⟪x, A.toEuclideanLin x⟫) := funext hpdf_eq
        rw [hfun]
        fun_prop
      exact hcont.aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume]
        TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) S :=
      Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have hEq : (∫⁻ x, ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S x) ∂volume) = 1 := by
      simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hlint
    rw [hEq, ENNReal.toReal_one]
  simp_rw [hpdf_eq] at hint_pdf
  rw [integral_const_mul] at hint_pdf
  have hsqrt_pos : 0 < Real.sqrt (Real.pi ^ n / A.det) := Real.sqrt_pos.2 (by positivity)
  have hmul := congrArg (fun t ↦ Real.sqrt (Real.pi ^ n / A.det) * t) hint_pdf
  simpa [mul_inv_cancel_left₀ hsqrt_pos.ne'] using hmul

/-- Matrix determinant lemma (`\label{lem:sherman-morrison}`): for any nonsingular matrix
`A : Matrix (Fin n) (Fin n) ℝ` and vectors `u, v : Fin n → ℝ`,
`det (A + u vᵀ) = (1 + vᵀ A⁻¹ u) * det A`. -/
theorem matrix_det_add_vecMulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (u v : Fin n → ℝ) :
    (A + Matrix.vecMulVec u v).det = (1 + dotProduct v (A⁻¹.mulVec u)) * A.det := by
  rw [Matrix.det_add_vecMulVec hA u v, mul_comm]

end

end Papers.arxiv_2211_04406
