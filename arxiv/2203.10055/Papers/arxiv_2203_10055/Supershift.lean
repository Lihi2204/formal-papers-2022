module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.EasyInitialCondition
public import Papers.arxiv_2203_10055.CentrifugalExamples
public import Papers.arxiv_2203_10055.PointInteractions
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Morera

/-!
# Superoscillations, Supershift Stability, and Parameter Analyticity

This module formalizes the Aharonov–Berry superoscillation example (`main.tex:69-82`),
Section 4 (`defi_Supershift`, Remark 4.2, Theorem 4.3 `satz_Supershift_property`, Remark 4.4
`bem_Supershift`, Theorem 4.5 `satz_Analyticity`, `main.tex:743-843`), and concrete joint
satisfiability witnesses on the repulsive and attractive centrifugal Green's functions
(`CentrifugalExamples.lean`) and point-interaction Green's function (`PointInteractions.lean`)
from Peter Schlosser, *Time evolution of superoscillations for the Schrödinger equation on
`ℝ \ {0}`*, `arXiv:2203.10055v1`, under standard Lean axioms.

Corollary 3.4 (`cor_easy_greens_initial` and `cor_greensFunction_easy_cauchy`) is formalized in
and re-exported from `Papers.«arxiv-2203.10055».EasyInitialCondition`.

## Main declarations

* `Papers.«arxiv-2203.10055».aharonovBerrySeq_eq_sum`,
  `Papers.«arxiv-2203.10055».aharonovBerryFreq_mem_Icc`,
  `Papers.«arxiv-2203.10055».tendsto_aharonovBerrySeq_in_expGrowthEntire`: binomial plane-wave
  expansion, bandlimit `k_j ∈ [-1, 1]`, and `𝒜_1(ℂ)`-convergence `F_n → e^{ikz}`.
* `Papers.«arxiv-2203.10055».remark_aharonovBerry_admitsSupershift`: Remark 4.2.
* `Papers.«arxiv-2203.10055».thm_supershift_property`,
  `Papers.«arxiv-2203.10055».cor_supershift_property_easy`: Theorem 4.3 (`satz_Supershift_property`)
  under Assumption 3.1 and Corollary 3.4.
* `Papers.«arxiv-2203.10055».remark_supershift_time_persistence`: Remark 4.4 (`bem_Supershift`).
* `Papers.«arxiv-2203.10055».thm_supershift_analyticity_of_core`,
  `Papers.«arxiv-2203.10055».thm_supershift_analyticity`: Theorem 4.5 (`satz_Analyticity`).
* `Papers.«arxiv-2203.10055».witness_cauchy_centrifugalBessel`,
  `Papers.«arxiv-2203.10055».witness_easy_cauchy_centrifugalHankel`,
  `Papers.«arxiv-2203.10055».witness_supershift_and_analyticity_centrifugal`,
  `Papers.«arxiv-2203.10055».witness_cauchy_pointInteraction`: joint-hypothesis non-vacuity
  witnesses on `centrifugalBesselGreen`, `centrifugalHankelGreen`, and `pointInteractionGreen`.

## Source correspondence

* `main.tex:69-82` (`Eq_Example`, `Eq_Example_coefficients`, `Eq_Example_convergence_formal`) —
  `aharonovBerrySeq_eq_sum`, `aharonovBerryFreq_mem_Icc`,
  `tendsto_aharonovBerrySeq_in_expGrowthEntire`.
* `main.tex:766-768` (Remark 4.2) — `remark_aharonovBerry_admitsSupershift`.
* `main.tex:776-790` (`satz_Supershift_property`) — `thm_supershift_property`.
* `main.tex:794-796` (`bem_Supershift`) — `remark_supershift_time_persistence`.
* `main.tex:809-843` (`satz_Analyticity`) — `thm_supershift_analyticity_of_core`,
  `thm_supershift_analyticity`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval

namespace Papers.arxiv_2203_10055

/-! ### Section 1: Aharonov–Berry superoscillating sequence (`main.tex:69-82`) -/

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)

private lemma sin_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])

private lemma cos_pos_of_Ioo {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩

private lemma cos_add_I_mul_sin_eq (k : ℝ) (w : ℂ) :
    Complex.cos w + Complex.I * (k : ℂ) * Complex.sin w =
      (((1 - k) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w) +
        (((1 + k) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w) := by
  rw [Complex.cos, Complex.sin, show -w * Complex.I = -Complex.I * w by ring,
    show w * Complex.I = Complex.I * w by ring]
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

private lemma norm_pow_sub_pow_le {a b : ℂ} {R : ℝ} (hR : 1 ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ m : ℕ, ‖a ^ m - b ^ m‖ ≤ (m : ℝ) * R ^ m * ‖a - b‖
  | 0 => by simp
  | m + 1 => by
    have ih := norm_pow_sub_pow_le hR ha hb m
    have ha_m : ‖a ^ m‖ ≤ R ^ m := (norm_pow_le a m).trans (pow_le_pow_left₀ (norm_nonneg _) ha m)
    have hRm_le : R ^ m ≤ R ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) hR
    have hsplit : a ^ (m + 1) - b ^ (m + 1) = a ^ m * (a - b) + (a ^ m - b ^ m) * b := by ring
    have hterm2 : ((m : ℝ) * R ^ m * ‖a - b‖) * R = (m : ℝ) * R ^ (m + 1) * ‖a - b‖ := by
      rw [pow_succ]; ring
    calc ‖a ^ (m + 1) - b ^ (m + 1)‖
        ≤ ‖a ^ m * (a - b)‖ + ‖(a ^ m - b ^ m) * b‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖a ^ m‖ * ‖a - b‖ + ‖a ^ m - b ^ m‖ * ‖b‖ := by rw [norm_mul, norm_mul]
      _ ≤ R ^ m * ‖a - b‖ + ((m : ℝ) * R ^ m * ‖a - b‖) * R :=
          add_le_add (mul_le_mul_of_nonneg_right ha_m (norm_nonneg _))
            (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ ≤ R ^ (m + 1) * ‖a - b‖ + (m : ℝ) * R ^ (m + 1) * ‖a - b‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hRm_le (norm_nonneg _)) hterm2.le
      _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by push_cast; ring

/-- Binomial plane-wave expansion (`main.tex:70-76`, `Eq_Example`):
`(cos(z / n) + i k sin(z / n))^n = ∑_{j=0}^n C_j(n) e^{i k_j(n) z}`. -/
theorem aharonovBerrySeq_eq_sum (k : ℝ) (n : ℕ) (z : ℂ) :
    aharonovBerrySeq k n z =
      ∑ j ∈ Finset.range (n + 1),
        aharonovBerryCoeff k n j * Complex.exp (Complex.I * (aharonovBerryFreq n j : ℂ) * z) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [aharonovBerrySeq_def]; simp [aharonovBerryCoeff_def, aharonovBerryFreq_def]
  · rw [aharonovBerrySeq_def]; simp only [hn, ↓reduceIte]
    rw [cos_add_I_mul_sin_eq, add_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((j : ℂ) * (-Complex.I * (z / (n : ℂ)))) *
        Complex.exp (((n - j : ℕ) : ℂ) * (Complex.I * (z / (n : ℂ)))) =
        Complex.exp (Complex.I * (aharonovBerryFreq n j : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1
      rw [Nat.cast_sub hj_le, aharonovBerryFreq_def]; simp only [hn, ↓reduceIte]
      push_cast; field_simp [hn_ne]; ring
    have hterm : aharonovBerryCoeff k n j *
        Complex.exp (Complex.I * (aharonovBerryFreq n j : ℂ) * z) =
        (n.choose j : ℂ) * (((1 + k) / 2 : ℝ) : ℂ) ^ (n - j) * (((1 - k) / 2 : ℝ) : ℂ) ^ j *
          (Complex.exp ((j : ℂ) * (-Complex.I * (z / (n : ℂ)))) *
            Complex.exp (((n - j : ℕ) : ℂ) * (Complex.I * (z / (n : ℂ))))) := by
      rw [aharonovBerryCoeff_def, hexp]
    rw [hterm]; ring

/-- Every Aharonov–Berry Fourier frequency `k_j(n) = 1 - 2 j / n` (`0 ≤ j ≤ n`) lies in
`[-1, 1]`. -/
theorem aharonovBerryFreq_mem_Icc {n j : ℕ} (hj : j ≤ n) :
    aharonovBerryFreq n j ∈ Icc (-1 : ℝ) 1 := by
  by_cases hn : n = 0
  · rw [aharonovBerryFreq_def]; simp [hn]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdiv_nonneg : 0 ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
    have hdiv_le : 2 * (j : ℝ) / (n : ℝ) ≤ 2 :=
      (div_le_iff₀ hn_pos).mpr (by linarith [show (j : ℝ) ≤ n from Nat.cast_le.mpr hj])
    rw [aharonovBerryFreq_def]; simp only [hn, ↓reduceIte, mem_Icc]
    exact ⟨by linarith, by linarith⟩

private lemma aharonovBerry_coeff_abs_sum (k : ℝ) :
    |((1 - k) / 2 : ℝ)| + |((1 + k) / 2 : ℝ)| ≤ 1 + |k| := by
  have h1 : |1 - k| ≤ 1 + |k| := by simpa using abs_sub (1 : ℝ) k
  have h2 : |1 + k| ≤ 1 + |k| := by simpa using abs_add_le (1 : ℝ) k
  rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith

private lemma aharonovBerry_norm_le (k : ℝ) {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ‖aharonovBerrySeq k n z‖ ≤ (1 + |k|) ^ n * Real.exp ‖z‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbase : ‖Complex.cos (z / (n : ℂ)) + Complex.I * (k : ℂ) * Complex.sin (z / (n : ℂ))‖ ≤
      (1 + |k|) * Real.exp (‖z‖ / n) := by
    rw [cos_add_I_mul_sin_eq]
    have he_neg : ‖Complex.exp (-Complex.I * (z / (n : ℂ)))‖ ≤ Real.exp (‖z‖ / n) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      calc (-Complex.I * (z / (n : ℂ))).re ≤ ‖-Complex.I * (z / (n : ℂ))‖ := Complex.re_le_norm _
        _ = ‖z‖ / n := by
            rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_natCast]
    have he_pos : ‖Complex.exp (Complex.I * (z / (n : ℂ)))‖ ≤ Real.exp (‖z‖ / n) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      calc (Complex.I * (z / (n : ℂ))).re ≤ ‖Complex.I * (z / (n : ℂ))‖ := Complex.re_le_norm _
        _ = ‖z‖ / n := by rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_natCast]
    calc ‖(((1 - k) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (z / (n : ℂ))) +
            (((1 + k) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (z / (n : ℂ)))‖
        ≤ |((1 - k) / 2 : ℝ)| * ‖Complex.exp (-Complex.I * (z / (n : ℂ)))‖ +
          |((1 + k) / 2 : ℝ)| * ‖Complex.exp (Complex.I * (z / (n : ℂ)))‖ := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
      _ ≤ |((1 - k) / 2 : ℝ)| * Real.exp (‖z‖ / n) +
          |((1 + k) / 2 : ℝ)| * Real.exp (‖z‖ / n) :=
          add_le_add (mul_le_mul_of_nonneg_left he_neg (abs_nonneg _))
            (mul_le_mul_of_nonneg_left he_pos (abs_nonneg _))
      _ = (|((1 - k) / 2 : ℝ)| + |((1 + k) / 2 : ℝ)|) * Real.exp (‖z‖ / n) := by ring
      _ ≤ (1 + |k|) * Real.exp (‖z‖ / n) :=
          mul_le_mul_of_nonneg_right (aharonovBerry_coeff_abs_sum k) (Real.exp_nonneg _)
  rw [aharonovBerrySeq_def]; simp only [hn, ↓reduceIte, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hbase n).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']

/-- Convergence in `𝒜_1(ℂ)` (`main.tex:78-81`, `Eq_Example_convergence_formal`): for every
`k : ℝ`, `aharonovBerrySeq k n → (fun z ↦ exp(i k z))` in `expGrowthEntireSpace 1`. -/
theorem tendsto_aharonovBerrySeq_in_expGrowthEntire (k : ℝ) :
    TendstoInExpGrowthEntire 1 (aharonovBerrySeq k)
      (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * z)) := by
  set M : ℝ := 1 + |k|
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg k]
  have hM_pos : 0 < M := by linarith
  have hmem_Fn : ∀ n : ℕ, aharonovBerrySeq k n ∈ expGrowthEntireSpace 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · convert (expGrowthEntireSpace 1).one_mem using 1
      ext z; rw [aharonovBerrySeq_def]; simp
    · have hdiff : Differentiable ℂ (aharonovBerrySeq k n) := by
        have hfn : aharonovBerrySeq k n = fun z ↦
            (Complex.cos (z / (n : ℂ)) + Complex.I * (k : ℂ) * Complex.sin (z / (n : ℂ))) ^ n :=
          funext fun z ↦ by rw [aharonovBerrySeq_def]; simp only [hn, ↓reduceIte]
        rw [hfn]; fun_prop
      refine (mem_expGrowthEntireSpace_iff).mpr ((isExpGrowthEntire_def _ _).mpr
        ⟨hdiff, M ^ n, pow_nonneg hM_pos.le n, 1, zero_le_one, fun z ↦ ?_⟩)
      simpa only [one_mul, Real.rpow_one] using aharonovBerry_norm_le k hn z
  have hmem_F₀ : (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * z)) ∈ expGrowthEntireSpace 1 := by
    refine (mem_expGrowthEntireSpace_iff).mpr ((isExpGrowthEntire_def _ _).mpr
      ⟨by fun_prop, 1, zero_le_one, |k|, abs_nonneg k, fun z ↦ ?_⟩)
    rw [one_mul, Real.rpow_one, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (Complex.I * (k : ℂ) * z).re ≤ ‖Complex.I * (k : ℂ) * z‖ := Complex.re_le_norm _
      _ = |k| * ‖z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [tendstoInExpGrowthEntire_iff_forall_eps]
  refine ⟨hmem_Fn, hmem_F₀, 4 * M * (2 * M) + M + 1, by positivity, fun ε hε ↦ ?_⟩
  set δ : ℝ := 1 / (4 * M)
  have hδ : 0 < δ := by positivity
  set B : ℝ := 4 * M * (2 * M) + M + 1
  have htend_small : Tendsto (fun n : ℕ ↦ 2 * (M + M ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_large : Tendsto (fun n : ℕ ↦ 2 * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
  have hev_n : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 * (M + M ^ 2) / (n : ℝ) ≤ ε ∧ 2 * ((2 : ℝ)⁻¹) ^ n ≤ ε :=
    (eventually_ge_atTop 1).and ((htend_small.eventually (Iic_mem_nhds hε)).and
      (htend_large.eventually (Iic_mem_nhds hε)))
  filter_upwards [hev_n] with n ⟨hn1, hn_small, hn_large⟩ z
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hF₀_pow : Complex.exp (Complex.I * (k : ℂ) * z) =
      (Complex.exp (Complex.I * (k : ℂ) * (z / (n : ℂ)))) ^ n := by
    rw [← Complex.exp_nat_mul]; congr 1
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hnc]
  rw [Real.rpow_one]
  by_cases hregime : ‖z‖ ≤ δ * (n : ℝ)
  · set w : ℂ := z / (n : ℂ)
    have hw_norm : ‖w‖ = ‖z‖ / (n : ℝ) := by dsimp [w]; rw [norm_div, Complex.norm_natCast]
    have hw_le : ‖w‖ ≤ δ := by rw [hw_norm]; exact (div_le_iff₀ hn_pos).mpr hregime
    have hw_le_quarter : ‖w‖ ≤ 1 / 4 := hw_le.trans (by
      dsimp [δ]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
    have hw_le_one : ‖w‖ ≤ 1 := by linarith
    have hcos_err : ‖Complex.cos w - 1‖ ≤ ‖w‖ ^ 2 := by
      have hcw : Complex.cos w - 1 =
          ((Complex.exp (Complex.I * w) - 1 - Complex.I * w) +
            (Complex.exp (-Complex.I * w) - 1 - -Complex.I * w)) / 2 := by
        rw [Complex.cos, show w * Complex.I = Complex.I * w by ring,
          show -w * Complex.I = -Complex.I * w by ring]; ring
      rw [hcw, norm_div, Complex.norm_ofNat]
      have he1 := Complex.norm_exp_sub_one_sub_id_le
        (by simpa [norm_mul, Complex.norm_I] using hw_le_one : ‖Complex.I * w‖ ≤ 1)
      have he2 := Complex.norm_exp_sub_one_sub_id_le
        (by simpa [norm_mul, norm_neg, Complex.norm_I] using hw_le_one : ‖-Complex.I * w‖ ≤ 1)
      rw [norm_mul, Complex.norm_I, one_mul] at he1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at he2
      linarith [norm_add_le (Complex.exp (Complex.I * w) - 1 - Complex.I * w)
        (Complex.exp (-Complex.I * w) - 1 - -Complex.I * w)]
    have hsin_err : ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 2 := by
      have hsw : Complex.sin w - w =
          ((Complex.exp (-Complex.I * w) - 1 - -Complex.I * w) -
            (Complex.exp (Complex.I * w) - 1 - Complex.I * w)) * Complex.I / 2 := by
        rw [Complex.sin, show w * Complex.I = Complex.I * w by ring,
          show -w * Complex.I = -Complex.I * w by ring]
        linear_combination -(w * Complex.I_sq)
      rw [hsw, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      have he1 := Complex.norm_exp_sub_one_sub_id_le
        (by simpa [norm_mul, Complex.norm_I] using hw_le_one : ‖Complex.I * w‖ ≤ 1)
      have he2 := Complex.norm_exp_sub_one_sub_id_le
        (by simpa [norm_mul, norm_neg, Complex.norm_I] using hw_le_one : ‖-Complex.I * w‖ ≤ 1)
      rw [norm_mul, Complex.norm_I, one_mul] at he1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at he2
      linarith [norm_sub_le (Complex.exp (-Complex.I * w) - 1 - -Complex.I * w)
        (Complex.exp (Complex.I * w) - 1 - Complex.I * w)]
    set ζ : ℂ := Complex.cos w + Complex.I * (k : ℂ) * Complex.sin w
    set η : ℂ := Complex.exp (Complex.I * (k : ℂ) * w)
    have hζ_lin : ‖ζ - (1 + Complex.I * (k : ℂ) * w)‖ ≤ M * ‖w‖ ^ 2 := by
      have hid : ζ - (1 + Complex.I * (k : ℂ) * w) =
          (Complex.cos w - 1) + Complex.I * (k : ℂ) * (Complex.sin w - w) := by dsimp [ζ]; ring
      rw [hid]
      calc ‖(Complex.cos w - 1) + Complex.I * (k : ℂ) * (Complex.sin w - w)‖
          ≤ ‖Complex.cos w - 1‖ + ‖Complex.I * (k : ℂ) * (Complex.sin w - w)‖ := norm_add_le _ _
        _ = ‖Complex.cos w - 1‖ + |k| * ‖Complex.sin w - w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖w‖ ^ 2 + |k| * ‖w‖ ^ 2 :=
            add_le_add hcos_err (mul_le_mul_of_nonneg_left hsin_err (abs_nonneg _))
        _ = M * ‖w‖ ^ 2 := by dsimp [M]; ring
    set R : ℝ := Real.exp (M * ‖w‖)
    have hR1 : 1 ≤ R := Real.one_le_exp (mul_nonneg hM_pos.le (norm_nonneg _))
    have hζ_R : ‖ζ‖ ≤ R := by
      have hMw : M * ‖w‖ ≤ 1 / 4 := by
        calc M * ‖w‖ ≤ M * δ := mul_le_mul_of_nonneg_left hw_le hM_pos.le
          _ = 1 / 4 := by dsimp [δ]; field_simp [hM_pos.ne']
      have h1_le : ‖1 + Complex.I * (k : ℂ) * w‖ ≤ 1 + |k| * ‖w‖ := by
        calc ‖1 + Complex.I * (k : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (k : ℂ) * w‖ :=
            norm_add_le _ _
          _ = 1 + |k| * ‖w‖ := by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
      have htri : ‖ζ‖ ≤ ‖1 + Complex.I * (k : ℂ) * w‖ + ‖ζ - (1 + Complex.I * (k : ℂ) * w)‖ := by
        simpa [add_sub_cancel] using norm_add_le (1 + Complex.I * (k : ℂ) * w)
          (ζ - (1 + Complex.I * (k : ℂ) * w))
      calc ‖ζ‖ ≤ (1 + |k| * ‖w‖) + M * ‖w‖ ^ 2 := htri.trans (add_le_add h1_le hζ_lin)
        _ = 1 + (|k| + M * ‖w‖) * ‖w‖ := by ring
        _ ≤ 1 + M * ‖w‖ := by
            have hle : |k| + M * ‖w‖ ≤ M := by dsimp [M]; linarith
            gcongr
        _ ≤ R := by dsimp [R]; linarith [Real.add_one_le_exp (M * ‖w‖)]
    have hη_R : ‖η‖ ≤ R := by
      dsimp [η, R]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      calc (Complex.I * (k : ℂ) * w).re ≤ ‖Complex.I * (k : ℂ) * w‖ := Complex.re_le_norm _
        _ = |k| * ‖w‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M * ‖w‖ := by dsimp [M]; nlinarith [norm_nonneg w]
    have hdiff_base : ‖ζ - η‖ ≤ (M + M ^ 2) * (‖z‖ / n) ^ 2 := by
      have harg_le : ‖Complex.I * (k : ℂ) * w‖ ≤ 1 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |k| * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
              (norm_nonneg _)
          _ ≤ M * δ := mul_le_mul_of_nonneg_left hw_le hM_pos.le
          _ ≤ 1 := by dsimp [δ]; rw [mul_one_div, div_le_one (by positivity)]; linarith
      have hη_err := Complex.norm_exp_sub_one_sub_id_le harg_le
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at hη_err
      have hk_sq : (|k| * ‖w‖) ^ 2 ≤ M ^ 2 * ‖w‖ ^ 2 := by
        have hkM : |k| ≤ M := by dsimp [M]; linarith
        nlinarith [sq_nonneg ‖w‖, abs_nonneg k]
      have hsplit : ζ - η = (ζ - (1 + Complex.I * (k : ℂ) * w)) -
          (η - 1 - Complex.I * (k : ℂ) * w) := by ring
      rw [hsplit, ← hw_norm]
      exact (norm_sub_le _ _).trans (by linarith [hζ_lin, hη_err, hk_sq])
    have hRn : R ^ n = Real.exp (M * ‖z‖) := by
      dsimp [R]; rw [← Real.exp_nat_mul, hw_norm]; congr 1; field_simp [hn_pos.ne']
    have hz_sq : ‖z‖ ^ 2 ≤ 2 * Real.exp ‖z‖ := by
      have hsum := Real.sum_le_exp_of_nonneg (norm_nonneg z) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      linarith [norm_nonneg z]
    rw [aharonovBerrySeq_def]; simp only [hn0, ↓reduceIte, hF₀_pow]
    calc ‖ζ ^ n - η ^ n‖ ≤ (n : ℝ) * R ^ n * ‖ζ - η‖ := norm_pow_sub_pow_le hR1 hζ_R hη_R n
      _ ≤ (n : ℝ) * Real.exp (M * ‖z‖) * ((M + M ^ 2) * (‖z‖ / n) ^ 2) := by
          rw [hRn]; exact mul_le_mul_of_nonneg_left hdiff_base (by positivity)
      _ = ((M + M ^ 2) / n) * ‖z‖ ^ 2 * Real.exp (M * ‖z‖) := by field_simp [hn_pos.ne']
      _ ≤ ((M + M ^ 2) / n) * (2 * Real.exp ‖z‖) * Real.exp (M * ‖z‖) := by gcongr
      _ = (2 * (M + M ^ 2) / n) * (Real.exp ‖z‖ * Real.exp (M * ‖z‖)) := by ring
      _ = (2 * (M + M ^ 2) / n) * Real.exp ((M + 1) * ‖z‖) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ ε * Real.exp (B * ‖z‖) := by
          refine mul_le_mul hn_small (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hε.le
          have hMB : M + 1 ≤ B := by dsimp [B]; nlinarith
          exact mul_le_mul_of_nonneg_right hMB (norm_nonneg _)
  · push Not at hregime
    have hn_bound : (n : ℝ) < 4 * M * ‖z‖ := by
      calc (n : ℝ) < ‖z‖ / δ := (lt_div_iff₀ hδ).mpr (by linarith)
        _ = 4 * M * ‖z‖ := by dsimp [δ]; field_simp [hM_pos.ne']
    have hlog_2M : Real.log (2 * M) ≤ 2 * M :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hM_pow : M ^ n ≤ ((2 : ℝ)⁻¹) ^ n * Real.exp (4 * M * (2 * M) * ‖z‖) := by
      have h2M_pos : 0 < 2 * M := by positivity
      have hpow_eq : M ^ n = ((2 : ℝ)⁻¹) ^ n * (2 * M) ^ n := by
        rw [← mul_pow, inv_mul_cancel_left₀ (by norm_num)]
      have h2M_exp : (2 * M) ^ n = Real.exp ((n : ℝ) * Real.log (2 * M)) := by
        rw [← Real.rpow_natCast (2 * M) n, Real.rpow_def_of_pos h2M_pos, mul_comm]
      rw [hpow_eq, h2M_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      calc (n : ℝ) * Real.log (2 * M) ≤ (n : ℝ) * (2 * M) :=
            mul_le_mul_of_nonneg_left hlog_2M hn_pos.le
        _ ≤ (4 * M * ‖z‖) * (2 * M) := mul_le_mul_of_nonneg_right hn_bound.le (by positivity)
        _ = 4 * M * (2 * M) * ‖z‖ := by ring
    have hFn_bnd : ‖aharonovBerrySeq k n z‖ ≤ M ^ n * Real.exp ‖z‖ :=
      aharonovBerry_norm_le k hn0 z
    have hF₀_bnd : ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ ≤ Real.exp (M * ‖z‖) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      calc (Complex.I * (k : ℂ) * z).re ≤ ‖Complex.I * (k : ℂ) * z‖ := Complex.re_le_norm _
        _ = |k| * ‖z‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M * ‖z‖ := by dsimp [M]; nlinarith [norm_nonneg z]
    have h1_le_Mpow : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM_ge
    have hpart1 : ‖aharonovBerrySeq k n z‖ ≤ ((2 : ℝ)⁻¹) ^ n * Real.exp (B * ‖z‖) := by
      have hleft : ‖aharonovBerrySeq k n z‖ ≤
          ((2 : ℝ)⁻¹) ^ n * Real.exp (4 * M * (2 * M) * ‖z‖) * Real.exp ‖z‖ :=
        hFn_bnd.trans (mul_le_mul_of_nonneg_right hM_pow (Real.exp_nonneg _))
      have hleft' : ‖aharonovBerrySeq k n z‖ ≤
          ((2 : ℝ)⁻¹) ^ n * Real.exp ((4 * M * (2 * M) + 1) * ‖z‖) :=
        hleft.trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      refine hleft'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [hM_pos]) (norm_nonneg _)
    have hpart2 : ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ ≤
        ((2 : ℝ)⁻¹) ^ n * Real.exp (B * ‖z‖) := by
      calc ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ ≤ 1 * Real.exp (M * ‖z‖) := by
            simpa only [one_mul] using hF₀_bnd
        _ ≤ M ^ n * Real.exp (M * ‖z‖) := mul_le_mul_of_nonneg_right h1_le_Mpow (Real.exp_nonneg _)
        _ ≤ (((2 : ℝ)⁻¹) ^ n * Real.exp (4 * M * (2 * M) * ‖z‖)) * Real.exp (M * ‖z‖) :=
            mul_le_mul_of_nonneg_right hM_pow (Real.exp_nonneg _)
        _ = ((2 : ℝ)⁻¹) ^ n * Real.exp ((4 * M * (2 * M) + M) * ‖z‖) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ ((2 : ℝ)⁻¹) ^ n * Real.exp (B * ‖z‖) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
    calc ‖aharonovBerrySeq k n z - Complex.exp (Complex.I * (k : ℂ) * z)‖
        ≤ ‖aharonovBerrySeq k n z‖ + ‖Complex.exp (Complex.I * (k : ℂ) * z)‖ := norm_sub_le _ _
      _ ≤ 2 * ((2 : ℝ)⁻¹) ^ n * Real.exp (B * ‖z‖) := by linarith
      _ ≤ ε * Real.exp (B * ‖z‖) := mul_le_mul_of_nonneg_right hn_large (Real.exp_nonneg _)

/-! ### Section 4: Supershift property and Remarks 4.2 & 4.4 -/

/-- Convergence `F_n → F₀` in `𝒜_q(ℂ)` (`q ≥ 0`) implies uniform convergence on every compact
subset `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_of_tendstoInExpGrowthEntire {q : ℝ} (hq : 0 ≤ q)
    {Fseq : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} (hconv : TendstoInExpGrowthEntire q Fseq F₀)
    {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn Fseq F₀ atTop K := by
  rw [tendstoInExpGrowthEntire_iff_forall_eps] at hconv
  rcases hconv with ⟨_, _, B, hB, hFeps⟩
  rcases hK.exists_bound_of_continuousOn continuousOn_id with ⟨R', hR'⟩
  set R : ℝ := max R' 0
  have hR_le : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ (hR' z hz).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M : ℝ := Real.exp (B * R ^ q)
  have hM_pos : 0 < M := Real.exp_pos _
  filter_upwards [hFeps ((ε / 2) / M) (by positivity)] with n hn z hz
  rw [dist_comm, dist_eq_norm]
  have hzr : Real.exp (B * ‖z‖ ^ q) ≤ M := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg z) (hR_le z hz) hq) hB)
  calc ‖Fseq n z - F₀ z‖ ≤ ((ε / 2) / M) * Real.exp (B * ‖z‖ ^ q) := hn z
    _ ≤ ((ε / 2) / M) * M := mul_le_mul_of_nonneg_left hzr (by positivity)
    _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
    _ < ε := half_lt_self hε

/-- **Remark 4.2 (`main.tex:766-768`)**: for `k ∈ ℝ \ [-1, 1]`, the Aharonov–Berry sequence
`aharonovBerrySeq k` admits a supershift on `X = ℂ` with `𝒪 = ℝ`, `𝒰 = [-1, 1]`, and
`φ_κ(z) = exp(i κ z)`. -/
theorem remark_aharonovBerry_admitsSupershift {k : ℝ} (hk : k ∉ Icc (-1 : ℝ) 1) :
    AdmitsSupershift {z : ℂ | z.im = 0} {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1}
      (fun κ z ↦ Complex.exp (Complex.I * κ * z))
      (aharonovBerryCoeff k) (fun n j ↦ (aharonovBerryFreq n j : ℂ)) := by
  rw [admitsSupershift_def]
  refine ⟨⟨fun z hz ↦ hz.1, fun hsub ↦ hk ?_⟩, fun n l hl ↦ ?_, (k : ℂ),
    ⟨by simp, fun hmem ↦ hk (by simpa using hmem.2)⟩, fun K hK ↦ ?_⟩
  · have hmem : (k : ℂ) ∈ {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1} := hsub (by simp)
    simpa using hmem.2
  · exact ⟨Complex.ofReal_im _, by simpa using aharonovBerryFreq_mem_Icc hl⟩
  · have hcomb : supershiftCombo (fun κ z ↦ Complex.exp (Complex.I * κ * z))
        (aharonovBerryCoeff k) (fun n j ↦ (aharonovBerryFreq n j : ℂ)) = aharonovBerrySeq k := by
      ext n z; rw [supershiftCombo_apply, aharonovBerrySeq_eq_sum]
    rw [hcomb]
    exact tendstoUniformlyOn_of_tendstoInExpGrowthEntire zero_le_one
      (tendsto_aharonovBerrySeq_in_expGrowthEntire k) hK

private lemma supershift_property_of_cauchy {T : ℝ≥0∞} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}
    (hlin : ∀ t ∈ timeInterval T, ∀ x ≠ 0,
      (∀ F₁ ∈ expGrowthEntireSpace q, ∀ F₂ ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ F₁ z + F₂ z) t x =
          waveFunction G F₁ t x + waveFunction G F₂ t x) ∧
      (∀ c : ℂ, ∀ F ∈ expGrowthEntireSpace q,
        waveFunction G (fun z ↦ c * F z) t x = c * waveFunction G F t x))
    (hcont_dep : ∀ Fseq : ℕ → ℂ → ℂ, ∀ F₀ : ℂ → ℂ, TendstoInExpGrowthEntire q Fseq F₀ →
      ∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
        TendstoUniformlyOn (fun n x ↦ waveFunction G (Fseq n) t x)
          (waveFunction G F₀ t) atTop K)
    {O U : Set ℂ} (hsub : U ⊂ O) {φ : ℂ → ℂ → ℂ} (hφ : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    {C κ : ℕ → ℕ → ℂ} (hκ : ∀ n, ∀ l ≤ n, κ n l ∈ U) {κ₀ : ℂ}
    (hconv : TendstoInExpGrowthEntire q (supershiftCombo φ C κ) (φ κ₀)) :
    (∀ t ∈ timeInterval T, ∀ n : ℕ, ∀ x ≠ 0,
      waveFunction G (supershiftCombo φ C κ n) t x =
        supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ n x) ∧
    (∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
      TendstoUniformlyOn (fun n x ↦ waveFunction G (supershiftCombo φ C κ n) t x)
        (waveFunction G (φ κ₀) t) atTop K ∧
      TendstoUniformlyOn
        (supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ)
        (waveFunction G (φ κ₀) t) atTop K) := by
  have hsplit : ∀ t ∈ timeInterval T, ∀ n : ℕ, ∀ x ≠ 0,
      waveFunction G (supershiftCombo φ C κ n) t x =
        supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ n x := by
    intro t ht n x hx
    obtain ⟨hadd, hsmul⟩ := hlin t ht x hx
    have hzero : waveFunction G (fun _ ↦ (0 : ℂ)) t x = 0 := by
      simpa using hsmul (0 : ℂ) (0 : ℂ → ℂ) (expGrowthEntireSpace q).zero_mem
    have hind : ∀ m : ℕ, m ≤ n + 1 →
        (fun z ↦ ∑ l ∈ Finset.range m, C n l * φ (κ n l) z) ∈ expGrowthEntireSpace q ∧
          waveFunction G (fun z ↦ ∑ l ∈ Finset.range m, C n l * φ (κ n l) z) t x =
            ∑ l ∈ Finset.range m, C n l * waveFunction G (φ (κ n l)) t x := by
      intro m hm
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact ⟨(expGrowthEntireSpace q).zero_mem, hzero⟩
      | succ m ih =>
        obtain ⟨ih_mem, ih_eq⟩ := ih (Nat.le_of_succ_le hm)
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp hm
        have hφ_m : φ (κ n m) ∈ expGrowthEntireSpace q := hφ _ (hsub.subset (hκ n m hm_le))
        have hterm_mem : (fun z ↦ C n m * φ (κ n m) z) ∈ expGrowthEntireSpace q :=
          (expGrowthEntireSpace q).smul_mem hφ_m (C n m)
        have hsum_fn : (fun z ↦ ∑ l ∈ Finset.range (m + 1), C n l * φ (κ n l) z) =
            fun z ↦ (∑ l ∈ Finset.range m, C n l * φ (κ n l) z) + C n m * φ (κ n m) z := by
          ext z; exact Finset.sum_range_succ _ m
        rw [hsum_fn]
        refine ⟨(expGrowthEntireSpace q).add_mem ih_mem hterm_mem, ?_⟩
        rw [hadd _ ih_mem _ hterm_mem, ih_eq, hsmul _ _ hφ_m, Finset.sum_range_succ]
    have hcombo_fn : supershiftCombo φ C κ n =
        fun z ↦ ∑ l ∈ Finset.range (n + 1), C n l * φ (κ n l) z :=
      funext fun z ↦ supershiftCombo_apply φ C κ n z
    rw [hcombo_fn, supershiftCombo_apply]
    exact (hind (n + 1) le_rfl).2
  refine ⟨hsplit, fun t ht K hK hK_sub ↦ ?_⟩
  have h1 := hcont_dep (supershiftCombo φ C κ) (φ κ₀) hconv t ht K hK hK_sub
  refine ⟨h1, h1.congr (Eventually.of_forall fun n x hx ↦ ?_)⟩
  exact hsplit t ht n x (mem_puncturedReal_iff.mp (hK_sub hx))

/-- **Theorem 4.3 (`satz_Supershift_property`, `main.tex:776-790`)**: under
`SatisfiesGreensAssumptions T V M N G`, if `F_n = ∑_{l=0}^n C_l(n) φ_{κ_l(n)} → φ_{κ₀}` in
`𝒜_q(ℂ)` (`q ∈ (0, 2)`) with `κ_l(n) ∈ 𝒰 ⊊ 𝒪` and `κ₀ ∈ ℂ`, then for every `t ∈ (0, T)`,
`Ψ(t, x; F_n) = ∑_{l=0}^n C_l(n) Ψ(t, x; φ_{κ_l(n)})` for all `x ≠ 0` and both converge to
`Ψ(t, ·; φ_{κ₀})` uniformly on every compact subset `K ⊆ ℝ \ {0}`. -/
theorem thm_supershift_property {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesGreensAssumptions T V M N G)
    {O U : Set ℂ} (hsub : U ⊂ O) {q : ℝ} (hq : q ∈ Ioo 0 2)
    {φ : ℂ → ℂ → ℂ} (hφ : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    {C κ : ℕ → ℕ → ℂ} (hκ : ∀ n, ∀ l ≤ n, κ n l ∈ U) {κ₀ : ℂ}
    (hconv : TendstoInExpGrowthEntire q (supershiftCombo φ C κ) (φ κ₀)) :
    (∀ t ∈ timeInterval T, ∀ n : ℕ, ∀ x ≠ 0,
      waveFunction G (supershiftCombo φ C κ n) t x =
        supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ n x) ∧
    (∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
      TendstoUniformlyOn (fun n x ↦ waveFunction G (supershiftCombo φ C κ n) t x)
        (waveFunction G (φ κ₀) t) atTop K ∧
      TendstoUniformlyOn
        (supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ)
        (waveFunction G (φ κ₀) t) atTop K) := by
  have ⟨_, hlin, hcont⟩ := thm_greensFunction_cauchy hass hq
  exact supershift_property_of_cauchy hlin hcont hsub hφ hκ hconv

/-- **Theorem 4.3 (`satz_Supershift_property`) under Corollary 3.4**: the same supershift
stability holds under `SatisfiesEasyGreensAssumptions T V M N G`. -/
theorem cor_supershift_property_easy {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesEasyGreensAssumptions T V M N G)
    {O U : Set ℂ} (hsub : U ⊂ O) {q : ℝ} (hq : q ∈ Ioo 0 2)
    {φ : ℂ → ℂ → ℂ} (hφ : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    {C κ : ℕ → ℕ → ℂ} (hκ : ∀ n, ∀ l ≤ n, κ n l ∈ U) {κ₀ : ℂ}
    (hconv : TendstoInExpGrowthEntire q (supershiftCombo φ C κ) (φ κ₀)) :
    (∀ t ∈ timeInterval T, ∀ n : ℕ, ∀ x ≠ 0,
      waveFunction G (supershiftCombo φ C κ n) t x =
        supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ n x) ∧
    (∀ t ∈ timeInterval T, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
      TendstoUniformlyOn (fun n x ↦ waveFunction G (supershiftCombo φ C κ n) t x)
        (waveFunction G (φ κ₀) t) atTop K ∧
      TendstoUniformlyOn
        (supershiftCombo (fun κ' x ↦ waveFunction G (φ κ') t x) C κ)
        (waveFunction G (φ κ₀) t) atTop K) := by
  have ⟨_, hlin, hcont⟩ := cor_greensFunction_easy_cauchy hass hq
  exact supershift_property_of_cauchy hlin hcont hsub hφ hκ hconv

/-- **Remark 4.4 (`bem_Supershift`, `main.tex:794-796`)**: under the hypotheses of Theorem 4.3,
both the initial conditions `(F_n)_n` (on `ℝ` and on `ℝ \ {0}`) and the time-evolved solutions
`Ψ(t, ·; F_n)` on `ℝ \ {0}` for every `t ∈ (0, T)` satisfy Definition 4.1 (`AdmitsSupershift`). -/
theorem remark_supershift_time_persistence {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesGreensAssumptions T V M N G)
    {O U : Set ℂ} (hsub : U ⊂ O) {q : ℝ} (hq : q ∈ Ioo 0 2)
    {φ : ℂ → ℂ → ℂ} (hφ : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    {C κ : ℕ → ℕ → ℂ} (hκ : ∀ n, ∀ l ≤ n, κ n l ∈ U)
    {κ₀ : ℂ} (hκ₀ : κ₀ ∈ O \ U)
    (hconv : TendstoInExpGrowthEntire q (supershiftCombo φ C κ) (φ κ₀)) :
    AdmitsSupershift O U (fun κ (x : ℝ) ↦ φ κ (x : ℂ)) C κ ∧
    AdmitsSupershift O U (fun κ (x : puncturedReal) ↦ φ κ (x.1 : ℂ)) C κ ∧
    ∀ t ∈ timeInterval T,
      AdmitsSupershift O U
        (fun κ (x : puncturedReal) ↦ waveFunction G (φ κ) t x.1) C κ := by
  have hsup := (thm_supershift_property hass hsub hq hφ hκ hconv).2
  simp only [admitsSupershift_def]
  refine ⟨⟨hsub, hκ, κ₀, hκ₀, fun K hK ↦ ?_⟩,
    ⟨hsub, hκ, κ₀, hκ₀, fun K hK ↦ ?_⟩, fun t ht ↦ ⟨hsub, hκ, κ₀, hκ₀, fun K hK ↦ ?_⟩⟩
  · have hKc : IsCompact ((fun x : ℝ ↦ (x : ℂ)) '' K) := hK.image Complex.continuous_ofReal
    have hu := tendstoUniformlyOn_of_tendstoInExpGrowthEntire hq.1.le hconv hKc
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn x hx
    simpa [supershiftCombo_apply] using hn (x : ℂ) ⟨x, hx, rfl⟩
  · have hKc : IsCompact ((fun x : puncturedReal ↦ (x.1 : ℂ)) '' K) :=
      hK.image (Complex.continuous_ofReal.comp continuous_subtype_val)
    have hu := tendstoUniformlyOn_of_tendstoInExpGrowthEntire hq.1.le hconv hKc
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn x hx
    simpa [supershiftCombo_apply] using hn (x.1 : ℂ) ⟨x, hx, rfl⟩
  · have hKimg : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hKsub : Subtype.val '' K ⊆ puncturedReal := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
    have hu := (hsup t ht (Subtype.val '' K) hKimg hKsub).2
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn x hx
    simpa [supershiftCombo_apply] using hn x.1 ⟨x, hx, rfl⟩

/-! ### Section 4: Theorem 4.5 (`satz_Analyticity`, `main.tex:809-843`) -/

/-- **Theorem 4.5 (`satz_Analyticity`, core-sector form, `main.tex:809-843`)**: under
`SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a` with `α ∈ (0, π / 2)`, if `𝒪 ⊆ ℂ`
is open, `q ∈ (0, 2)`, and `(φ_κ)_{κ ∈ 𝒪}` lies in `𝒜_q(ℂ)` with bound
`|φ_κ(z)| ≤ A(κ) exp(B(κ) |z|^q)` for continuous `A, B : ℂ → ℝ` on `𝒪` and `κ ↦ φ_κ(z)`
holomorphic on `𝒪` for all `z ∈ S_α`, then `κ ↦ waveFunction G (φ κ) t x` is holomorphic on `𝒪`
for every `t ∈ (0, T)` and `x ≠ 0`. -/
theorem thm_supershift_analyticity_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {O : Set ℂ} (hO : IsOpen O) {q : ℝ} (hq : q ∈ Ioo 0 2)
    {φ : ℂ → ℂ → ℂ} {A B : ℂ → ℝ}
    (hA_cont : ContinuousOn A O) (hB_cont : ContinuousOn B O)
    (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hφ_mem : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    (hφ_bnd : ∀ κ ∈ O, ∀ z : ℂ, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖ ^ q))
    (hφ_holo : ∀ z ∈ doubleSector α, DifferentiableOn ℂ (fun κ ↦ φ κ z) O)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableOn ℂ (fun κ ↦ waveFunction G (φ κ) t x) O := by
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  have hA₀_nn : 0 ≤ A₀ t x := (hc A₀ (by simp)).2 t ht x hx
  have hB₀_nn : 0 ≤ B₀ t x := (hc B₀ (by simp)).2 t ht x hx
  have hat_pos : 0 < a t := haPos t ht
  have hsin := sin_pos_of_Ioo hα
  have hcos := cos_pos_of_Ioo hα
  set c : ℝ := 2 * a t * Real.sin α * Real.cos α
  have hc_pos : 0 < c := by positivity
  have hpq : max p q ∈ Ioo 0 2 := greensMaxMemIoo hp hq
  let rotIntegrand : ℂ → ℝ → ℂ := fun κ y ↦ Gext t x (rotRayC α y) * φ κ (rotRayC α y)
  have hrot_eq : ∀ κ ∈ O, waveFunction G (φ κ) t x =
      Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ, rotIntegrand κ y := fun κ hκ ↦
    waveFunction_eq_rotated_integral hα hcore_orig hq (hφ_mem κ hκ) ht hx
  have hdom_of_compact : ∀ K : Set ℂ, IsCompact K → K ⊆ O →
      ∃ dom : ℝ → ℝ, Integrable dom volume ∧
        ∀ κ ∈ K, ∀ y ≠ 0, ‖rotIntegrand κ y‖ ≤ dom y := by
    intro K hK hKO
    rcases hK.exists_bound_of_continuousOn (hA_cont.mono hKO) with ⟨MA', hMA'⟩
    rcases hK.exists_bound_of_continuousOn (hB_cont.mono hKO) with ⟨MB', hMB'⟩
    set MA : ℝ := max MA' 0
    set MB : ℝ := max MB' 0
    have hMA_nn : 0 ≤ MA := le_max_right _ _
    have hMB_nn : 0 ≤ MB := le_max_right _ _
    set Mtot : ℝ := B₀ t x + MB
    let dom : ℝ → ℝ := fun y ↦ MA * A₀ t x * Real.exp Mtot *
      Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y| + Mtot * |y| ^ max p q)
    refine ⟨dom, (integrable_exp_quad_lin_rpow_real hc_pos (2 * a t * |x|)
      (add_nonneg hB₀_nn hMB_nn) hpq).const_mul _, fun κ hκK y hy0 ↦ ?_⟩
    have hκO : κ ∈ O := hKO hκK
    have hAκ : A κ ≤ MA := by
      have h1 : ‖A κ‖ ≤ MA' := hMA' κ hκK
      rw [Real.norm_of_nonneg (hA_nn κ hκO)] at h1
      exact h1.trans (le_max_left _ _)
    have hBκ : B κ ≤ MB := by
      have h1 : ‖B κ‖ ≤ MB' := hMB' κ hκK
      rw [Real.norm_of_nonneg (hB_nn κ hκO)] at h1
      exact h1.trans (le_max_left _ _)
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y|) := by
      refine (greensNormPhaseExpRotRayC α (a t) x y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hat_pos]
    have hred_le : ‖reducedGreensKernel a Gext t x (rotRayC α y)‖ ≤
        A₀ t x * Real.exp (B₀ t x * |y| ^ p) := by
      simpa only [norm_rotRayC] using (hbnd t ht x hx _ (mul_exp_I_mem_doubleSector hα hy0)).1
    have hφ_le : ‖φ κ (rotRayC α y)‖ ≤ MA * Real.exp (MB * |y| ^ q) := by
      have h1 := hφ_bnd κ hκO (rotRayC α y)
      rw [norm_rotRayC] at h1
      exact h1.trans (mul_le_mul hAκ (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hBκ (Real.rpow_nonneg (abs_nonneg y) q)))
        (Real.exp_nonneg _) hMA_nn)
    have hpair := greensExpRpowPairLe hp hq hA₀_nn hB₀_nn hMA_nn hMB_nn le_rfl hred_le hφ_le
    dsimp only [rotIntegrand, dom]
    rw [greensExt_eq_exp_mul_reduced a Gext t x (rotRayC α y), mul_assoc, norm_mul, norm_mul]
    have hrearr : Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y|) *
          (MA * A₀ t x * Real.exp Mtot * Real.exp (Mtot * |y| ^ max p q)) =
        MA * A₀ t x * Real.exp Mtot *
          (Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y|) * Real.exp (Mtot * |y| ^ max p q)) := by
      ring
    calc ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ *
          (‖reducedGreensKernel a Gext t x (rotRayC α y)‖ * ‖φ κ (rotRayC α y)‖)
        ≤ Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y|) *
            (MA * A₀ t x * Real.exp Mtot * Real.exp (Mtot * |y| ^ max p q)) :=
          mul_le_mul hph hpair (by positivity) (Real.exp_nonneg _)
      _ = MA * A₀ t x * Real.exp Mtot *
            Real.exp (-c * y ^ 2 + 2 * a t * |x| * |y| + Mtot * |y| ^ max p q) := by
          rw [hrearr, ← Real.exp_add]
  have hcont : ContinuousOn (fun κ ↦ waveFunction G (φ κ) t x) O := by
    intro κ₀ hκ₀
    rcases Metric.isOpen_iff.mp hO κ₀ hκ₀ with ⟨r, hr, hball⟩
    have hcb_sub : Metric.closedBall κ₀ (r / 2) ⊆ O :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨dom, hdom_int, hdom_bd⟩ :=
      hdom_of_compact (Metric.closedBall κ₀ (r / 2)) (isCompact_closedBall κ₀ (r / 2)) hcb_sub
    have hcb_nhds : Metric.closedBall κ₀ (r / 2) ∈ 𝓝[O] κ₀ :=
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds κ₀ (half_pos hr))
    have hint_lim : Tendsto (fun κ ↦ ∫ y : ℝ, rotIntegrand κ y)
        (𝓝[O] κ₀) (𝓝 (∫ y : ℝ, rotIntegrand κ₀ y)) := by
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact (integrable_rotated_greens_of_core hα hcore_orig hq (hφ_mem κ hκ) ht
          hx).aestronglyMeasurable
      · filter_upwards [hcb_nhds] with κ hκ
        filter_upwards [ae_ne_zero] with y hy0
        exact hdom_bd κ hκ y hy0
      · filter_upwards [ae_ne_zero] with y hy0
        have hcont_y := (hφ_holo _ (mul_exp_I_mem_doubleSector hα hy0)).continuousOn κ₀ hκ₀
        exact tendsto_const_nhds.mul hcont_y
    have hmul_lim := (tendsto_const_nhds (x := Complex.exp ((α : ℂ) * Complex.I))).mul hint_lim
    rw [← hrot_eq κ₀ hκ₀] at hmul_lim
    exact hmul_lim.congr' (Eventually.mono self_mem_nhdsWithin fun κ hκ ↦ (hrot_eq κ hκ).symm)
  have hcons : Complex.IsConservativeOn (fun κ ↦ waveFunction G (φ κ) t x) O := by
    intro z w hrect
    rw [← add_eq_zero_iff_eq_neg]
    have hrect_cpt : IsCompact (Complex.Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
    obtain ⟨dom, hdom_int, hdom_bd⟩ := hdom_of_compact (Complex.Rectangle z w) hrect_cpt hrect
    have hseg : ∀ (γ : ℝ → ℂ) (a_end b_end : ℝ), Continuous γ →
        (∀ s ∈ uIcc a_end b_end, γ s ∈ Complex.Rectangle z w) →
        (∫ s in a_end..b_end, ∫ y : ℝ, rotIntegrand (γ s) y) =
          (∫ y : ℝ, Gext t x (rotRayC α y) * ∫ s in a_end..b_end, φ (γ s) (rotRayC α y)) ∧
          Integrable (fun y : ℝ ↦
            Gext t x (rotRayC α y) * ∫ s in a_end..b_end, φ (γ s) (rotRayC α y)) volume := by
      intro γ a_end b_end hγ_cont hγ_rect
      rcases eq_or_ne a_end b_end with rfl | hab
      · simp
      · set c₀ : ℝ := min a_end b_end
        set d₀ : ℝ := max a_end b_end
        have hI_sub : Ioo c₀ d₀ ⊆ uIcc a_end b_end := Ioo_subset_Icc_self
        let g : ℝ → ℝ → ℂ := fun s y ↦ rotIntegrand (γ s) y
        have hmeas_ind : Measurable (((Ioo c₀ d₀) ×ˢ puncturedReal).indicator
            (Function.uncurry g)) := by
          refine measurable_caratheodory_open isOpen_Ioo isOpen_puncturedReal.measurableSet
            (fun y hy ↦ ?_) (fun s hs ↦ ?_)
          · have hy0 : y ≠ 0 := mem_puncturedReal_iff.mp hy
            have hcont_φ : ContinuousOn (fun κ ↦ φ κ (rotRayC α y)) O :=
              (hφ_holo _ (mul_exp_I_mem_doubleSector hα hy0)).continuousOn
            exact continuousOn_const.mul (hcont_φ.comp hγ_cont.continuousOn
              fun s hs ↦ hrect (hγ_rect s (hI_sub hs)))
          · refine measurable_piecewise_punctured_of_continuousOn ?_
            have hs_rect := hrect (hγ_rect s (hI_sub hs))
            obtain ⟨hφ_diff, _⟩ := (isExpGrowthEntire_def q _).mp
              (mem_expGrowthEntireSpace_iff.mp (hφ_mem (γ s) hs_rect))
            have hrot_cont : Continuous (rotRayC α) :=
              Complex.continuous_ofReal.mul continuous_const
            have hG_cont : ContinuousOn (fun y : ℝ ↦ Gext t x (rotRayC α y)) puncturedReal :=
              (hhol t ht x hx).1.comp hrot_cont.continuousOn
                fun y hy ↦ mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy)
            exact hG_cont.mul (hφ_diff.continuous.comp hrot_cont).continuousOn
        have hae_d₀ : ∀ᵐ s : ℝ ∂volume, s ≠ d₀ := by
          rw [ae_iff]; exact measure_mono_null (fun s hs ↦ not_not.mp hs) (measure_singleton d₀)
        have hae_fst_uIoc : ∀ᵐ s : ℝ ∂volume.restrict (uIoc a_end b_end), s ∈ Ioo c₀ d₀ := by
          rw [ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [hae_d₀] with s hsd hs_mem
          have hmem_Ioc : s ∈ Ioc c₀ d₀ := by
            rcases le_total a_end b_end with h | h
            · simpa [c₀, d₀, min_eq_left h, max_eq_right h, uIoc_of_le h] using hs_mem
            · simpa [c₀, d₀, min_eq_right h, max_eq_left h, uIoc_of_ge h] using hs_mem
          exact ⟨hmem_Ioc.1, lt_of_le_of_ne hmem_Ioc.2 hsd⟩
        have hae_fst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc a_end b_end)).prod volume),
            p.1 ∈ Ioo c₀ d₀ := Measure.quasiMeasurePreserving_fst.ae hae_fst_uIoc
        have hae_snd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (uIoc a_end b_end)).prod volume),
            p.2 ∈ puncturedReal :=
          Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero.mono fun _ hy ↦
            mem_puncturedReal_iff.mpr hy)
        have hae_eq : (((Ioo c₀ d₀) ×ˢ puncturedReal).indicator (Function.uncurry g))
            =ᵐ[(volume.restrict (uIoc a_end b_end)).prod volume] Function.uncurry g := by
          filter_upwards [hae_fst, hae_snd] with p hp1 hp2
          exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨hp1, hp2⟩) _
        have hg_aesm : AEStronglyMeasurable (Function.uncurry g)
            ((volume.restrict (uIoc a_end b_end)).prod volume) :=
          hmeas_ind.aestronglyMeasurable.congr hae_eq
        have huIoc_lt : volume (uIoc a_end b_end) < ⊤ := by
          rcases le_total a_end b_end with h | h
          · rw [uIoc_of_le h]; exact measure_Ioc_lt_top
          · rw [uIoc_of_ge h]; exact measure_Ioc_lt_top
        have hprod_dom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * dom p.2)
            ((volume.restrict (uIoc a_end b_end)).prod volume) :=
          (integrableOn_const (hs := huIoc_lt.ne)).mul_prod hdom_int
        have hg_prod : Integrable (Function.uncurry g)
            ((volume.restrict (uIoc a_end b_end)).prod volume) := by
          refine hprod_dom.mono' hg_aesm ?_
          filter_upwards [hae_fst, hae_snd] with p hp1 hp2
          simpa [Function.uncurry, g] using hdom_bd (γ p.1) (hγ_rect p.1 (hI_sub hp1))
            p.2 (mem_puncturedReal_iff.mp hp2)
        have hswap := intervalIntegral_integral_swap hg_prod
        have hcongr_in : ∀ y : ℝ, (∫ s in a_end..b_end, g s y) =
            Gext t x (rotRayC α y) * ∫ s in a_end..b_end, φ (γ s) (rotRayC α y) := fun y ↦ by
          dsimp [g, rotIntegrand]; exact intervalIntegral.integral_const_mul _ _
        simp_rw [hcongr_in] at hswap
        refine ⟨hswap, ?_⟩
        have hint_uIoc : Integrable (fun y : ℝ ↦ ∫ s in uIoc a_end b_end, g s y) volume :=
          hg_prod.integral_prod_right
        have heq_sign : ∀ y : ℝ, (∫ s in a_end..b_end, g s y) =
            (if a_end ≤ b_end then (1 : ℝ) else (-1 : ℝ)) • ∫ s in uIoc a_end b_end, g s y :=
          fun y ↦ by
            split_ifs with h
            · rw [one_smul, intervalIntegral.integral_of_le h, uIoc_of_le h]
            · push Not at h
              rw [intervalIntegral.integral_of_ge h.le, uIoc_of_ge h.le, neg_one_smul]
        refine (hint_uIoc.smul (if a_end ≤ b_end then (1 : ℝ) else (-1 : ℝ))).congr ?_
        filter_upwards with y
        dsimp only [Pi.smul_apply]
        rw [← hcongr_in y, heq_sign y]
    have hm1 : ∀ u ∈ uIcc z.re w.re,
        (u : ℂ) + (z.im : ℂ) * Complex.I ∈ Complex.Rectangle z w := fun u hu ↦
      Complex.mem_reProdIm.mpr ⟨by simp [hu], by simp⟩
    have hm2 : ∀ u ∈ uIcc z.re w.re,
        (u : ℂ) + (w.im : ℂ) * Complex.I ∈ Complex.Rectangle z w := fun u hu ↦
      Complex.mem_reProdIm.mpr ⟨by simp [hu], by simp⟩
    have hm3 : ∀ v ∈ uIcc z.im w.im,
        (w.re : ℂ) + (v : ℂ) * Complex.I ∈ Complex.Rectangle z w := fun v hv ↦
      Complex.mem_reProdIm.mpr ⟨by simp, by simp [hv]⟩
    have hm4 : ∀ v ∈ uIcc z.im w.im,
        (z.re : ℂ) + (v : ℂ) * Complex.I ∈ Complex.Rectangle z w := fun v hv ↦
      Complex.mem_reProdIm.mpr ⟨by simp, by simp [hv]⟩
    obtain ⟨hs1, hi1⟩ := hseg (fun u : ℝ ↦ (u : ℂ) + (z.im : ℂ) * Complex.I) z.re w.re
      (by fun_prop) hm1
    obtain ⟨hs2, hi2⟩ := hseg (fun u : ℝ ↦ (u : ℂ) + (w.im : ℂ) * Complex.I) z.re w.re
      (by fun_prop) hm2
    obtain ⟨hs3, hi3⟩ := hseg (fun v : ℝ ↦ (w.re : ℂ) + (v : ℂ) * Complex.I) z.im w.im
      (by fun_prop) hm3
    obtain ⟨hs4, hi4⟩ := hseg (fun v : ℝ ↦ (z.re : ℂ) + (v : ℂ) * Complex.I) z.im w.im
      (by fun_prop) hm4
    have hwedge_eq :
        Complex.wedgeIntegral z w (fun κ ↦ waveFunction G (φ κ) t x) +
          Complex.wedgeIntegral w z (fun κ ↦ waveFunction G (φ κ) t x) =
        Complex.exp ((α : ℂ) * Complex.I) * (
          ((∫ u in z.re..w.re, ∫ y : ℝ, rotIntegrand ((u : ℂ) + (z.im : ℂ) * Complex.I) y) -
           (∫ u in z.re..w.re, ∫ y : ℝ, rotIntegrand ((u : ℂ) + (w.im : ℂ) * Complex.I) y)) +
          Complex.I *
           ((∫ v in z.im..w.im, ∫ y : ℝ, rotIntegrand ((w.re : ℂ) + (v : ℂ) * Complex.I) y) -
            (∫ v in z.im..w.im, ∫ y : ℝ, rotIntegrand ((z.re : ℂ) + (v : ℂ) * Complex.I) y))) := by
      rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
      have hc1 : (∫ u in z.re..w.re, waveFunction G (φ ((u : ℂ) + (z.im : ℂ) * Complex.I)) t x) =
          Complex.exp ((α : ℂ) * Complex.I) *
            ∫ u in z.re..w.re, ∫ y : ℝ, rotIntegrand ((u : ℂ) + (z.im : ℂ) * Complex.I) y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u hu ↦ hrot_eq _ (hrect (hm1 u hu))
      have hc2 : (∫ u in z.re..w.re, waveFunction G (φ ((u : ℂ) + (w.im : ℂ) * Complex.I)) t x) =
          Complex.exp ((α : ℂ) * Complex.I) *
            ∫ u in z.re..w.re, ∫ y : ℝ, rotIntegrand ((u : ℂ) + (w.im : ℂ) * Complex.I) y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u hu ↦ hrot_eq _ (hrect (hm2 u hu))
      have hc3 : (∫ v in z.im..w.im, waveFunction G (φ ((w.re : ℂ) + (v : ℂ) * Complex.I)) t x) =
          Complex.exp ((α : ℂ) * Complex.I) *
            ∫ v in z.im..w.im, ∫ y : ℝ, rotIntegrand ((w.re : ℂ) + (v : ℂ) * Complex.I) y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v hv ↦ hrot_eq _ (hrect (hm3 v hv))
      have hc4 : (∫ v in z.im..w.im, waveFunction G (φ ((z.re : ℂ) + (v : ℂ) * Complex.I)) t x) =
          Complex.exp ((α : ℂ) * Complex.I) *
            ∫ v in z.im..w.im, ∫ y : ℝ, rotIntegrand ((z.re : ℂ) + (v : ℂ) * Complex.I) y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v hv ↦ hrot_eq _ (hrect (hm4 v hv))
      simp only [smul_eq_mul] at hs1 hs2 hs3 hs4 ⊢
      rw [hc1, hc2, hc3, hc4]; ring
    have hint12 : Integrable (fun y : ℝ ↦
        Gext t x (rotRayC α y) *
          (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * Complex.I) (rotRayC α y)) -
        Gext t x (rotRayC α y) *
          (∫ u in z.re..w.re, φ ((u : ℂ) + (w.im : ℂ) * Complex.I) (rotRayC α y))) volume :=
      hi1.sub hi2
    have hint34 : Integrable (fun y : ℝ ↦
        Complex.I *
          (Gext t x (rotRayC α y) *
            (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)) -
           Gext t x (rotRayC α y) *
            (∫ v in z.im..w.im, φ ((z.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)))) volume :=
      (hi3.sub hi4).const_mul Complex.I
    rw [hwedge_eq, hs1, hs2, hs3, hs4, ← integral_sub hi1 hi2, ← integral_sub hi3 hi4,
      ← integral_const_mul, ← integral_add hint12 hint34]
    have hae_zero : (fun y : ℝ ↦
        (Gext t x (rotRayC α y) *
          (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * Complex.I) (rotRayC α y)) -
         Gext t x (rotRayC α y) *
          (∫ u in z.re..w.re, φ ((u : ℂ) + (w.im : ℂ) * Complex.I) (rotRayC α y))) +
        Complex.I *
         (Gext t x (rotRayC α y) *
          (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)) -
          Gext t x (rotRayC α y) *
          (∫ v in z.im..w.im, φ ((z.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)))) =ᵐ[volume]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [ae_ne_zero] with y hy0
      have hy_cons := (hφ_holo _ (mul_exp_I_mem_doubleSector hα hy0)).isConservativeOn z w hrect
      rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hy_cons
      simp only [smul_eq_mul] at hy_cons
      have hfac :
          (Gext t x (rotRayC α y) *
            (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * Complex.I) (rotRayC α y)) -
           Gext t x (rotRayC α y) *
            (∫ u in z.re..w.re, φ ((u : ℂ) + (w.im : ℂ) * Complex.I) (rotRayC α y))) +
          Complex.I *
           (Gext t x (rotRayC α y) *
            (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)) -
            Gext t x (rotRayC α y) *
            (∫ v in z.im..w.im, φ ((z.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y))) =
          Gext t x (rotRayC α y) * (
            (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * Complex.I) (rotRayC α y)) -
            (∫ u in z.re..w.re, φ ((u : ℂ) + (w.im : ℂ) * Complex.I) (rotRayC α y)) +
            Complex.I *
              (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y)) -
            Complex.I *
              (∫ v in z.im..w.im, φ ((z.re : ℂ) + (v : ℂ) * Complex.I) (rotRayC α y))) := by
        ring
      rw [hfac, hy_cons, mul_zero]
    rw [integral_congr_ae hae_zero, integral_zero, mul_zero]
  exact TauCeti.morera hO hcont hcons

/-- **Theorem 4.5 (`satz_Analyticity`, `main.tex:809-843`)**: under
`SatisfiesGreensAssumptions T V M N G`, if `𝒪 ⊆ ℂ` is open, `q ∈ (0, 2)`, and
`(φ_κ)_{κ ∈ 𝒪}` lies in `𝒜_q(ℂ)` with `|φ_κ(z)| ≤ A(κ) exp(B(κ) |z|^q)` for continuous
`A, B : ℂ → ℝ` on `𝒪` and `κ ↦ φ_κ(z)` holomorphic on `𝒪` for all `z ∈ ℂ`, then
`κ ↦ waveFunction G (φ κ) t x` is holomorphic on `𝒪` for every `t ∈ (0, T)` and `x ≠ 0`. -/
theorem thm_supershift_analyticity {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ}
    {M N : Matrix (Fin 2) (Fin 2) ℂ} {G : ℝ → ℝ → ℝ → ℂ}
    (hass : SatisfiesGreensAssumptions T V M N G)
    {O : Set ℂ} (hO : IsOpen O) {q : ℝ} (hq : q ∈ Ioo 0 2)
    {φ : ℂ → ℂ → ℂ} {A B : ℂ → ℝ}
    (hA_cont : ContinuousOn A O) (hB_cont : ContinuousOn B O)
    (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hφ_mem : ∀ κ ∈ O, φ κ ∈ expGrowthEntireSpace q)
    (hφ_bnd : ∀ κ ∈ O, ∀ z : ℂ, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖ ^ q))
    (hφ_holo : ∀ z : ℂ, DifferentiableOn ℂ (fun κ ↦ φ κ z) O)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableOn ℂ (fun κ ↦ waveFunction G (φ κ) t x) O := by
  rcases (satisfiesGreensAssumptions_def _ _ _ _ _).mp hass with ⟨α, hα, Gext, a, hcore, _⟩
  exact thm_supershift_analyticity_of_core hα hcore hO hq hA_cont hB_cont hA_nn hB_nn hφ_mem
    hφ_bnd (fun z _ ↦ hφ_holo z) ht hx

/-! ### Non-vacuity and joint-hypothesis witnesses on centrifugal potentials -/

private lemma planeWave_mem_expGrowthEntireSpace (κ : ℂ) :
    (fun z : ℂ ↦ Complex.exp (Complex.I * κ * z)) ∈ expGrowthEntireSpace 1 := by
  refine (mem_expGrowthEntireSpace_iff).mpr ((isExpGrowthEntire_def _ _).mpr
    ⟨by fun_prop, 1, zero_le_one, ‖κ‖, norm_nonneg κ, fun z ↦ ?_⟩)
  rw [one_mul, Real.rpow_one, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (Complex.I * κ * z).re ≤ ‖Complex.I * κ * z‖ := Complex.re_le_norm _
    _ = ‖κ‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]

private lemma aharonovBerry_Icc_ssubset_real :
    {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1} ⊂ {z : ℂ | z.im = 0} := by
  refine ⟨fun z hz ↦ hz.1, fun h ↦ ?_⟩
  have h2 := (h (by simp : (2 : ℂ) ∈ {z : ℂ | z.im = 0})).2
  norm_num at h2

private lemma aharonovBerry_supershiftCombo_tendsto (k : ℝ) :
    TendstoInExpGrowthEntire 1
      (supershiftCombo (fun κ z ↦ Complex.exp (Complex.I * κ * z))
        (aharonovBerryCoeff k) (fun n j ↦ (aharonovBerryFreq n j : ℂ)))
      (fun z ↦ Complex.exp (Complex.I * (k : ℂ) * z)) := by
  have heq : supershiftCombo (fun κ z ↦ Complex.exp (Complex.I * κ * z))
      (aharonovBerryCoeff k) (fun n j ↦ (aharonovBerryFreq n j : ℂ)) =
      aharonovBerrySeq k := by
    ext n z; rw [supershiftCombo_apply, aharonovBerrySeq_eq_sum]
  rw [heq]; exact tendsto_aharonovBerrySeq_in_expGrowthEntire k

private lemma aharonovBerry_freq_mem_band {n l : ℕ} (hl : l ≤ n) :
    (aharonovBerryFreq n l : ℂ) ∈ {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1} :=
  ⟨Complex.ofReal_im _, by simpa using aharonovBerryFreq_mem_Icc hl⟩

/-- Joint-hypothesis non-vacuity witness for Theorems 3.3, 4.3, and Remark 4.4 on the repulsive
centrifugal potential `V(t, x) = 1 / x^2` (`M = 1`, `N = 0`, `G = centrifugalBesselGreen 1`)
with the Aharonov–Berry initial sequence `aharonovBerrySeq 2` (`k = 2 ∉ [-1, 1]`). -/
theorem witness_cauchy_centrifugalBessel :
    IsSchrodingerSolution ⊤ (fun _ x ↦ (1 : ℂ) / (x : ℂ) ^ 2) 1 0
      (fun x : ℝ ↦ Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)))
      (waveFunction (centrifugalBesselGreen 1) (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z))) ∧
    ∀ t ∈ timeInterval ⊤, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
      TendstoUniformlyOn
        (supershiftCombo
          (fun κ' x ↦ waveFunction (centrifugalBesselGreen 1)
            (fun z ↦ Complex.exp (Complex.I * κ' * z)) t x)
          (aharonovBerryCoeff 2) (fun n j ↦ (aharonovBerryFreq n j : ℂ)))
        (waveFunction (centrifugalBesselGreen 1)
          (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z)) t)
        atTop K := by
  have hass := prop_centrifugal_bessel_greensAssumptions (by norm_num : (0 : ℝ) < 1)
  have hq : (1 : ℝ) ∈ Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have hcauchy := (thm_greensFunction_cauchy hass hq).1
    (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z)) (planeWave_mem_expGrowthEntireSpace 2)
  have hsup := (thm_supershift_property hass aharonovBerry_Icc_ssubset_real hq
    (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun _ _ hl ↦ aharonovBerry_freq_mem_band hl)
    (aharonovBerry_supershiftCombo_tendsto 2)).2
  exact ⟨by simpa using hcauchy.2, fun t ht K hK hK_sub ↦ (hsup t ht K hK hK_sub).2⟩

/-- Joint-hypothesis non-vacuity witness for Corollary 3.4 and `cor_supershift_property_easy` on
the attractive centrifugal potential `V(t, x) = -1 / x^2` (`M = 1`, `N = 0`,
`G = centrifugalHankelGreen (-1)`) with `aharonovBerrySeq 2`. -/
theorem witness_easy_cauchy_centrifugalHankel :
    IsSchrodingerSolution ⊤ (fun _ x ↦ (-1 : ℂ) / (x : ℂ) ^ 2) 1 0
      (fun x : ℝ ↦ Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)))
      (waveFunction (centrifugalHankelGreen (-1)) (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z))) ∧
    ∀ t ∈ timeInterval ⊤, ∀ K : Set ℝ, IsCompact K → K ⊆ puncturedReal →
      TendstoUniformlyOn
        (supershiftCombo
          (fun κ' x ↦ waveFunction (centrifugalHankelGreen (-1))
            (fun z ↦ Complex.exp (Complex.I * κ' * z)) t x)
          (aharonovBerryCoeff 2) (fun n j ↦ (aharonovBerryFreq n j : ℂ)))
        (waveFunction (centrifugalHankelGreen (-1))
          (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z)) t)
        atTop K := by
  have hass := prop_centrifugal_hankel_easyGreensAssumptions (by norm_num : (-1 : ℝ) < 0)
  have hq : (1 : ℝ) ∈ Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have hcauchy := (cor_greensFunction_easy_cauchy hass hq).1
    (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z)) (planeWave_mem_expGrowthEntireSpace 2)
  have hsup := (cor_supershift_property_easy hass aharonovBerry_Icc_ssubset_real hq
    (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun _ _ hl ↦ aharonovBerry_freq_mem_band hl)
    (aharonovBerry_supershiftCombo_tendsto 2)).2
  exact ⟨by simpa using hcauchy.2, fun t ht K hK hK_sub ↦ (hsup t ht K hK hK_sub).2⟩

/-- Joint-hypothesis non-vacuity witness for Remark 4.4 and Theorem 4.5 (`satz_Analyticity`):
for `φ κ z = exp(i κ z)` on `𝒪 = ℂ`, `κ ↦ waveFunction G (φ κ) t x` is entire in `κ` for every
`t > 0` and `x ≠ 0` for both `centrifugalBesselGreen 1` and `centrifugalHankelGreen (-1)`, and
`aharonovBerrySeq 2` evolves into an `AdmitsSupershift` family on `ℝ \ {0}` under
`centrifugalBesselGreen 1`. -/
theorem witness_supershift_and_analyticity_centrifugal :
    (∀ t ∈ timeInterval ⊤,
      AdmitsSupershift {z : ℂ | z.im = 0} {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1}
        (fun κ (x : puncturedReal) ↦
          waveFunction (centrifugalBesselGreen 1)
            (fun z ↦ Complex.exp (Complex.I * κ * z)) t x.1)
        (aharonovBerryCoeff 2) (fun n j ↦ (aharonovBerryFreq n j : ℂ))) ∧
    (∀ t ∈ timeInterval ⊤, ∀ x ≠ 0,
      Differentiable ℂ (fun κ ↦
        waveFunction (centrifugalBesselGreen 1) (fun z ↦ Complex.exp (Complex.I * κ * z)) t x) ∧
      Differentiable ℂ (fun κ ↦
        waveFunction (centrifugalHankelGreen (-1))
          (fun z ↦ Complex.exp (Complex.I * κ * z)) t x)) := by
  have hassB := prop_centrifugal_bessel_greensAssumptions (by norm_num : (0 : ℝ) < 1)
  have hα : Real.pi / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hassH := prop_centrifugal_hankel_easyGreensAssumptionsAt (by norm_num : (-1 : ℝ) < 0)
    hα zero_lt_one
  rcases (satisfiesEasyGreensAssumptionsAt_def _ _ _ _ _ _ _).mp hassH with
    ⟨_, _, GextH, aH, hcoreH_D, _⟩
  have hcoreH_S := hcoreH_D.mono (doubleSector_subset_extendedSector hα.1.le zero_le_one)
  have hq : (1 : ℝ) ∈ Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have hk2 : (2 : ℂ) ∈ {z : ℂ | z.im = 0} \ {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1} :=
    ⟨by simp, fun h ↦ by have h2 := h.2; norm_num at h2⟩
  have hrem := (remark_supershift_time_persistence hassB aharonovBerry_Icc_ssubset_real hq
    (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun _ _ hl ↦ aharonovBerry_freq_mem_band hl)
    hk2 (aharonovBerry_supershiftCombo_tendsto 2)).2.2
  have hbnd : ∀ κ : ℂ, ∀ z : ℂ,
      ‖Complex.exp (Complex.I * κ * z)‖ ≤ (1 : ℝ) * Real.exp (‖κ‖ * ‖z‖ ^ (1 : ℝ)) := by
    intro κ z
    rw [one_mul, Real.rpow_one, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (Complex.I * κ * z).re ≤ ‖Complex.I * κ * z‖ := Complex.re_le_norm _
      _ = ‖κ‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  refine ⟨hrem, fun t ht x hx ↦ ⟨?_, ?_⟩⟩
  · rw [← differentiableOn_univ]
    exact thm_supershift_analyticity hassB isOpen_univ hq continuousOn_const
      continuous_norm.continuousOn (fun _ _ ↦ zero_le_one) (fun κ _ ↦ norm_nonneg κ)
      (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun κ _ ↦ hbnd κ)
      (fun z ↦ by fun_prop) ht hx
  · rw [← differentiableOn_univ]
    exact thm_supershift_analyticity_of_core hα hcoreH_S isOpen_univ hq continuousOn_const
      continuous_norm.continuousOn (fun _ _ ↦ zero_le_one) (fun κ _ ↦ norm_nonneg κ)
      (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun κ _ ↦ hbnd κ)
      (fun z _ ↦ by fun_prop) ht hx

/-- Joint-hypothesis non-vacuity witness for Proposition 5.3 and Theorems 3.3, 4.3, 4.5, and
Remark 4.4 on the point-interaction Green's function (`ϕ = 0`, `α = 0`, `β = 1`, where
`N = i (1 + J) ≠ 0` and `η ≠ 0`) with initial sequence `aharonovBerrySeq 2`. -/
theorem witness_cauchy_pointInteraction :
    IsSchrodingerSolution ⊤ (fun _ _ ↦ 0)
      (1 - unitaryPointMatrix 0 0 1) (Complex.I • (1 + unitaryPointMatrix 0 0 1))
      (fun x : ℝ ↦ Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ)))
      (waveFunction (pointInteractionGreen 0 0 1)
        (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z))) ∧
    (∀ t ∈ timeInterval ⊤,
      AdmitsSupershift {z : ℂ | z.im = 0} {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1}
        (fun κ (x : puncturedReal) ↦
          waveFunction (pointInteractionGreen 0 0 1)
            (fun z ↦ Complex.exp (Complex.I * κ * z)) t x.1)
        (aharonovBerryCoeff 2) (fun n j ↦ (aharonovBerryFreq n j : ℂ))) ∧
    (∀ t ∈ timeInterval ⊤, ∀ x ≠ 0,
      Differentiable ℂ (fun κ ↦
        waveFunction (pointInteractionGreen 0 0 1)
          (fun z ↦ Complex.exp (Complex.I * κ * z)) t x)) := by
  have hass := prop_point_interaction_greensAssumptions (⟨le_rfl, Real.pi_pos⟩ :
    (0 : ℝ) ∈ Ico 0 Real.pi) (by norm_num : ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1)
  have hq : (1 : ℝ) ∈ Ioo 0 2 := ⟨zero_lt_one, one_lt_two⟩
  have hk2 : (2 : ℂ) ∈ {z : ℂ | z.im = 0} \ {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1} :=
    ⟨by simp, fun h ↦ by have h2 := h.2; norm_num at h2⟩
  have hcauchy := (thm_greensFunction_cauchy hass hq).1
    (fun z ↦ Complex.exp (Complex.I * (2 : ℂ) * z)) (planeWave_mem_expGrowthEntireSpace 2)
  have hrem := (remark_supershift_time_persistence hass aharonovBerry_Icc_ssubset_real hq
    (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun _ _ hl ↦ aharonovBerry_freq_mem_band hl)
    hk2 (aharonovBerry_supershiftCombo_tendsto 2)).2.2
  have hbnd : ∀ κ : ℂ, ∀ z : ℂ,
      ‖Complex.exp (Complex.I * κ * z)‖ ≤ (1 : ℝ) * Real.exp (‖κ‖ * ‖z‖ ^ (1 : ℝ)) := by
    intro κ z; rw [one_mul, Real.rpow_one, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq (by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]))
  refine ⟨by simpa using hcauchy.2, hrem, fun t ht x hx ↦ ?_⟩
  rw [← differentiableOn_univ]
  exact thm_supershift_analyticity hass isOpen_univ hq continuousOn_const
    continuous_norm.continuousOn (fun _ _ ↦ zero_le_one) (fun κ _ ↦ norm_nonneg κ)
    (fun κ _ ↦ planeWave_mem_expGrowthEntireSpace κ) (fun κ _ ↦ hbnd κ) (fun z ↦ by fun_prop) ht hx

end Papers.arxiv_2203_10055
