module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05210.OperatorDefs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2205_05210.Lemmas
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sections 3 and 4: Boundedness of $\mathbf{H}_\lambda$ and $\mathbf{H}_\mu$

Formalization of Section 1 line 185, Section 3 (Theorem 1.5, `\label{main-1}`), and Section 4
(power-series asymptotics `\label{est}` and Theorem 1.6, `\label{main-2}`) of Jianjun Jin, Shuan
Tang, and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v5`, *Complex Anal. Oper. Theory* **16**, 103 (2022)), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».one_div_add_add_one_eq_integral`: line 185 integral representation of
  $(k + n + 1)^{-1}$.
* `Papers.«arxiv-2205.05210».isBoundedHilbertTypeOp_of_le`,
  `Papers.«arxiv-2205.05210».not_isBoundedHilbertTypeOp_of_lt`,
  `Papers.«arxiv-2205.05210».le_of_isBoundedHilbertTypeOp`,
  `Papers.«arxiv-2205.05210».isBoundedHilbertTypeOp_iff_le`: Theorem 1.5 (`\label{main-1}`).
* `Papers.«arxiv-2205.05210».summable_nat_add_one_rpow_mul_pow`,
  `Papers.«arxiv-2205.05210».summable_nat_add_one_rpow_mul_pow_succ`,
  `Papers.«arxiv-2205.05210».exists_tsum_nat_add_one_rpow_mul_pow_le`,
  `Papers.«arxiv-2205.05210».exists_tsum_nat_rpow_mul_pow_le`,
  `Papers.«arxiv-2205.05210».exists_le_tsum_nat_rpow_mul_pow`,
  `Papers.«arxiv-2205.05210».exists_asymp_tsum_nat_rpow_mul_pow_sq`: Section 4 power-series
  asymptotic estimates (`\label{est}`).
* `Papers.«arxiv-2205.05210».isBoundedMeasureHilbertOp_of_isCarleson`,
  `Papers.«arxiv-2205.05210».isUnitIntervalCarleson_of_isBoundedMeasureHilbertOp`,
  `Papers.«arxiv-2205.05210».isBoundedMeasureHilbertOp_iff_isCarleson`:
  Theorem 1.6 (`\label{main-2}`).

## Source correspondence

From `main.tex`: Section 1 (L180–199) and Sections 3–4 (L318–396).

## Formalization notes

* Section 3 (`main.tex` L342): the prefactor of the scaled integral is printed as $(n + \alpha)$
  instead of $(n + \theta)$. Moreover, the improper integral $\int_{(1+\theta)/(n+\theta)}^\infty
  (1+t)^{-\lambda} t^{-(\alpha+1+\varepsilon)/2}\,\mathrm{d}t$ in L342–348 diverges when
  $\lambda + (\alpha + 1 + \varepsilon)/2 \le 1$; we replace the lower tail estimate by an
  unconditionally positive bound over $(1, 2] \subseteq ((1+\theta)/(n+1+\theta), \infty)$ using
  integrability deduced from row summability of the bounded operator.
* Section 4 (`main.tex` L372): $\|f_w\|_{\theta, \alpha}^2 = (1 - w^2)\sum_{k=0}^\infty w^{2k} =
  1$ holds exactly via geometric summation rather than only up to constants.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace Asymptotics
open scoped ENNReal NNReal Real

private lemma min_one_add_theta_rpow_le {θ p : ℝ} (hθ : 0 < θ) (m : ℕ) :
    min (1 : ℝ) ((1 + θ) ^ p) * ((m + 1 : ℕ) : ℝ) ^ p ≤ (((m + 1 : ℕ) : ℝ) + θ) ^ p := by
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_pos m
  have hx0 : 0 < x := by linarith
  rcases le_or_gt 0 p with hp | hp
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx0.le p)).trans
      (by simpa only [one_mul] using Real.rpow_le_rpow hx0.le (by linarith) hp)
  · have hmul : ((1 + θ) * x) ^ p ≤ (x + θ) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hp.le
    rw [Real.mul_rpow (by positivity) hx0.le] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx0.le p)).trans hmul

private lemma real_fockMatrix_row_eq {K : ℕ → ℕ → ℝ} {θ α β : ℝ} (f : WeightedFockSpace θ α)
    {c : ℕ → ℝ} (hf : ∀ k, entireTaylorCoeff f k = (c k : ℂ))
    {T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β}
    (hT : ∀ g : WeightedFockSpace θ α, ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
        entireTaylorCoeff g k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
        (entireTaylorCoeff (T g) n)) (n : ℕ) :
    Summable (fun k : ℕ ↦ K n k * c k * Real.sqrt (k.factorial : ℝ)) ∧
      ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff (T f) n‖ ^ 2 * (n.factorial : ℝ) =
        ((n : ℝ) + θ) ^ β * (∑' k : ℕ, K n k * c k * Real.sqrt (k.factorial : ℝ)) ^ 2 := by
  have hcast : ∀ k : ℕ,
      ((((Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k * Real.sqrt (k.factorial : ℝ) : ℝ) :
        ℂ)) = (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
        entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := fun k ↦ by
    rw [hf k]; simp only [Complex.ofReal_mul]
  have hreal_hs : HasSum (fun k : ℕ ↦
      (Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k * Real.sqrt (k.factorial : ℝ))
      (entireTaylorCoeff (T f) n).re :=
    (Complex.reCLM.hasSum (hT f n)).congr_fun fun k ↦ by
      rw [← hcast k, Complex.reCLM_apply, Complex.ofReal_re]
  have h2 : HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k *
      Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      ((∑' k : ℕ, (Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k *
        Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hreal_hs.summable.hasSum
  have hb_eq : entireTaylorCoeff (T f) n =
      ((∑' k : ℕ, (Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k *
        Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := ((hT f n).congr_fun hcast).unique h2
  have hsqrt_n : (Real.sqrt (n.factorial : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  have hK_sum : Summable (fun k : ℕ ↦ K n k * c k * Real.sqrt (k.factorial : ℝ)) :=
    (summable_mul_left_iff hsqrt_n).mp (hreal_hs.summable.congr fun k ↦ show
      (Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k * Real.sqrt (k.factorial : ℝ) =
        (Real.sqrt (n.factorial : ℝ))⁻¹ * (K n k * c k * Real.sqrt (k.factorial : ℝ)) by ring)
  have htsum_eq : ∑' k : ℕ, (Real.sqrt (n.factorial : ℝ))⁻¹ * K n k * c k *
      Real.sqrt (k.factorial : ℝ) =
      (Real.sqrt (n.factorial : ℝ))⁻¹ * ∑' k : ℕ, K n k * c k * Real.sqrt (k.factorial : ℝ) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have hfac_n : ((Real.sqrt (n.factorial : ℝ))⁻¹) ^ 2 * (n.factorial : ℝ) = 1 := by
    have hfn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [inv_pow, Real.sq_sqrt hfn.le, inv_mul_cancel₀ hfn.ne']
  refine ⟨hK_sum, ?_⟩
  rw [hb_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, htsum_eq, mul_pow]
  linear_combination ((n : ℝ) + θ) ^ β *
    (∑' k : ℕ, K n k * c k * Real.sqrt (k.factorial : ℝ)) ^ 2 * hfac_n

/-! ### 1. Line 185 Integral Identity -/

/-- Integral representation `(k + n + 1)⁻¹ = ∫ t in (0 : ℝ)..1, t ^ (k + n)` (`main.tex` L185).
-/
theorem one_div_add_add_one_eq_integral (k n : ℕ) :
    ((k : ℝ) + (n : ℝ) + 1)⁻¹ = ∫ t in (0 : ℝ)..1, t ^ (k + n) := by
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (k + n)), sub_zero, inv_eq_one_div]
  push_cast; rfl

/-! ### 2. Section 3: Theorem 1.5 (`\label{main-1}`) -/

/-- Sufficiency in Theorem 1.5 (`\label{main-1}`): if `1 + (β - α) / 2 ≤ λ`, then
$\mathbf{H}_\lambda : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is
bounded. -/
theorem isBoundedHilbertTypeOp_of_le {lam θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) (hle : 1 + (β - α) / 2 ≤ lam) :
    IsBoundedHilbertTypeOp lam θ α β := by
  let s : ℝ := 1 + (β - α) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hlam : 0 < lam := lt_of_lt_of_le hs hle
  let C₀ : ℝ := (1 + 2 * θ) ^ s
  have hC₀ : 0 < C₀ := by positivity
  rw [isBoundedHilbertTypeOp_iff]
  refine isBoundedWeightedFockMatrixOp_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (C₀ := C₀) fun n k ↦ ?_
  have hker_pos : 0 < hilbertTypeKernel lam n k := by rw [hilbertTypeKernel_apply]; positivity
  rw [abs_of_pos hker_pos, hilbertTypeKernel_apply, checkHilbertKernel_apply, ← one_div,
    ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  change ((k : ℝ) + (n : ℝ) + 2 * θ) ^ s ≤ C₀ * (((k : ℝ) + (n : ℝ)) ^ lam + 1)
  by_cases hkn : k + n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hkn
    have h2θ : (2 * θ) ^ s ≤ C₀ := Real.rpow_le_rpow (by positivity) (by linarith) hs.le
    have h1 : (1 : ℝ) ≤ ((0 : ℕ) + (0 : ℕ) : ℝ) ^ lam + 1 := by simp [Real.zero_rpow hlam.ne']
    simpa only [Nat.cast_zero, zero_add] using h2θ.trans (le_mul_of_one_le_right hC₀.le h1)
  · have hkn1 : (1 : ℝ) ≤ (k : ℝ) + (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hkn)
    have hsum_le : (k : ℝ) + (n : ℝ) + 2 * θ ≤ (1 + 2 * θ) * ((k : ℝ) + (n : ℝ)) := by nlinarith
    have hrpow1 : ((k : ℝ) + (n : ℝ) + 2 * θ) ^ s ≤ C₀ * ((k : ℝ) + (n : ℝ)) ^ s := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hsum_le hs.le
    have hrpow2 : ((k : ℝ) + (n : ℝ)) ^ s ≤ ((k : ℝ) + (n : ℝ)) ^ lam + 1 := by
      linarith [Real.rpow_le_rpow_of_exponent_le hkn1 hle]
    exact hrpow1.trans (mul_le_mul_of_nonneg_left hrpow2 hC₀.le)

/-- Necessity contrapositive in Theorem 1.5 (`\label{main-1}`): for `λ > 0`, `-1 < α`, `θ > 0`,
and `λ < 1 + (β - α) / 2`, $\mathbf{H}_\lambda : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ is not bounded. -/
theorem not_isBoundedHilbertTypeOp_of_lt {lam θ α β : ℝ} (hlam : 0 < lam) (hα₁ : -1 < α)
    (hθ : 0 < θ) (hlt : lam < 1 + (β - α) / 2) :
    ¬ IsBoundedHilbertTypeOp lam θ α β := by
  intro hbdd
  rw [isBoundedHilbertTypeOp_iff, isBoundedWeightedFockMatrixOp_iff] at hbdd
  obtain ⟨T, hT⟩ := hbdd
  let ε : ℝ := ((β - α) + 2 * (1 - lam)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hγ_pos : 0 < ε * θ ^ ε := mul_pos hε (Real.rpow_pos_of_pos hθ ε)
  let γ : ℝ := Real.sqrt (ε * θ ^ ε)
  have hγ : 0 < γ := Real.sqrt_pos.mpr hγ_pos
  let c : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | k + 1 => γ * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2) /
        Real.sqrt (((k + 1).factorial : ℝ))
  let a : ℕ → ℂ := fun k ↦ (c k : ℂ)
  have ha_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α * ‖a k‖ ^ 2 * (k.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have hnat : Summable (fun k : ℕ ↦ (ε * θ ^ ε) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε))) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hnat
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hkt : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + θ := by positivity
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnorm : ‖a (k + 1)‖ ^ 2 =
        (ε * θ ^ ε) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε)) / ((k + 1).factorial : ℝ) := by
      dsimp only [a, c]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
        Real.sq_sqrt hγ_pos.le, Real.sq_sqrt hfac.le, ← Real.rpow_natCast, ← Real.rpow_mul hkt.le,
        show (-(α + 1 + ε) / 2) * ((2 : ℕ) : ℝ) = -(α + 1 + ε) by norm_num]
    have hexp : (((k + 1 : ℕ) : ℝ) + θ) ^ α * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε)) =
        (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + ε)) := by rw [← Real.rpow_add hkt]; congr 1; ring
    have hle : (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + ε)) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_nonpos hk1 (by linarith) (by linarith)
    rw [hnorm, show (((k + 1 : ℕ) : ℝ) + θ) ^ α *
        ((ε * θ ^ ε) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε)) / ((k + 1).factorial : ℝ)) *
        ((k + 1).factorial : ℝ) = (ε * θ ^ ε) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(1 + ε)) by
      rw [← hexp]; field_simp [hfac.ne']]
    exact mul_le_mul_of_nonneg_left hle hγ_pos.le
  let fε : WeightedFockSpace θ α := WeightedFockSpace.ofCoeff hθ a ha_sum
  have hf_coeff : ∀ k, entireTaylorCoeff fε k = (c k : ℂ) :=
    WeightedFockSpace.entireTaylorCoeff_ofCoeff _ _ _
  let S : ℕ → ℝ := fun n ↦ ∑' k : ℕ,
    hilbertTypeKernel lam n (k + 1) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2)
  have hS_info : ∀ n : ℕ,
      Summable (fun k : ℕ ↦ hilbertTypeKernel lam n (k + 1) *
        (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2)) ∧
      ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff (T fε) n‖ ^ 2 * (n.factorial : ℝ) =
        γ ^ 2 * (((n : ℝ) + θ) ^ β * (S n) ^ 2) := by
    intro n
    obtain ⟨hK_sum, hnorm_eq⟩ := real_fockMatrix_row_eq fε hf_coeff hT n
    have hterm_eq : ∀ k : ℕ,
        hilbertTypeKernel lam n (k + 1) * c (k + 1) * Real.sqrt ((k + 1).factorial : ℝ) =
          γ * (hilbertTypeKernel lam n (k + 1) *
            (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2)) := fun k ↦ by
      have hfac : (0 : ℝ) < Real.sqrt ((k + 1).factorial : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
      dsimp only [c]; field_simp [hfac.ne']
    have hS_sum : Summable (fun k : ℕ ↦
        hilbertTypeKernel lam n (k + 1) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2)) :=
      (summable_mul_left_iff hγ.ne').mp (((summable_nat_add_iff 1).mpr hK_sum).congr hterm_eq)
    have htsum_eq : ∑' k : ℕ, hilbertTypeKernel lam n k * c k * Real.sqrt (k.factorial : ℝ) =
        γ * S n := by
      rw [hK_sum.tsum_eq_zero_add]
      have hc0 : hilbertTypeKernel lam n 0 * c 0 * Real.sqrt ((0 : ℕ).factorial : ℝ) = 0 := by
        simp [c]
      rw [hc0, zero_add, tsum_congr hterm_eq, tsum_mul_left]
    refine ⟨hS_sum, ?_⟩
    rw [hnorm_eq, htsum_eq, mul_pow]; ring
  have hS_sq_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + θ) ^ β * (S n) ^ 2) :=
    (summable_mul_left_iff (pow_ne_zero 2 hγ.ne')).mp
      (((T fε).summable_norm_sq hθ).congr fun n ↦ (hS_info n).2)
  let M : ℝ := 1 + (2 * θ) ^ (-lam)
  have hM : 0 < M := by dsimp [M]; positivity
  have hker_lower : ∀ n k : ℕ,
      M⁻¹ * (((k + 1 : ℕ) : ℝ) + (n : ℝ) + 2 * θ) ^ (-lam) ≤
        hilbertTypeKernel lam n (k + 1) := by
    intro n k
    set x : ℝ := ((k + 1 : ℕ) : ℝ) + (n : ℝ)
    have hx : 0 ≤ x := by positivity
    have hxθ : 0 < x + 2 * θ := by positivity
    have h1 : x ^ lam ≤ (x + 2 * θ) ^ lam := Real.rpow_le_rpow hx (by linarith) hlam.le
    have h2θ : (2 * θ) ^ lam ≤ (x + 2 * θ) ^ lam :=
      Real.rpow_le_rpow (by positivity) (by linarith) hlam.le
    have h2 : (1 : ℝ) ≤ (2 * θ) ^ (-lam) * (x + 2 * θ) ^ lam := by
      have hunit : (2 * θ) ^ (-lam) * (2 * θ) ^ lam = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      exact hunit ▸ mul_le_mul_of_nonneg_left h2θ (by positivity)
    have hden : x ^ lam + 1 ≤ M * (x + 2 * θ) ^ lam := by dsimp only [M]; linarith
    rw [hilbertTypeKernel_apply, Real.rpow_neg hxθ.le, ← mul_inv,
      inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  let ψ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-lam) * t ^ (-(α + 1 + ε) / 2)
  have hψ_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ψ t := fun t ht ↦ by
    have ht0 : 0 < t := ht; dsimp only [ψ]; positivity
  let I₀ : ℝ := ∫ t in Ioc (1 : ℝ) 2, ψ t
  have hI₀_pos : 0 < I₀ := by
    have hψ_cont : ContinuousOn ψ (Icc (1 : ℝ) 2) :=
      ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
          Or.inl (by dsimp; linarith [hx.1])).mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (by dsimp; linarith [hx.1]))
    let c₀ : ℝ := 3 ^ (-lam) * 2 ^ (-(α + 1 + ε) / 2)
    have hc₀_pos : 0 < c₀ := by positivity
    have hc₀_le : ∫ _ in Ioc (1 : ℝ) 2, c₀ ≤ I₀ := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hψ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      dsimp only [ψ, c₀]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) (by linarith))
        (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)) (by positivity) (by positivity)
    have hc₀_eval : ∫ _ in Ioc (1 : ℝ) 2, c₀ = c₀ := by simp; norm_num
    linarith
  have hS_lower : ∀ n : ℕ,
      M⁻¹ * I₀ * (((n + 1 : ℕ) : ℝ) + θ) ^ (1 - lam - (α + 1 + ε) / 2) ≤ S (n + 1) := by
    intro n
    let N : ℕ := n + 1
    let cN : ℝ := (N : ℝ) + θ
    have hcN_pos : 0 < cN := by positivity
    let φ : ℝ → ℝ := fun s ↦ (s + cN) ^ (-lam) * s ^ (-(α + 1 + ε) / 2)
    let g : ℝ → ℝ := fun x ↦ φ (x + θ)
    have hφ_anti : AntitoneOn φ (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hx0.trans_le hxy
      dsimp only [φ]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
        (Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)) (by positivity) (by positivity)
    have hg_anti : AntitoneOn g (Ici (1 : ℝ)) := fun x hx y hy hxy ↦
      hφ_anti (mem_Ioi.mpr (by linarith [mem_Ici.mp hx]))
        (mem_Ioi.mpr (by linarith [mem_Ici.mp hy])) (by linarith)
    have hg_nn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ g t := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans zero_lt_one ht; dsimp only [g, φ]; positivity
    have hterm_le : ∀ k : ℕ, g ((k + 1 : ℕ) : ℝ) ≤
        M * (hilbertTypeKernel lam N (k + 1) * (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2)) :=
      fun k ↦ by
        have hpos : 0 ≤ (((k + 1 : ℕ) : ℝ) + θ) ^ (-(α + 1 + ε) / 2) := by positivity
        have hk' := mul_le_mul_of_nonneg_left (hker_lower N k) hM.le
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hk'
        have h1 : (((k + 1 : ℕ) : ℝ) + θ + cN) ^ (-lam) ≤
            M * hilbertTypeKernel lam N (k + 1) := by
          simpa only [cN, show ((k + 1 : ℕ) : ℝ) + θ + ((N : ℝ) + θ) =
            ((k + 1 : ℕ) : ℝ) + (N : ℝ) + 2 * θ by ring] using hk'
        simpa only [g, φ, mul_assoc] using mul_le_mul_of_nonneg_right h1 hpos
    have hg_sum1 : Summable (fun k : ℕ ↦ g ((k + 1 : ℕ) : ℝ)) :=
      Summable.of_nonneg_of_le (fun k ↦ by dsimp [g, φ]; positivity) hterm_le
        ((hS_info N).1.mul_left M)
    have hg_int : IntegrableOn g (Ioi (1 : ℝ)) := by
      simpa only [Nat.cast_one] using
        AntitoneOn.integrableOn_Ioi_of_summable_comp_add (N := 1)
          (by simpa only [Nat.cast_one] using hg_anti) (by simpa [Nat.cast_add] using hg_sum1)
          (by simpa only [Nat.cast_one] using hg_nn)
    have hg_int_le : ∫ x in Ioi (1 : ℝ), g x ≤ ∑' k : ℕ, g ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using AntitoneOn.integral_le_tsum_comp_add 1
        (by simpa only [Nat.cast_one] using hg_anti) ((summable_nat_add_iff 1).mp hg_sum1)
        (by simpa only [Nat.cast_one] using hg_nn)
    have htsum_le : ∑' k : ℕ, g ((k + 1 : ℕ) : ℝ) ≤ M * S N :=
      (hg_sum1.tsum_le_tsum hterm_le ((hS_info N).1.mul_left M)).trans_eq tsum_mul_left
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + θ) volume volume :=
      measurePreserving_add_right volume θ
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ x + θ) :=
      (Homeomorph.addRight θ).measurableEmbedding
    have hpre : (fun x : ℝ ↦ x + θ) ⁻¹' Ioi (1 + θ) = Ioi 1 := by ext x; simp
    have hφ_int : IntegrableOn φ (Ioi (1 + θ)) := by
      refine (hmp.integrableOn_comp_preimage hemb).mp ?_; rw [hpre]; exact hg_int
    have hφ_eq : ∫ s in Ioi (1 + θ), φ s = ∫ x in Ioi (1 : ℝ), g x := by
      rw [← hpre]; exact (hmp.setIntegral_preimage_emb hemb φ (Ioi (1 + θ))).symm
    have hφ_mul : ∀ {t : ℝ}, 0 < t → φ (cN * t) = cN ^ (-lam - (α + 1 + ε) / 2) * ψ t := by
      intro t ht_pos; dsimp only [φ, ψ]
      rw [show cN * t + cN = cN * (1 + t) by ring, Real.mul_rpow hcN_pos.le (by linarith),
        Real.mul_rpow hcN_pos.le ht_pos.le, ← mul_assoc, mul_right_comm _ ((1 + t) ^ (-lam)),
        ← Real.rpow_add hcN_pos,
        show (-lam) + -(α + 1 + ε) / 2 = -lam - (α + 1 + ε) / 2 by ring]
      ring
    have hscale_int : IntegrableOn ψ (Ioi ((1 + θ) / cN)) := by
      have hcomp :=
        (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff φ ((1 + θ) / cN) hcN_pos).mpr
      rw [mul_div_cancel₀ _ hcN_pos.ne'] at hcomp
      have h_eq : IntegrableOn (fun t ↦ cN ^ (-lam - (α + 1 + ε) / 2) * ψ t)
          (Ioi ((1 + θ) / cN)) :=
        (hcomp hφ_int).congr_fun (fun t ht ↦ hφ_mul (lt_trans (by positivity) ht))
          measurableSet_Ioi
      exact IntegrableOn.congr_fun (h_eq.const_mul (cN ^ (-lam - (α + 1 + ε) / 2))⁻¹)
        (fun t _ ↦ inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hcN_pos _).ne' _)
        measurableSet_Ioi
    have hscale : ∫ s in Ioi (1 + θ), φ s =
        cN ^ (1 - lam - (α + 1 + ε) / 2) * ∫ t in Ioi ((1 + θ) / cN), ψ t := by
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi φ ((1 + θ) / cN) hcN_pos
      rw [mul_div_cancel₀ _ hcN_pos.ne'] at hcomp
      have hmul : ∫ s in Ioi (1 + θ), φ s = cN * ∫ t in Ioi ((1 + θ) / cN), φ (cN * t) := by
        rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcN_pos.ne', one_mul]
      have hcongr : ∫ t in Ioi ((1 + θ) / cN), φ (cN * t) =
          ∫ t in Ioi ((1 + θ) / cN), cN ^ (-lam - (α + 1 + ε) / 2) * ψ t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hφ_mul (lt_trans (by positivity) ht)
      rw [hmul, hcongr, integral_const_mul, ← mul_assoc]
      nth_rw 1 [← Real.rpow_one cN]
      rw [← Real.rpow_add hcN_pos,
        show (1 : ℝ) + (-lam - (α + 1 + ε) / 2) = 1 - lam - (α + 1 + ε) / 2 by ring]
    have hmono : I₀ ≤ ∫ t in Ioi ((1 + θ) / cN), ψ t := by
      have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi ((1 + θ) / cN) := fun t ht ↦ by
        have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hle1 : (1 + θ) / cN ≤ 1 := (div_le_one hcN_pos).mpr (by dsimp only [cN]; linarith)
        exact mem_Ioi.mpr (lt_of_le_of_lt hle1 ht.1)
      refine setIntegral_mono_set hscale_int ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hψ_nn t (lt_trans (by positivity) ht)
    calc M⁻¹ * I₀ * cN ^ (1 - lam - (α + 1 + ε) / 2)
        ≤ M⁻¹ * (∫ t in Ioi ((1 + θ) / cN), ψ t) * cN ^ (1 - lam - (α + 1 + ε) / 2) := by gcongr
      _ = M⁻¹ * ∫ x in Ioi (1 : ℝ), g x := by
          rw [mul_assoc, mul_comm (∫ t in Ioi ((1 + θ) / cN), ψ t), ← hscale, hφ_eq]
      _ ≤ M⁻¹ * ∑' k : ℕ, g ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hg_int_le (inv_nonneg.mpr hM.le)
      _ ≤ M⁻¹ * (M * S N) := mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hM.le)
      _ = S N := inv_mul_cancel_left₀ hM.ne' (S N)
  have htail_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 + ε)) := by
    let c₁ : ℝ := (M⁻¹ * I₀) ^ 2 * min (1 : ℝ) ((1 + θ) ^ (-1 + ε))
    have hc₁ : 0 < c₁ := by positivity
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + θ) ^ β * (S (n + 1)) ^ 2) :=
      (summable_nat_add_iff 1).mpr hS_sq_sum
    refine (hshift.mul_left c₁⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hnθ : 0 < ((n + 1 : ℕ) : ℝ) + θ := by positivity
    have hpow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hS_lower n) 2) (Real.rpow_nonneg hnθ.le β)
    have hsq : ((((n + 1 : ℕ) : ℝ) + θ) ^ (1 - lam - (α + 1 + ε) / 2)) ^ 2 =
        (((n + 1 : ℕ) : ℝ) + θ) ^ (2 * (1 - lam) - (α + 1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnθ.le]; congr 1; ring
    have hexp : β + (2 * (1 - lam) - (α + 1 + ε)) = -1 + ε := by dsimp [ε]; ring
    rw [mul_pow, hsq, ← mul_assoc, mul_comm _ ((M⁻¹ * I₀) ^ 2), mul_assoc,
      ← Real.rpow_add hnθ, hexp] at hpow
    have hmin : c₁ * ((n + 1 : ℕ) : ℝ) ^ (-1 + ε) ≤
        (M⁻¹ * I₀) ^ 2 * (((n + 1 : ℕ) : ℝ) + θ) ^ (-1 + ε) := by
      simpa [c₁, mul_assoc] using
        mul_le_mul_of_nonneg_left (min_one_add_theta_rpow_le hθ n) (sq_nonneg (M⁻¹ * I₀))
    exact (le_inv_mul_iff₀ hc₁).mpr (hmin.trans hpow)
  have hlt_neg_one : -1 + ε < -1 :=
    Real.summable_nat_rpow.mp ((summable_nat_add_iff 1).mp htail_sum)
  linarith

/-- Necessity in Theorem 1.5 (`\label{main-1}`): for `λ > 0`, `-1 < α`, `θ > 0`, boundedness of
$\mathbf{H}_\lambda : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$
implies `1 + (β - α) / 2 ≤ λ`. -/
theorem le_of_isBoundedHilbertTypeOp {lam θ α β : ℝ} (hlam : 0 < lam) (hα₁ : -1 < α)
    (hθ : 0 < θ) (hbdd : IsBoundedHilbertTypeOp lam θ α β) : 1 + (β - α) / 2 ≤ lam :=
  by_contra fun hlt ↦ not_isBoundedHilbertTypeOp_of_lt hlam hα₁ hθ (lt_of_not_ge hlt) hbdd

/-- Theorem 1.5 (`\label{main-1}`): for `λ > 0`, `-1 < α, β < 1`, and `θ > 0`,
$\mathbf{H}_\lambda$ is bounded from $\mathcal{F}^2_{\theta, \alpha}$ to
$\mathcal{F}^2_{\theta, \beta}$ if and only if `1 + (β - α) / 2 ≤ λ`. -/
theorem isBoundedHilbertTypeOp_iff_le {lam θ α β : ℝ} (hlam : 0 < lam) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) (hθ : 0 < θ) :
    IsBoundedHilbertTypeOp lam θ α β ↔ 1 + (β - α) / 2 ≤ lam :=
  ⟨le_of_isBoundedHilbertTypeOp hlam hα₁ hθ,
    isBoundedHilbertTypeOp_of_le hθ hα₁ hα₂ hβ₁ hβ₂⟩

/-! ### 3. Section 4 Power-Series Estimate (`\label{est}`) -/

private lemma hasSum_choose_mul_pow (c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (c + (n : ℝ) - 1) n * r ^ n) ((1 - r) ^ (-c)) := by
  have hfp := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c
  have hmem : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, Real.norm_of_nonneg hr0]
    exact hr1
  have hs := hfp.hasSum hmem
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith)] at hs
  refine hs.congr_fun fun n ↦ ?_; simp [smul_eq_mul, mul_comm]

private lemma choose_add_sub_one_eq_gamma_div {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Ring.choose (c + (n : ℝ) - 1) n =
      Real.Gamma (c + (n : ℝ)) / (Real.Gamma c * (n.factorial : ℝ)) := by
  have h1 : Ring.multichoose c n = Ring.choose (c + (n : ℝ) - 1) n := by
    simpa [add_sub_assoc] using Ring.multichoose_eq c n
  have h2 : (n.factorial : ℝ) * Ring.multichoose c n = (ascPochhammer ℝ n).eval c := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have h3 : Real.Gamma (c + (n : ℝ)) / Real.Gamma c = (ascPochhammer ℝ n).eval c :=
    Real.Gamma_add_nat_div_Gamma_eq c fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← h1]
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← div_div, h3, ← h2, mul_div_cancel_left₀ _ hfn]

private lemma choose_add_sub_one_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < Ring.choose (c + (n : ℝ) - 1) n := by
  rw [choose_add_sub_one_eq_gamma_div hc n]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos hc) (Nat.cast_pos.mpr n.factorial_pos))

private lemma exists_two_sided_choose_bounds {c : ℝ} (hc : 0 < c) :
    ∃ m > 0, ∃ M > 0, ∀ n : ℕ,
      m * ((n + 1 : ℕ) : ℝ) ^ (c - 1) ≤ Ring.choose (c + (n : ℝ) - 1) n ∧
      Ring.choose (c + (n : ℝ) - 1) n ≤ M * ((n + 1 : ℕ) : ℝ) ^ (c - 1) := by
  let q : ℕ → ℝ := fun n ↦ Ring.choose (c + (n : ℝ) - 1) n / ((n + 1 : ℕ) : ℝ) ^ (c - 1)
  have hq_pos : ∀ n : ℕ, 0 < q n := fun n ↦
    div_pos (choose_add_sub_one_pos hc n) (Real.rpow_pos_of_pos (by positivity) _)
  have hΓ_lim : Tendsto (fun n : ℕ ↦
      Real.Gamma ((n : ℝ) + 1 + (c - 1)) / ((n : ℝ) ^ (c - 1) * (n.factorial : ℝ))) atTop
      (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hfn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    positivity
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hn1]; ring
  have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (c - 1)) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using hratio.rpow_const (Or.inl one_ne_zero)
  have hq_lim : Tendsto q atTop (𝓝 (Real.Gamma c)⁻¹) := by
    have hprod := (hΓ_lim.mul hrpow).mul_const (Real.Gamma c)⁻¹
    rw [one_mul, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow_n : 0 < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn0 _
    have hpow_n1 : 0 < ((n + 1 : ℕ) : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos (by positivity) _
    have hfn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    have hΓc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
    dsimp only [q]
    rw [choose_add_sub_one_eq_gamma_div hc n, Real.div_rpow hn0.le (by positivity),
      show c + (n : ℝ) = (n : ℝ) + 1 + (c - 1) by ring]
    field_simp [hpow_n.ne', hpow_n1.ne', hfn.ne', hΓc]
  let L : ℝ := (Real.Gamma c)⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (Real.Gamma_pos_of_pos hc)
  obtain ⟨N₀, hN₀⟩ :=
    ((hq_lim.eventually (lt_mem_nhds (show L / 2 < L by dsimp [L]; linarith))).and
      (hq_lim.eventually
        (gt_mem_nhds (show L < 3 * L / 2 by dsimp [L]; linarith)))).exists_forall_of_atTop
  let s : Finset ℕ := Finset.range (N₀ + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
  let m : ℝ := min (L / 2) (s.inf' hs q)
  let M : ℝ := max (3 * L / 2) (s.sup' hs q)
  refine ⟨m, lt_min (by linarith) ((Finset.lt_inf'_iff hs).mpr fun n _ ↦ hq_pos n),
    M, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun n ↦ ?_⟩
  have hqm : m ≤ q n ∧ q n ≤ M := by
    by_cases hn : N₀ ≤ n
    · exact ⟨(min_le_left _ _).trans (hN₀ n hn).1.le, (hN₀ n hn).2.le.trans (le_max_left _ _)⟩
    · have hmem : n ∈ s := Finset.mem_range.mpr (by omega)
      exact ⟨(min_le_right _ _).trans (Finset.inf'_le q hmem),
        (Finset.le_sup' q hmem).trans (le_max_right _ _)⟩
  have hpow_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨(le_div_iff₀ hpow_pos).mp hqm.1, (div_le_iff₀ hpow_pos).mp hqm.2⟩

/-- Summability of `n ↦ ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n` for `0 ≤ r < 1` and any `c : ℝ`. -/
theorem summable_nat_add_one_rpow_mul_pow {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n) := by
  by_cases hc : 0 < c
  · obtain ⟨m, hm, _, _, hbd⟩ := exists_two_sided_choose_bounds hc
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hasSum_choose_mul_pow c hr0 hr1).summable.mul_left m⁻¹)
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (c - 1) ≤ m⁻¹ * Ring.choose (c + (n : ℝ) - 1) n :=
      (le_inv_mul_iff₀ hm).mpr (hbd n).1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n) |>.trans_eq (by ring)
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (c - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n) (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)

/-- Summability of `n ↦ ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1)` for `0 ≤ r < 1` and any
`c : ℝ`. -/
theorem summable_nat_add_one_rpow_mul_pow_succ {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1)) :=
  ((summable_nat_add_one_rpow_mul_pow hr0 hr1).mul_left r).congr fun n ↦ by rw [pow_succ']; ring

/-- Shifted Section 4 power-series upper bound (`\label{est}`): for `c > 0`,
`∑' n, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n ≤ C * (1 - r) ^ (-c)` for `r ∈ [0, 1)`. -/
theorem exists_tsum_nat_add_one_rpow_mul_pow_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n) ≤ C * (1 - r) ^ (-c) := by
  obtain ⟨m, hm, _, _, hbd⟩ := exists_two_sided_choose_bounds hc
  refine ⟨m⁻¹, inv_pos.mpr hm, fun r hr ↦ ?_⟩
  have hsum := hasSum_choose_mul_pow c hr.1 hr.2
  calc ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n
      ≤ ∑' n : ℕ, m⁻¹ * (Ring.choose (c + (n : ℝ) - 1) n * r ^ n) := by
        refine (summable_nat_add_one_rpow_mul_pow hr.1 hr.2).tsum_le_tsum (fun n ↦ ?_)
          (hsum.summable.mul_left m⁻¹)
        have h1 : ((n + 1 : ℕ) : ℝ) ^ (c - 1) ≤ m⁻¹ * Ring.choose (c + (n : ℝ) - 1) n :=
          (le_inv_mul_iff₀ hm).mpr (hbd n).1
        exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.1 n)).trans_eq (by ring)
    _ = m⁻¹ * (1 - r) ^ (-c) := by rw [tsum_mul_left, hsum.tsum_eq]

/-- Section 4 power-series upper bound (`\label{est}`): for `c > 0`,
`∑' n, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1) ≤ C * (1 - r) ^ (-c)` for `r ∈ [0, 1)`. -/
theorem exists_tsum_nat_rpow_mul_pow_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1)) ≤ C * (1 - r) ^ (-c) := by
  obtain ⟨C, hC, hbd⟩ := exists_tsum_nat_add_one_rpow_mul_pow_le hc
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hle : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ n :=
    (summable_nat_add_one_rpow_mul_pow_succ hr.1 hr.2).tsum_le_tsum (fun n ↦ by
      have hpow : r ^ (n + 1) ≤ r ^ n := by
        rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hr.1 n) hr.2.le
      exact mul_le_mul_of_nonneg_left hpow (by positivity))
      (summable_nat_add_one_rpow_mul_pow hr.1 hr.2)
  exact hle.trans (hbd r hr)

/-- Section 4 power-series lower bound (`\label{est}`): for `c > 0` and `r₀ > 0`,
`C * (1 - r) ^ (-c) ≤ ∑' n, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1)` for `r ∈ [r₀, 1)`. -/
theorem exists_le_tsum_nat_rpow_mul_pow {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) :
    ∃ C > 0, ∀ r ∈ Set.Ico r₀ 1,
      C * (1 - r) ^ (-c) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1) := by
  obtain ⟨_, _, M, hM, hbd⟩ := exists_two_sided_choose_bounds hc
  refine ⟨r₀ * M⁻¹, mul_pos hr₀ (inv_pos.mpr hM), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr.1
  have hsum := hasSum_choose_mul_pow c hr_pos.le hr.2
  have h1 : (r₀ * M⁻¹) * (1 - r) ^ (-c) ≤
      (r * M⁻¹) * ∑' n : ℕ, Ring.choose (c + (n : ℝ) - 1) n * r ^ n := by
    rw [hsum.tsum_eq]
    have hpow_nn : 0 ≤ (1 - r) ^ (-c) := Real.rpow_nonneg (by linarith [hr.2]) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.1 (inv_nonneg.mpr hM.le))
      hpow_nn
  have h2 : (r * M⁻¹) * ∑' n : ℕ, Ring.choose (c + (n : ℝ) - 1) n * r ^ n ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * r ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine (hsum.summable.mul_left (r * M⁻¹)).tsum_le_tsum (fun n ↦ ?_)
      (summable_nat_add_one_rpow_mul_pow_succ hr_pos.le hr.2)
    have hcoeff : M⁻¹ * Ring.choose (c + (n : ℝ) - 1) n ≤ ((n + 1 : ℕ) : ℝ) ^ (c - 1) :=
      (inv_mul_le_iff₀ hM).mpr (hbd n).2
    rw [show (r * M⁻¹) * (Ring.choose (c + (n : ℝ) - 1) n * r ^ n) =
      (M⁻¹ * Ring.choose (c + (n : ℝ) - 1) n) * r ^ (n + 1) by rw [pow_succ']; ring]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr_pos.le _)
  exact h1.trans h2

/-- Section 4 two-sided power-series asymptotic (`\label{est}`): for `c > 0` and
`w ∈ [1 / 2, 1)`, `∑' n, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * w ^ (2 * (n + 1)) ≍ (1 - w ^ 2) ^ (-c)`. -/
theorem exists_asymp_tsum_nat_rpow_mul_pow_sq {c : ℝ} (hc : 0 < c) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ w ∈ Set.Ico (1 / 2 : ℝ) 1,
      C₁ * (1 - w ^ 2) ^ (-c) ≤
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * w ^ (2 * (n + 1))) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (c - 1) * w ^ (2 * (n + 1))) ≤
        C₂ * (1 - w ^ 2) ^ (-c) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_le_tsum_nat_rpow_mul_pow hc (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₂, hC₂, hhi⟩ := exists_tsum_nat_rpow_mul_pow_le hc
  refine ⟨C₁, hC₁, C₂, hC₂, fun w hw ↦ ?_⟩
  have hw2_lo : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith [hw.1]
  have hw2_hi : w ^ 2 < 1 := by nlinarith [hw.1, hw.2]
  rw [tsum_congr fun n ↦ by rw [pow_mul]]
  exact ⟨hlo (w ^ 2) ⟨hw2_lo, hw2_hi⟩, hhi (w ^ 2) ⟨by positivity, hw2_hi⟩⟩

/-! ### 4. Section 4: Theorem 1.6 (`\label{main-2}`) -/

/-- Sufficiency in Theorem 1.6 (`\label{main-2}`): if `μ` is a `(1 + (β - α) / 2)`-Carleson
measure on `[0, 1)`, then $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ is bounded. -/
theorem isBoundedMeasureHilbertOp_of_isCarleson {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) :
    IsBoundedMeasureHilbertOp μ θ α β := by
  have hs : 0 < 1 + (β - α) / 2 := by linarith
  obtain ⟨C₀, _, hC₀⟩ := exists_carlesonMoment_le hs hθ hμ
  rw [isBoundedMeasureHilbertOp_iff]
  refine isBoundedWeightedFockMatrixOp_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (C₀ := C₀) fun n k ↦ ?_
  rw [measureHilbertKernel_apply, abs_of_nonneg (carlesonMoment_nonneg μ (k + n)),
    checkHilbertKernel_apply, ← Real.rpow_neg (by positivity)]
  simpa only [Nat.cast_add] using hC₀ (k + n)

private lemma unitHalfOpenTail_mul_pow_le_carlesonMoment (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    μ.real (unitHalfOpenTail w) * w ^ m ≤ carlesonMoment μ m := by
  let g : Set.Ico (0 : ℝ) 1 → ℝ := (unitHalfOpenTail w).indicator (fun _ ↦ w ^ m)
  have hg_int : Integrable g μ :=
    (integrableOn_const (by simp : μ (unitHalfOpenTail w) ≠ ⊤)).integrable_indicator
      (measurableSet_unitHalfOpenTail w)
  have hx_int : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ (x : ℝ) ^ m) μ :=
    Integrable.of_bound (continuous_subtype_val.pow m).aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg x.2.1 m)]; exact pow_le_one₀ x.2.1 x.2.2.le
  have hle : ∀ x : Set.Ico (0 : ℝ) 1, g x ≤ (x : ℝ) ^ m := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ unitHalfOpenTail w
    · rw [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ hw (mem_unitHalfOpenTail_iff.mp hx) m
    · rw [Set.indicator_of_notMem hx]; exact pow_nonneg x.2.1 m
  have hconst : ∫ x : Set.Ico (0 : ℝ) 1, g x ∂μ = μ.real (unitHalfOpenTail w) * w ^ m := by
    dsimp only [g]
    rw [integral_indicator_const _ (measurableSet_unitHalfOpenTail w), smul_eq_mul]
  rw [← hconst, carlesonMoment_def]
  exact integral_mono hg_int hx_int hle

/-- Necessity in Theorem 1.6 (`\label{main-2}`): if `μ` is a finite Borel measure on `[0, 1)` and
$\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is bounded
(for `θ > 0`, `α < 1`, `-1 < β`), then `μ` is a `(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`.
-/
theorem isUnitIntervalCarleson_of_isBoundedMeasureHilbertOp {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1)
    (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)} [IsFiniteMeasure μ]
    (hbdd : IsBoundedMeasureHilbertOp μ θ α β) :
    IsUnitIntervalCarleson (1 + (β - α) / 2) μ := by
  let s : ℝ := 1 + (β - α) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hc₁ : 0 < 1 + β := by linarith
  have hc₂ : 0 < 1 - α / 2 := by linarith
  obtain ⟨A₁, hA₁_pos, hA₁⟩ :=
    exists_le_tsum_nat_rpow_mul_pow hc₁ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨A₂, hA₂_pos, hA₂⟩ :=
    exists_le_tsum_nat_rpow_mul_pow hc₂ (by norm_num : (0 : ℝ) < 1 / 4)
  rw [isBoundedMeasureHilbertOp_iff, isBoundedWeightedFockMatrixOp_iff] at hbdd
  obtain ⟨T, hT⟩ := hbdd
  let Cβ : ℝ := min (1 : ℝ) ((1 + θ) ^ β)
  let Cα : ℝ := min (1 : ℝ) ((1 + θ) ^ (-α / 2))
  have hCβ : 0 < Cβ := by dsimp [Cβ]; positivity
  have hCα : 0 < Cα := by dsimp [Cα]; positivity
  let c_const : ℝ := Cβ * Cα ^ 2 * A₂ ^ 2 * A₁
  have hc_const : 0 < c_const := by dsimp [c_const]; positivity
  let C₀ : ℝ := (‖T‖ + 1) / Real.sqrt c_const
  have hC₀ : 0 < C₀ := by positivity
  have htail_half : ∀ w ∈ Set.Ico (1 / 2 : ℝ) 1,
      μ.real (unitHalfOpenTail w) ≤ C₀ * (1 - w ^ 2) ^ s := by
    intro w hw
    have hw0 : 0 ≤ w := by linarith [hw.1]
    have hw2_lo : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith [hw.1]
    have hw2_hi : w ^ 2 < 1 := by nlinarith [hw.1, hw.2]
    have h1w2_pos : 0 < 1 - w ^ 2 := by linarith
    let cw : ℕ → ℝ := fun k ↦
      Real.sqrt (1 - w ^ 2) * ((k : ℝ) + θ) ^ (-α / 2) * w ^ k / Real.sqrt (k.factorial : ℝ)
    let aw : ℕ → ℂ := fun k ↦ (cw k : ℂ)
    have hcw_nn : ∀ k, 0 ≤ cw k := fun k ↦ by dsimp only [cw]; positivity
    have hterm_w : ∀ k : ℕ,
        ((k : ℝ) + θ) ^ α * ‖aw k‖ ^ 2 * (k.factorial : ℝ) = (1 - w ^ 2) * (w ^ 2) ^ k := by
      intro k
      have hkt : 0 < (k : ℝ) + θ := by positivity
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
      have hkt_sq : (((k : ℝ) + θ) ^ (-α / 2)) ^ 2 = ((k : ℝ) + θ) ^ (-α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkt.le]; congr 1; ring
      have hnorm : ‖aw k‖ ^ 2 =
          (1 - w ^ 2) * ((k : ℝ) + θ) ^ (-α) * (w ^ 2) ^ k / (k.factorial : ℝ) := by
        dsimp only [aw, cw]
        rw [Complex.norm_real, Real.norm_of_nonneg (hcw_nn k), div_pow, mul_pow, mul_pow,
          Real.sq_sqrt h1w2_pos.le, Real.sq_sqrt hfac.le, hkt_sq, ← pow_mul, mul_comm k 2,
          pow_mul]
      have hexp : ((k : ℝ) + θ) ^ α * ((k : ℝ) + θ) ^ (-α) = 1 := by
        rw [← Real.rpow_add hkt, add_neg_cancel, Real.rpow_zero]
      rw [hnorm, show ((k : ℝ) + θ) ^ α *
          ((1 - w ^ 2) * ((k : ℝ) + θ) ^ (-α) * (w ^ 2) ^ k / (k.factorial : ℝ)) *
          (k.factorial : ℝ) = (1 - w ^ 2) * (((k : ℝ) + θ) ^ α * ((k : ℝ) + θ) ^ (-α)) *
          (w ^ 2) ^ k * ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) by ring,
        hexp, inv_mul_cancel₀ hfac.ne', mul_one, mul_one]
    have haw_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α * ‖aw k‖ ^ 2 * (k.factorial : ℝ)) :=
      ((summable_geometric_of_lt_one (sq_nonneg w) hw2_hi).mul_left (1 - w ^ 2)).congr fun k ↦
        (hterm_w k).symm
    let fw : WeightedFockSpace θ α := WeightedFockSpace.ofCoeff hθ aw haw_sum
    have hfw_norm : ‖fw‖ = 1 := by
      have hsq : ‖fw‖ ^ 2 = 1 := by
        rw [WeightedFockSpace.norm_ofCoeff_sq]
        simp_rw [hterm_w]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg w) hw2_hi]
        exact mul_inv_cancel₀ h1w2_pos.ne'
      nlinarith [norm_nonneg fw]
    have hfw_coeff : ∀ k, entireTaylorCoeff fw k = (cw k : ℂ) :=
      WeightedFockSpace.entireTaylorCoeff_ofCoeff _ _ _
    let Sw : ℕ → ℝ := fun n ↦
      ∑' k : ℕ, ((k : ℝ) + θ) ^ (-α / 2) * w ^ k * carlesonMoment μ (k + n)
    have hSw_info : ∀ n : ℕ,
        Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ (-α / 2) * w ^ k * carlesonMoment μ (k + n)) ∧
        ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff (T fw) n‖ ^ 2 * (n.factorial : ℝ) =
          (1 - w ^ 2) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2 := by
      intro n
      obtain ⟨hK_sum, hnorm_eq⟩ := real_fockMatrix_row_eq fw hfw_coeff hT n
      have hterm_eq : ∀ k : ℕ,
          measureHilbertKernel μ n k * cw k * Real.sqrt (k.factorial : ℝ) =
            Real.sqrt (1 - w ^ 2) *
              (((k : ℝ) + θ) ^ (-α / 2) * w ^ k * carlesonMoment μ (k + n)) := fun k ↦ by
        have hfac : 0 < Real.sqrt (k.factorial : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)
        dsimp only [cw]; rw [measureHilbertKernel_apply]; field_simp [hfac.ne']
      have hSw_sum : Summable (fun k : ℕ ↦
          ((k : ℝ) + θ) ^ (-α / 2) * w ^ k * carlesonMoment μ (k + n)) :=
        (summable_mul_left_iff (Real.sqrt_pos.mpr h1w2_pos).ne').mp (hK_sum.congr hterm_eq)
      have htsum_eq : ∑' k : ℕ, measureHilbertKernel μ n k * cw k * Real.sqrt (k.factorial : ℝ) =
          Real.sqrt (1 - w ^ 2) * Sw n := by rw [tsum_congr hterm_eq, tsum_mul_left]
      refine ⟨hSw_sum, ?_⟩
      rw [hnorm_eq, htsum_eq, mul_pow, Real.sq_sqrt h1w2_pos.le]; ring
    have hT_bd : (∑' n : ℕ, (1 - w ^ 2) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2) ≤ ‖T‖ ^ 2 := by
      have hsq : ‖T fw‖ ^ 2 ≤ ‖T‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm fw) 2).trans_eq (by rw [hfw_norm, mul_one])
      rw [(T fw).norm_sq_eq_tsum hθ] at hsq
      simpa only [fun n ↦ (hSw_info n).2] using hsq
    have hT_sum : Summable (fun n : ℕ ↦ (1 - w ^ 2) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2) :=
      ((T fw).summable_norm_sq hθ).congr fun n ↦ (hSw_info n).2
    let Kw : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-α / 2) * (w ^ 2) ^ (k + 1)
    let Nw : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)
    have hKw_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-α / 2) * (w ^ 2) ^ (k + 1)) := by
      simpa only [show (1 - α / 2) - 1 = -α / 2 by ring] using
        summable_nat_add_one_rpow_mul_pow_succ (c := 1 - α / 2) (sq_nonneg w) hw2_hi
    have hNw_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)) := by
      simpa only [add_sub_cancel_left] using
        summable_nat_add_one_rpow_mul_pow_succ (c := 1 + β) (sq_nonneg w) hw2_hi
    have hKw_nn : 0 ≤ Kw := tsum_nonneg fun _ ↦ by positivity
    have hNw_nn : 0 ≤ Nw := tsum_nonneg fun _ ↦ by positivity
    have hSw_lower : ∀ n : ℕ,
        Cα * μ.real (unitHalfOpenTail w) * w ^ (n + 1) * Kw ≤ Sw (n + 1) := by
      intro n
      have hdrop : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + θ) ^ (-α / 2) * w ^ (k + 1) *
          carlesonMoment μ ((k + 1) + (n + 1)) ≤ Sw (n + 1) := by
        dsimp only [Sw]
        rw [(hSw_info (n + 1)).1.tsum_eq_zero_add]
        have h0 : 0 ≤ ((0 : ℝ) + θ) ^ (-α / 2) * w ^ 0 * carlesonMoment μ (0 + (n + 1)) :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hw0 0)) (carlesonMoment_nonneg _ _)
        simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using le_add_of_nonneg_left h0
      have htsum : Cα * μ.real (unitHalfOpenTail w) * w ^ (n + 1) * Kw ≤
          ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + θ) ^ (-α / 2) * w ^ (k + 1) *
            carlesonMoment μ ((k + 1) + (n + 1)) := by
        dsimp only [Kw]; rw [← tsum_mul_left]
        refine (hKw_sum.mul_left _).tsum_le_tsum (fun k ↦ ?_)
          ((summable_nat_add_iff 1).mpr (hSw_info (n + 1)).1)
        have hmom := unitHalfOpenTail_mul_pow_le_carlesonMoment μ hw0 ((k + 1) + (n + 1))
        have hCα_le := min_one_add_theta_rpow_le (p := -α / 2) hθ k
        rw [show (Cα * μ.real (unitHalfOpenTail w) * w ^ (n + 1)) *
            (((k + 1 : ℕ) : ℝ) ^ (-α / 2) * (w ^ 2) ^ (k + 1)) =
            (Cα * ((k + 1 : ℕ) : ℝ) ^ (-α / 2)) * w ^ (k + 1) *
              (μ.real (unitHalfOpenTail w) * w ^ ((k + 1) + (n + 1))) by
          rw [pow_add, ← pow_mul, mul_comm 2 (k + 1), pow_mul]; ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCα_le (pow_nonneg hw0 _)) hmom
          (mul_nonneg measureReal_nonneg (pow_nonneg hw0 _)) (by positivity)
      exact htsum.trans hdrop
    have hmain_bd :
        (1 - w ^ 2) * Cβ * Cα ^ 2 * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2 * Nw ≤
          ‖T‖ ^ 2 := by
      have hdrop_n : ∑' n : ℕ, (1 - w ^ 2) * (((n + 1 : ℕ) : ℝ) + θ) ^ β * (Sw (n + 1)) ^ 2 ≤
          ∑' n : ℕ, (1 - w ^ 2) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2 := by
        rw [hT_sum.tsum_eq_zero_add]
        have h0 : 0 ≤ (1 - w ^ 2) * ((0 : ℝ) + θ) ^ β * (Sw 0) ^ 2 := by positivity
        simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using le_add_of_nonneg_left h0
      have htsum_n :
          (1 - w ^ 2) * Cβ * Cα ^ 2 * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2 * Nw ≤
            ∑' n : ℕ, (1 - w ^ 2) * (((n + 1 : ℕ) : ℝ) + θ) ^ β * (Sw (n + 1)) ^ 2 := by
        dsimp only [Nw]; rw [← tsum_mul_left]
        refine (hNw_sum.mul_left _).tsum_le_tsum (fun n ↦ ?_)
          ((summable_nat_add_iff 1).mpr hT_sum)
        have hsq : (Cα * μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1) ≤
            (Sw (n + 1)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) (hSw_lower n) 2
          rwa [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
            show Cα ^ 2 * μ.real (unitHalfOpenTail w) ^ 2 * (w ^ 2) ^ (n + 1) * Kw ^ 2 =
              (Cα * μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1) by ring] at h1
        have hCβ_le := min_one_add_theta_rpow_le (p := β) hθ n
        rw [show ((1 - w ^ 2) * Cβ * Cα ^ 2 * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2) *
            (((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)) =
            (1 - w ^ 2) * (Cβ * ((n + 1 : ℕ) : ℝ) ^ β) *
              ((Cα * μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1)) by ring]
        gcongr
      exact htsum_n.trans (hdrop_n.trans hT_bd)
    have hNw_lo : A₁ * (1 - w ^ 2) ^ (-(1 + β)) ≤ Nw := by
      simpa only [add_sub_cancel_left] using hA₁ (w ^ 2) ⟨hw2_lo, hw2_hi⟩
    have hKw_lo : A₂ * (1 - w ^ 2) ^ (-(1 - α / 2)) ≤ Kw := by
      simpa only [show 1 - α / 2 - 1 = -α / 2 by ring] using hA₂ (w ^ 2) ⟨hw2_lo, hw2_hi⟩
    have hpow_comb : (1 - w ^ 2) * ((1 - w ^ 2) ^ (-(1 - α / 2))) ^ 2 *
        (1 - w ^ 2) ^ (-(1 + β)) = ((1 - w ^ 2) ^ s)⁻¹ ^ 2 := by
      rw [← Real.rpow_neg h1w2_pos.le, ← Real.rpow_natCast ((1 - w ^ 2) ^ (-s)),
        ← Real.rpow_mul h1w2_pos.le, ← Real.rpow_natCast ((1 - w ^ 2) ^ (-(1 - α / 2))),
        ← Real.rpow_mul h1w2_pos.le]
      nth_rw 1 [← Real.rpow_one (1 - w ^ 2)]
      rw [← Real.rpow_add h1w2_pos, ← Real.rpow_add h1w2_pos]; congr 1; dsimp [s]; ring
    have hsq_asymp : c_const * (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 ≤ ‖T‖ ^ 2 := by
      have hKw_sq : A₂ ^ 2 * ((1 - w ^ 2) ^ (-(1 - α / 2))) ^ 2 ≤ Kw ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hKw_lo 2
      have h1 : c_const * (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 =
          (1 - w ^ 2) * Cβ * Cα ^ 2 * (μ.real (unitHalfOpenTail w)) ^ 2 *
            (A₂ ^ 2 * ((1 - w ^ 2) ^ (-(1 - α / 2))) ^ 2) *
            (A₁ * (1 - w ^ 2) ^ (-(1 + β))) := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow, ← hpow_comb]; dsimp only [c_const]; ring
      rw [h1]
      exact (by gcongr : _ ≤ (1 - w ^ 2) * Cβ * Cα ^ 2 * (μ.real (unitHalfOpenTail w)) ^ 2 *
        Kw ^ 2 * Nw).trans hmain_bd
    have hsq_lt : (μ.real (unitHalfOpenTail w)) ^ 2 ≤ (C₀ * (1 - w ^ 2) ^ s) ^ 2 := by
      have h1 : (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 ≤
          ((‖T‖ + 1) / Real.sqrt c_const) ^ 2 := by
        rw [div_pow (‖T‖ + 1), Real.sq_sqrt hc_const.le, le_div_iff₀ hc_const, mul_comm]
        exact hsq_asymp.trans (by nlinarith [norm_nonneg T])
      have hpow_pos : 0 < ((1 - w ^ 2) ^ s) ^ 2 := pow_pos (Real.rpow_pos_of_pos h1w2_pos s) 2
      rw [div_pow, div_le_iff₀ hpow_pos] at h1; simpa only [C₀, mul_pow] using h1
    have hsqrt := Real.sqrt_le_sqrt hsq_lt
    rwa [Real.sqrt_sq measureReal_nonneg,
      Real.sqrt_sq (mul_nonneg hC₀.le (Real.rpow_nonneg h1w2_pos.le s))] at hsqrt
  let C₁ : ℝ := max (C₀ * 2 ^ s) (μ.real Set.univ * 2 ^ s + 1)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine (isUnitIntervalCarleson_iff_measureReal μ).mpr ⟨C₁, hC₁, fun t ht ↦ ?_⟩
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hpow_nn : 0 ≤ (1 - t) ^ s := Real.rpow_nonneg h1t_pos.le s
  by_cases ht_half : 1 / 2 ≤ t
  · have hrpow : (1 - t ^ 2) ^ s ≤ 2 ^ s * (1 - t) ^ s := by
      rw [← Real.mul_rpow zero_le_two h1t_pos.le]
      exact Real.rpow_le_rpow (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.2]) hs.le
    calc μ.real (unitHalfOpenTail t) ≤ C₀ * (1 - t ^ 2) ^ s := htail_half t ⟨ht_half, ht.2⟩
      _ ≤ (C₀ * 2 ^ s) * (1 - t) ^ s := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrpow hC₀.le
      _ ≤ C₁ * (1 - t) ^ s := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
  · have h1t_half : 1 ≤ 2 * (1 - t) := by linarith [not_le.mp ht_half]
    have hrpow : (1 : ℝ) ≤ 2 ^ s * (1 - t) ^ s := by
      rw [← Real.mul_rpow zero_le_two h1t_pos.le]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1t_half hs.le
    have huni : μ.real Set.univ ≤ μ.real Set.univ * (2 ^ s * (1 - t) ^ s) :=
      le_mul_of_one_le_right measureReal_nonneg hrpow
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans
      ((by nlinarith : μ.real Set.univ ≤ (μ.real Set.univ * 2 ^ s + 1) * (1 - t) ^ s).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn))

/-- Theorem 1.6 (`\label{main-2}`): for `-1 < α, β < 1`, `θ > 0`, and a finite positive Borel
measure `μ` on `[0, 1)`, $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ is bounded if and only if `μ` is a `(1 + (β - α) / 2)`-Carleson
measure on `[0, 1)`. -/
theorem isBoundedMeasureHilbertOp_iff_isCarleson {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    IsBoundedMeasureHilbertOp μ θ α β ↔ IsUnitIntervalCarleson (1 + (β - α) / 2) μ :=
  ⟨isUnitIntervalCarleson_of_isBoundedMeasureHilbertOp hθ hα₂ hβ₁,
    isBoundedMeasureHilbertOp_of_isCarleson hθ hα₁ hα₂ hβ₁ hβ₂⟩

end Papers.arxiv_2205_05210
