module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Rohit Kumar,
   "Landau-Bloch type theorem for elliptic and $K$-quasiregular harmonic mappings",
   arXiv:2212.09021 (v2), https://arxiv.org/abs/2212.09021, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128215. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Elliptic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleAverage
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.HarmonicMapping.PartykaSakan

/-!
# Coefficient Estimates for Elliptic, $K$-Quasiregular, and $K$-Quasiconformal Harmonic Mappings

This module formalizes Section 2 coefficient estimates (Theorem 2.1, Corollary 2.4, and
Theorem 2.8) of Vasudevarao Allu and Rohit Kumar, *Landau-Bloch type theorem for elliptic and
$K$-quasiregular harmonic mappings* (`arXiv:2212.09021v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn`: if
  $f = h + \overline{g}$ is $(K, K')$-elliptic harmonic on `Metric.ball (0 : ℂ) 1`
  with $h(z) = \sum_{n=1}^{\infty} a_n z^n$, $g(z) = \sum_{n=1}^{\infty} b_n z^n$, and
  $\lambda_f(z) \le \lambda$ for all $z \in \mathbb{D}$, then
  $|a_n| + |b_n| \le (K\lambda + \sqrt{K'}) / n$ for every $n \ge 1$.
* `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn`:
  $K$-quasiregular harmonic specialization $|a_n| + |b_n| \le K\lambda / n$, together with the
  conformal ($K = 1$) specializations matching Grigoyan's estimate $|a_n| + |b_n| \le \lambda / n$.
* `Papers.arxiv_2212_09021.norm_coeff_le_of_isQuasiconformalHarmonicOn_ball`: for a
  $K$-quasiconformal harmonic self-mapping $f = h + \overline{g}$ of `Metric.ball (0 : ℂ) 1` onto
  `Metric.ball (0 : ℂ) 1` with $h(z) = \sum_{n=1}^{\infty} a_n z^n$ and
  $g(z) = \sum_{n=1}^{\infty} b_n z^n$, both $|a_n|$ and $|b_n|$ are bounded by
  $K^{3K} 2^{5(K - 1/K)/2} / n$ for every $n \ge 1$ (via `PaperLib`
  `Complex.norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball`, proved under
  standard Lean axioms).
* `Papers.arxiv_2212_09021.ellipticHarmonic_coefficient_witness`,
  `Papers.arxiv_2212_09021.quasiconformalHarmonic_coefficient_witness`: joint intended-domain
  witnesses on the unit disk, including a genuine non-holomorphic `(2, 3/4)`-elliptic ($K' > 0$,
  $b_1 \ne 0$) and `3`-quasiregular harmonic mapping, and a genuine non-holomorphic
  `2`-quasiconformal harmonic self-mapping of `Metric.ball (0 : ℂ) 1` ($K = 2 > 1$, $b_1 \ne 0$).

## Source correspondence

Corresponds to `main.tex` (Section 2, `arXiv:2212.09021v2`):

* `\label{Rohi-Vasu-P1-Theorem-001}` (Theorem 2.1):
  `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn`.
* `\label{Rohi-Vasu-P1-Corollary-001}` (Corollary 2.4) & line 459 (`K = 1, K' = 0` remark):
  `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn`,
  `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isEllipticHarmonicOn_one_zero`,
  `Papers.arxiv_2212_09021.norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn_one`.
* `\label{Rohi-Vasu-P1-Theorem-004}` (Theorem 2.8):
  `Papers.arxiv_2212_09021.norm_coeff_le_of_isQuasiconformalHarmonicOn_ball`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09021

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section CauchyCoefficientHelper

private lemma analyticOnNhd_of_series_succ {h : ℂ → ℂ} {a : ℕ → ℂ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) :
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) :=
  (analyticOnNhd_of_forall_mem_ball_hasSum_succ zero_lt_one hh).1

private lemma iteratedDeriv_eq_factorial_mul_of_series_succ {h : ℂ → ℂ} {a : ℕ → ℂ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n h 0 = (n.factorial : ℂ) * a n := by
  let c : ℕ → ℂ := fun m ↦ if m = 0 then 0 else a m
  have hhc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * z ^ m) (h z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    have hshift : (fun m : ℕ ↦ c (m + 1) * z ^ (m + 1)) = fun m : ℕ ↦ a (m + 1) * z ^ (m + 1) :=
      funext fun m ↦ by simp [c]
    have h0 : Finset.sum (Finset.range 1) (fun m : ℕ ↦ c m * z ^ m) = 0 := by simp [c]
    rw [hshift, h0, sub_zero]
    exact hh z hz
  have hfac := iteratedDeriv_eq_factorial_mul_of_hasSum zero_lt_one hhc n
  have hn0 : n ≠ 0 := by omega
  simpa [c, hn0] using hfac

private lemma nat_mul_norm_coeff_le_circleAverage_deriv {h : ℂ → ℂ} {a : ℕ → ℂ}
    (hh : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ‖a n‖ * r ^ (n - 1) ≤ Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r := by
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_of_series_succ hh
  have hd_diff : DifferentiableOn ℂ (deriv h) (closedBall (0 : ℂ) r) :=
    hh_an.deriv.differentiableOn.mono (closedBall_subset_ball hr1)
  have hcauchy := hd_diff.circleIntegral_one_div_sub_center_pow_smul hr0 (n - 1)
  have hn_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hit : iteratedDeriv (n - 1) (deriv h) 0 = (n.factorial : ℂ) * a n := by
    rw [← iteratedDeriv_succ', hn_succ]
    exact iteratedDeriv_eq_factorial_mul_of_series_succ hh hn
  rw [hit] at hcauchy
  let Φ : ℂ → ℂ := fun z ↦ z ^ (-((n - 1 : ℕ) : ℤ)) * deriv h z
  have havg_eq : Real.circleAverage Φ 0 r = (n : ℂ) * a n := by
    rw [Real.circleAverage_eq_circleIntegral hr0.ne']
    have hint_eq :
        (∮ z in C(0, r), (z - 0)⁻¹ • Φ z) =
          ∮ z in C(0, r), (1 / (z - 0) ^ (n - 1 + 1)) • deriv h z := by
      refine circleIntegral.integral_congr hr0.le fun z hz ↦ ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hzn]; exact hr0)
      dsimp only [Φ]
      rw [smul_eq_mul, smul_eq_mul, sub_zero, one_div, zpow_neg, zpow_natCast,
        ← mul_assoc (z⁻¹), mul_comm (z⁻¹) ((z ^ (n - 1))⁻¹), ← mul_inv, pow_succ]
    rw [hint_eq, hcauchy, smul_eq_mul, smul_eq_mul]
    have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hfac_sub : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_n : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
      have hnat : n.factorial = n * (n - 1).factorial := by
        conv_lhs => rw [← hn_succ, Nat.factorial_succ, hn_succ]
      exact_mod_cast hnat
    rw [hfac_n]
    field_simp [h2piI, hfac_sub]
  have hnorm_le : (n : ℝ) * ‖a n‖ ≤ Real.circleAverage (fun z ↦ ‖Φ z‖) 0 r := by
    calc
      (n : ℝ) * ‖a n‖ = ‖(n : ℂ) * a n‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖Real.circleAverage Φ 0 r‖ := by rw [havg_eq]
      _ ≤ Real.circleAverage (fun z ↦ ‖Φ z‖) 0 r := Real.norm_circleAverage_le_circleAverage_norm
  have hr_pow_pos : 0 < r ^ (n - 1) := pow_pos hr0 (n - 1)
  have hsphere_norm :
      Real.circleAverage (fun z ↦ ‖Φ z‖) 0 r =
        (r ^ (n - 1))⁻¹ * Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r := by
    have hcongr : Real.circleAverage (fun z ↦ ‖Φ z‖) 0 r =
        Real.circleAverage (fun z ↦ (r ^ (n - 1))⁻¹ * ‖deriv h z‖) 0 r := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz
      dsimp only [Φ]
      rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, hzn]
    have hsmul :
        Real.circleAverage (fun z ↦ (r ^ (n - 1))⁻¹ * ‖deriv h z‖) 0 r =
          (r ^ (n - 1))⁻¹ * Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r := by
      simpa only [smul_eq_mul] using
        (Real.circleAverage_fun_smul :
          Real.circleAverage (fun z ↦ (r ^ (n - 1))⁻¹ • ‖deriv h z‖) 0 r =
            (r ^ (n - 1))⁻¹ • Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r)
    rw [hcongr, hsmul]
  rw [hsphere_norm] at hnorm_le
  calc
    (n : ℝ) * ‖a n‖ * r ^ (n - 1)
        ≤ ((r ^ (n - 1))⁻¹ * Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r) * r ^ (n - 1) :=
          mul_le_mul_of_nonneg_right hnorm_le hr_pow_pos.le
    _ = Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r := by
          rw [mul_assoc, mul_comm (Real.circleAverage _ 0 r), ← mul_assoc,
            inv_mul_cancel₀ hr_pow_pos.ne', one_mul]

end CauchyCoefficientHelper

section EllipticAndQuasiregularBounds

/-- **Coefficient bound for $(K, K')$-elliptic harmonic mappings**:
if $f = h + \overline{g}$ is $(K, K')$-elliptic harmonic on `Metric.ball (0 : ℂ) 1` with
$h(z) = \sum_{n=1}^{\infty} a_n z^n$, $g(z) = \sum_{n=1}^{\infty} b_n z^n$, and
`minDirectionalStretch f z ≤ lam` on `Metric.ball (0 : ℂ) 1`, then for every $n \ge 1$,
`‖a n‖ + ‖b n‖ ≤ (K * lam + Real.sqrt K') / n`. -/
theorem norm_add_norm_coeff_le_of_isEllipticHarmonicOn
    {K K' lam : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ (K * lam + Real.sqrt K') / n := by
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := analyticOnNhd_of_series_succ hha
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_of_series_succ hgb
  have hstretch_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv h z‖ + ‖deriv g z‖ ≤ K * lam + Real.sqrt K' := by
    intro z hz
    have hfz_eq : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
    have hf_fderiv : fderiv ℝ f z = fderiv ℝ (fun w ↦ h w + conj (g w)) z := hfz_eq.fderiv_eq
    have hΛ_eq : maxDirectionalStretch f z = ‖deriv h z‖ + ‖deriv g z‖ := by
      calc
        maxDirectionalStretch f z = ‖fderiv ℝ f z‖ := by
          rw [norm_fderiv_eq_maxDirectionalStretch]
        _ = ‖fderiv ℝ (fun w ↦ h w + conj (g w)) z‖ := by rw [hf_fderiv]
        _ = maxDirectionalStretch (fun w ↦ h w + conj (g w)) z :=
              norm_fderiv_eq_maxDirectionalStretch _ z
        _ = ‖deriv h z‖ + ‖deriv g z‖ :=
              maxDirectionalStretch_add_conj (hh_an z hz).differentiableAt
                (hg_an z hz).differentiableAt
    have hJ : 0 ≤ complexJacobian f z :=
      (isSensePreservingOn_iff_complexJacobian_pos.mp hf.1 z hz).le
    have hsq : ‖fderiv ℝ f z‖ ^ 2 ≤ K * complexJacobian f z + K' := by
      rw [norm_fderiv_eq_maxDirectionalStretch]
      exact hf.maxDirectionalStretch_sq_le isOpen_ball z hz
    rw [← hΛ_eq]
    exact maxDirectionalStretch_le_mul_minDirectionalStretch_add_sqrt hf.2.2.one_le hJ hsq
      (hlam z hz)
  have hr_bound : ∀ {r : ℝ}, 0 < r → r < 1 →
      (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1) ≤ K * lam + Real.sqrt K' := by
    intro r hr0 hr1
    have ha_r := nat_mul_norm_coeff_le_circleAverage_deriv hha hr0 hr1 hn
    have hb_r := nat_mul_norm_coeff_le_circleAverage_deriv hgb hr0 hr1 hn
    have hh_cont : ContinuousOn (fun z ↦ ‖deriv h z‖) (sphere (0 : ℂ) r) :=
      (continuous_norm.comp_continuousOn hh_an.deriv.continuousOn).mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))
    have hg_cont : ContinuousOn (fun z ↦ ‖deriv g z‖) (sphere (0 : ℂ) r) :=
      (continuous_norm.comp_continuousOn hg_an.deriv.continuousOn).mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))
    have hh_int : CircleIntegrable (fun z ↦ ‖deriv h z‖) 0 r :=
      hh_cont.circleIntegrable hr0.le
    have hg_int : CircleIntegrable (fun z ↦ ‖deriv g z‖) 0 r :=
      hg_cont.circleIntegrable hr0.le
    have hsum_avg :
        Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r +
          Real.circleAverage (fun z ↦ ‖deriv g z‖) 0 r =
          Real.circleAverage (fun z ↦ ‖deriv h z‖ + ‖deriv g z‖) 0 r :=
      (Real.circleAverage_fun_add hh_int hg_int).symm
    have hcircle_le :
        Real.circleAverage (fun z ↦ ‖deriv h z‖ + ‖deriv g z‖) 0 r ≤ K * lam + Real.sqrt K' :=
      Real.circleAverage_mono_on_of_le_circle (hh_int.add hg_int) fun z hz ↦ by
        rw [abs_of_pos hr0] at hz
        exact hstretch_le z ((sphere_subset_closedBall.trans (closedBall_subset_ball hr1)) hz)
    calc
      (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1)
          = (n : ℝ) * ‖a n‖ * r ^ (n - 1) + (n : ℝ) * ‖b n‖ * r ^ (n - 1) := by ring
      _ ≤ Real.circleAverage (fun z ↦ ‖deriv h z‖) 0 r +
            Real.circleAverage (fun z ↦ ‖deriv g z‖) 0 r := add_le_add ha_r hb_r
      _ = Real.circleAverage (fun z ↦ ‖deriv h z‖ + ‖deriv g z‖) 0 r := hsum_avg
      _ ≤ K * lam + Real.sqrt K' := hcircle_le
  have htend_seq : Tendsto
      (fun k : ℕ ↦ (n : ℝ) * (‖a n‖ + ‖b n‖) * (1 - 1 / ((k : ℝ) + 2)) ^ (n - 1))
      atTop (𝓝 ((n : ℝ) * (‖a n‖ + ‖b n‖))) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    simpa only [one_pow, mul_one] using tendsto_const_nhds.mul (hr.pow (n - 1))
  have hmul_le : (n : ℝ) * (‖a n‖ + ‖b n‖) ≤ K * lam + Real.sqrt K' := by
    refine le_of_tendsto htend_seq (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hr0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      linarith
    have hr1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hk_pos]
    exact hr_bound hr0 hr1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (le_div_iff₀ hn_pos).mpr (by rwa [mul_comm])

/-- **Coefficient bound for $K$-quasiregular harmonic mappings**:
if $f = h + \overline{g}$ is $K$-quasiregular harmonic on `Metric.ball (0 : ℂ) 1` with
$h(z) = \sum_{n=1}^{\infty} a_n z^n$, $g(z) = \sum_{n=1}^{\infty} b_n z^n$, and
`minDirectionalStretch f z ≤ lam` on `Metric.ball (0 : ℂ) 1`, then for every $n \ge 1$,
`‖a n‖ + ‖b n‖ ≤ K * lam / n`. -/
theorem norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn
    {K lam : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ K * lam / n := by
  have he := norm_add_norm_coeff_le_of_isEllipticHarmonicOn
    (hf.isEllipticHarmonicOn isOpen_ball) hfg hha hgb hlam hn
  simpa only [Real.sqrt_zero, add_zero] using he

/-- Conformal specialization `K = 1, K' = 0` of `norm_add_norm_coeff_le_of_isEllipticHarmonicOn`:
`‖a n‖ + ‖b n‖ ≤ lam / n` for every `n ≥ 1`. -/
theorem norm_add_norm_coeff_le_of_isEllipticHarmonicOn_one_zero
    {lam : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsEllipticHarmonicOn 1 0 f (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ lam / n := by
  have h1 := norm_add_norm_coeff_le_of_isEllipticHarmonicOn hf hfg hha hgb hlam hn
  simpa only [one_mul, Real.sqrt_zero, add_zero] using h1

/-- Conformal specialization `K = 1` of `norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn`:
`‖a n‖ + ‖b n‖ ≤ lam / n` for every `n ≥ 1`. -/
theorem norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn_one
    {lam : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsQuasiregularHarmonicOn 1 f (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ lam)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ + ‖b n‖ ≤ lam / n := by
  have h1 := norm_add_norm_coeff_le_of_isQuasiregularHarmonicOn hf hfg hha hgb hlam hn
  simpa only [one_mul] using h1

end EllipticAndQuasiregularBounds

section QuasiconformalSelfMapBound

/-- **Coefficient bound for $K$-quasiconformal harmonic self-mappings of the unit disk**:
if $f = h + \overline{g}$ is a $K$-quasiconformal harmonic homeomorphism of
`Metric.ball (0 : ℂ) 1` onto `Metric.ball (0 : ℂ) 1` with $h(z) = \sum_{n=1}^{\infty} a_n z^n$
and $g(z) = \sum_{n=1}^{\infty} b_n z^n$, then for every $n \ge 1$,
`‖a n‖ ≤ K ^ (3 * K) * 2 ^ (5 * (K - 1 / K) / 2) / n` and
`‖b n‖ ≤ K ^ (3 * K) * 2 ^ (5 * (K - 1 / K) / 2) / n`.

Proved under standard Lean axioms via
`Complex.norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball`. -/
theorem norm_coeff_le_of_isQuasiconformalHarmonicOn_ball
    {K : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - 1 / K) / 2) / n ∧
      ‖b n‖ ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - 1 / K) / 2) / n := by
  have hps := norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball hf hfg hha hgb hn
  simpa only [partykaSakanUpperBound_def, one_div] using hps

end QuasiconformalSelfMapBound

section IntendedDomainWitnesses

private lemma hasSum_single_coeff_succ (c : ℂ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (if n + 1 = 1 then c else 0) * z ^ (n + 1)) (c * z) := by
  have hsingle : (fun n : ℕ ↦ (if n + 1 = 1 then c else 0) * z ^ (n + 1)) =
      fun n : ℕ ↦ if n = 0 then c * z else 0 := by
    ext n
    cases n <;> simp
  rw [hsingle]
  exact hasSum_ite_eq 0 (c * z)

/-- Joint intended-domain witness: the non-holomorphic affine
harmonic mapping `z ↦ z + (1 / 2) * conj z` has nonzero co-analytic term (`b 1 = 1 / 2 ≠ 0`),
is both `(2, 3 / 4)`-elliptic harmonic (`K' > 0`) and `3`-quasiregular harmonic on
`Metric.ball (0 : ℂ) 1`, and satisfies `minDirectionalStretch f z ≤ 1 / 2` everywhere on
`Metric.ball (0 : ℂ) 1`. -/
theorem ellipticHarmonic_coefficient_witness :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * conj z
    let h : ℂ → ℂ := fun z ↦ z
    let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z
    let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    let b : ℕ → ℂ := fun n ↦ if n = 1 then 1 / 2 else 0
    b 1 ≠ 0 ∧
      IsEllipticHarmonicOn 2 (3 / 4) f (ball (0 : ℂ) 1) ∧
      IsQuasiregularHarmonicOn 3 f (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ 1 / 2) := by
  intro f h g a b
  have hfg : ∀ z : ℂ, f z = h z + conj (g z) := fun z ↦ by
    simp only [f, h, g, map_mul, map_div₀, map_one, map_ofNat]
  have hh_an : AnalyticOnNhd ℂ h univ := fun _ _ ↦ analyticAt_id
  have hg_an : AnalyticOnNhd ℂ g univ := fun _ _ ↦ analyticAt_const.mul analyticAt_id
  have hharm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
    rw [show f = fun z ↦ h z + conj (g z) from funext hfg]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd
      (hh_an.mono (subset_univ _)) (hg_an.mono (subset_univ _))
  have hdh : ∀ z : ℂ, deriv h z = 1 := fun z ↦ by simp [h]
  have hdg : ∀ z : ℂ, deriv g z = 1 / 2 := fun z ↦ by
    have : HasDerivAt g (1 / 2) z := by
      simpa [g] using (hasDerivAt_id' z).const_mul (1 / 2 : ℂ)
    exact this.deriv
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    rw [show f = fun z ↦ h z + conj (g z) from funext hfg,
      isSensePreservingOn_add_conj_iff
        (fun z _ ↦ (hh_an z trivial).differentiableAt)
        (fun z _ ↦ (hg_an z trivial).differentiableAt)]
    intro z _
    rw [hdh z, hdg z]
    norm_num
  have hstretch_max : ∀ z : ℂ, maxDirectionalStretch f z = 3 / 2 := fun z ↦ by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      maxDirectionalStretch_add_conj
        (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt,
      hdh z, hdg z]
    norm_num
  have hstretch_min : ∀ z : ℂ, minDirectionalStretch f z = 1 / 2 := fun z ↦ by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      minDirectionalStretch_add_conj
        (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt,
      hdh z, hdg z]
    norm_num
  have hJ : ∀ z : ℂ, complexJacobian f z = 3 / 4 := fun z ↦ by
    rw [show f = fun w ↦ h w + conj (g w) from funext hfg,
      complexJacobian_add_conj
        (hh_an z trivial).differentiableAt (hg_an z trivial).differentiableAt,
      hdh z, hdg z]
    norm_num
  refine ⟨by norm_num [b], ?_, ?_, fun z _ ↦ hfg z, ?_, ?_, fun z _ ↦ (hstretch_min z).le⟩
  · refine isEllipticHarmonicOn_of_harmonicOnNhd isOpen_ball (by norm_num) (by norm_num)
      hsense hharm fun z _ ↦ ?_
    rw [hstretch_max z, hJ z]
    norm_num
  · refine ⟨by norm_num, hsense, hharm, fun z _ ↦ ?_⟩
    rw [hstretch_max z, hstretch_min z]
    norm_num
  · intro z _
    simpa [h, a] using hasSum_single_coeff_succ 1 z
  · intro z _
    simpa [g, b] using hasSum_single_coeff_succ (1 / 2) z

private noncomputable def qcWitnessH (z : ℂ) : ℂ :=
  (255 / 256 : ℂ) * z - (1 / 16 : ℂ) * z ^ 3

private noncomputable def qcWitnessG (z : ℂ) : ℂ :=
  ((255 / 4096 : ℂ) * z) / (1 - (1 / 16 : ℂ) * z ^ 2)

private noncomputable def qcWitnessF (z : ℂ) : ℂ :=
  qcWitnessH z + conj (qcWitnessG z)

private lemma qcWitness_denom_norm_ge {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (15 / 16 : ℝ) ≤ ‖(1 : ℂ) - (1 / 16 : ℂ) * z ^ 2‖ := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hpow : ‖(1 / 16 : ℂ) * z ^ 2‖ ≤ 1 / 16 := by
    rw [norm_mul, norm_pow]
    have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
    rw [h16]
    nlinarith [norm_nonneg z]
  have hsub := norm_sub_norm_le (1 : ℂ) ((1 / 16 : ℂ) * z ^ 2)
  rw [norm_one] at hsub
  linarith

private lemma qcWitness_denom_ne_zero {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (1 : ℂ) - (1 / 16 : ℂ) * z ^ 2 ≠ 0 := by
  intro h0
  have hge := qcWitness_denom_norm_ge hz
  rw [h0, norm_zero] at hge
  norm_num at hge

private lemma qcWitnessH_analyticOnNhd : AnalyticOnNhd ℂ qcWitnessH (closedBall (0 : ℂ) 1) := by
  intro z _
  exact (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul (analyticAt_id.pow 3))

private lemma qcWitnessG_analyticOnNhd : AnalyticOnNhd ℂ qcWitnessG (closedBall (0 : ℂ) 1) := by
  intro z hz
  exact (analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2)))
    (qcWitness_denom_ne_zero hz)

private lemma qcWitnessH_deriv (z : ℂ) :
    deriv qcWitnessH z = (255 / 256 : ℂ) - (3 / 16 : ℂ) * z ^ 2 := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (255 / 256 : ℂ) * w) (255 / 256 : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (255 / 256 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (1 / 16 : ℂ) * w ^ 3) ((3 / 16 : ℂ) * z ^ 2) z := by
    convert ((hasDerivAt_pow 3 z).const_mul (1 / 16 : ℂ)) using 1
    ring
  exact (h1.sub h2).deriv

private lemma qcWitnessH_deriv2 (z : ℂ) :
    deriv (deriv qcWitnessH) z = -(3 / 8 : ℂ) * z := by
  have hfun : deriv qcWitnessH = fun w : ℂ ↦ (255 / 256 : ℂ) - (3 / 16 : ℂ) * w ^ 2 :=
    funext qcWitnessH_deriv
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℂ ↦ (255 / 256 : ℂ)) 0 z := hasDerivAt_const z _
  have h2 : HasDerivAt (fun w : ℂ ↦ (3 / 16 : ℂ) * w ^ 2) ((3 / 8 : ℂ) * z) z := by
    convert ((hasDerivAt_pow 2 z).const_mul (3 / 16 : ℂ)) using 1
    ring
  convert (h1.sub h2).deriv using 1
  ring

private lemma qcWitnessG_deriv_of_ne {z : ℂ} (hne : (1 : ℂ) - (1 / 16 : ℂ) * z ^ 2 ≠ 0) :
    deriv qcWitnessG z =
      ((255 / 4096 : ℂ) * (1 + (1 / 16 : ℂ) * z ^ 2)) / (1 - (1 / 16 : ℂ) * z ^ 2) ^ 2 := by
  have hnum : HasDerivAt (fun w : ℂ ↦ (255 / 4096 : ℂ) * w) (255 / 4096 : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (255 / 4096 : ℂ)
  have hden : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (1 / 16 : ℂ) * w ^ 2) (-(1 / 8 : ℂ) * z) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_pow 2 z).const_mul (1 / 16 : ℂ)) using 1
    ring
  have hd : HasDerivAt qcWitnessG
      ((255 / 4096 * (1 - 1 / 16 * z ^ 2) - 255 / 4096 * z * (-(1 / 8) * z)) /
        (1 - 1 / 16 * z ^ 2) ^ 2) z :=
    hnum.div hden hne
  rw [hd.deriv]
  ring

private lemma qcWitnessG_deriv {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    deriv qcWitnessG z =
      ((255 / 4096 : ℂ) * (1 + (1 / 16 : ℂ) * z ^ 2)) / (1 - (1 / 16 : ℂ) * z ^ 2) ^ 2 :=
  qcWitnessG_deriv_of_ne (qcWitness_denom_ne_zero hz)

private lemma qcWitnessG_deriv2 {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    deriv (deriv qcWitnessG) z =
      ((255 / 32768 : ℂ) * z * (3 + (1 / 16 : ℂ) * z ^ 2)) /
        (1 - (1 / 16 : ℂ) * z ^ 2) ^ 3 := by
  have hne := qcWitness_denom_ne_zero hz
  let dg : ℂ → ℂ := fun w ↦
    ((255 / 4096 : ℂ) * (1 + (1 / 16 : ℂ) * w ^ 2)) / (1 - (1 / 16 : ℂ) * w ^ 2) ^ 2
  have heq : deriv qcWitnessG =ᶠ[nhds z] dg := by
    have hopen : IsOpen {w : ℂ | (1 : ℂ) - (1 / 16 : ℂ) * w ^ 2 ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hne] with w hw
    exact qcWitnessG_deriv_of_ne hw
  rw [heq.deriv_eq]
  have hnum : HasDerivAt (fun w : ℂ ↦ (255 / 4096 : ℂ) * (1 + (1 / 16 : ℂ) * w ^ 2))
      ((255 / 32768 : ℂ) * z) z := by
    have h1 := ((hasDerivAt_pow 2 z).const_mul (1 / 16 : ℂ)).const_add (1 : ℂ)
    convert h1.const_mul (255 / 4096 : ℂ) using 1
    ring
  have hden0 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (1 / 16 : ℂ) * w ^ 2) (-(1 / 8 : ℂ) * z) z := by
    convert (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_pow 2 z).const_mul (1 / 16 : ℂ)) using 1
    ring
  have hden : HasDerivAt (fun w : ℂ ↦ ((1 : ℂ) - (1 / 16 : ℂ) * w ^ 2) ^ 2)
      (-(1 / 4 : ℂ) * z * (1 - (1 / 16 : ℂ) * z ^ 2)) z := by
    convert hden0.pow 2 using 1
    ring
  have hd : HasDerivAt dg
      (((255 / 32768 : ℂ) * z * (1 - (1 / 16 : ℂ) * z ^ 2) ^ 2 -
          (255 / 4096 : ℂ) * (1 + (1 / 16 : ℂ) * z ^ 2) *
            (-(1 / 4 : ℂ) * z * (1 - (1 / 16 : ℂ) * z ^ 2))) /
        ((1 - (1 / 16 : ℂ) * z ^ 2) ^ 2) ^ 2) z :=
    hnum.div hden (pow_ne_zero 2 hne)
  rw [hd.deriv]
  field_simp [hne]
  ring

private lemma qcWitness_isQuasiregular :
    IsQuasiregularHarmonicOn 2 qcWitnessF (ball (0 : ℂ) 1) := by
  have hh_ball : AnalyticOnNhd ℂ qcWitnessH (ball (0 : ℂ) 1) :=
    qcWitnessH_analyticOnNhd.mono ball_subset_closedBall
  have hg_ball : AnalyticOnNhd ℂ qcWitnessG (ball (0 : ℂ) 1) :=
    qcWitnessG_analyticOnNhd.mono ball_subset_closedBall
  have hharm : HarmonicOnNhd qcWitnessF (ball (0 : ℂ) 1) :=
    harmonicOnNhd_add_conj_of_analyticOnNhd hh_ball hg_ball
  have h3g_le_h : ∀ z ∈ ball (0 : ℂ) 1, 3 * ‖deriv qcWitnessG z‖ ≤ ‖deriv qcWitnessH z‖ ∧
      0 < ‖deriv qcWitnessH z‖ := by
    intro z hz
    have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_cl
    have hdh_ge : (207 / 256 : ℝ) ≤ ‖deriv qcWitnessH z‖ := by
      rw [qcWitnessH_deriv]
      have h1 := norm_sub_norm_le (255 / 256 : ℂ) ((3 / 16 : ℂ) * z ^ 2)
      have h2 : ‖(255 / 256 : ℂ)‖ = 255 / 256 := by norm_num
      have h3 : ‖(3 / 16 : ℂ) * z ^ 2‖ ≤ 3 / 16 := by
        rw [norm_mul, norm_pow, show ‖(3 / 16 : ℂ)‖ = 3 / 16 by norm_num]
        nlinarith [norm_nonneg z]
      linarith
    have hdg_le : ‖deriv qcWitnessG z‖ ≤ 289 / 3840 := by
      rw [qcWitnessG_deriv hz_cl, norm_div, norm_mul, norm_pow]
      have hden_ge := qcWitness_denom_norm_ge hz_cl
      have hnum_le : ‖(1 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ ≤ 17 / 16 := by
        calc
          ‖(1 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(1 / 16 : ℂ) * z ^ 2‖ :=
            norm_add_le _ _
          _ ≤ 1 + 1 / 16 := by
            rw [norm_one, norm_mul, norm_pow, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
            nlinarith [norm_nonneg z]
          _ = 17 / 16 := by norm_num
      have hconst : ‖(255 / 4096 : ℂ)‖ = 255 / 4096 := by norm_num
      rw [hconst]
      have hden_sq : ((15 / 16 : ℝ) ^ 2) ≤ ‖(1 : ℂ) - (1 / 16 : ℂ) * z ^ 2‖ ^ 2 := by nlinarith
      calc
        (255 / 4096 : ℝ) * ‖(1 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ /
            ‖(1 : ℂ) - (1 / 16 : ℂ) * z ^ 2‖ ^ 2
            ≤ (255 / 4096 : ℝ) * (17 / 16) / ((15 / 16 : ℝ) ^ 2) := by
              gcongr
        _ = 289 / 3840 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hsense : IsSensePreservingOn qcWitnessF (ball (0 : ℂ) 1) := by
    rw [show qcWitnessF = fun z ↦ qcWitnessH z + conj (qcWitnessG z) from rfl,
      isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh_ball z hz).differentiableAt)
        (fun z hz ↦ (hg_ball z hz).differentiableAt)]
    intro z hz
    have ⟨h1, h2⟩ := h3g_le_h z hz
    linarith [norm_nonneg (deriv qcWitnessG z)]
  refine ⟨by norm_num, hsense, hharm, fun z hz ↦ ?_⟩
  rw [show qcWitnessF = fun w ↦ qcWitnessH w + conj (qcWitnessG w) from rfl,
    maxDirectionalStretch_add_conj (hh_ball z hz).differentiableAt (hg_ball z hz).differentiableAt,
    minDirectionalStretch_add_conj (hh_ball z hz).differentiableAt (hg_ball z hz).differentiableAt]
  have ⟨h1, h2⟩ := h3g_le_h z hz
  have hsub : 0 ≤ ‖deriv qcWitnessH z‖ - ‖deriv qcWitnessG z‖ := by
    linarith [norm_nonneg (deriv qcWitnessG z)]
  rw [abs_of_nonneg hsub]
  linarith

private lemma qcWitness_injOn_closedBall :
    Set.InjOn qcWitnessF (closedBall (0 : ℂ) 1) := by
  have hlam : (1 / 2 : ℝ) ≤ |‖deriv qcWitnessH 0‖ - ‖deriv qcWitnessG 0‖| := by
    rw [qcWitnessH_deriv 0, qcWitnessG_deriv (mem_closedBall_self zero_le_one)]
    norm_num
  have hL : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖deriv (deriv qcWitnessH) z‖ + ‖deriv (deriv qcWitnessG) z‖ ≤ 19 / 40 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hH2 : ‖deriv (deriv qcWitnessH) z‖ ≤ 3 / 8 := by
      rw [qcWitnessH_deriv2, norm_mul, show ‖-(3 / 8 : ℂ)‖ = 3 / 8 by norm_num]
      nlinarith
    have hG2 : ‖deriv (deriv qcWitnessG) z‖ ≤ 1 / 10 := by
      rw [qcWitnessG_deriv2 hz, norm_div, norm_mul, norm_mul, norm_pow]
      have hden_ge := qcWitness_denom_norm_ge hz
      have hnum_le : ‖(3 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ ≤ 49 / 16 := by
        calc
          ‖(3 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ ≤ ‖(3 : ℂ)‖ + ‖(1 / 16 : ℂ) * z ^ 2‖ :=
            norm_add_le _ _
          _ ≤ 3 + 1 / 16 := by
            rw [show ‖(3 : ℂ)‖ = 3 by norm_num, norm_mul, norm_pow,
              show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
            nlinarith [norm_nonneg z]
          _ = 49 / 16 := by norm_num
      have hconst : ‖(255 / 32768 : ℂ)‖ = 255 / 32768 := by norm_num
      rw [hconst]
      have hden_cube : ((15 / 16 : ℝ) ^ 3) ≤ ‖(1 : ℂ) - (1 / 16 : ℂ) * z ^ 2‖ ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hden_ge 3
      calc
        (255 / 32768 : ℝ) * ‖z‖ * ‖(3 : ℂ) + (1 / 16 : ℂ) * z ^ 2‖ /
            ‖(1 : ℂ) - (1 / 16 : ℂ) * z ^ 2‖ ^ 3
            ≤ (255 / 32768 : ℝ) * 1 * (49 / 16) / ((15 / 16 : ℝ) ^ 3) := by
              gcongr
        _ ≤ 1 / 10 := by norm_num
    linarith
  exact injOn_add_conj_closedBall_of_mul_lt qcWitnessH_analyticOnNhd qcWitnessG_analyticOnNhd
    hlam hL zero_lt_one le_rfl (by norm_num)

private lemma qcWitness_norm_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖qcWitnessF z‖ = 1 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hzcz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
    norm_num
  set w : ℂ := 1 - (1 / 16 : ℂ) * conj z ^ 2
  have hw_ne : w ≠ 0 := by
    have hcz_cl : conj z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_conj, hz1]
    exact qcWitness_denom_ne_zero hcz_cl
  have hconj_g : conj (qcWitnessG z) = ((255 / 4096 : ℂ) * conj z) / w := by
    simp only [qcWitnessG, w, map_div₀, map_mul, map_sub, map_one, map_ofNat, map_pow]
  have hconj_w : conj w = 1 - (1 / 16 : ℂ) * z ^ 2 := by
    simp only [w, map_sub, map_one, map_mul, map_div₀, map_ofNat, map_pow, Complex.conj_conj]
  have hprod : qcWitnessF z * w = z * conj w := by
    rw [qcWitnessF, hconj_g, add_mul, div_mul_cancel₀ _ hw_ne, qcWitnessH, hconj_w]
    calc
      ((255 / 256 : ℂ) * z - (1 / 16 : ℂ) * z ^ 3) * (1 - (1 / 16 : ℂ) * conj z ^ 2) +
          (255 / 4096 : ℂ) * conj z
          = (255 / 256 : ℂ) * z - (255 / 4096 : ℂ) * (z * conj z) * conj z - (1 / 16 : ℂ) * z ^ 3 +
              (1 / 256 : ℂ) * z * (z * conj z) ^ 2 + (255 / 4096 : ℂ) * conj z := by ring
      _ = (255 / 256 : ℂ) * z - (255 / 4096 : ℂ) * 1 * conj z - (1 / 16 : ℂ) * z ^ 3 +
            (1 / 256 : ℂ) * z * 1 ^ 2 + (255 / 4096 : ℂ) * conj z := by rw [hzcz]
      _ = z * (1 - (1 / 16 : ℂ) * z ^ 2) := by ring
  have hnorm_prod := congrArg norm hprod
  rw [norm_mul, norm_mul, hz1, one_mul, Complex.norm_conj] at hnorm_prod
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw_ne) (by simpa using hnorm_prod)

private lemma qcWitness_mapsTo_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    qcWitnessF z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  by_cases hfz0 : qcWitnessF z = 0
  · simp [hfz0]
  set u : ℂ := qcWitnessF z / (‖qcWitnessF z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hfz0),
      div_self (norm_ne_zero_iff.mpr hfz0)]
  let F : ℂ → ℂ := fun w ↦ Complex.exp (qcWitnessH w * conj u + qcWitnessG w * u)
  have hF_norm : ∀ w : ℂ, ‖F w‖ = Real.exp (qcWitnessF w * conj u).re := by
    intro w
    rw [Complex.norm_exp]
    congr 1
    simp only [qcWitnessF, add_mul, Complex.add_re]
    have hconj_re : (conj (qcWitnessG w) * conj u).re = (qcWitnessG w * u).re := by
      rw [← map_mul, Complex.conj_re]
    rw [hconj_re]
  have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    have hAn : AnalyticOnNhd ℂ F (closedBall (0 : ℂ) 1) := fun w hw ↦
      ((qcWitnessH_analyticOnNhd w hw).mul analyticAt_const |>.add
        ((qcWitnessG_analyticOnNhd w hw).mul analyticAt_const)).cexp
    refine ⟨(hAn.mono ball_subset_closedBall).differentiableOn, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hAn.continuousOn
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖F w‖ ≤ Real.exp 1 := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [hF_norm w]
    apply Real.exp_le_exp.mpr
    calc
      (qcWitnessF w * conj u).re ≤ ‖qcWitnessF w * conj u‖ := Complex.re_le_norm _
      _ = ‖qcWitnessF w‖ * ‖conj u‖ := norm_mul _ _
      _ = 1 := by rw [qcWitness_norm_sphere hw, Complex.norm_conj, hu_norm, mul_one]
  have hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ Real.exp 1 := fun w hw ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_diff hfront (subset_closure hw)
  have hre_z : (qcWitnessF z * conj u).re = ‖qcWitnessF z‖ := by
    have hmul : qcWitnessF z * conj u = (‖qcWitnessF z‖ : ℂ) := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖qcWitnessF z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfz0)
      push_cast
      field_simp [hne]
    rw [hmul, Complex.ofReal_re]
  have hle1 : ‖qcWitnessF z‖ ≤ 1 := by
    have h1 := hbound z hz
    rw [hF_norm z, hre_z] at h1
    exact Real.exp_le_exp.mp h1
  refine lt_of_le_of_ne hle1 fun heq1 ↦ ?_
  have hmax : IsMaxOn (norm ∘ F) (ball (0 : ℂ) 1) z := fun w hw ↦ by
    change ‖F w‖ ≤ ‖F z‖
    rw [hF_norm z, hre_z, heq1]
    exact hbound w hw
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hF_diff.differentiableOn hz hmax
    (mem_ball_self zero_lt_one)
  dsimp only [Function.comp_apply, Function.const_apply] at hconst
  have hF0 : ‖F 0‖ = 1 := by
    simp [F, qcWitnessH, qcWitnessG]
  rw [hF0, hF_norm z, hre_z, heq1] at hconst
  have h1lt : (1 : ℝ) < Real.exp 1 := by simp
  linarith

private lemma qcWitness_isQuasiconformal :
    IsQuasiconformalHarmonicOn 2 qcWitnessF (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  refine ⟨qcWitness_isQuasiregular, ?_⟩
  have hcont_cl : ContinuousOn qcWitnessF (closedBall (0 : ℂ) 1) :=
    qcWitnessH_analyticOnNhd.continuousOn.add
      (Complex.conjCLE.continuous.comp_continuousOn qcWitnessG_analyticOnNhd.continuousOn)
  have hf0 : qcWitnessF 0 = 0 := by simp [qcWitnessF, qcWitnessH, qcWitnessG]
  have hball_sub : ball (0 : ℂ) 1 ⊆ qcWitnessF '' ball (0 : ℂ) 1 := by
    have hsphere : ∀ z ∈ sphere (0 : ℂ) 1, (1 : ℝ) ≤ ‖qcWitnessF z - qcWitnessF 0‖ := fun z hz ↦ by
      rw [hf0, sub_zero, qcWitness_norm_sphere hz]
    simpa [hf0] using ball_subset_image_ball_of_continuousOn_of_injOn zero_lt_one hcont_cl
      (qcWitness_injOn_closedBall.mono ball_subset_closedBall) hsphere
  have himg_eq : qcWitnessF '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    Subset.antisymm (fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ qcWitness_mapsTo_ball hz) hball_sub
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hCE : Topology.IsClosedEmbedding ((closedBall (0 : ℂ) 1).domRestrict qcWitnessF) :=
    hcont_cl.domRestrict.isClosedEmbedding qcWitness_injOn_closedBall.injective
  have hEmb : Topology.IsEmbedding ((ball (0 : ℂ) 1).domRestrict qcWitnessF) :=
    hCE.isEmbedding.comp (Topology.IsEmbedding.inclusion ball_subset_closedBall)
  let e : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    hEmb.toHomeomorph.trans (Homeomorph.setCongr (by rw [Set.range_domRestrict, himg_eq]))
  exact ⟨e, fun _ ↦ rfl⟩

/-- Joint intended-domain witness: the explicit non-holomorphic harmonic mapping
`f(z) = (255 / 256) * z - (1 / 16) * z ^ 3 + conj ((255 / 4096) * z / (1 - (1 / 16) * z ^ 2))`
has nonzero co-analytic part (`b 1 = 255 / 4096 ≠ 0`) and is a genuine `2`-quasiconformal harmonic
self-mapping (`K = 2 > 1`) of `Metric.ball (0 : ℂ) 1` onto `Metric.ball (0 : ℂ) 1`. -/
theorem quasiconformalHarmonic_coefficient_witness :
    let h : ℂ → ℂ := fun z ↦ (255 / 256 : ℂ) * z - (1 / 16 : ℂ) * z ^ 3
    let g : ℂ → ℂ := fun z ↦ ((255 / 4096 : ℂ) * z) / (1 - (1 / 16 : ℂ) * z ^ 2)
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    let a : ℕ → ℂ := fun n ↦ if n = 1 then 255 / 256 else if n = 3 then -(1 / 16) else 0
    let b : ℕ → ℂ := fun n ↦ if n % 2 = 1 then (255 / 4096 : ℂ) * (1 / 16 : ℂ) ^ (n / 2) else 0
    a 1 ≠ 0 ∧ b 1 ≠ 0 ∧ f (1 / 2 : ℂ) ≠ f 0 ∧
      IsQuasiconformalHarmonicOn 2 f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z)) := by
  intro h g f a b
  refine ⟨by norm_num [a], by norm_num [b], ?_, qcWitness_isQuasiconformal, fun _ _ ↦ rfl, ?_, ?_⟩
  · simp only [f, h, g, map_div₀, map_mul, map_sub, map_one, map_ofNat, map_zero, map_pow]
    norm_num
  · intro z _
    have hfin : HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1))
        (∑ n ∈ Finset.range 3, a (n + 1) * z ^ (n + 1)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have h1 : n + 1 ≠ 1 := by omega
      have h3 : n + 1 ≠ 3 := by omega
      simp only [a, h1, h3, ↓reduceIte, zero_mul]
    convert hfin using 1
    simp [Finset.sum_range_succ, h, a]
    ring
  · intro z hz
    have hnorm_lt : ‖(1 / 16 : ℂ) * z ^ 2‖ < 1 := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul, norm_pow, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
      nlinarith [norm_nonneg z]
    have hgeom : HasSum (fun k : ℕ ↦ ((255 / 4096 : ℂ) * z) * ((1 / 16 : ℂ) * z ^ 2) ^ k)
        (g z) := by
      simpa [g, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left ((255 / 4096 : ℂ) * z)
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ hk ↦ by
      dsimp only at hk
      omega
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
    · have hodd : (n + 1) % 2 ≠ 1 := by
        intro h1
        apply hn
        refine ⟨n / 2, ?_⟩
        dsimp only
        omega
      simp only [b, hodd, ↓reduceIte, zero_mul]
    · have hfun : (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) ∘ (fun k : ℕ ↦ 2 * k) =
          fun k : ℕ ↦ ((255 / 4096 : ℂ) * z) * ((1 / 16 : ℂ) * z ^ 2) ^ k := by
        ext k
        dsimp only [Function.comp_apply]
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [b, hmod, ↓reduceIte, hdiv, mul_pow, ← pow_mul]
        ring
      rw [hfun]
      exact hgeom

end IntendedDomainWitnesses

end Papers.arxiv_2212_09021
