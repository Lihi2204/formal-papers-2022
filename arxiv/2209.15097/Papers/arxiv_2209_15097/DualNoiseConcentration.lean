module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v1), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15097.ClusterNoiseConcentration
public import Papers.arxiv_2209_15097.CovarianceSeparation
public import Papers.arxiv_2209_15097.DualCertificate

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Moments.Bernstein

/-!
# Dual Noise Concentration and Truncated Bernstein Bounds

Regime parameter bounds, balance-free within-block covariance separation, and truncated Bernstein
`ℓ₂` concentration for centered Gaussian quadratic forms in *Likelihood Adjusted Semidefinite
Programs for Clustering Heterogeneous Data* (Yubo Zhuang, Xiaohui Chen, Yun Yang,
`arXiv:2209.15097v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and re-exporting `ClusterNoiseConcentration`:

1. **Regime parameter bounds**: `ninety_nine_mul_log_add_sq_div_le_dim`,
   `ninety_nine_mul_log_le_dim`, `dim_le_div_ninety_nine`,
   `nine_thousand_eight_hundred_one_mul_log_le`, and `sq_log_le_fifteen_div_thousand_mul`.
2. **Balance-free covariance separation**: `withinBlockSimDiff_ge_of_card_ge_eight`,
   `withinBlockSimDiff_ge_of_mem_covSepGoodEvent'`,
   `withinBlockSimDiff_ge_of_card_ge_three_at`, and
   `withinBlockSimDiff_ge_of_mem_covSepGoodEventAt'`.
3. **Truncated Bernstein `ℓ₂` quadratic-form concentration**: `quadSqTruncGoodEventAt`,
   `quadSqGoodEventAt`, `quadSqTruncGoodEvent`, `quadSqGoodEvent`,
   `measureReal_quadSqTruncGoodEventAt_compl_le`, `measureReal_quadSqTruncGoodEvent_compl_le`,
   `measureReal_quadSqTruncGoodEvent_ge`, `mem_quadSqGoodEventAt_of_trunc`,
   `mem_quadSqGoodEvent_of_trunc`, `sum_sq_quad_sub_trace_le`,
   `sum_sq_quad_sub_trace_at_le_five_mul`, `sum_sq_quad_sub_trace_le_five_mul`, and
   `measureReal_quadSqGoodEvent_ge`.

## Source correspondence

- `MAIN.tex`, Appendix A.5.3 (`\label{thm:main_thm}`, lines
  1244–1309, and `\label{lem:sepa2}`, lines 1312–1331).

## Formalization notes

None in this module (see `Papers/arxiv-2209.15097/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability WithLp
open scoped BigOperators MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Regime Parameter Bounds -/

section RegimeParameterBounds

/-- Under `(99 / 100) * (1 + log n / p + p / n) ≤ klDivEigRatio (Sigma k) (Sigma l)` for `k ≠ l`
with `2 ≤ K` and positive-definite covariances, `min D_{(0,1)} D_{(1,0)} ≤ 1` forces
`99 * log n + 99 * p ^ 2 / n ≤ p`. -/
theorem ninety_nine_mul_log_add_sq_div_le_dim {p n K : ℕ}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    99 * Real.log n + 99 * (p : ℝ) ^ 2 / n ≤ (p : ℝ) := by
  let k₀ : Fin K := ⟨0, by omega⟩
  let l₀ : Fin K := ⟨1, by omega⟩
  have hkl₀ : k₀ ≠ l₀ := by simp [Fin.ext_iff, k₀, l₀]
  have hle1 : (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ 1 :=
    (le_min (hsep k₀ l₀ hkl₀) (hsep l₀ k₀ hkl₀.symm)).trans
      (min_klDivEigRatio_le_one (hSigma k₀) (hSigma l₀))
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : Real.log n / p + (p : ℝ) / n ≤ 1 / 99 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 99 * p)
  have hlhs : (99 * (p : ℝ)) * (Real.log n / p + (p : ℝ) / n) =
      99 * Real.log n + 99 * (p : ℝ) ^ 2 / n := by
    field_simp [hp_pos.ne', hn_pos.ne']
  linarith

/-- Dimension lower bound `99 * log n ≤ p` forced by the `(99 / 100)` spectral KL regime. -/
theorem ninety_nine_mul_log_le_dim {p n K : ℕ}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    99 * Real.log n ≤ (p : ℝ) := by
  have h := ninety_nine_mul_log_add_sq_div_le_dim hp hn hK hSigma hsep
  linarith [show (0 : ℝ) ≤ 99 * (p : ℝ) ^ 2 / n by positivity]

/-- Dimension upper bound `p ≤ n / 99` forced by the `(99 / 100)` spectral KL regime. -/
theorem dim_le_div_ninety_nine {p n K : ℕ}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    (p : ℝ) ≤ (n : ℝ) / 99 := by
  have h := ninety_nine_mul_log_add_sq_div_le_dim hp hn hK hSigma hsep
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq : 99 * (p : ℝ) ^ 2 / n ≤ (p : ℝ) := by linarith
  rw [div_le_iff₀ hn_pos] at hsq
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 99)]
  nlinarith

/-- Sample-size lower bound `9801 * log n ≤ n` forced by the `(99 / 100)` spectral KL regime. -/
theorem nine_thousand_eight_hundred_one_mul_log_le {p n K : ℕ}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    9801 * Real.log n ≤ (n : ℝ) := by
  linarith [ninety_nine_mul_log_le_dim hp hn hK hSigma hsep,
    dim_le_div_ninety_nine hp hn hK hSigma hsep]

/-- Elementary squared-logarithm bound `(log n) ^ 2 ≤ (15 / 1000) * n` from `2 ≤ n` and
`9801 * log n ≤ n`. -/
theorem sq_log_le_fifteen_div_thousand_mul_of_mul_log_le {n : ℕ} (hn : 2 ≤ n)
    (hlog : 9801 * Real.log n ≤ (n : ℝ)) :
    (Real.log n) ^ 2 ≤ (15 / 1000 : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rcases le_total (Real.log n) 15 with hle | hge
  · nlinarith
  · set x : ℝ := Real.log n / 2
    have hx_nn : 0 ≤ x := by dsimp [x]; linarith
    have hpow4 : x ^ 4 / 24 ≤ Real.exp x := by
      have h5 := Real.sum_le_exp_of_nonneg hx_nn 5
      have hle : x ^ 4 / 24 ≤ ∑ i ∈ Finset.range 5, x ^ i / i.factorial := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        nlinarith [sq_nonneg x]
      exact hle.trans h5
    have hsq_exp : (x ^ 4 / 24) ^ 2 ≤ (Real.exp x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow4 2
    have hexp_sq : (Real.exp x) ^ 2 = (n : ℝ) := by
      rw [sq, ← Real.exp_add, show x + x = Real.log n by dsimp [x]; ring, Real.exp_log hn_pos]
    have hpow8 : (Real.log n) ^ 8 / 147456 ≤ (n : ℝ) := by
      have hid : (x ^ 4 / 24) ^ 2 = (Real.log n) ^ 8 / 147456 := by dsimp [x]; ring
      linarith
    have hpow6 : (15 : ℝ) ^ 6 ≤ (Real.log n) ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
    have hmul : (15 : ℝ) ^ 6 * (Real.log n) ^ 2 ≤ (Real.log n) ^ 8 :=
      (mul_le_mul_of_nonneg_right hpow6 (sq_nonneg _)).trans_eq (by ring)
    linarith

/-- Squared-logarithm bound `(log n) ^ 2 ≤ (15 / 1000) * n` forced by the `(99 / 100)` spectral
KL separation regime. -/
theorem sq_log_le_fifteen_div_thousand_mul {p n K : ℕ}
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hp : 0 < p) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (hsep : ∀ k l : Fin K, k ≠ l →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma k) (Sigma l)) :
    (Real.log n) ^ 2 ≤ (15 / 1000 : ℝ) * (n : ℝ) :=
  sq_log_le_fifteen_div_thousand_mul_of_mul_log_le hn
    (nine_thousand_eight_hundred_one_mul_log_le hp hn hK hSigma hsep)

end RegimeParameterBounds

/-! ### 2. Balance-Free Within-Block Covariance Separation Bound -/

section BalanceFreeCovarianceSeparation

open scoped Matrix.Norms.L2Operator

private lemma sqrt_trace_mul_sq_le' {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) {a : ℝ} (ha : 0 ≤ a) :
    √((B * B).trace * a) ≤ √((p : ℝ) * a) * ‖B‖ := by
  calc √((B * B).trace * a)
      ≤ √((p : ℝ) * a * ‖B‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [trace_mul_self_le_mul_l2_opNorm_sq hB])
    _ = √((p : ℝ) * a) * ‖B‖ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg B)]

/-- **Balance-free quantitative within-block separation bound**: on `covSepGoodEvent z Sigma Z`,
requiring only `(8 : ℝ) ≤ (clusterFiber z l).card`, `99 * log n ≤ p`, and
`99 / 100 ≤ klDivEigRatio (Sigma k) (Sigma l)` yields
`(1 / 2) * |G_l| * p * ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j`. -/
theorem withinBlockSimDiff_ge_of_card_ge_eight {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n) {k l : Fin K} (hkl : k ≠ l)
    (hc8 : (8 : ℝ) ≤ ((clusterFiber z l).card : ℝ))
    (hp_log : 99 * Real.log n ≤ (p : ℝ))
    (hkl_ge : (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hω : ω ∈ covSepGoodEvent z Sigma Z) {j : Fin n} (hj : j ∈ clusterFiber z l) :
    (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
        ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  have hj_mem := hj
  obtain rfl : z j = l := (mem_clusterFiber_iff z l j).mp hj
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set G := clusterFiber z (z j)
  set c : ℝ := (G.card : ℝ)
  have hc_pos : 0 < c := by linarith
  have hcinv_le : c⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hsqrt_cinv : √(c⁻¹) ≤ 3 / 8 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  set B := relCovDiff (Sigma k) (Sigma (z j))
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  set m := ‖B‖
  have hm_nn : 0 ≤ m := norm_nonneg B
  have hsqrt1 : √((p : ℝ) * (2 * Real.log n)) ≤ (1 / 7 : ℝ) * p :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (p : ℝ)]⟩
  obtain ⟨hb1, hb2, hb3⟩ := (covSepPairGood_def z Sigma Z k j ω) ▸
    (mem_covSepGoodEvent_iff z Sigma Z ω).mp hω k j hkl
  have hrt1 : √((B * B).trace * (2 * Real.log n)) ≤ (1 / 7 : ℝ) * p * m :=
    (sqrt_trace_mul_sq_le' hB (by positivity)).trans (by nlinarith)
  have hrt2 : √(2 * (c⁻¹ * (B * B).trace) * (2 * Real.log n)) ≤ (1 / 14 : ℝ) * (p * m) := by
    have h2cinv : √(2 * c⁻¹) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [show 2 * (c⁻¹ * (B * B).trace) * (2 * Real.log n) =
        (2 * c⁻¹) * ((B * B).trace * (2 * Real.log n)) by ring, Real.sqrt_mul (by positivity)]
    exact (mul_le_mul h2cinv hrt1 (by positivity) (by positivity)).trans_eq (by ring)
  have hrt3 : √(c * (B * B).trace * (2 * Real.log n)) ≤ √c * ((1 / 7 : ℝ) * p * m) := by
    rw [mul_assoc, Real.sqrt_mul hc_pos.le]; gcongr
  set E₁ := ⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace
  set E₂ := ⟪clusterSampleMean G Z ω, B.toEuclideanLin (Z j ω)⟫
  set E₃ := c⁻¹ * (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - B.trace
  have hE1 : |E₁| ≤ (226 / 693 : ℝ) * (p * m) := by nlinarith
  have hE2 : |E₂| ≤ (1357 / 5544 : ℝ) * (p * m) := by
    have ha := mul_le_mul hcinv_le (abs_trace_le_mul_l2_opNorm hB) (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hcinv_le (by nlinarith : 2 * √((B * B).trace * (2 * Real.log n)) +
      2 * m * (2 * Real.log n) ≤ (226 / 693 : ℝ) * (p * m)) (by positivity) (by positivity)
    have hc_t := mul_le_mul (by nlinarith : √(c⁻¹) * m ≤ (3 / 8 : ℝ) * m)
      (by linarith : 2 * Real.log n ≤ (2 / 99 : ℝ) * p) (by positivity) (by positivity)
    linarith
  have hE3 : (c / 2) * |E₃| ≤ (311 / 5544 : ℝ) * (c * p * m) := by
    have hcE3 : |(∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| = c * |E₃| := by
      rw [show (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace = c * E₃ by
        simp only [E₃]; field_simp [hc_pos.ne'], abs_mul, abs_of_pos hc_pos]
    have hsqrt_c : √c ≤ c * (3 / 8 : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h1_c : (1 : ℝ) ≤ c / 8 := by linarith
    have hm2 : 2 * m * (2 * Real.log n) ≤ 2 * m * ((2 / 99 : ℝ) * p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (c / 2) * |E₃| = (1 / 2 : ℝ) * (c * |E₃|) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 * √(c * (B * B).trace * (2 * Real.log n)) +
            2 * m * (2 * Real.log n)) := by rw [← hcE3]; linarith
      _ ≤ (1 / 2 : ℝ) * (2 * (√c * ((1 / 7 : ℝ) * p * m)) + 2 * m * ((2 / 99 : ℝ) * p)) := by
          linarith [mul_le_mul_of_nonneg_left hrt3 zero_le_two, hm2]
      _ = √c * ((1 / 7 : ℝ) * p * m) + 1 * (m * ((2 / 99 : ℝ) * p)) := by ring
      _ ≤ (c * (3 / 8 : ℝ)) * ((1 / 7 : ℝ) * p * m) + (c / 8) * (m * ((2 / 99 : ℝ) * p)) := by
          gcongr
      _ = (311 / 5544 : ℝ) * (c * p * m) := by ring
  have hexp := withinBlockSimDiff_gmmSample_eq z μ (hSigma k) (hSigma (z j)) hB Z ω hj_mem
  rw [sum_eigenvalues_sub_log_one_add_eq hB] at hexp
  have hexp' : withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k (z j) j =
      c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) +
        (c / 2) * E₁ - c * E₂ + (c / 2) * E₃ := by
    rw [hexp]; dsimp only [G, c, B, m, E₁, E₂, E₃]; ring
  have hc2_nn : 0 ≤ c / 2 := div_nonneg hc_pos.le zero_le_two
  have hcpm_nn : 0 ≤ c * p * m := mul_nonneg (mul_nonneg hc_pos.le hp_pos.le) hm_nn
  have hmain : (99 / 200 : ℝ) * (c * p * m) ≤
      (1 / 2 : ℝ) * (c * p * m * klDivEigRatio (Sigma k) (Sigma (z j))) := by
    have hmul : (99 / 100 : ℝ) * (c * p * m) ≤
        c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) :=
      mul_comm (99 / 100 : ℝ) _ ▸ mul_le_mul_of_nonneg_left hkl_ge hcpm_nn
    linarith only [hmul]
  obtain ⟨hE1_l, _⟩ := abs_le.mp hE1
  obtain ⟨_, hE2_u⟩ := abs_le.mp hE2
  have hcE1 : -(c / 2) * ((226 / 693 : ℝ) * (p * m)) ≤ (c / 2) * E₁ := by
    linarith only [mul_le_mul_of_nonneg_left hE1_l hc2_nn]
  have hcE2 : -c * ((1357 / 5544 : ℝ) * (p * m)) ≤ -c * E₂ := by
    linarith only [mul_le_mul_of_nonneg_left hE2_u hc_pos.le]
  have hcE3 : -(311 / 5544 : ℝ) * (c * p * m) ≤ (c / 2) * E₃ := by
    linarith only [mul_le_mul_of_nonneg_left (neg_abs_le E₃) hc2_nn, hE3]
  have herr : (2572 / 5544 : ℝ) * (c * p * m) ≤ (99 / 200 : ℝ) * (c * p * m) :=
    mul_le_mul_of_nonneg_right (by norm_num) hcpm_nn
  have herr_eq : (c / 2) * ((226 / 693 : ℝ) * (p * m)) + c * ((1357 / 5544 : ℝ) * (p * m)) +
      (311 / 5544 : ℝ) * (c * p * m) = (2572 / 5544 : ℝ) * (c * p * m) :=
    (fun (x y w : ℝ) ↦ by ring) c p m
  rw [hexp']
  linarith only [hmain, hcE1, hcE2, hcE3, herr, herr_eq]

/-- Balance-free within-block separation corollary directly under the global `(99 / 100)` spectral
KL separation hypothesis and `(8 : ℝ) ≤ (clusterFiber z l).card`. -/
theorem withinBlockSimDiff_ge_of_mem_covSepGoodEvent' {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n)
    (hsep : ∀ a b : Fin K, a ≠ b →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma a) (Sigma b))
    (hω : ω ∈ covSepGoodEvent z Sigma Z) {k l : Fin K} (hkl : k ≠ l)
    (hc8 : (8 : ℝ) ≤ ((clusterFiber z l).card : ℝ)) {j : Fin n} (hj : j ∈ clusterFiber z l) :
    (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
        ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  have hK2 : 2 ≤ K := by
    by_contra! hlt; have hK0 := k.pos; have hK1 : K = 1 := by omega
    subst hK1; exact hkl (Subsingleton.elim k l)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1le : (1 : ℝ) ≤ 1 + Real.log n / p + (p : ℝ) / n := by
    linarith [div_nonneg hlog_nn hp_pos.le, div_nonneg hp_pos.le hn_pos.le]
  have hkl_ge : (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    linarith [hsep k l hkl, mul_le_mul_of_nonneg_left h1le (by norm_num : (0 : ℝ) ≤ 99 / 100)]
  exact withinBlockSimDiff_ge_of_card_ge_eight z μ hSigma Z hp hn hkl hc8
    (ninety_nine_mul_log_le_dim hp hn hK2 hSigma hsep) hkl_ge hω hj

/-- **Balance-free quantitative within-block separation at arbitrary scale `t`**: on
`covSepGoodEventAt z Sigma Z t` (`0 ≤ t`), requiring `(3 : ℝ) ≤ (clusterFiber z l).card`,
`1000 * t ≤ p`, and `99 / 100 ≤ klDivEigRatio (Sigma k) (Sigma l)` yields
`(1 / 2) * |G_l| * p * ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j`. -/
theorem withinBlockSimDiff_ge_of_card_ge_three_at {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {t : ℝ} {ω : Ω}
    (hp : 0 < p) {k l : Fin K} (hkl : k ≠ l)
    (hc3 : (3 : ℝ) ≤ ((clusterFiber z l).card : ℝ)) (ht_nn : 0 ≤ t)
    (ht_p : 1000 * t ≤ (p : ℝ))
    (hkl_ge : (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l))
    (hω : ω ∈ covSepGoodEventAt z Sigma Z t) {j : Fin n} (hj : j ∈ clusterFiber z l) :
    (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
        ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  have hj_mem := hj
  obtain rfl : z j = l := (mem_clusterFiber_iff z l j).mp hj
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set G := clusterFiber z (z j)
  set c : ℝ := (G.card : ℝ)
  have hc_pos : 0 < c := by linarith
  have hcinv_le : c⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hsqrt_cinv : √(c⁻¹) ≤ 3 / 5 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  set B := relCovDiff (Sigma k) (Sigma (z j))
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  set m := ‖B‖
  have hm_nn : 0 ≤ m := norm_nonneg B
  have hsqrt1 : √((p : ℝ) * t) ≤ (1 / 31 : ℝ) * p :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (p : ℝ)]⟩
  obtain ⟨hb1, hb2, hb3⟩ := (covSepPairGoodAt_def z Sigma Z t k j ω) ▸
    (mem_covSepGoodEventAt_iff z Sigma Z t ω).mp hω k j hkl
  have hrt1 : √((B * B).trace * t) ≤ (1 / 31 : ℝ) * p * m :=
    (sqrt_trace_mul_sq_le' hB ht_nn).trans (by nlinarith)
  have hrt2 : √(2 * (c⁻¹ * (B * B).trace) * t) ≤ (5 / 186 : ℝ) * (p * m) := by
    have h2cinv : √(2 * c⁻¹) ≤ 5 / 6 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [show 2 * (c⁻¹ * (B * B).trace) * t = (2 * c⁻¹) * ((B * B).trace * t) by ring,
      Real.sqrt_mul (by positivity)]
    exact (mul_le_mul h2cinv hrt1 (by positivity) (by positivity)).trans_eq (by ring)
  have hrt3 : √(c * (B * B).trace * t) ≤ √c * ((1 / 31 : ℝ) * p * m) := by
    rw [mul_assoc, Real.sqrt_mul hc_pos.le]; gcongr
  set E₁ := ⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace
  set E₂ := ⟪clusterSampleMean G Z ω, B.toEuclideanLin (Z j ω)⟫
  set E₃ := c⁻¹ * (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - B.trace
  have hE1 : |E₁| ≤ (1 / 15 : ℝ) * (p * m) := by nlinarith
  have hE2 : |E₂| ≤ (2 / 5 : ℝ) * (p * m) := by
    have ha : c⁻¹ * |B.trace| ≤ (1 / 3 : ℝ) * (p * m) :=
      mul_le_mul hcinv_le (abs_trace_le_mul_l2_opNorm hB) (abs_nonneg _) (by positivity)
    have hb := mul_le_mul hcinv_le (by nlinarith : 2 * √((B * B).trace * t) +
      2 * m * t ≤ (1 / 15 : ℝ) * (p * m)) (by positivity) (by positivity)
    have hc_t : √(c⁻¹) * m * t ≤ (3 / 5000 : ℝ) * (p * m) :=
      (mul_le_mul (by nlinarith : √(c⁻¹) * m ≤ (3 / 5 : ℝ) * m)
        (by linarith : t ≤ (1 / 1000 : ℝ) * p) (by positivity) (by positivity)).trans_eq (by ring)
    have hsum : (1 / 3 : ℝ) * (p * m) + (1 / 3 : ℝ) * ((1 / 15 : ℝ) * (p * m)) +
        ((5 / 186 : ℝ) * (p * m) + (3 / 5000 : ℝ) * (p * m)) ≤ (2 / 5 : ℝ) * (p * m) := by
      nlinarith [mul_nonneg hp_pos.le hm_nn]
    calc |E₂|
        ≤ c⁻¹ * |B.trace| + c⁻¹ * (2 * √((B * B).trace * t) + 2 * m * t) +
            (√(2 * (c⁻¹ * (B * B).trace) * t) + √(c⁻¹) * m * t) := hb2
      _ ≤ (1 / 3 : ℝ) * (p * m) + (1 / 3 : ℝ) * ((1 / 15 : ℝ) * (p * m)) +
            ((5 / 186 : ℝ) * (p * m) + (3 / 5000 : ℝ) * (p * m)) := by gcongr
      _ ≤ (2 / 5 : ℝ) * (p * m) := hsum
  have hE3 : (c / 2) * |E₃| ≤ (1 / 50 : ℝ) * (c * p * m) := by
    have hcE3 : |(∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace| = c * |E₃| := by
      rw [show (∑ s ∈ G, ⟪Z s ω, B.toEuclideanLin (Z s ω)⟫) - c * B.trace = c * E₃ by
        simp only [E₃]; field_simp [hc_pos.ne'], abs_mul, abs_of_pos hc_pos]
    have hsqrt_c : √c ≤ c * (3 / 5 : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h1_c : (1 : ℝ) ≤ c / 3 := by linarith
    have hm2 : 2 * m * t ≤ 2 * m * ((1 / 1000 : ℝ) * p) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (c / 2) * |E₃| = (1 / 2 : ℝ) * (c * |E₃|) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 * √(c * (B * B).trace * t) + 2 * m * t) := by rw [← hcE3]; linarith
      _ ≤ (1 / 2 : ℝ) * (2 * (√c * ((1 / 31 : ℝ) * p * m)) + 2 * m * ((1 / 1000 : ℝ) * p)) := by
          linarith [mul_le_mul_of_nonneg_left hrt3 zero_le_two, hm2]
      _ = √c * ((1 / 31 : ℝ) * p * m) + 1 * (m * ((1 / 1000 : ℝ) * p)) := by ring
      _ ≤ (c * (3 / 5 : ℝ)) * ((1 / 31 : ℝ) * p * m) + (c / 3) * (m * ((1 / 1000 : ℝ) * p)) := by
          gcongr
      _ = (1831 / 93000 : ℝ) * (c * p * m) := by ring
      _ ≤ (1 / 50 : ℝ) * (c * p * m) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hexp := withinBlockSimDiff_gmmSample_eq z μ (hSigma k) (hSigma (z j)) hB Z ω hj_mem
  rw [sum_eigenvalues_sub_log_one_add_eq hB] at hexp
  have hexp' : withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k (z j) j =
      c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) +
        (c / 2) * E₁ - c * E₂ + (c / 2) * E₃ := by
    rw [hexp]; dsimp only [G, c, B, m, E₁, E₂, E₃]; ring
  have hc2_nn : 0 ≤ c / 2 := div_nonneg hc_pos.le zero_le_two
  have hcpm_nn : 0 ≤ c * p * m := mul_nonneg (mul_nonneg hc_pos.le hp_pos.le) hm_nn
  have hmain : (99 / 200 : ℝ) * (c * p * m) ≤
      (1 / 2 : ℝ) * (c * p * m * klDivEigRatio (Sigma k) (Sigma (z j))) := by
    have hmul : (99 / 100 : ℝ) * (c * p * m) ≤
        c * p * m * klDivEigRatio (Sigma k) (Sigma (z j)) :=
      mul_comm (99 / 100 : ℝ) _ ▸ mul_le_mul_of_nonneg_left hkl_ge hcpm_nn
    linarith only [hmul]
  obtain ⟨hE1_l, _⟩ := abs_le.mp hE1
  obtain ⟨_, hE2_u⟩ := abs_le.mp hE2
  have hcE1 : -(c / 2) * ((1 / 15 : ℝ) * (p * m)) ≤ (c / 2) * E₁ := by
    linarith only [mul_le_mul_of_nonneg_left hE1_l hc2_nn]
  have hcE2 : -c * ((2 / 5 : ℝ) * (p * m)) ≤ -c * E₂ := by
    linarith only [mul_le_mul_of_nonneg_left hE2_u hc_pos.le]
  have hcE3 : -(1 / 50 : ℝ) * (c * p * m) ≤ (c / 2) * E₃ := by
    linarith only [mul_le_mul_of_nonneg_left (neg_abs_le E₃) hc2_nn, hE3]
  have herr : (34 / 75 : ℝ) * (c * p * m) ≤ (99 / 200 : ℝ) * (c * p * m) :=
    mul_le_mul_of_nonneg_right (by norm_num) hcpm_nn
  have herr_eq : (c / 2) * ((1 / 15 : ℝ) * (p * m)) + c * ((2 / 5 : ℝ) * (p * m)) +
      (1 / 50 : ℝ) * (c * p * m) = (34 / 75 : ℝ) * (c * p * m) :=
    (fun (x y w : ℝ) ↦ by ring) c p m
  rw [hexp']
  linarith only [hmain, hcE1, hcE2, hcE3, herr, herr_eq]

/-- Balance-free within-block separation corollary at scale `t` directly under the global
`(99 / 100)` spectral KL separation hypothesis, `(3 : ℝ) ≤ (clusterFiber z l).card`, and
`1000 * t ≤ p`. -/
theorem withinBlockSimDiff_ge_of_mem_covSepGoodEventAt' {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (μ : Fin K → EuclideanSpace ℝ (Fin p))
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ m : Fin K, (Sigma m).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {t : ℝ} {ω : Ω}
    (hp : 0 < p) (hn : 2 ≤ n) (ht_nn : 0 ≤ t) (ht_p : 1000 * t ≤ (p : ℝ))
    (hsep : ∀ a b : Fin K, a ≠ b →
      (99 / 100 : ℝ) * (1 + Real.log n / p + (p : ℝ) / n) ≤ klDivEigRatio (Sigma a) (Sigma b))
    (hω : ω ∈ covSepGoodEventAt z Sigma Z t) {k l : Fin K} (hkl : k ≠ l)
    (hc3 : (3 : ℝ) ≤ ((clusterFiber z l).card : ℝ)) {j : Fin n} (hj : j ∈ clusterFiber z l) :
    (1 / 2 : ℝ) * ((clusterFiber z l).card : ℝ) * (p : ℝ) *
        ‖relCovDiff (Sigma k) (Sigma l)‖ * klDivEigRatio (Sigma k) (Sigma l) ≤
      withinBlockSimDiff z Sigma (gmmSample z μ Sigma Z ω) k l j := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1le : (1 : ℝ) ≤ 1 + Real.log n / p + (p : ℝ) / n := by
    linarith [div_nonneg hlog_nn hp_pos.le, div_nonneg hp_pos.le hn_pos.le]
  have hkl_ge : (99 / 100 : ℝ) ≤ klDivEigRatio (Sigma k) (Sigma l) := by
    linarith [hsep k l hkl, mul_le_mul_of_nonneg_left h1le (by norm_num : (0 : ℝ) ≤ 99 / 100)]
  exact withinBlockSimDiff_ge_of_card_ge_three_at z μ hSigma Z hp hkl hc3 ht_nn ht_p hkl_ge hω hj

end BalanceFreeCovarianceSeparation

/-! ### 3. Truncated Bernstein `ℓ₂` Bound on Centered Gaussian Quadratic Forms -/

section TruncatedBernsteinQuadSq

open scoped Matrix.Norms.L2Operator

/-- Threshold-parameterized high-probability truncated Bernstein event controlling the sum of
truncated squared centered quadratic forms
`min ((⟪Z j ω, B Z j ω⟫ - B.trace) ^ 2) (16 * p * L * ‖B‖ ^ 2)` across all `k ≠ l`. -/
def quadSqTruncGoodEventAt {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) : Set Ω :=
  {ω | ∀ k l : Fin K, k ≠ l →
    ∑ j ∈ clusterFiber z l,
      min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
        (16 * (p : ℝ) * L * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
      (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
        (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2}

/-- Definitional unfolding of `quadSqTruncGoodEventAt`. -/
lemma quadSqTruncGoodEventAt_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) :
    quadSqTruncGoodEventAt z Sigma Z L = {ω | ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
          (16 * (p : ℝ) * L * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2} := by rfl

/-- Membership characterization for `quadSqTruncGoodEventAt`. -/
@[grind =] lemma mem_quadSqTruncGoodEventAt_iff {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) (ω : Ω) :
    ω ∈ quadSqTruncGoodEventAt z Sigma Z L ↔ ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
          (16 * (p : ℝ) * L * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := Iff.rfl

/-- Threshold-parameterized untruncated `ℓ₂` concentration event controlling
`∑ j ∈ clusterFiber z l, (⟪Z j ω, B Z j ω⟫ - B.trace) ^ 2` across all `k ≠ l`. -/
def quadSqGoodEventAt {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) : Set Ω :=
  {ω | ∀ k l : Fin K, k ≠ l →
    ∑ j ∈ clusterFiber z l,
      (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
        (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
      (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
        (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2}

/-- Definitional unfolding of `quadSqGoodEventAt`. -/
lemma quadSqGoodEventAt_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) :
    quadSqGoodEventAt z Sigma Z L = {ω | ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2} := by rfl

/-- Membership characterization for `quadSqGoodEventAt`. -/
@[grind =] lemma mem_quadSqGoodEventAt_iff {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (L : ℝ) (ω : Ω) :
    ω ∈ quadSqGoodEventAt z Sigma Z L ↔ ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := Iff.rfl

/-- High-probability truncated Bernstein event controlling the sum of truncated squared centered
quadratic forms `min ((⟪Z j ω, B Z j ω⟫ - B.trace) ^ 2) (16 * p * log n * ‖B‖ ^ 2)` across all
distinct cluster pairs `(k, l)`. -/
def quadSqTruncGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : Set Ω :=
  quadSqTruncGoodEventAt z Sigma Z (Real.log n)

/-- Definitional unfolding of `quadSqTruncGoodEvent`. -/
lemma quadSqTruncGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    quadSqTruncGoodEvent z Sigma Z = {ω | ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
          (16 * (p : ℝ) * Real.log n * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * (Real.log n) ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2} := by rfl

/-- Membership characterization for `quadSqTruncGoodEvent`. -/
@[grind =] lemma mem_quadSqTruncGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (ω : Ω) : ω ∈ quadSqTruncGoodEvent z Sigma Z ↔ ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
          (16 * (p : ℝ) * Real.log n * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * (Real.log n) ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := Iff.rfl

/-- Untruncated `ℓ₂` concentration event controlling
`∑ j ∈ clusterFiber z l, (⟪Z j ω, B Z j ω⟫ - B.trace) ^ 2` across all `k ≠ l`. -/
def quadSqGoodEvent {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) : Set Ω :=
  quadSqGoodEventAt z Sigma Z (Real.log n)

/-- Definitional unfolding of `quadSqGoodEvent`. -/
lemma quadSqGoodEvent_def {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) :
    quadSqGoodEvent z Sigma Z = {ω | ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * (Real.log n) ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2} := by rfl

/-- Membership characterization for `quadSqGoodEvent`. -/
@[grind =] lemma mem_quadSqGoodEvent_iff {Ω : Type*} {p n K : ℕ} (z : Fin n → Fin K)
    (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ) (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (ω : Ω) : ω ∈ quadSqGoodEvent z Sigma Z ↔ ∀ k l : Fin K, k ≠ l →
      ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * (Real.log n) ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := Iff.rfl

private lemma measureReal_badQuadSqTruncAt_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {L : ℝ} (hL_nn : 0 ≤ L) (k l : Fin K) :
    P.real {ω | ¬ (k ≠ l →
      ∑ j ∈ clusterFiber z l,
        min ((⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2)
          (16 * (p : ℝ) * L * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) ≤
        (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2)} ≤
      Real.exp (-(2 * L)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hkl : k = l
  · subst hkl; simp [(Real.exp_pos _).le]
  · set B := relCovDiff (Sigma k) (Sigma l)
    have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
    set s := clusterFiber z l
    set c : ℝ := (s.card : ℝ)
    set b : ℝ := 16 * (p : ℝ) * L * ‖B‖ ^ 2
    have hb0 : 0 ≤ b := by positivity
    set rhs : ℝ := (4 * c + 38 * L ^ 2) * (p : ℝ) * ‖B‖ ^ 2
    have hrhs0 : 0 ≤ rhs := by positivity
    rcases hb0.eq_or_lt with hb_zero | hb_pos
    · have hempty : {ω | ¬ (k ≠ l →
          ∑ j ∈ s, min ((⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2) b ≤ rhs)} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]; intro _
        rw [← hb_zero, Finset.sum_eq_zero fun _ _ ↦ min_eq_right (sq_nonneg _)]; exact hrhs0
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    · have hL_pos : 0 < L := by
        by_contra!; have hL0 : L = 0 := le_antisymm (by linarith) hL_nn
        simp [b, hL0] at hb_pos
      let φ : EuclideanSpace ℝ (Fin p) → ℝ :=
        fun g ↦ min ((⟪g, B.toEuclideanLin g⟫ - B.trace) ^ 2) b
      have hφ_meas : Measurable φ :=
        ((((Continuous.inner continuous_id
          B.toEuclideanLin.toContinuousLinearMap.continuous).sub continuous_const).pow 2).min
          continuous_const).measurable
      have hφ_nn : ∀ g, 0 ≤ φ g := fun _ ↦ le_min (sq_nonneg _) hb0
      have hφ_le_b : ∀ g, φ g ≤ b := fun _ ↦ min_le_right _ _
      let W : Fin n → Ω → ℝ := fun j ω ↦ φ (Z j ω)
      let μW : Fin n → ℝ := fun j ↦ ∫ ω, W j ω ∂P
      let X : Fin n → Ω → ℝ := fun j ω ↦ W j ω - μW j
      have hindep_X : iIndepFun X P :=
        hindep.comp (fun j g ↦ φ g - μW j) fun _ ↦ hφ_meas.sub measurable_const
      have hW_L2 : ∀ j : Fin n, MemLp (W j) 2 P := fun j ↦
        MemLp.of_bound (hφ_meas.comp_aemeasurable (hZ j).aemeasurable).aestronglyMeasurable b
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hφ_nn (Z j ω))]; exact hφ_le_b (Z j ω))
      have hμW_nn : ∀ j : Fin n, 0 ≤ μW j := fun j ↦ integral_nonneg fun ω ↦ hφ_nn (Z j ω)
      have hX_L2 : ∀ j ∈ s, MemLp (X j) 2 P := fun j _ ↦ (hW_L2 j).sub (memLp_const (μW j))
      have hX_mean : ∀ j ∈ s, P[X j] = 0 := fun j _ ↦ by
        change ∫ ω, (W j ω - μW j) ∂P = 0
        rw [integral_sub ((hW_L2 j).integrable one_le_two) (integrable_const (μW j)),
          integral_const]
        simp [μW]
      have hX_le_b : ∀ j ∈ s, ∀ᵐ ω ∂P, X j ω ≤ b := fun j _ ↦
        Filter.Eventually.of_forall fun ω ↦ by dsimp [X]; linarith [hφ_le_b (Z j ω), hμW_nn j]
      let ν := stdGaussian (EuclideanSpace ℝ (Fin p))
      let fQ : EuclideanSpace ℝ (Fin p) → ℝ := fun g ↦ ⟪g, B.toEuclideanLin g⟫
      have hfQ_cont : Continuous fQ :=
        Continuous.inner continuous_id B.toEuclideanLin.toContinuousLinearMap.continuous
      let q : EuclideanSpace ℝ (Fin p) → ℝ := fun g ↦ (fQ g - B.trace) ^ 2
      have hq_int_eq : ∫ g, q g ∂ν = 2 * (B * B).trace := by
        rw [← variance_quadraticForm_stdGaussian hB,
          variance_eq_integral hfQ_cont.measurable.aemeasurable,
          integral_quadraticForm_stdGaussian B]
      have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0, b] at hb_pos
      have htr_pos : 0 < (B * B).trace :=
        lt_of_le_of_ne hB.trace_mul_self_nonneg
          (Ne.symm (hB.trace_mul_self_eq_zero_iff.not.mpr hB_ne))
      have hq_int : Integrable q ν := by
        by_contra hni; rw [integral_undef hni] at hq_int_eq; linarith
      have hφ_int_ν : Integrable φ ν :=
        (MemLp.of_bound hφ_meas.aestronglyMeasurable b
          (Filter.Eventually.of_forall fun g ↦ by
            rw [Real.norm_of_nonneg (hφ_nn g)]; exact hφ_le_b g)).integrable one_le_two
      have hμW_le_two : ∀ j : Fin n, μW j ≤ 2 * (p : ℝ) * ‖B‖ ^ 2 := fun j ↦ by
        calc μW j = ∫ g, φ g ∂ν := (hZ j).integral_comp hφ_meas.aestronglyMeasurable
          _ ≤ ∫ g, q g ∂ν := integral_mono hφ_int_ν hq_int fun _ ↦ min_le_left _ _
          _ = 2 * (B * B).trace := hq_int_eq
          _ ≤ 2 * (p : ℝ) * ‖B‖ ^ 2 := by linarith [trace_mul_self_le_mul_l2_opNorm_sq hB]
      have hX_sq_le : ∀ j : Fin n, ∫ ω, X j ω ^ 2 ∂P ≤ 2 * (p : ℝ) * ‖B‖ ^ 2 * b := fun j ↦ by
        have hvarW : ∫ ω, X j ω ^ 2 ∂P = ∫ ω, W j ω ^ 2 ∂P - μW j ^ 2 := by
          rw [← variance_eq_integral (hW_L2 j).aestronglyMeasurable.aemeasurable,
            variance_eq_sub (hW_L2 j)]; rfl
        have hW2_le : ∫ ω, W j ω ^ 2 ∂P ≤ b * μW j :=
          (integral_mono (hW_L2 j).integrable_sq (((hW_L2 j).integrable one_le_two).const_mul b)
            fun ω ↦ by nlinarith [hφ_nn (Z j ω), hφ_le_b (Z j ω)]).trans_eq
            (integral_const_mul b (W j))
        nlinarith [sq_nonneg (μW j), hμW_le_two j]
      set v := ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P
      set P_B : ℝ := (p : ℝ) * ‖B‖ ^ 2
      have hPB_nn : 0 ≤ P_B := by positivity
      set v_ub : ℝ := 2 * c * P_B * b
      have hv_le : v ≤ v_ub :=
        (Finset.sum_le_sum fun j _ ↦ hX_sq_le j).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, v_ub, P_B, c]; ring)
      have hsum_μW : ∑ j ∈ s, μW j ≤ 2 * c * P_B :=
        (Finset.sum_le_sum fun j _ ↦ hμW_le_two j).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, P_B, c]; ring)
      set q_tail : ℝ := 2 * L
      set r : ℝ := √(2 * q_tail * v_ub)
      set ε : ℝ := r + (2 / 3 : ℝ) * q_tail * b
      have hε_pos : 0 < ε := by positivity
      have hr_le : r ≤ (2 * c + 16 * L ^ 2) * P_B := by
        have hr_eq : 2 * q_tail * v_ub = (2 * c) * (8 * L * P_B) ^ 2 := by
          dsimp [q_tail, v_ub, b, P_B]; ring
        rw [show r = √(2 * q_tail * v_ub) from rfl, hr_eq, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        have hamgm : √(2 * c) * (8 * L) ≤ 2 * c + 16 * L ^ 2 := by
          nlinarith [sq_nonneg (√(2 * c) - 4 * L), Real.sq_sqrt (by positivity : 0 ≤ 2 * c)]
        nlinarith
      have hsum_ε_le : (∑ j ∈ s, μW j) + ε ≤ rhs := by
        have hqb : (2 / 3 : ℝ) * q_tail * b = (64 / 3 : ℝ) * L ^ 2 * P_B := by
          dsimp [q_tail, b, P_B]; ring
        have h2 : 2 * c * P_B + (2 * c + 16 * L ^ 2) * P_B + (64 / 3 : ℝ) * L ^ 2 * P_B ≤
            rhs := by dsimp [rhs, P_B]; nlinarith
        dsimp [ε]; linarith
      have hsub : {ω | ¬ (k ≠ l → ∑ j ∈ s, W j ω ≤ rhs)} ⊆ {ω | ε ≤ ∑ j ∈ s, X j ω} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, not_imp, not_le] at hω ⊢
        linarith [hω.2, Finset.sum_sub_distrib (s := s) (fun j ↦ W j ω) μW]
      have hbern := hindep_X.measureReal_sum_ge_le_of_ae_le hX_L2 hX_mean hX_le_b hε_pos.le
      have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hden_pos : 0 < 2 * (v + b * ε / 3) := by positivity
      have hexp_bound : Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) ≤ Real.exp (-q_tail) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
        have hr_sq : r ^ 2 = 2 * q_tail * v_ub := Real.sq_sqrt (by positivity)
        have hquad_id : ε ^ 2 - 2 * q_tail * (v_ub + b * ε / 3) =
            (2 / 3 : ℝ) * q_tail * b * r := by dsimp [ε]; linear_combination hr_sq
        nlinarith [show 0 ≤ (2 / 3 : ℝ) * q_tail * b * r by positivity]
      exact (measureReal_mono hsub).trans (hbern.trans hexp_bound)

/-- Complement failure probability bound for `quadSqTruncGoodEventAt`: for `0 ≤ L`,
`P.real (quadSqTruncGoodEventAt z Sigma Z L)ᶜ ≤ K ^ 2 * exp (-2 * L)`. -/
theorem measureReal_quadSqTruncGoodEventAt_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {p n K : ℕ} {P : Measure Ω} (z : Fin n → Fin K)
    {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ} (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {L : ℝ} (hL_nn : 0 ≤ L) :
    P.real (quadSqTruncGoodEventAt z Sigma Z L)ᶜ ≤
      (K : ℝ) ^ 2 * Real.exp (-(2 * L)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let bad : Fin K × Fin K → Set Ω := fun q ↦
    {ω | ¬ (q.1 ≠ q.2 →
      ∑ j ∈ clusterFiber z q.2,
        min ((⟪Z j ω, (relCovDiff (Sigma q.1) (Sigma q.2)).toEuclideanLin (Z j ω)⟫ -
            (relCovDiff (Sigma q.1) (Sigma q.2)).trace) ^ 2)
          (16 * (p : ℝ) * L * ‖relCovDiff (Sigma q.1) (Sigma q.2)‖ ^ 2) ≤
        (4 * ((clusterFiber z q.2).card : ℝ) + 38 * L ^ 2) *
          (p : ℝ) * ‖relCovDiff (Sigma q.1) (Sigma q.2)‖ ^ 2)}
  have hcompl_sub : (quadSqTruncGoodEventAt z Sigma Z L)ᶜ ⊆
      ⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)), bad q := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_quadSqTruncGoodEventAt_iff, not_forall, Set.mem_iUnion,
      Finset.mem_product, Finset.mem_univ, and_self, exists_true_left, Prod.exists, bad] at hω ⊢
    exact hω
  calc P.real (quadSqTruncGoodEventAt z Sigma Z L)ᶜ
      ≤ P.real (⋃ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)), bad q) :=
        measureReal_mono hcompl_sub (measure_ne_top P _)
    _ ≤ ∑ q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)), P.real (bad q) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin K × Fin K)), Real.exp (-(2 * L)) :=
        Finset.sum_le_sum fun q _ ↦ measureReal_badQuadSqTruncAt_le z hSigma hindep hZ hL_nn q.1 q.2
    _ = (K : ℝ) ^ 2 * Real.exp (-(2 * L)) := by
        simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-- Complement failure probability bound for `quadSqTruncGoodEvent`: for `2 ≤ n`,
`P.real (quadSqTruncGoodEvent z Sigma Z)ᶜ ≤ K ^ 2 * exp (-2 * log n)`. -/
theorem measureReal_quadSqTruncGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hn : 2 ≤ n) :
    P.real (quadSqTruncGoodEvent z Sigma Z)ᶜ ≤
      (K : ℝ) ^ 2 * Real.exp (-(2 * Real.log n)) :=
  measureReal_quadSqTruncGoodEventAt_compl_le z hSigma hindep hZ
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

/-- **Truncated Bernstein `ℓ₂` tail bound**: for `2 ≤ n`,
`1 - K ^ 2 * exp (-2 * log n) ≤ P.real (quadSqTruncGoodEvent z Sigma Z)`. -/
theorem measureReal_quadSqTruncGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hn : 2 ≤ n) :
    1 - (K : ℝ) ^ 2 * Real.exp (-(2 * Real.log n)) ≤
      P.real (quadSqTruncGoodEvent z Sigma Z) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have huniv : (1 : ℝ) ≤ P.real (quadSqTruncGoodEvent z Sigma Z) +
      P.real (quadSqTruncGoodEvent z Sigma Z)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith [measureReal_quadSqTruncGoodEvent_compl_le z hSigma hindep hZ hn]

/-- On `covSepGoodEventAt z Sigma Z L ∩ quadSqTruncGoodEventAt z Sigma Z L`, whenever
`99 * L ≤ p` and `0 ≤ L`, the truncation level `16 * p * L * ‖B‖ ^ 2` is never active, so
`ω ∈ quadSqGoodEventAt z Sigma Z L`. -/
theorem mem_quadSqGoodEventAt_of_trunc {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {L : ℝ} {ω : Ω}
    (hL_nn : 0 ≤ L) (hp_L : 99 * L ≤ (p : ℝ))
    (hcov : ω ∈ covSepGoodEventAt z Sigma Z L) (htrunc : ω ∈ quadSqTruncGoodEventAt z Sigma Z L) :
    ω ∈ quadSqGoodEventAt z Sigma Z L := by
  rw [mem_quadSqGoodEventAt_iff]
  intro k l hkl
  set B := relCovDiff (Sigma k) (Sigma l)
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  have hpt : ∀ j ∈ clusterFiber z l,
      (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2 =
        min ((⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2)
          (16 * (p : ℝ) * L * ‖B‖ ^ 2) := by
    intro j hj
    have hzj : z j = l := (mem_clusterFiber_iff z l j).mp hj
    have hpair := (mem_covSepGoodEventAt_iff z Sigma Z L ω).mp hcov k j (hzj ▸ hkl)
    rw [covSepPairGoodAt_def, hzj] at hpair
    have hb1 := hpair.1
    have hrt : 2 * √((B * B).trace * L) ≤ 3 * √((p : ℝ) * L) * ‖B‖ := by
      have h1 := sqrt_trace_mul_sq_le' hB hL_nn
      nlinarith [Real.sqrt_nonneg ((p : ℝ) * L), norm_nonneg B]
    have hlin : 2 * ‖B‖ * L ≤ √((p : ℝ) * L) * ‖B‖ := by
      have h2L : 2 * L ≤ √((p : ℝ) * L) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
      nlinarith [norm_nonneg B]
    have habs : |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤ 4 * √((p : ℝ) * L) * ‖B‖ := by
      linarith
    have hsq : (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2 ≤
        16 * (p : ℝ) * L * ‖B‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hpow
      calc (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2
          ≤ (4 * √((p : ℝ) * L) * ‖B‖) ^ 2 := hpow
        _ = 16 * (√((p : ℝ) * L)) ^ 2 * ‖B‖ ^ 2 := by ring
        _ = 16 * (p : ℝ) * L * ‖B‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    exact (min_eq_left hsq).symm
  rw [Finset.sum_congr rfl hpt]
  exact (mem_quadSqTruncGoodEventAt_iff z Sigma Z L ω).mp htrunc k l hkl

/-- On `covSepGoodEvent ∩ quadSqTruncGoodEvent`, whenever `99 * log n ≤ p`, the truncation level
`16 * p * log n * ‖B‖ ^ 2` is never active, so `ω ∈ quadSqGoodEvent z Sigma Z`. -/
theorem mem_quadSqGoodEvent_of_trunc {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hn : 2 ≤ n) (hp_log : 99 * Real.log n ≤ (p : ℝ))
    (hcov : ω ∈ covSepGoodEvent z Sigma Z) (htrunc : ω ∈ quadSqTruncGoodEvent z Sigma Z) :
    ω ∈ quadSqGoodEvent z Sigma Z := by
  rw [mem_quadSqGoodEvent_iff]
  intro k l hkl
  set B := relCovDiff (Sigma k) (Sigma l)
  have hB : B.IsHermitian := isHermitian_relCovDiff (hSigma k)
  set L := Real.log n
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpt : ∀ j ∈ clusterFiber z l,
      (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2 =
        min ((⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2)
          (16 * (p : ℝ) * L * ‖B‖ ^ 2) := by
    intro j hj
    have hzj : z j = l := (mem_clusterFiber_iff z l j).mp hj
    have hpair := (mem_covSepGoodEvent_iff z Sigma Z ω).mp hcov k j (hzj ▸ hkl)
    rw [covSepPairGood_def, hzj] at hpair
    have hb1 := hpair.1
    have hrt : 2 * √((B * B).trace * (2 * L)) ≤ 3 * √((p : ℝ) * L) * ‖B‖ := by
      have h1 := sqrt_trace_mul_sq_le' hB (by positivity : 0 ≤ 2 * L)
      have h2 : 2 * √((p : ℝ) * (2 * L)) ≤ 3 * √((p : ℝ) * L) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * √((p : ℝ) * (2 * L))),
          ← Real.sqrt_sq (by positivity : 0 ≤ 3 * √((p : ℝ) * L))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [norm_nonneg B]
    have hlin : 2 * ‖B‖ * (2 * L) ≤ √((p : ℝ) * L) * ‖B‖ := by
      have h4L : 4 * L ≤ √((p : ℝ) * L) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
      nlinarith [norm_nonneg B]
    have habs : |⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace| ≤ 4 * √((p : ℝ) * L) * ‖B‖ := by
      linarith
    have hsq : (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2 ≤
        16 * (p : ℝ) * L * ‖B‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hpow
      calc (⟪Z j ω, B.toEuclideanLin (Z j ω)⟫ - B.trace) ^ 2
          ≤ (4 * √((p : ℝ) * L) * ‖B‖) ^ 2 := hpow
        _ = 16 * (√((p : ℝ) * L)) ^ 2 * ‖B‖ ^ 2 := by ring
        _ = 16 * (p : ℝ) * L * ‖B‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    exact (min_eq_left hsq).symm
  rw [Finset.sum_congr rfl hpt]
  exact (mem_quadSqTruncGoodEvent_iff z Sigma Z ω).mp htrunc k l hkl

/-- Deterministic `ℓ₂` bound `(4 * |G_l| + 38 * (log n) ^ 2) * p * ‖B‖ ^ 2` on centered squared
quadratic forms on `covSepGoodEvent ∩ quadSqTruncGoodEvent`. -/
theorem sum_sq_quad_sub_trace_le {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hn : 2 ≤ n) (hp_log : 99 * Real.log n ≤ (p : ℝ))
    (hcov : ω ∈ covSepGoodEvent z Sigma Z) (htrunc : ω ∈ quadSqTruncGoodEvent z Sigma Z)
    {k l : Fin K} (hkl : k ≠ l) :
    ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
      (4 * ((clusterFiber z l).card : ℝ) + 38 * (Real.log n) ^ 2) *
        (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 :=
  (mem_quadSqGoodEvent_iff z Sigma Z ω).mp
    (mem_quadSqGoodEvent_of_trunc z hSigma Z hn hp_log hcov htrunc) k l hkl

/-- Clean `5 * n * p * ‖B‖ ^ 2` bound on centered squared quadratic forms at arbitrary scale `L`
when `L ^ 2 ≤ (15 / 1000) * n` (or `L ^ 2 ≤ (1 / 49) * n`). -/
theorem sum_sq_quad_sub_trace_at_le_five_mul {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {L : ℝ} {ω : Ω}
    (hquad : ω ∈ quadSqGoodEventAt z Sigma Z L)
    (hL_sq : L ^ 2 ≤ (1 / 49 : ℝ) * (n : ℝ))
    {k l : Fin K} (hkl : k ≠ l) :
    ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
      5 * (n : ℝ) * (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := by
  have hbase := (mem_quadSqGoodEventAt_iff z Sigma Z L ω).mp hquad k l hkl
  have hcard_le : ((clusterFiber z l).card : ℝ) ≤ n := by
    exact_mod_cast (clusterFiber z l).card_le_univ.trans_eq (Fintype.card_fin n)
  have hcoef : 4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2 ≤ 5 * (n : ℝ) := by linarith
  calc ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2
      ≤ (4 * ((clusterFiber z l).card : ℝ) + 38 * L ^ 2) *
          ((p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) := by linarith
    _ ≤ (5 * (n : ℝ)) * ((p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 5 * (n : ℝ) * (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 := by ring

/-- Clean `5 * n * p * ‖B‖ ^ 2` bound on centered squared quadratic forms when
`(log n) ^ 2 ≤ (15 / 1000) * n`. -/
theorem sum_sq_quad_sub_trace_le_five_mul {Ω : Type*} {p n K : ℕ}
    (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    (Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)) {ω : Ω}
    (hquad : ω ∈ quadSqGoodEvent z Sigma Z)
    (hlog_sq : (Real.log n) ^ 2 ≤ (15 / 1000 : ℝ) * (n : ℝ))
    {k l : Fin K} (hkl : k ≠ l) :
    ∑ j ∈ clusterFiber z l,
        (⟪Z j ω, (relCovDiff (Sigma k) (Sigma l)).toEuclideanLin (Z j ω)⟫ -
          (relCovDiff (Sigma k) (Sigma l)).trace) ^ 2 ≤
      5 * (n : ℝ) * (p : ℝ) * ‖relCovDiff (Sigma k) (Sigma l)‖ ^ 2 :=
  sum_sq_quad_sub_trace_at_le_five_mul z Sigma Z hquad
    (hlog_sq.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n))) hkl

private lemma nullMeasurableSet_covSepGoodEvent {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) (Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) :
    NullMeasurableSet (covSepGoodEvent z Sigma Z) P := by
  let S₀ : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {x | ∀ k : Fin K, ∀ j : Fin n, k ≠ z j →
      covSepPairGood z Sigma (fun i (y : Fin n → EuclideanSpace ℝ (Fin p)) ↦ y i) k j x}
  have hS₀ : MeasurableSet S₀ := by
    have heq : S₀ = ⋂ k : Fin K, ⋂ j : Fin n,
        {x | k ≠ z j →
          covSepPairGood z Sigma (fun i (y : Fin n → EuclideanSpace ℝ (Fin p)) ↦ y i) k j x} := by
      ext x; simp [S₀]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hkj : k = z j
    · subst hkj; simp
    · simp only [hkj, Ne, not_false_eq_true, true_implies, covSepPairGood_def,
        clusterSampleMean_def]
      set B := relCovDiff (Sigma k) (Sigma (z j))
      set c := ((clusterFiber z (z j)).card : ℝ)
      have hc1 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |⟪x j, B.toEuclideanLin (x j)⟫ - B.trace| := by
        fun_prop
      have hc2 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |⟪c⁻¹ • ∑ i ∈ clusterFiber z (z j), x i, B.toEuclideanLin (x j)⟫| := by
        fun_prop
      have hc3 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
          |(∑ s ∈ clusterFiber z (z j), ⟪x s, B.toEuclideanLin (x s)⟫) - c * B.trace| := by
        fun_prop
      exact (isClosed_le hc1 continuous_const).measurableSet.inter
        ((isClosed_le hc2 continuous_const).measurableSet.inter
          (isClosed_le hc3 continuous_const).measurableSet)
  exact (aemeasurable_pi_iff.mpr fun i ↦ (hZ i).aemeasurable).nullMeasurableSet_preimage hS₀

/-- Complement failure probability bound for `covSepGoodEvent`: for `2 ≤ n`,
`P.real (covSepGoodEvent z Sigma Z)ᶜ ≤ 8 * K / n`. -/
theorem measureReal_covSepGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hn : 2 ≤ n) :
    P.real (covSepGoodEvent z Sigma Z)ᶜ ≤ 8 * (K : ℝ) / n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [probReal_compl_eq_one_sub₀ (nullMeasurableSet_covSepGoodEvent z Sigma hZ)]
  linarith [measureReal_covSepGoodEvent_ge z hSigma hindep hZ hn]

/-- High-probability bound for the untruncated `quadSqGoodEvent` when `2 ≤ n` and
`99 * log n ≤ p`. -/
theorem measureReal_quadSqGoodEvent_ge {Ω : Type*} [MeasurableSpace Ω] {p n K : ℕ}
    {P : Measure Ω} (z : Fin n → Fin K) {Sigma : Fin K → Matrix (Fin p) (Fin p) ℝ}
    (hSigma : ∀ k : Fin K, (Sigma k).PosDef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    (hn : 2 ≤ n) (hp_log : 99 * Real.log n ≤ (p : ℝ)) :
    1 - 8 * (K : ℝ) / n - (K : ℝ) ^ 2 * Real.exp (-(2 * Real.log n)) ≤
      P.real (quadSqGoodEvent z Sigma Z) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub_compl : (quadSqGoodEvent z Sigma Z)ᶜ ⊆
      (covSepGoodEvent z Sigma Z)ᶜ ∪ (quadSqTruncGoodEvent z Sigma Z)ᶜ := by
    intro ω hω
    by_cases hcov : ω ∈ covSepGoodEvent z Sigma Z
    · by_cases htr : ω ∈ quadSqTruncGoodEvent z Sigma Z
      · exact False.elim (hω (mem_quadSqGoodEvent_of_trunc z hSigma Z hn hp_log hcov htr))
      · exact Or.inr htr
    · exact Or.inl hcov
  have hcompl_le : P.real (quadSqGoodEvent z Sigma Z)ᶜ ≤
      8 * (K : ℝ) / n + (K : ℝ) ^ 2 * Real.exp (-(2 * Real.log n)) :=
    (measureReal_mono hsub_compl).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_covSepGoodEvent_compl_le z hSigma hindep hZ hn)
        (measureReal_quadSqTruncGoodEvent_compl_le z hSigma hindep hZ hn)))
  have huniv : (1 : ℝ) ≤ P.real (quadSqGoodEvent z Sigma Z) +
      P.real (quadSqGoodEvent z Sigma Z)ᶜ :=
    probReal_univ (μ := P) ▸ (measureReal_mono (Set.union_compl_self _).ge).trans
      (measureReal_union_le _ _)
  linarith

end TruncatedBernsteinQuadSq

end Papers.arxiv_2209_15097

end
