module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.CharacterizationSeries
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Large-Height Gaussian CLT, Mixture Approximation, and Crossover (`arXiv:2202.10363v1`)

This module formalizes the second half of Section 4 (`Content/Characterization.tex`, lines 14–62)
of Reza Aghazadeh Ayoubi and Umberto Spagnolini, *Performance of dense wireless networks in 5G and
beyond using stochastic geometry* (`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.norm_charFun_ucaSectored_sub_gaussianReal_le`,
  `Papers.arxiv_2202_10363.tendsto_charFun_standardized_ucaSectored_atTop`: explicit finite-`h`
  cubic remainder bound against `gaussianReal μ_h σ_h²` and exact `h → ∞` standardized Gaussian
  CLT limit (`Characterization.tex:15–17`).
- `Papers.arxiv_2202_10363.xiWeightGaussian`, `Papers.arxiv_2202_10363.xiWeightStable`,
  `Papers.arxiv_2202_10363.heavisideSwitch`, `Papers.arxiv_2202_10363.xiApproxMixture`,
  `Papers.arxiv_2202_10363.psiApproxDecomposable`,
  `Papers.arxiv_2202_10363.psiApproxDecomposable_eq_exp_xiApproxMixture`,
  `Papers.arxiv_2202_10363.xiWeightGaussian_eq_mean_var`: two-regime Gaussian–stable mixture
  approximation (`eq:MixtureDist`, `eq:WeightGaussian`, `eq:Weight`, `eq:DecomposableCF`).
- `Papers.arxiv_2202_10363.xiSeriesTerm`, `Papers.arxiv_2202_10363.xiSeriesTermPaper`,
  `Papers.arxiv_2202_10363.xiSeries_eq_tsum_xiSeriesTerm`,
  `Papers.arxiv_2202_10363.erratum_seriesTerm_gain_power`,
  `Papers.arxiv_2202_10363.erratum_crossover_complex_eq_only_zero`,
  `Papers.arxiv_2202_10363.omegaBar`,
  `Papers.arxiv_2202_10363.norm_xiSeriesTerm_two_eq_three_iff_omegaBar`,
  `Papers.arxiv_2202_10363.erratum_omegaBar_h10_vs_h20`: series-term and crossover-frequency
  errata (`Characterization.tex:52, 55`) together with the sharp modulus crossover `ω̄`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/Characterization.tex` (`sec:InterfCharact`): large-`h` Gaussian CLT, `eq:MixtureDist`,
  `eq:WeightGaussian`, `eq:Weight`, `eq:DecomposableCF`, `S_i(ω)`, and `ω̄` (`Fig. 12`
  `Charac_Point.eps.png`).

## Formalization Notes

- `Content/Characterization.tex:52` places `G_avg^{(i)}` inside `(...)^i`, raising the `2i`-th
  mean gain to the `i`-th power rather than keeping `G_avg^{(i)}` linear outside
  (`erratum_seriesTerm_gain_power`).
- `Content/Characterization.tex:55` states `S_2(ω) = S_3(ω) / β̄²` in `ℂ`, which holds only at
  `ω = 0` because `S_2(ω)` is real and `S_3(ω)` is purely imaginary; the intended magnitude balance
  `‖S_2(ω)‖ = ‖S_3(ω)‖ / β̄²` uniquely yields `ω̄ = 3(3 - α)/(2 - α) · h^{2b} · G_avg^{(2)} /
  G_avg^{(3)}` (`norm_xiSeriesTerm_two_eq_three_iff_omegaBar`). Moreover, `Characterization.tex:55`
  prints `h = {2, 5, 10, 100}m` for `ω̄ = {32, 355, 13070, 858160}`, whereas Fig. 12 uses `h = 20m`
  (`ω̄ ≈ 13124`, vs `< 2200` at `h = 10m`; `erratum_omegaBar_h10_vs_h20`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2202_10363

/-! ### Large-height cubic remainder bound and Gaussian CLT (`Characterization.tex:15`) -/

/-- Cubic-and-higher tail of `π b⁻¹ λ Ξ'(b⁻¹, ω)` beyond the quadratic variance term. -/
private def xiCubicTail {K : ℕ} (lam b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑ k : Fin K, ∑' j : ℕ,
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
      (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
      (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3)

private lemma scaled_xiPrimeSeries_eq_var_add_tail {K : ℕ} {lam b h βSq : ℝ} (hb : 1 < b)
    (hh : h ≠ 0) (Gc : Fin K → ℝ) (ω : ℝ) :
    ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiPrimeSeries b⁻¹ b h βSq Gc ω =
      -((ucaInterferenceVariance lam b h βSq (sectoredMeanPowerGain Gc 2) * ω ^ 2 / 2 : ℝ) : ℂ) +
        xiCubicTail lam b h βSq Gc ω := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hsplit : ∀ k : Fin K,
      (∑' i : ℕ, (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 2 : ℂ) - (b⁻¹ : ℝ)) /
          (((i + 2 : ℂ) - (b⁻¹ : ℝ)) * (((i + 2).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 2)) =
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - (b⁻¹ : ℝ)) /
          (((2 : ℂ) - (b⁻¹ : ℝ)) * ((2 : ℕ).factorial : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ 2 +
          ∑' j : ℕ, (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
            (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3) := by
    intro k
    have hs := xiSeries_term_summable_shifted (α := b⁻¹) (b := b) (h := h) (βSq := βSq)
      (g := Gc k) (ω := ω) hα1 hh (m := 2) (by decide)
    have hsp := tsum_nat_split hs
    refine hsp.trans (congrArg₂ (· + ·) ?_ (tsum_congr fun j ↦ ?_))
    · simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat, Complex.ofReal_natCast]
    · push_cast
      ring_nf
  rw [xiPrimeSeries_def]
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  have h_quad :
      ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * (((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K,
          (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - (b⁻¹ : ℝ)) /
            (((2 : ℂ) - (b⁻¹ : ℝ)) * ((2 : ℕ).factorial : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ 2) =
        -((ucaInterferenceVariance lam b h βSq (sectoredMeanPowerGain Gc 2) * ω ^ 2 / 2 : ℝ) :
          ℂ) := by
    have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
    have hpow : (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - ((b⁻¹ : ℝ) : ℂ))) =
        (((h ^ 2) ^ (1 - 2 * b) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) - ((b⁻¹ : ℝ) : ℂ) = ((2 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hr.le]
      congr 1
      rw [Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b),
        ← Real.rpow_neg (Real.rpow_nonneg (sq_nonneg h) b), ← Real.rpow_mul (sq_nonneg h)]
      congr 1
      field_simp [hb0.ne']
      ring
    have hsum_k :
        (∑ k : Fin K, (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - (b⁻¹ : ℝ)) /
            (((2 : ℂ) - (b⁻¹ : ℝ)) * ((2 : ℕ).factorial : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ 2) =
          -((((h ^ 2) ^ (1 - 2 * b) : ℝ) : ℂ) / (2 * ((2 : ℂ) - (b⁻¹ : ℝ))) *
            (ω : ℂ) ^ 2 * (βSq : ℂ) ^ 2 * ∑ k : Fin K, ((Gc k ^ 4 : ℝ) : ℂ)) := by
      have hterm : ∀ k : Fin K,
          (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - (b⁻¹ : ℝ)) /
              (((2 : ℂ) - (b⁻¹ : ℝ)) * ((2 : ℕ).factorial : ℂ))) *
              (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ 2 =
            -((((h ^ 2) ^ (1 - 2 * b) : ℝ) : ℂ) / (2 * ((2 : ℂ) - (b⁻¹ : ℝ))) *
              (ω : ℂ) ^ 2 * (βSq : ℂ) ^ 2) * ((Gc k ^ 4 : ℝ) : ℂ) := by
        intro k
        rw [hpow, mul_pow, mul_pow, mul_pow, Complex.I_sq]
        have h2f : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
        rw [h2f]
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, neg_mul]
    rw [hsum_k, ucaInterferenceVariance_def, sectoredMeanPowerGain_two]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [h_quad]
  congr 1
  rw [xiCubicTail, Complex.ofReal_div, div_eq_mul_inv, ← Complex.ofReal_inv]
  exact (mul_assoc _ _ _).symm

private lemma six_mul_factorial_le_add_three (j : ℕ) : 6 * j ! ≤ (j + 3)! := by
  induction j with
  | zero => decide
  | succ k ih =>
    rw [Nat.factorial_succ (k + 3), Nat.factorial_succ k]
    nlinarith

private lemma norm_xiCubicTail_le {K : ℕ} (hK : 0 < K) {lam b h βSq : ℝ} (hlam : 0 ≤ lam)
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βSq) (Gc : Fin K → ℝ) (ω : ℝ) :
    ‖xiCubicTail lam b h βSq Gc ω‖ ≤
      (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) *
        (|ω| * βSq * (∑ k : Fin K, Gc k ^ 2)) ^ 3 *
        Real.exp (|ω| * βSq * (∑ k : Fin K, Gc k ^ 2) / (h ^ 2) ^ b) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  let r : ℝ := ((h ^ 2) ^ b)⁻¹
  have hr : 0 < r := inv_rpow_pos_of_ne hh
  let M : ℝ := ∑ k : Fin K, Gc k ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr3 : r ^ (3 - b⁻¹) = (h ^ 2) ^ (1 - 3 * b) := by
    dsimp only [r]
    rw [Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b),
      ← Real.rpow_neg (Real.rpow_nonneg (sq_nonneg h) b), ← Real.rpow_mul (sq_nonneg h)]
    congr 1
    field_simp [hb0.ne']
    ring
  let Cterm : ℝ := (h ^ 2) ^ (1 - 3 * b) / 12 * (|ω| * βSq * M) ^ 3
  have hCterm_nn : 0 ≤ Cterm := by
    have hpow := Real.rpow_nonneg (sq_nonneg h) (1 - 3 * b)
    positivity
  have h_each_k : ∀ k : Fin K,
      ‖∑' j : ℕ, ((((r : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
          (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3))‖ ≤
        Cterm * Real.exp (r * (|ω| * βSq * M)) := by
    intro k
    have hs : Summable fun j : ℕ ↦
        ((((r : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
          (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3)) := by
      simpa [r] using xiSeries_term_summable_shifted (α := b⁻¹) (b := b) (h := h) (βSq := βSq)
        (g := Gc k) (ω := ω) hα1 hh (m := 3) (by decide)
    have hGk : Gc k ^ 2 ≤ M :=
      Finset.single_le_sum (fun m _ ↦ sq_nonneg (Gc m)) (Finset.mem_univ k)
    have h_bd : ∀ j : ℕ,
        ‖((((r : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
            (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3))‖ ≤
          Cterm * ((r * (|ω| * βSq * M)) ^ j / (j ! : ℝ)) := by
      intro j
      have hden_ge : (2 : ℝ) ≤ (j : ℝ) + 3 - b⁻¹ := by
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hden_pos : 0 < (j : ℝ) + 3 - b⁻¹ := by linarith
      have hden_C : ‖((j + 3 : ℂ) - (b⁻¹ : ℝ))‖ = (j : ℝ) + 3 - b⁻¹ := by
        rw [show ((j + 3 : ℂ) - (b⁻¹ : ℝ)) = ((((j : ℝ) + 3 - b⁻¹ : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hr_norm : ‖(r : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ))‖ = r ^ (3 - b⁻¹) * r ^ j := by
        rw [show ((j + 3 : ℂ) - (b⁻¹ : ℝ)) = ((((j : ℕ) + (3 - b⁻¹) : ℝ) : ℂ)) by
          push_cast; ring, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re,
          Real.rpow_add hr, Real.rpow_natCast]
        ring
      have hfac_C : ‖(((j + 3).factorial : ℝ) : ℂ)‖ = ((j + 3).factorial : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have harg_norm :
          ‖(Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3)‖ =
            (|ω| * βSq * Gc k ^ 2) ^ (j + 3) := by
        simp only [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hβ, sq_abs, mul_assoc]
      have h_inv_den : ((j : ℝ) + 3 - b⁻¹)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hden_ge
      have h_fac_le : (6 * (j ! : ℝ)) ≤ ((j + 3).factorial : ℝ) := by
        exact_mod_cast six_mul_factorial_le_add_three j
      have h_inv_fac : (((j + 3).factorial : ℝ))⁻¹ ≤ (6 * (j ! : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos j))) h_fac_le
      have harg_le : (|ω| * βSq * Gc k ^ 2) ^ (j + 3) ≤
          (|ω| * βSq * M) ^ 3 * (|ω| * βSq * M) ^ j := by
        rw [pow_add, mul_comm ((|ω| * βSq * M) ^ 3) _]
        gcongr
      rw [norm_mul, norm_div, norm_mul, hr_norm, hden_C, hfac_C, harg_norm, div_eq_mul_inv, mul_inv]
      calc
        r ^ (3 - b⁻¹) * r ^ j * (((j : ℝ) + 3 - b⁻¹)⁻¹ * ((j + 3).factorial : ℝ)⁻¹) *
              (|ω| * βSq * Gc k ^ 2) ^ (j + 3)
            ≤ r ^ (3 - b⁻¹) * r ^ j * (2⁻¹ * (6 * (j ! : ℝ))⁻¹) *
                ((|ω| * βSq * M) ^ 3 * (|ω| * βSq * M) ^ j) := by
              gcongr
        _ = (r ^ (3 - b⁻¹) / 12 * (|ω| * βSq * M) ^ 3) *
              ((r * (|ω| * βSq * M)) ^ j / (j ! : ℝ)) := by
              rw [mul_pow, mul_inv]
              ring
        _ = Cterm * ((r * (|ω| * βSq * M)) ^ j / (j ! : ℝ)) := by rw [hr3]
    have hs_rhs : Summable fun j : ℕ ↦ Cterm * ((r * (|ω| * βSq * M)) ^ j / (j ! : ℝ)) :=
      (Real.summable_pow_div_factorial _).mul_left Cterm
    have h_tsum_le := (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum h_bd hs_rhs)
    have h_exp : (∑' j : ℕ, Cterm * ((r * (|ω| * βSq * M)) ^ j / (j ! : ℝ))) =
        Cterm * Real.exp (r * (|ω| * βSq * M)) := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
        (NormedSpace.expSeries_div_hasSum_exp (r * (|ω| * βSq * M))).tsum_eq]
    exact h_tsum_le.trans_eq h_exp
  rw [xiCubicTail, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : ‖∑ k : Fin K, ∑' j : ℕ,
      ((((r : ℝ) : ℂ) ^ ((j + 3 : ℂ) - (b⁻¹ : ℝ)) /
        (((j + 3 : ℂ) - (b⁻¹ : ℝ)) * (((j + 3).factorial : ℝ) : ℂ))) *
        (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (j + 3))‖ ≤
      (K : ℝ) * (Cterm * Real.exp (r * (|ω| * βSq * M))) := by
    calc
      ‖∑ k : Fin K, _‖ ≤ ∑ k : Fin K, ‖∑' j : ℕ, _‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin K, Cterm * Real.exp (r * (|ω| * βSq * M)) :=
          Finset.sum_le_sum fun k _ ↦ h_each_k k
      _ = (K : ℝ) * (Cterm * Real.exp (r * (|ω| * βSq * M))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc
    Real.pi * b⁻¹ * lam / K * ‖∑ k : Fin K, _‖
        ≤ Real.pi * b⁻¹ * lam / K * ((K : ℝ) * (Cterm * Real.exp (r * (|ω| * βSq * M)))) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) * (|ω| * βSq * M) ^ 3 *
          Real.exp (|ω| * βSq * M / (h ^ 2) ^ b) := by
          dsimp only [Cterm, r]
          field_simp [hK0]

private lemma norm_exp_sub_exp_le_of_re_le_zero {A B : ℂ} (hA : A.re ≤ 0) (hB : B.re ≤ 0) :
    ‖Complex.exp A - Complex.exp B‖ ≤ ‖A - B‖ := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * (A - B) + B
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (γ s)) (Complex.exp (γ t) * (A - B)) t := by
    intro t _
    have hγ : HasDerivAt γ (A - B) t := by
      simpa [γ] using ((hasDerivAt_id t).ofReal_comp.mul_const (A - B)).add_const B
    exact hγ.cexp
  have hcont : Continuous fun s : ℝ ↦ Complex.exp (γ s) * (A - B) := by
    refine (Complex.continuous_exp.comp ?_).mul continuous_const
    exact (Complex.continuous_ofReal.mul continuous_const).add continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have h0 : Complex.exp (γ 0) = Complex.exp B := by simp [γ]
  have h1 : Complex.exp (γ 1) = Complex.exp A := by simp [γ]
  rw [h0, h1] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖A - B‖) fun t ht ↦ ?_).trans_eq
    ?_
  · rw [uIoc_of_le zero_le_one] at ht
    have hre : (γ t).re ≤ 0 := by
      simp only [γ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re]
      nlinarith [ht.1, ht.2]
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  · simp

/-- Explicit finite-`h` cubic remainder bound comparing the sectored UCA interference
characteristic function against `gaussianReal μ_h σ_h²` (`Characterization.tex:15`). -/
theorem norm_charFun_ucaSectored_sub_gaussianReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    let μh := meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1)
    let σSq := ucaInterferenceVariance lam b h βSq (sectoredMeanPowerGain Gc 2)
    let v : ℝ≥0 := ⟨σSq, ucaInterferenceVariance_nonneg hlam hb (sectoredMeanPowerGain_nonneg Gc 2)⟩
    ‖MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω -
        MeasureTheory.charFun (ProbabilityTheory.gaussianReal μh v) ω‖ ≤
      (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) *
        (|ω| * βSq * (∑ k : Fin K, Gc k ^ 2)) ^ 3 *
        Real.exp (|ω| * βSq * (∑ k : Fin K, Gc k ^ 2) / (h ^ 2) ^ b) := by
  intro μh σSq v
  let _ := hP.isProbabilityMeasure
  let _ : IsProbabilityMeasure (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_losInterference hP.measurable b h
      (measurable_sectorArrayGain Gc) ⊤).aemeasurable).mpr hP.isProbabilityMeasure
  let A : ℂ := ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω
  let B : ℂ := (ω : ℂ) * (μh : ℂ) * Complex.I - ((v : ℝ) : ℂ) * (ω : ℂ) ^ 2 / 2
  have hcf_I : MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      Complex.exp A :=
    charFun_losInterference_ucaSectored_eq_exp_xiSeries hK hlam hb hh hβ hG_ne hP ω
  have hcf_G : MeasureTheory.charFun (ProbabilityTheory.gaussianReal μh v) ω = Complex.exp B :=
    ProbabilityTheory.charFun_gaussianReal ω
  have hA_re : A.re ≤ 0 := by
    rw [← Real.exp_le_one_iff, ← Complex.norm_exp, ← hcf_I]
    exact MeasureTheory.norm_charFun_le_one ω
  have hB_re : B.re ≤ 0 := by
    have hσ_nn : 0 ≤ (v : ℝ) := v.2
    have hB_eq : B = ((ω * μh : ℝ) : ℂ) * Complex.I - (((v : ℝ) * ω ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp only [B]
      push_cast
      ring
    have hre : B.re = -((v : ℝ) * ω ^ 2 / 2) := by
      rw [hB_eq, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Complex.ofReal_re,
        zero_sub]
    rw [hre]
    exact neg_nonpos.mpr (by positivity)
  have h_sub_eq : A - B = xiCubicTail lam b h βSq Gc ω := by
    have hv : (v : ℝ) = σSq := rfl
    dsimp only [A, B]
    rw [hv, show σSq = ucaInterferenceVariance lam b h βSq (sectoredMeanPowerGain Gc 2) from rfl,
      show μh = meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1) from rfl,
      scaled_xiSeries_eq_scaled_xiPrimeSeries_add_mean lam hb hh Gc ω,
      scaled_xiPrimeSeries_eq_var_add_tail hb hh Gc ω]
    push_cast
    ring
  rw [hcf_I, hcf_G]
  exact (norm_exp_sub_exp_le_of_re_le_zero hA_re hB_re).trans
    (h_sub_eq ▸ norm_xiCubicTail_le hK hlam hb hh hβ.le Gc ω)

private lemma charFun_map_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (_hX : Measurable X) (a s t : ℝ) :
    MeasureTheory.charFun ((P.map X).map (fun x : ℝ ↦ (x - a) / s)) t =
      Complex.exp (-Complex.I * ((t / s : ℝ) : ℂ) * (a : ℂ)) *
        MeasureTheory.charFun (P.map X) (t / s) := by
  have hcont_aff : Continuous fun x : ℝ ↦ (x - a) / s :=
    (continuous_id.sub continuous_const).div_const s
  have hcont_exp : ∀ u : ℝ, Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) :=
    fun u ↦ Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map hcont_aff.aemeasurable (hcont_exp t).aestronglyMeasurable,
    MeasureTheory.charFun_apply_real, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Standardized large-`h` Central Limit Theorem (`Characterization.tex:15`): for any fixed
frequency `ω : ℝ`, the characteristic function of the centered and variance-normalized aggregate
interference `(I_h - μ_h) / σ_h` converges to `charFun (gaussianReal 0 1) ω` as `h → ∞`. -/
theorem tendsto_charFun_standardized_ucaSectored_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b βSq : ℝ} (hlam : 0 < lam) (hb : 1 < b) (hβ : 0 < βSq)
    {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    Tendsto (fun h : ℝ ↦
        let μh := meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1)
        let σh := Real.sqrt (ucaInterferenceVariance lam b h βSq (sectoredMeanPowerGain Gc 2))
        MeasureTheory.charFun
          ((P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)).map
            (fun x ↦ (x - μh) / σh)) ω)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) ω)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let G2 : ℝ := sectoredMeanPowerGain Gc 2
  let k₀ : Fin K := ⟨0, hK⟩
  have hG2_pos : 0 < G2 := sectoredMeanPowerGain_pos (hG_ne k₀) 2
  let C2 : ℝ := Real.pi * lam * (b⁻¹ / (2 - b⁻¹)) * βSq ^ 2 * G2
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have h2α : 0 < 2 - b⁻¹ := by linarith
  have hC2_pos : 0 < C2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  let M : ℝ := ∑ k : Fin K, Gc k ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hev_eq : ∀ᶠ h in atTop,
      (let μh := meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1)
       let σh := Real.sqrt (ucaInterferenceVariance lam b h βSq G2)
       MeasureTheory.charFun
         ((P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)).map
           (fun x ↦ (x - μh) / σh)) ω) =
        Complex.exp (-((ω ^ 2 / 2 : ℝ) : ℂ) +
          xiCubicTail lam b h βSq Gc
            (ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h (hh : 0 < h)
    dsimp only
    let μh := meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1)
    let σSq := ucaInterferenceVariance lam b h βSq G2
    let σh := Real.sqrt σSq
    have hσSq_pos : 0 < σSq := ucaInterferenceVariance_pos hlam hb hh.ne' hβ.ne' hG2_pos
    have hσh_pos : 0 < σh := Real.sqrt_pos.mpr hσSq_pos
    have hσ_sq : σh ^ 2 = σSq := Real.sq_sqrt hσSq_pos.le
    rw [charFun_map_sub_div (measurable_losInterference hP.measurable b h
      (measurable_sectorArrayGain Gc) ⊤) μh σh ω,
      charFun_losInterference_ucaSectored_eq_exp_xiSeries hK hlam.le hb hh.ne' hβ hG_ne hP
        (ω / σh),
      ← Complex.exp_add, scaled_xiSeries_eq_scaled_xiPrimeSeries_add_mean lam hb hh.ne' Gc (ω / σh),
      scaled_xiPrimeSeries_eq_var_add_tail hb hh.ne' Gc (ω / σh)]
    congr 1
    have hvar_eq : σSq * (ω / σh) ^ 2 / 2 = ω ^ 2 / 2 := by
      rw [div_pow, ← hσ_sq]
      field_simp [hσh_pos.ne']
    change -Complex.I * ((ω / σh : ℝ) : ℂ) * (μh : ℂ) +
        (-((σSq * (ω / σh) ^ 2 / 2 : ℝ) : ℂ) + xiCubicTail lam b h βSq Gc (ω / σh) +
          Complex.I * ((ω / σh : ℝ) : ℂ) * (μh : ℂ)) =
      -((ω ^ 2 / 2 : ℝ) : ℂ) + xiCubicTail lam b h βSq Gc (ω / σh)
    rw [hvar_eq]
    ring
  have hσ_formula : ∀ h : ℝ, 0 < h →
      Real.sqrt (ucaInterferenceVariance lam b h βSq G2) = Real.sqrt C2 * h ^ (1 - 2 * b) := by
    intro h hh
    rw [ucaInterferenceVariance_def,
      show Real.pi * lam * (b⁻¹ / (2 - b⁻¹)) * (h ^ 2) ^ (1 - 2 * b) * βSq ^ 2 * G2 =
        C2 * ((h ^ (1 - 2 * b)) ^ 2) by
        rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le, ← Real.rpow_natCast (h ^ (1 - 2 * b)) 2,
          ← Real.rpow_mul hh.le, mul_comm (1 - 2 * b) ((2 : ℕ) : ℝ)]
        dsimp only [C2]
        ring,
      Real.sqrt_mul hC2_pos.le, Real.sqrt_sq (Real.rpow_nonneg hh.le _)]
  have hexp_arg : Tendsto
      (fun h : ℝ ↦ |ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M /
        (h ^ 2) ^ b)
      atTop (𝓝 0) := by
    let c := |ω| * βSq * M / Real.sqrt C2
    have hev : ∀ᶠ h in atTop,
        |ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M / (h ^ 2) ^ b =
          c * h⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      rw [hσ_formula h hh, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hC2_pos)
        (Real.rpow_pos_of_pos hh _)), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
      have hpow_comb : h ^ (1 - 2 * b) * h ^ ((2 : ℕ) * b) = h := by
        rw [← Real.rpow_add hh]
        norm_num
      dsimp only [c]
      calc
        |ω| / (Real.sqrt C2 * h ^ (1 - 2 * b)) * βSq * M / h ^ ((2 : ℕ) * b)
            = |ω| * βSq * M / Real.sqrt C2 / (h ^ (1 - 2 * b) * h ^ ((2 : ℕ) * b)) := by ring
        _ = (|ω| * βSq * M / Real.sqrt C2) * h⁻¹ := by rw [hpow_comb, div_eq_mul_inv]
    have hlim : Tendsto (fun h : ℝ ↦ c * h⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hpoly_arg : Tendsto
      (fun h : ℝ ↦ (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) *
        (|ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M) ^ 3)
      atTop (𝓝 0) := by
    let c := (Real.pi * b⁻¹ * lam / 12) * (|ω| * βSq * M / Real.sqrt C2) ^ 3
    have hev : ∀ᶠ h in atTop,
        (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) *
          (|ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M) ^ 3 =
          c * h⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
      rw [hσ_formula h hh, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr hC2_pos)
        (Real.rpow_pos_of_pos hh _)), ← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
      have h_cube : (h ^ (1 - 2 * b)) ^ 3 = h ^ (3 - 6 * b) := by
        rw [← Real.rpow_natCast (h ^ (1 - 2 * b)) 3, ← Real.rpow_mul hh.le]
        congr 1
        norm_num
        ring
      have h_pow_div : h ^ ((2 : ℕ) * (1 - 3 * b)) / h ^ (3 - 6 * b) = h⁻¹ := by
        rw [← Real.rpow_sub hh]
        norm_num
        rw [show 2 * (1 - 3 * b) - (3 - 6 * b) = -1 by ring, Real.rpow_neg_one]
      dsimp only [c]
      calc
        (Real.pi * b⁻¹ * lam / 12) * h ^ ((2 : ℕ) * (1 - 3 * b)) *
            (|ω| / (Real.sqrt C2 * h ^ (1 - 2 * b)) * βSq * M) ^ 3
            = (Real.pi * b⁻¹ * lam / 12) * (|ω| * βSq * M / Real.sqrt C2) ^ 3 *
                (h ^ ((2 : ℕ) * (1 - 3 * b)) / (h ^ (1 - 2 * b)) ^ 3) := by ring
        _ = c * h⁻¹ := by rw [h_cube, h_pow_div]
    have hlim : Tendsto (fun h : ℝ ↦ c * h⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have htail_norm : Tendsto
      (fun h : ℝ ↦ ‖xiCubicTail lam b h βSq Gc
        (ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2))‖)
      atTop (𝓝 0) := by
    have h_ub : Tendsto
        (fun h : ℝ ↦ (Real.pi * b⁻¹ * lam / 12) * (h ^ 2) ^ (1 - 3 * b) *
            (|ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M) ^ 3 *
          Real.exp (|ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)| * βSq * M /
            (h ^ 2) ^ b))
        atTop (𝓝 (0 * Real.exp 0)) := hpoly_arg.mul (Real.continuous_exp.continuousAt.tendsto.comp
      hexp_arg)
    rw [Real.exp_zero, mul_one] at h_ub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    exact norm_xiCubicTail_le hK hlam.le hb hh.ne' hβ.le Gc _
  have htail_zero : Tendsto
      (fun h : ℝ ↦ xiCubicTail lam b h βSq Gc
        (ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htail_norm
  have hcf_G : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) ω =
      Complex.exp (-((ω ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hcf_G]
  have hexp_lim : Tendsto
      (fun h : ℝ ↦ Complex.exp (-((ω ^ 2 / 2 : ℝ) : ℂ) +
        xiCubicTail lam b h βSq Gc
          (ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2))))
      atTop (𝓝 (Complex.exp (-((ω ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hsum : Tendsto
        (fun h : ℝ ↦ -((ω ^ 2 / 2 : ℝ) : ℂ) +
          xiCubicTail lam b h βSq Gc
            (ω / Real.sqrt (ucaInterferenceVariance lam b h βSq G2)))
        atTop (𝓝 (-((ω ^ 2 / 2 : ℝ) : ℂ) + 0)) := tendsto_const_nhds.add htail_zero
    rw [add_zero] at hsum
    exact Complex.continuous_exp.continuousAt.tendsto.comp hsum
  exact hexp_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-! ### Gaussian–stable mixture approximation (`eq:MixtureDist`–`eq:DecomposableCF`) -/

/-- Gaussian low-frequency exponent factor `W_1(ω)` (`eq:WeightGaussian`,
`Characterization.tex:26`). -/
def xiWeightGaussian (α b h βSq G1 G2 ω : ℝ) : ℂ :=
  (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - (α : ℂ)) / (1 - (α : ℂ))) *
      Complex.I * (ω : ℂ) * ((βSq * G1 : ℝ) : ℂ) -
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (2 - (α : ℂ)) / (2 * (2 - (α : ℂ)))) *
      ((ω ^ 2 * βSq ^ 2 * G2 : ℝ) : ℂ)

theorem xiWeightGaussian_def (α b h βSq G1 G2 ω : ℝ) :
    xiWeightGaussian α b h βSq G1 G2 ω =
      (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - (α : ℂ)) / (1 - (α : ℂ))) *
          Complex.I * (ω : ℂ) * ((βSq * G1 : ℝ) : ℂ) -
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (2 - (α : ℂ)) / (2 * (2 - (α : ℂ)))) *
          ((ω ^ 2 * βSq ^ 2 * G2 : ℝ) : ℂ) := by
  rfl

/-- Skewed `α`-stable high-frequency exponent factor `W_2(ω)` (`eq:Weight`,
`Characterization.tex:27`). -/
def xiWeightStable (α βSq Galpha ω : ℝ) : ℂ :=
  (-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) * ((βSq ^ α * Galpha : ℝ) : ℂ)

theorem xiWeightStable_def (α βSq Galpha ω : ℝ) :
    xiWeightStable α βSq Galpha ω =
      (-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
        ((βSq ^ α * Galpha : ℝ) : ℂ) := by
  rfl

/-- Heaviside regime-switching function `a(ω) = 1` for `ω < ω̄` and `0` otherwise
(`Characterization.tex:24`). -/
def heavisideSwitch (omegaBar ω : ℝ) : ℝ :=
  if ω < omegaBar then 1 else 0

theorem heavisideSwitch_def (omegaBar ω : ℝ) :
    heavisideSwitch omegaBar ω = if ω < omegaBar then 1 else 0 := by
  rfl

theorem heavisideSwitch_eq_one {omegaBar ω : ℝ} (hω : ω < omegaBar) :
    heavisideSwitch omegaBar ω = 1 := by
  simp [heavisideSwitch_def, hω]

theorem heavisideSwitch_eq_zero {omegaBar ω : ℝ} (hω : omegaBar ≤ ω) :
    heavisideSwitch omegaBar ω = 0 := by
  simp [heavisideSwitch_def, hω]

/-- Two-regime exponent mixture `Ξ(α, ω) ≈ W_1(ω) a(ω) + W_2(ω) (1 - a(ω))`
(`eq:MixtureDist`, `Characterization.tex:21`). -/
def xiApproxMixture (α b h βSq G1 G2 Galpha omegaBar ω : ℝ) : ℂ :=
  xiWeightGaussian α b h βSq G1 G2 ω * (heavisideSwitch omegaBar ω : ℂ) +
    xiWeightStable α βSq Galpha ω * ((1 - heavisideSwitch omegaBar ω : ℝ) : ℂ)

theorem xiApproxMixture_def (α b h βSq G1 G2 Galpha omegaBar ω : ℝ) :
    xiApproxMixture α b h βSq G1 G2 Galpha omegaBar ω =
      xiWeightGaussian α b h βSq G1 G2 ω * (heavisideSwitch omegaBar ω : ℂ) +
        xiWeightStable α βSq Galpha ω * ((1 - heavisideSwitch omegaBar ω : ℝ) : ℂ) := by
  rfl

/-- Decomposable characteristic-function approximation (`eq:DecomposableCF`,
`Characterization.tex:31`): `exp(π α λ W_1(ω) a(ω)) * exp(π α λ W_2(ω) (1 - a(ω)))`. -/
def psiApproxDecomposable (lam α b h βSq G1 G2 Galpha omegaBar ω : ℝ) : ℂ :=
  Complex.exp (((Real.pi * α * lam : ℝ) : ℂ) * xiWeightGaussian α b h βSq G1 G2 ω *
      (heavisideSwitch omegaBar ω : ℂ)) *
    Complex.exp (((Real.pi * α * lam : ℝ) : ℂ) * xiWeightStable α βSq Galpha ω *
      ((1 - heavisideSwitch omegaBar ω : ℝ) : ℂ))

theorem psiApproxDecomposable_def (lam α b h βSq G1 G2 Galpha omegaBar ω : ℝ) :
    psiApproxDecomposable lam α b h βSq G1 G2 Galpha omegaBar ω =
      Complex.exp (((Real.pi * α * lam : ℝ) : ℂ) * xiWeightGaussian α b h βSq G1 G2 ω *
          (heavisideSwitch omegaBar ω : ℂ)) *
        Complex.exp (((Real.pi * α * lam : ℝ) : ℂ) * xiWeightStable α βSq Galpha ω *
          ((1 - heavisideSwitch omegaBar ω : ℝ) : ℂ)) := by
  rfl

/-- Equivalence of `eq:MixtureDist` and `eq:DecomposableCF` (`Characterization.tex:21, 31`). -/
theorem psiApproxDecomposable_eq_exp_xiApproxMixture (lam α b h βSq G1 G2 Galpha omegaBar ω : ℝ) :
    psiApproxDecomposable lam α b h βSq G1 G2 Galpha omegaBar ω =
      Complex.exp (((Real.pi * α * lam : ℝ) : ℂ) *
        xiApproxMixture α b h βSq G1 G2 Galpha omegaBar ω) := by
  rw [psiApproxDecomposable_def, xiApproxMixture_def, ← Complex.exp_add]
  congr 1
  ring

/-- Identification of the scaled low-frequency mixture weight `π b⁻¹ λ W_1(ω)` with the
Gaussian exponent `j ω μ_h - σ_h² ω² / 2` (`Characterization.tex:26`). -/
theorem xiWeightGaussian_eq_mean_var (lam : ℝ) {b h : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (βSq G1 G2 ω : ℝ) :
    ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiWeightGaussian b⁻¹ b h βSq G1 G2 ω =
      Complex.I * (ω : ℂ) * (meanLosInterferenceUCA lam b h βSq G1 : ℂ) -
        ((ucaInterferenceVariance lam b h βSq G2 * ω ^ 2 / 2 : ℝ) : ℂ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
  have hpow1 : (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - ((b⁻¹ : ℝ) : ℂ))) =
      (((h ^ 2) ^ (1 - b) : ℝ) : ℂ) := by
    rw [show 1 - ((b⁻¹ : ℝ) : ℂ) = ((1 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le]
    congr 1
    rw [Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b),
      ← Real.rpow_neg (Real.rpow_nonneg (sq_nonneg h) b), ← Real.rpow_mul (sq_nonneg h)]
    congr 1
    field_simp [hb0.ne']
    ring
  have hpow2 : (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (2 - ((b⁻¹ : ℝ) : ℂ))) =
      (((h ^ 2) ^ (1 - 2 * b) : ℝ) : ℂ) := by
    rw [show 2 - ((b⁻¹ : ℝ) : ℂ) = ((2 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le]
    congr 1
    rw [Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b),
      ← Real.rpow_neg (Real.rpow_nonneg (sq_nonneg h) b), ← Real.rpow_mul (sq_nonneg h)]
    congr 1
    field_simp [hb0.ne']
    ring
  rw [xiWeightGaussian_def, mul_sub, hpow1, hpow2, meanLosInterferenceUCA_def,
    ucaInterferenceVariance_def]
  have h1b : (1 - (b : ℂ)⁻¹) ≠ 0 := by
    rw [show (1 - (b : ℂ)⁻¹) = ((1 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hα1).ne'
  have h2b : (2 - (b : ℂ)⁻¹) ≠ 0 := by
    rw [show (2 - (b : ℂ)⁻¹) = ((2 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 2 - b⁻¹).ne'
  have hbm1 : ((b - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hb).ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  push_cast
  field_simp [h1b, h2b, hbm1, hbC]

/-! ### Series-term erratum, complex crossover, and sharp `ω̄` (`Characterization.tex:52, 55`) -/

/-- Repaired `i`-th series term `S_i(ω)` of `Ξ(α, ω)` with `G_avg^{(i)}` linear outside
`(j ω βSq)^i` (`Characterization.tex:9, 52`). -/
def xiSeriesTerm (i : ℕ) (α b h βSq Gavg_i ω : ℝ) : ℂ :=
  (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - α) /
    (((i : ℂ) - α) * ((i.factorial : ℝ) : ℂ))) *
    (Gavg_i : ℂ) * (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ i

theorem xiSeriesTerm_def (i : ℕ) (α b h βSq Gavg_i ω : ℝ) :
    xiSeriesTerm i α b h βSq Gavg_i ω =
      (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - α) /
        (((i : ℂ) - α) * ((i.factorial : ℝ) : ℂ))) *
        (Gavg_i : ℂ) * (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ i := by
  rfl

/-- Literal `S_i(ω)` printed in `Characterization.tex:52`, which places `G_avg^{(i)}` inside
`(j ω βSq G_avg^{(i)})^i`. -/
def xiSeriesTermPaper (i : ℕ) (α b h βSq Gavg_i ω : ℝ) : ℂ :=
  (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - α) /
    (((i : ℂ) - α) * ((i.factorial : ℝ) : ℂ))) *
    (Complex.I * (ω : ℂ) * (βSq : ℂ) * (Gavg_i : ℂ)) ^ i

theorem xiSeriesTermPaper_def (i : ℕ) (α b h βSq Gavg_i ω : ℝ) :
    xiSeriesTermPaper i α b h βSq Gavg_i ω =
      (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - α) /
        (((i : ℂ) - α) * ((i.factorial : ℝ) : ℂ))) *
        (Complex.I * (ω : ℂ) * (βSq : ℂ) * (Gavg_i : ℂ)) ^ i := by
  rfl

private lemma sum_inv_mul_const_mul_pow {K : ℕ} (c w : ℂ) (g : Fin K → ℝ) (n : ℕ) :
    ∑ k : Fin K, ((K : ℝ)⁻¹ : ℂ) * (c * (w * ((g k ^ 2 : ℝ) : ℂ)) ^ n) =
      c * (((∑ k : Fin K, ((g k ^ 2) ^ n : ℝ)) / K : ℝ) : ℂ) * w ^ n := by
  have h : ∀ k : Fin K, ((K : ℝ)⁻¹ : ℂ) * (c * (w * ((g k ^ 2 : ℝ) : ℂ)) ^ n) =
      (c * ((K : ℝ)⁻¹ : ℂ) * w ^ n) * (((g k ^ 2) ^ n : ℝ) : ℂ) := fun k ↦ by
    rw [mul_pow, ← Complex.ofReal_pow]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  ring

private lemma summable_and_sum_tsum_eq {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ k ∈ s, Summable (f k)) :
    Summable (fun n : ℕ ↦ ∑ k ∈ s, f k n) ∧
      (∑ k ∈ s, ∑' n : ℕ, f k n) = ∑' n : ℕ, ∑ k ∈ s, f k n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert a s ha ih =>
    rcases ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) with ⟨hs_sum, ih_eq⟩
    have ha_sum := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simpa only [Finset.sum_insert ha] using ha_sum.add hs_sum
    · rw [Finset.sum_insert ha, ih_eq, ← ha_sum.tsum_add hs_sum]
      simp_rw [Finset.sum_insert ha]

/-- Exact identification showing `xiSeries b⁻¹ b h βSq Gc ω` is the `tsum` of
`xiSeriesTerm (i + 1) b⁻¹ b h βSq (sectoredMeanPowerGain Gc (i + 1)) ω`. -/
theorem xiSeries_eq_tsum_xiSeriesTerm {K : ℕ} (_hK : 0 < K) {b h βSq : ℝ} (hb : 1 < b)
    (hh : h ≠ 0) (Gc : Fin K → ℝ) (ω : ℝ) :
    xiSeries b⁻¹ b h βSq Gc ω =
      ∑' i : ℕ, xiSeriesTerm (i + 1) b⁻¹ b h βSq (sectoredMeanPowerGain Gc (i + 1)) ω := by
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hsum : ∀ k : Fin K, Summable fun i : ℕ ↦
      (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - (b⁻¹ : ℝ)) /
        (((i + 1 : ℂ) - (b⁻¹ : ℝ)) * (((i + 1).factorial : ℝ) : ℂ))) *
        (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
    intro k
    simpa using xiSeries_term_summable_shifted hα1 hh (m := 1) le_rfl
  rw [xiSeries_def, Finset.mul_sum]
  simp_rw [← tsum_mul_left]
  rw [(summable_and_sum_tsum_eq Finset.univ fun k _ ↦ (hsum k).mul_left ((K : ℝ)⁻¹ : ℂ)).2]
  refine tsum_congr fun i ↦ ?_
  rw [xiSeriesTerm_def, show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; rfl,
    sectoredMeanPowerGain_natCast]
  have hcast : ((i + 1 : ℕ) : ℂ) = (i : ℂ) + 1 := by push_cast; rfl
  rw [hcast]
  exact sum_inv_mul_const_mul_pow
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (((i : ℂ) + 1) - (b⁻¹ : ℝ)) /
      ((((i : ℂ) + 1) - (b⁻¹ : ℝ)) * (((i + 1).factorial : ℝ) : ℂ)))
    (Complex.I * (ω : ℂ) * (βSq : ℂ)) Gc (i + 1)

/-- Erratum (`Characterization.tex:52`): `xiSeriesTermPaper` raises `G_avg^{(i)}` to the `i`-th
power `(G_avg^{(i)})^i`, so it disagrees with the true term `xiSeriesTerm` whenever `2 ≤ i`,
`G_avg^{(i)} ∉ {0, 1}`, and `ω ≠ 0`. -/
theorem erratum_seriesTerm_gain_power {i : ℕ} (hi : 2 ≤ i) {b h βSq Gavg_i ω : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hβ : βSq ≠ 0) (hω : ω ≠ 0) (hG0 : Gavg_i ≠ 0)
    (hG1 : Gavg_i ≠ 1) (hG_nonneg : 0 ≤ Gavg_i) :
    xiSeriesTermPaper i b⁻¹ b h βSq Gavg_i ω ≠ xiSeriesTerm i b⁻¹ b h βSq Gavg_i ω := by
  intro heq
  rw [xiSeriesTermPaper_def, xiSeriesTerm_def] at heq
  have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
  have hrC : ((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcpow_ne : ((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - (b⁻¹ : ℝ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hrC)
  have hden_ne : (((i : ℂ) - (b⁻¹ : ℝ)) * ((i.factorial : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero ?_
      (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)))
    have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have h_pos : (0 : ℝ) < (i : ℝ) - b⁻¹ := by
      have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    rw [show (i : ℂ) - (b⁻¹ : ℝ) = (((i : ℝ) - b⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr h_pos.ne'
  have hpref_ne : ((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i : ℂ) - (b⁻¹ : ℝ)) /
      (((i : ℂ) - (b⁻¹ : ℝ)) * ((i.factorial : ℝ) : ℂ)) ≠ 0 :=
    div_ne_zero hcpow_ne hden_ne
  have hiob_ne : (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ i ≠ 0 :=
    pow_ne_zero i (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
      (Complex.ofReal_ne_zero.mpr hβ))
  have h_pow : (Complex.I * (ω : ℂ) * (βSq : ℂ) * (Gavg_i : ℂ)) ^ i =
      (Gavg_i : ℂ) ^ i * (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ i := by
    rw [mul_pow]
    ring
  rw [h_pow, mul_assoc _ (Gavg_i : ℂ) _] at heq
  have hG_pow : (Gavg_i : ℂ) ^ i = (Gavg_i : ℂ) :=
    mul_right_cancel₀ hiob_ne (mul_left_cancel₀ hpref_ne heq)
  have hG_real : Gavg_i ^ i = Gavg_i := by exact_mod_cast hG_pow
  rcases eq_or_lt_of_le hG_nonneg with rfl | hG_pos
  · exact hG0 rfl
  · have hG_ne_one : Gavg_i < 1 ∨ 1 < Gavg_i := lt_or_gt_of_ne hG1
    rcases hG_ne_one with hlt | hgt
    · have hp : Gavg_i ^ i < Gavg_i := by
        calc
          Gavg_i ^ i ≤ Gavg_i ^ 2 := pow_le_pow_of_le_one hG_pos.le hlt.le hi
          _ = Gavg_i * Gavg_i := sq _
          _ < Gavg_i * 1 := mul_lt_mul_of_pos_left hlt hG_pos
          _ = Gavg_i := mul_one _
      exact hp.ne hG_real
    · have hp : Gavg_i < Gavg_i ^ i := by
        calc
          Gavg_i = Gavg_i * 1 := (mul_one _).symm
          _ < Gavg_i * Gavg_i := mul_lt_mul_of_pos_left hgt hG_pos
          _ = Gavg_i ^ 2 := (sq _).symm
          _ ≤ Gavg_i ^ i := pow_le_pow_right₀ hgt.le hi
      exact hp.ne' hG_real

/-- Erratum (`Characterization.tex:55`): solving `S_2(ω) = S_3(ω) / βSq` in `ℂ` holds only at
`ω = 0` because `S_2(ω)` is real and `S_3(ω)` is purely imaginary. -/
theorem erratum_crossover_complex_eq_only_zero {b h βSq G2 G3 : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hβ : 0 < βSq) (hG2 : 0 < G2) (_hG3 : 0 < G3) (ω : ℝ) :
    xiSeriesTerm 2 b⁻¹ b h βSq G2 ω = xiSeriesTerm 3 b⁻¹ b h βSq G3 ω / (βSq : ℂ) ↔ ω = 0 := by
  constructor
  · intro heq
    by_contra hω
    have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
    have hS2_real : (xiSeriesTerm 2 b⁻¹ b h βSq G2 ω).re ≠ 0 := by
      rw [xiSeriesTerm_def, Nat.cast_ofNat]
      have h2_pos : (0 : ℝ) < (2 : ℝ) - b⁻¹ := by linarith
      have hr2 : ((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - ((b⁻¹ : ℝ) : ℂ)) =
          (((((h ^ 2) ^ b)⁻¹ ^ ((2 : ℝ) - b⁻¹) : ℝ) : ℂ)) := by
        rw [show (2 : ℂ) - ((b⁻¹ : ℝ) : ℂ) = ((2 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hr.le]
      have hI2 : (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ 2 = -((ω ^ 2 * βSq ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [hr2, hI2]
      have h_simp :
          (((((h ^ 2) ^ b)⁻¹ ^ ((2 : ℝ) - b⁻¹) : ℝ) : ℂ) /
              (((2 : ℂ) - ((b⁻¹ : ℝ) : ℂ)) * ((Nat.factorial 2 : ℝ) : ℂ))) * (G2 : ℂ) *
              -((ω ^ 2 * βSq ^ 2 : ℝ) : ℂ) =
            ((-(((h ^ 2) ^ b)⁻¹ ^ ((2 : ℝ) - b⁻¹) / ((2 - b⁻¹) * 2) * G2 *
              (ω ^ 2 * βSq ^ 2)) : ℝ) : ℂ) := by
        have h2f : ((Nat.factorial 2 : ℝ) : ℂ) = 2 := by norm_num
        rw [h2f]
        push_cast
        ring
      rw [h_simp, Complex.ofReal_re]
      have hpow_pos : 0 < ((h ^ 2) ^ b)⁻¹ ^ ((2 : ℝ) - b⁻¹) := Real.rpow_pos_of_pos hr _
      have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      have hβ2 : 0 < βSq ^ 2 := sq_pos_of_ne_zero hβ.ne'
      exact neg_ne_zero.mpr (by positivity)
    have hS3_re : (xiSeriesTerm 3 b⁻¹ b h βSq G3 ω / (βSq : ℂ)).re = 0 := by
      rw [xiSeriesTerm_def, Nat.cast_ofNat]
      have hr3 : ((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((3 : ℂ) - ((b⁻¹ : ℝ) : ℂ)) =
          (((((h ^ 2) ^ b)⁻¹ ^ ((3 : ℝ) - b⁻¹) : ℝ) : ℂ)) := by
        rw [show (3 : ℂ) - ((b⁻¹ : ℝ) : ℂ) = ((3 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hr.le]
      have hI3 : (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ 3 =
          -(((ω ^ 3 * βSq ^ 3 : ℝ) : ℂ) * Complex.I) := by
        calc
          (Complex.I * (ω : ℂ) * (βSq : ℂ)) ^ 3 =
              (Complex.I ^ 2 * Complex.I) * (ω : ℂ) ^ 3 * (βSq : ℂ) ^ 3 := by ring
          _ = -(((ω ^ 3 * βSq ^ 3 : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.I_sq]; push_cast; ring
      rw [hr3, hI3]
      have h_pure :
          ((((((h ^ 2) ^ b)⁻¹ ^ ((3 : ℝ) - b⁻¹) : ℝ) : ℂ) /
              (((3 : ℂ) - ((b⁻¹ : ℝ) : ℂ)) * ((Nat.factorial 3 : ℝ) : ℂ))) * (G3 : ℂ) *
              -(((ω ^ 3 * βSq ^ 3 : ℝ) : ℂ) * Complex.I)) / (βSq : ℂ) =
            (((-(((h ^ 2) ^ b)⁻¹ ^ ((3 : ℝ) - b⁻¹) / ((3 - b⁻¹) * 6) * G3 *
              (ω ^ 3 * βSq ^ 3) / βSq) : ℝ) : ℂ) * Complex.I) := by
        have h3f : ((Nat.factorial 3 : ℝ) : ℂ) = 6 := by norm_num
        rw [h3f]
        push_cast
        ring
      rw [h_pure, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    exact hS2_real (by rw [heq, hS3_re])
  · rintro rfl
    simp [xiSeriesTerm_def]

/-- Sharp crossover frequency `ω̄ = 3(3 - α)/(2 - α) · (h²)^b · (G_avg^{(2)} / G_avg^{(3)})`
(`Characterization.tex:55`, Fig. 12). -/
def omegaBar (α b h G2 G3 : ℝ) : ℝ :=
  3 * (3 - α) / (2 - α) * (h ^ 2) ^ b * (G2 / G3)

theorem omegaBar_def (α b h G2 G3 : ℝ) :
    omegaBar α b h G2 G3 = 3 * (3 - α) / (2 - α) * (h ^ 2) ^ b * (G2 / G3) := by
  rfl

theorem omegaBar_pos {b h G2 G3 : ℝ} (hb : 1 < b) (hh : h ≠ 0) (hG2 : 0 < G2) (hG3 : 0 < G3) :
    0 < omegaBar b⁻¹ b h G2 G3 := by
  rw [omegaBar_def]
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have h2α : 0 < 2 - b⁻¹ := by linarith
  have h3α : 0 < 3 - b⁻¹ := by linarith
  have hpow : 0 < (h ^ 2) ^ b := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) b
  positivity

/-- For `ω > 0`, the magnitude balance `‖S_2(ω)‖ = ‖S_3(ω)‖ / βSq` holds if and only if
`ω = omegaBar b⁻¹ b h G2 G3`. -/
theorem norm_xiSeriesTerm_two_eq_three_iff_omegaBar {b h βSq G2 G3 : ℝ} (hb : 1 < b)
    (hh : h ≠ 0) (hβ : 0 < βSq) (hG2 : 0 < G2) (hG3 : 0 < G3) {ω : ℝ} (hω : 0 < ω) :
    ‖xiSeriesTerm 2 b⁻¹ b h βSq G2 ω‖ = ‖xiSeriesTerm 3 b⁻¹ b h βSq G3 ω‖ / βSq ↔
      ω = omegaBar b⁻¹ b h G2 G3 := by
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
  have h2α : 0 < 2 - b⁻¹ := by linarith
  have h3α : 0 < 3 - b⁻¹ := by linarith
  have hnorm2 : ‖xiSeriesTerm 2 b⁻¹ b h βSq G2 ω‖ =
      ((h ^ 2) ^ b)⁻¹ ^ (2 - b⁻¹) / ((2 - b⁻¹) * 2) * G2 * (ω ^ 2 * βSq ^ 2) := by
    rw [xiSeriesTerm_def, Nat.cast_ofNat, norm_mul, norm_mul, norm_div, norm_mul,
      show (2 : ℂ) - ((b⁻¹ : ℝ) : ℂ) = ((2 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg h2α.le,
      Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg hG2.le]
    simp only [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω, abs_of_pos hβ]
    have h2f : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [h2f]
    ring
  have hnorm3 : ‖xiSeriesTerm 3 b⁻¹ b h βSq G3 ω‖ =
      ((h ^ 2) ^ b)⁻¹ ^ (3 - b⁻¹) / ((3 - b⁻¹) * 6) * G3 * (ω ^ 3 * βSq ^ 3) := by
    rw [xiSeriesTerm_def, Nat.cast_ofNat, norm_mul, norm_mul, norm_div, norm_mul,
      show (3 : ℂ) - ((b⁻¹ : ℝ) : ℂ) = ((3 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re,
      Complex.norm_real, Real.norm_of_nonneg h3α.le,
      Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg hG3.le]
    simp only [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hω, abs_of_pos hβ]
    have h3f : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [h3f]
    ring
  have hr_split : ((h ^ 2) ^ b)⁻¹ ^ (3 - b⁻¹) =
      ((h ^ 2) ^ b)⁻¹ ^ (2 - b⁻¹) * ((h ^ 2) ^ b)⁻¹ := by
    rw [show (3 - b⁻¹ : ℝ) = (2 - b⁻¹) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  rw [hnorm2, hnorm3, hr_split, omegaBar_def]
  have hpow_ne : ((h ^ 2) ^ b)⁻¹ ^ (2 - b⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hhb_ne : (h ^ 2) ^ b ≠ 0 := (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) b).ne'
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  have hb2 : 2 * b - 1 ≠ 0 := by linarith
  have hb3 : b * 3 - 1 ≠ 0 := by linarith
  constructor
  · intro heq
    field_simp [hpow_ne, hhb_ne, h2α.ne', h3α.ne', hG3.ne', hβ.ne', hω.ne', hb0, hb2, hb3]
      at heq ⊢
    linarith
  · intro heq
    rw [heq]
    field_simp [hpow_ne, hhb_ne, h2α.ne', h3α.ne', hG3.ne', hβ.ne', hω.ne', hb0, hb2, hb3]
    norm_num

/-- Erratum (`Characterization.tex:55` vs Fig. 12 `Charac_Point.eps.png`): for `b = 1.3`
(`α = 10/13`) and unit point gain `G2 = G3 = 1`, the text prints `h = {2, 5, 10, 100}m` for
`ω̄ = {32, 355, 13070, 858160}`; at `h = 10`, `ω̄ < 2200` (contradicting `13070`), whereas at
Fig. 12's `h = 20`, `13050 < ω̄`. -/
theorem erratum_omegaBar_h10_vs_h20 :
    omegaBar (10 / 13) (13 / 10) 10 1 1 < 2200 ∧
      13050 < omegaBar (10 / 13) (13 / 10) 20 1 1 := by
  have hpref : 3 * (3 - (10 / 13 : ℝ)) / (2 - (10 / 13 : ℝ)) = 87 / 16 := by norm_num
  constructor
  · have h100 : (10 : ℝ) ^ 2 = 100 := by norm_num
    rw [omegaBar_def, h100, hpref]
    have hpow10 : (100 : ℝ) ^ (13 / 10 : ℝ) < 400 := by
      have hlt : ((100 : ℝ) ^ (13 / 10 : ℝ)) ^ (10 : ℝ) < (400 : ℝ) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        have h13 : (13 / 10 : ℝ) * 10 = ((13 : ℕ) : ℝ) := by norm_num
        rw [h13, Real.rpow_natCast, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      by_contra hge
      push Not at hge
      exact absurd (Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 10)) hlt.not_ge
    nlinarith
  · have h400 : (20 : ℝ) ^ 2 = 400 := by norm_num
    rw [omegaBar_def, h400, hpref]
    have hpow20 : (2400 : ℝ) < (400 : ℝ) ^ (13 / 10 : ℝ) := by
      have hlt : (2400 : ℝ) ^ (10 : ℝ) < ((400 : ℝ) ^ (13 / 10 : ℝ)) ^ (10 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        have h13 : (13 / 10 : ℝ) * 10 = ((13 : ℕ) : ℝ) := by norm_num
        rw [h13, Real.rpow_natCast, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      by_contra hle
      push Not at hle
      exact absurd (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle
        (by norm_num : (0 : ℝ) ≤ 10)) hlt.not_ge
    nlinarith

end Papers.arxiv_2202_10363
