module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_12845.ExplicitFormulaAsymptotics
import Papers.arxiv_2209_12845.PrimePowerDecomposition

/-!
# Conditional RH Error Estimates and Lemma 5 (`arXiv:2209.12845`)

This module derives the conditional Riemann Hypothesis prime-counting error bound
$\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y) = O(y^{1/2} \log y)$ (`\cite[Theorem 13.1]{MV}`) from
the truncated explicit formula for $\psi(x)$ and deduces `Lemma \ref{Lemma5}`
(`main.tex:216–253`):
$$\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+) = \frac{\psi_k(x) - x^{k+1}/(k+1)}{\log x}
  + O(x^{(k+1)/2} \log x) + O\!\left(\frac{x^{k + 1/2}}{\log x}\right)$$
for $k > -1$ under the Riemann Hypothesis.

## Main declarations

- `Papers.arxiv_2209_12845.psi_sub_self_isBigO_of_rh`: conditional RH bound
  $\psi(x) - x = O(x^{1/2} \log^2 x)$.
- `Papers.arxiv_2209_12845.schoenfeld_primeCounting_sub_logIntegral`: conditional RH bound
  $\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y) = O(y^{1/2} \log y)$ (`\cite[Theorem 13.1]{MV}`).
- `Papers.arxiv_2209_12845.integral_div_log_eq_ibp`: integration by parts for
  $\int_2^x f(u)/\log u\,du$ via Fubini's theorem.
- `Papers.arxiv_2209_12845.lemma5_piPow_sub_pi_rpow`: `Lemma \ref{Lemma5}` (`main.tex:216–220`).

## Source correspondence

- `main.tex` (lines 89, 243, citing `\cite[Theorem 13.1]{MV}`):
  `schoenfeld_primeCounting_sub_logIntegral`.
- `main.tex` (lines 216–253, `Lemma \ref{Lemma5}`):
  `lemma5_piPow_sub_pi_rpow`.
-/

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

private lemma sum_zetaZeroOrder_div_norm_le {T' : ℝ} (hT' : 13 ≤ T') (C_ball : ℝ)
    (hC_ball : ∀ t : ℝ,
      ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
        RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤ C_ball * Real.log (|t| + 2)) :
    (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) ≤
      2 * C_ball * Real.log (T' + 4) * (1 + Real.log (T' + 2)) := by
  let N : ℕ := ⌊T'⌋₊ + 1
  have hT'_pos : 0 < T' := by linarith
  have hC_nn : 0 ≤ C_ball := by
    have h0 := hC_ball 0
    simp only [abs_zero, zero_add, Complex.ofReal_zero, zero_mul, add_zero] at h0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_nn : (0 : ℝ) ≤ ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall (2 : ℂ) 4,
        RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcov : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      ∃ n ∈ Finset.Icc 13 N,
        (ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (n : ℂ) * I) 4 ∨
         ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (-(n : ℤ) : ℂ) * I) 4) ∧
        (n : ℝ) ≤ ‖ρ‖ := by
    intro ρ hρ
    obtain ⟨hζ, _, hre1, him_le⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    obtain ⟨hre_pos, hre_lt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre_lt1; linarith
    have hζ₁ : riemannZeta₁ ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mpr hζ
    have h13_im : 13 < |ρ.im| := by
      rcases le_or_gt |ρ.im| 9019 with hle | hgt
      · exact (ExplicitPrimeAbundancy.riemannHypothesis_9019 hζ hre_pos hle).2
      · linarith
    let n : ℕ := ⌊|ρ.im|⌋₊
    have hn13 : 13 ≤ n := Nat.le_floor h13_im.le
    have hnN : n ≤ N := by
      have : ⌊|ρ.im|⌋₊ ≤ ⌊T'⌋₊ := Nat.floor_mono him_le
      dsimp only [N]; omega
    have hn_le_im : (n : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
    have him_lt_n1 : |ρ.im| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn13, hnN⟩, ?_, hn_le_im.trans (Complex.abs_im_le_norm ρ)⟩
    rcases le_total 0 ρ.im with him_nn | him_neg
    · left
      rw [RiemannZeta.mem_zetaZerosInClosedBall, Metric.mem_closedBall, Complex.dist_eq]
      refine ⟨?_, hζ₁⟩
      have habs_im : |ρ.im - (n : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (by rw [abs_of_nonneg him_nn] at hn_le_im; linarith)]
        rw [abs_of_nonneg him_nn] at him_lt_n1; linarith
      have habs_re : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hnorm_sq : ‖ρ - ((2 : ℂ) + (n : ℂ) * I)‖ ^ 2 ≤ 4 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_eq : (ρ - ((2 : ℂ) + (n : ℂ) * I)).re = ρ.re - 2 := by simp
        have him_eq : (ρ - ((2 : ℂ) + (n : ℂ) * I)).im = ρ.im - (n : ℝ) := by simp
        rw [hre_eq, him_eq, ← sq, ← sq]
        have hsq1 : (ρ.re - 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_re 2
        have hsq2 : (ρ.im - (n : ℝ)) ^ 2 ≤ 1 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_im 2
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hnorm_sq
    · right
      rw [RiemannZeta.mem_zetaZerosInClosedBall, Metric.mem_closedBall, Complex.dist_eq]
      refine ⟨?_, hζ₁⟩
      have habs_im : |ρ.im - (-(n : ℤ) : ℝ)| ≤ 1 := by
        rw [abs_of_nonpos him_neg] at hn_le_im him_lt_n1
        push_cast; rw [abs_le]; constructor <;> linarith
      have habs_re : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hnorm_sq : ‖ρ - ((2 : ℂ) + (-(n : ℤ) : ℂ) * I)‖ ^ 2 ≤ 4 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_eq : (ρ - ((2 : ℂ) + (-(n : ℤ) : ℂ) * I)).re = ρ.re - 2 := by simp
        have him_eq : (ρ - ((2 : ℂ) + (-(n : ℤ) : ℂ) * I)).im = ρ.im - (-(n : ℤ) : ℝ) := by simp
        rw [hre_eq, him_eq, ← sq, ← sq]
        have hsq1 : (ρ.re - 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_re 2
        have hsq2 : (ρ.im - (-(n : ℤ) : ℝ)) ^ 2 ≤ 1 ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_im 2
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hnorm_sq
  let B (n : ℕ) : Finset ℂ :=
    RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (n : ℂ) * I) 4 ∪
      RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (-(n : ℤ) : ℂ) * I) 4
  have hsum_le : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) ≤
      ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) *
        ((∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
    calc (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖)
        ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            ∑ n ∈ Finset.Icc 13 N,
              if ρ ∈ B n then (RiemannZeta.zetaZeroOrder ρ : ℝ) / (n : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          obtain ⟨n, hnIcc, hmemB, hn_norm⟩ := hcov ρ hρ
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 13 ≤ n := (Finset.mem_Icc.mp hnIcc).1; positivity
          have hmem' : ρ ∈ B n := Finset.mem_union.mpr hmemB
          have hle1 : (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_pos hn_norm
          exact hle1.trans (le_trans (by simp [hmem'])
            (Finset.single_le_sum (fun m _ ↦ by split_ifs <;> positivity) hnIcc))
      _ = ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) *
            ((∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (· ∈ B n),
              RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_filter (p := (· ∈ B n)), Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ ≤ ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) *
            ((∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          gcongr
          exact fun _ hx ↦ (Finset.mem_filter.mp hx).2
  have hball_sum : ∀ n ∈ Finset.Icc 13 N,
      ((∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        2 * C_ball * Real.log (T' + 4) := fun n hn ↦ by
    have hn_le : (n : ℝ) ≤ T' + 1 := by
      have h1 : n ≤ ⌊T'⌋₊ + 1 := (Finset.mem_Icc.mp hn).2
      have h2 : (⌊T'⌋₊ : ℝ) ≤ T' := Nat.floor_le hT'_pos.le
      have h3 : (n : ℝ) ≤ (⌊T'⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have h1 := hC_ball (n : ℝ)
    have h2 := hC_ball (-(n : ℤ) : ℝ)
    simp only [Complex.ofReal_natCast, Int.cast_natCast] at h1 h2
    have hsub_le : (∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ) ≤
        (∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (n : ℂ) * I) 4,
          RiemannZeta.zetaZeroOrder ρ) +
        (∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (-(n : ℤ) : ℂ) * I) 4,
          RiemannZeta.zetaZeroOrder ρ) := by
      have hui := Finset.sum_union_inter
        (s₁ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (n : ℂ) * I) 4)
        (s₂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (-(n : ℤ) : ℂ) * I) 4)
        (f := RiemannZeta.zetaZeroOrder)
      dsimp only [B]; omega
    have hsub_r : ((∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        C_ball * Real.log (|(n : ℝ)| + 2) + C_ball * Real.log (|(-(n : ℤ) : ℝ)| + 2) := by
      have hc : ((∑ ρ ∈ B n, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
          ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (n : ℂ) * I) 4,
            RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) +
          ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (-(n : ℤ) : ℂ) * I) 4,
            RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) := by exact_mod_cast hsub_le
      simp only [Int.cast_natCast, Complex.ofReal_neg, Complex.ofReal_natCast] at h1 h2 hc
      simpa only [Int.cast_neg, Int.cast_natCast] using hc.trans (add_le_add h1 h2)
    have habs1 : |(n : ℝ)| + 2 ≤ T' + 4 := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith
    have habs2 : |(-(n : ℤ) : ℝ)| + 2 ≤ T' + 4 := by
      push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]; linarith
    have hlog1 : Real.log (|(n : ℝ)| + 2) ≤ Real.log (T' + 4) :=
      Real.log_le_log (by positivity) habs1
    have hlog2 : Real.log (|(-(n : ℤ) : ℝ)| + 2) ≤ Real.log (T' + 4) :=
      Real.log_le_log (by positivity) habs2
    nlinarith
  have hharm : ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) ≤ 1 + Real.log (T' + 2) := by
    have hsub : Finset.Icc 13 N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by omega)
    have hle1 : ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hN_pos : 1 ≤ N := by dsimp only [N]; omega
    have hle2 : ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      have hgen : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
          have hlog_step : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos (by linarith : (0 : ℝ) < k + 1))
            rw [Real.log_div hk_pos.ne' (by linarith)] at h1
            have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
              field_simp; ring
            linarith
          push_cast at hlog_step ⊢
          linarith
      exact hgen N hN_pos
    have hN_le : (N : ℝ) ≤ T' + 2 := by
      have : (⌊T'⌋₊ : ℝ) ≤ T' := Nat.floor_le hT'_pos.le
      dsimp only [N]; push_cast; linarith
    exact hle1.trans (hle2.trans (by gcongr))
  calc (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖)
      ≤ ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) * (2 * C_ball * Real.log (T' + 4)) := by
        refine hsum_le.trans (Finset.sum_le_sum fun n hn ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hball_sum n hn) (by positivity)
    _ = (2 * C_ball * Real.log (T' + 4)) * ∑ n ∈ Finset.Icc 13 N, (1 / (n : ℝ)) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (2 * C_ball * Real.log (T' + 4)) * (1 + Real.log (T' + 2)) :=
        mul_le_mul_of_nonneg_left hharm (by
          have : 0 ≤ Real.log (T' + 4) := Real.log_nonneg (by linarith)
          positivity)

private lemma norm_sum_zetaZeroOrder_cpow_div_le (hRH : RiemannHypothesis) {x₀ T' : ℝ}
    (hx₀ : 0 < x₀) (hT' : 13 ≤ T') (C_b : ℝ)
    (hb : ∀ t : ℝ,
      ((∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
        RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤ C_b * Real.log (|t| + 2)) :
    ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ ≤
      x₀ ^ (1 / 2 : ℝ) * (2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2))) := by
  calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ = ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          x₀ ^ (1 / 2 : ℝ) * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by
        refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨_, hre_lt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hre_lt1; linarith
        have hρ_triv : ¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
          rintro ⟨n, hn⟩
          have := congrArg Complex.re hn
          simp at this
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hρ_re : ρ.re = 1 / 2 := hRH ρ hζ hρ_triv hρ1
        rw [norm_div, norm_mul, Complex.norm_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₀, hρ_re]
        ring
    _ = x₀ ^ (1 / 2 : ℝ) *
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by rw [← Finset.mul_sum]
    _ ≤ x₀ ^ (1 / 2 : ℝ) * (2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2))) :=
        mul_le_mul_of_nonneg_left (sum_zetaZeroOrder_div_norm_le hT' C_b hb) (by positivity)

/-- **Conditional RH bound for $\psi(x) - x$**: assuming the Riemann Hypothesis,
$$\psi(x) - x = O(x^{1/2} \log^2 x)$$
as $x \to \infty$. -/
theorem psi_sub_self_isBigO_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x ^ 2 := by
  obtain ⟨C_tr, hC_tr, htr⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_b, hC_b, hb⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  let B₀ : ℝ := max 400 (Real.exp 2)
  refine IsBigO.of_bound (10 * C_tr + 16 * C_b + 4) ?_
  filter_upwards [eventually_ge_atTop B₀] with x hx
  have hx400 : 400 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) ((le_max_right _ _).trans hx))
  let m : ℕ := ⌊x⌋₊
  have hm_ge400 : 400 ≤ m := Nat.le_floor hx400
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  let x₀ : ℝ := (m : ℝ) + 1 / 2
  have hx₀_ge400 : 400 ≤ x₀ := by
    have : (400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge400
    dsimp only [x₀]; linarith
  have hx₀_le_2x : x₀ ≤ 2 * x := by dsimp only [x₀]; linarith
  have hx_le_2x₀ : x ≤ 2 * x₀ := by dsimp only [x₀]; linarith
  let T : ℝ := Real.sqrt x₀
  have hT_ge20 : 20 ≤ T := by
    rw [show (20 : ℝ) = Real.sqrt (20 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT_sq : T ^ 2 = x₀ := Real.sq_sqrt (by linarith)
  have hT_add1_le_m : T + 1 ≤ (m : ℝ) := by
    have hT_le : T ≤ (m : ℝ) / 2 := by
      nlinarith [show (400 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge400]
    linarith [show (400 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge400]
  obtain ⟨T', hT'lo, hT'hi, hfor⟩ := htr T (by linarith)
  have hpsi_x₀ := hfor m (by omega) hT_add1_le_m
  have hT'13 : 13 ≤ T' := by linarith
  have hT'_le_x₀ : T' ≤ x₀ := by
    have : (m : ℝ) + 1 / 2 = x₀ := rfl
    linarith
  have hsum_zeros_le :=
    norm_sum_zetaZeroOrder_cpow_div_le hRH (by linarith : 0 < x₀) hT'13 C_b hb
  have hdiff_x₀ : |Chebyshev.psi x₀ - x₀| ≤
      C_tr * (x₀ * Real.log x₀ ^ 2 / T + Real.log x₀) +
        x₀ ^ (1 / 2 : ℝ) * (2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2))) := by
    have hre_le : |Chebyshev.psi x₀ - x₀| ≤
        ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ)‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    have htri : ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ)‖ ≤
        ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) +
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ := by
      simpa [add_sub_cancel_right] using norm_add_le
        ((Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) +
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ)
        (-(∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ))
    have hpsi_x₀' : ‖(Chebyshev.psi x₀ : ℂ) - (x₀ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₀ : ℂ) ^ ρ / ρ‖ ≤
        C_tr * (x₀ * Real.log x₀ ^ 2 / T + Real.log x₀) := hpsi_x₀
    linarith [hre_le.trans htri, hpsi_x₀', hsum_zeros_le]
  have hpsi_step : |Chebyshev.psi x - Chebyshev.psi x₀| ≤ Real.log x := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
    have hfl_x₀ : ⌊x₀⌋₊ = m := by
      rw [Nat.floor_eq_iff (by linarith)]
      refine ⟨?_, ?_⟩ <;> dsimp only [x₀] <;> linarith
    rw [hfl_x₀, sub_self, abs_zero]
    exact Real.log_nonneg (by linarith)
  have hx₀_half_le : x₀ ^ (1 / 2 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    calc x₀ ^ (1 / 2 : ℝ) ≤ (2 * x) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hx₀_le_2x (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := Real.mul_rpow two_pos.le hx_pos.le
      _ ≤ 2 * x ^ (1 / 2 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hlog_x₀_le : Real.log x₀ ≤ 2 * Real.log x := by
    have h2x : (2 : ℝ) ≤ x := by linarith
    calc Real.log x₀ ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hx₀_le_2x
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
      _ ≤ Real.log x + Real.log x :=
          add_le_add_left (Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2x) _
      _ = 2 * Real.log x := by ring
  have hterm1 : x₀ * Real.log x₀ ^ 2 / T ≤ 8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by
    have hx₀_pos : 0 < x₀ := by linarith
    have hx₀_div : x₀ / T = x₀ ^ (1 / 2 : ℝ) := by
      have hsqrt_pos : 0 < √x₀ := Real.sqrt_pos.mpr hx₀_pos
      have hsq : √x₀ * √x₀ = x₀ := Real.mul_self_sqrt hx₀_pos.le
      have hdiv : x₀ / T = √x₀ := by
        dsimp only [T]; rw [div_eq_iff hsqrt_pos.ne']; exact hsq.symm
      rw [hdiv, Real.sqrt_eq_rpow]
    have hlogx₀_nn : 0 ≤ Real.log x₀ := Real.log_nonneg (by linarith)
    calc x₀ * Real.log x₀ ^ 2 / T = (x₀ / T) * Real.log x₀ ^ 2 := by ring
      _ = x₀ ^ (1 / 2 : ℝ) * Real.log x₀ ^ 2 := by rw [hx₀_div]
      _ ≤ (2 * x ^ (1 / 2 : ℝ)) * (2 * Real.log x) ^ 2 := by gcongr
      _ = 8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by ring
  have hterm2 : Real.log x₀ ≤ 2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by
    have h1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlogx_nn : 0 ≤ Real.log x := by linarith
    calc Real.log x₀ ≤ 2 * Real.log x := hlog_x₀_le
      _ ≤ 2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by nlinarith
  have hterm3 : 2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2)) ≤
      8 * C_b * Real.log x ^ 2 := by
    have hT'4 : T' + 4 ≤ x ^ 2 := by nlinarith
    have hT'2 : T' + 2 ≤ x ^ 2 := by nlinarith
    have hl1 : Real.log (T' + 4) ≤ 2 * Real.log x := by
      calc Real.log (T' + 4) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hT'4
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hl2 : 1 + Real.log (T' + 2) ≤ 2 * Real.log x := by
      have hsub : Real.log (T' + 2) ≤ Real.log x := by
        have hle_x : T' + 2 ≤ x := by nlinarith
        exact Real.log_le_log (by linarith) hle_x
      linarith
    have hl1_nn : 0 ≤ Real.log (T' + 4) := Real.log_nonneg (by linarith)
    have hl2_nn : 0 ≤ 1 + Real.log (T' + 2) := by
      have := Real.log_nonneg (by linarith : 1 ≤ T' + 2); linarith
    calc 2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2))
        = (2 * C_b) * (Real.log (T' + 4) * (1 + Real.log (T' + 2))) := by ring
      _ ≤ (2 * C_b) * ((2 * Real.log x) * (2 * Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hl1 hl2 hl2_nn (by linarith)) (by positivity)
      _ = 8 * C_b * Real.log x ^ 2 := by ring
  have hxx₀ : |x₀ - x| ≤ 1 := by
    have : x₀ = (m : ℝ) + 1 / 2 := rfl
    rw [abs_le]; constructor <;> linarith
  have h1_le_rhs : 1 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 2 := by
    have h1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hl1 : 1 ≤ Real.log x := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hl1)
  have hlog_le_rhs : Real.log x ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 2 := by
    have h1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hl1 : 1 ≤ Real.log x := by linarith
    have hlog_sq : Real.log x ≤ Real.log x ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ Real.log x)
    calc Real.log x = 1 * Real.log x := (one_mul _).symm
      _ ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 2 :=
          mul_le_mul h1 hlog_sq (by linarith) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |Chebyshev.psi x - x|
      ≤ |Chebyshev.psi x - Chebyshev.psi x₀| + |Chebyshev.psi x₀ - x₀| + |x₀ - x| := by
        have htri1 := abs_sub_le (Chebyshev.psi x) (Chebyshev.psi x₀) x
        have htri2 := abs_sub_le (Chebyshev.psi x₀) x₀ x
        linarith
    _ ≤ Real.log x + (C_tr * (8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) +
          2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2)) +
          (2 * x ^ (1 / 2 : ℝ)) * (8 * C_b * Real.log x ^ 2)) + 1 := by
        have hmul_b : x₀ ^ (1 / 2 : ℝ) * (2 * C_b * Real.log (T' + 4) * (1 + Real.log (T' + 2))) ≤
            (2 * x ^ (1 / 2 : ℝ)) * (8 * C_b * Real.log x ^ 2) := by
          refine mul_le_mul hx₀_half_le hterm3 ?_ (by positivity)
          have := Real.log_nonneg (by linarith : 1 ≤ T' + 4)
          have := Real.log_nonneg (by linarith : 1 ≤ T' + 2)
          positivity
        have hmul_tr := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_tr.le
        linarith [hpsi_step, hdiff_x₀, hmul_tr, hmul_b, hxx₀]
    _ ≤ (10 * C_tr + 16 * C_b + 4) * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by
        have h_eq : C_tr * (8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) +
              2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2)) +
            (2 * x ^ (1 / 2 : ℝ)) * (8 * C_b * Real.log x ^ 2) =
            (10 * C_tr + 16 * C_b) * (x ^ (1 / 2 : ℝ) * Real.log x ^ 2) := by ring
        linarith [h_eq, h1_le_rhs, hlog_le_rhs]

/-- **Conditional RH bound for $\pi(y) - \mathrm{Li}(y)$ (`\cite[Theorem 13.1]{MV}`,
`main.tex:89, 243`)**: assuming the Riemann Hypothesis,
$$\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y) = O(y^{1/2} \log y)$$
as $y \to \infty$. -/
theorem schoenfeld_primeCounting_sub_logIntegral (hRH : RiemannHypothesis) :
    (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y := by
  obtain ⟨C_ψ_raw, hψ_bd⟩ := (psi_sub_self_isBigO_of_rh hRH).bound
  obtain ⟨X_ψ, hX_ψ⟩ := Filter.eventually_atTop.mp hψ_bd
  let C_ψ : ℝ := |C_ψ_raw| + 1
  have hC_ψ : 0 < C_ψ := by dsimp only [C_ψ]; positivity
  let T₀ : ℝ := max 2 X_ψ
  have hT₀_ge2 : 2 ≤ T₀ := le_max_left 2 X_ψ
  let M_ψ : ℝ := Chebyshev.psi T₀ + T₀
  have hM_nn : 0 ≤ M_ψ := add_nonneg (Chebyshev.psi_nonneg T₀) (by linarith)
  have hψ_from2 : ∀ t : ℝ, 2 ≤ t → |Chebyshev.psi t - t| ≤
      (C_ψ + M_ψ / Real.log 2 ^ 2) * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) := by
    intro t ht2
    have ht_pos : 0 < t := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
    rcases le_or_gt t T₀ with ht_le | ht_gt
    · have habs : |Chebyshev.psi t - t| ≤ M_ψ := by
        have h1 : 0 ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
        have h2 : Chebyshev.psi t ≤ Chebyshev.psi T₀ := Chebyshev.psi_mono ht_le
        rw [abs_le]; dsimp only [M_ψ]; constructor <;> linarith
      have ht_half : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      calc |Chebyshev.psi t - t| ≤ M_ψ := habs
        _ = (M_ψ / Real.log 2 ^ 2) * (1 * Real.log 2 ^ 2) := by field_simp [hlog2.ne']
        _ ≤ (M_ψ / Real.log 2 ^ 2) * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) := by gcongr
        _ ≤ (C_ψ + M_ψ / Real.log 2 ^ 2) * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) := by
            gcongr; linarith
    · have h1 := hX_ψ t ((le_max_right 2 X_ψ).trans ht_gt.le)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1
      calc |Chebyshev.psi t - t| ≤ C_ψ_raw * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) := h1
        _ ≤ C_ψ * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) := by
            gcongr; dsimp only [C_ψ]; linarith [le_abs_self C_ψ_raw]
        _ ≤ (C_ψ + M_ψ / Real.log 2 ^ 2) * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (div_nonneg hM_nn (sq_nonneg _))) (by positivity)
  let C' : ℝ := C_ψ + M_ψ / Real.log 2 ^ 2
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  have hpi_pi : (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - primePowerCountingPow 0 y) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y := by
    have h1 := (lemma1_part2 (k := 0) (by norm_num)).neg_left
    have h1' : (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - primePowerCountingPow 0 y) =O[atTop]
        fun y : ℝ ↦ y ^ (1 / 2 : ℝ) / Real.log y + Real.log y := by
      refine h1.congr' ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
        rw [piPow_zero_eq_primeCounting hy]; ring
      · filter_upwards with y; simp
    refine h1'.trans (IsBigO.of_bound (1 / Real.log 2 ^ 2 + 1) ?_)
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
      have hy2 : 2 ≤ y := by have := Real.add_one_le_exp 1; linarith
      have hy_pos : 0 < y := by linarith
      have hlogy1 : 1 ≤ Real.log y :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hy)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have h1_le : y ^ (1 / 2 : ℝ) / Real.log y ≤
          (1 / Real.log 2 ^ 2) * (y ^ (1 / 2 : ℝ) * Real.log y) := by
        rw [div_le_iff₀ (by linarith)]
        calc y ^ (1 / 2 : ℝ) = y ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
          _ ≤ y ^ (1 / 2 : ℝ) * (Real.log y / Real.log 2) ^ 2 := by
              gcongr
              exact one_le_pow₀
                ((one_le_div hlog2).mpr (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy2))
          _ = (1 / Real.log 2 ^ 2) * (y ^ (1 / 2 : ℝ) * Real.log y) * Real.log y := by ring
      have h2_le : Real.log y ≤ 1 * (y ^ (1 / 2 : ℝ) * Real.log y) := by
        have hy_half : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      linarith
  have hli_int : ∀ y : ℝ, 2 ≤ y →
      (∫ t in (2 : ℝ)..y, (1 : ℝ) / Real.log t ^ 2) =
        -y / Real.log y + TauCeti.Real.logIntegral y +
          (2 / Real.log 2 - TauCeti.Real.logIntegral 2) := by
    intro y hy
    have hd1 : ∀ t ∈ Set.uIcc (2 : ℝ) y,
        HasDerivAt (fun s : ℝ ↦ -s / Real.log s)
          ((1 : ℝ) / Real.log t ^ 2 - (Real.log t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hy] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      refine ((hasDerivAt_id' t).neg.div (Real.hasDerivAt_log ht0) hlogt).congr_deriv ?_
      dsimp only [Pi.neg_apply]; field_simp [ht0, hlogt]; ring
    have hc1 : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / Real.log t ^ 2 - (Real.log t)⁻¹)
        (Set.uIcc (2 : ℝ) y) := fun t ht ↦ by
      rw [Set.uIcc_of_le hy] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((continuousAt_const.div ((Real.continuousAt_log ht0).pow 2)
        (pow_ne_zero 2 hlogt)).sub ((Real.continuousAt_log ht0).inv₀ hlogt)).continuousWithinAt
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / Real.log t ^ 2) volume 2 y := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
      exact (ContinuousOn.div continuousOn_const
        (fun t ht ↦ ((Real.continuousAt_log (by linarith [ht.1])).pow 2).continuousWithinAt)
        fun t ht ↦ pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne').integrableOn_Icc
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 y := by
      simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith)
    have hli2 : TauCeti.Real.logIntegral 2 = 0 := by
      rw [TauCeti.Real.logIntegral_def]; exact intervalIntegral.integral_same
    rw [intervalIntegral.integral_sub hi1 hi2, ← TauCeti.Real.logIntegral_def] at hftc1
    linarith [show -(-2 / Real.log 2) = 2 / Real.log 2 by ring]
  have hpsi_div : (fun y : ℝ ↦ (psiPow 0 y - y) / Real.log y) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y := by
    refine IsBigO.of_bound C' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    rw [psiPow_zero_eq_chebyshevPsi, Real.norm_eq_abs, abs_div, abs_of_pos hlogy,
      Real.norm_of_nonneg (by positivity), div_le_iff₀ hlogy]
    calc |Chebyshev.psi y - y| ≤ C' * (y ^ (1 / 2 : ℝ) * Real.log y ^ 2) := hψ_from2 y hy
      _ = C' * (y ^ (1 / 2 : ℝ) * Real.log y) * Real.log y := by ring
  have hI1 : (fun y : ℝ ↦ ∫ t in (2 : ℝ)..y, (psiPow 0 t - t) / (t * Real.log t ^ 2)) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y := by
    refine IsBigO.of_bound (2 * C') ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
    have hy2 : 2 ≤ y := by have := Real.add_one_le_exp 1; linarith
    have hy_pos : 0 < y := by linarith
    have hlogy1 : 1 ≤ Real.log y :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hy)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hdom : IntervalIntegrable (fun t : ℝ ↦ C' * t ^ (-(1 / 2 : ℝ))) volume 2 y :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul _
    have hpt : ∀ t ∈ uIoc (2 : ℝ) y,
        ‖(psiPow 0 t - t) / (t * Real.log t ^ 2)‖ ≤ C' * t ^ (-(1 / 2 : ℝ)) := by
      intro t ht
      rw [uIoc_of_le hy2, mem_Ioc] at ht
      have ht2 : 2 ≤ t := ht.1.le
      have ht_pos : 0 < t := by linarith
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
      rw [psiPow_zero_eq_chebyshevPsi, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlogt))]
      calc |Chebyshev.psi t - t| / (t * Real.log t ^ 2)
          ≤ (C' * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2)) / (t * Real.log t ^ 2) := by
            gcongr; exact hψ_from2 t ht2
        _ = C' * (t ^ (1 / 2 : ℝ) / t) := by field_simp [ht_pos.ne', hlogt.ne']
        _ = C' * t ^ (-(1 / 2 : ℝ)) := by
            congr 1
            rw [← Real.rpow_sub_one ht_pos.ne']; norm_num
    have hle1 := intervalIntegral.norm_integral_le_of_norm_le hy2
      (Filter.Eventually.of_forall fun t ht ↦ hpt t (uIoc_of_le hy2 ▸ ht)) hdom
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))] at hle1
    have h2nn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by positivity
    have heq_half : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [heq_half] at hle1 h2nn
    calc |∫ t in (2 : ℝ)..y, (psiPow 0 t - t) / (t * Real.log t ^ 2)|
        ≤ C' * ((y ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2)) := hle1
      _ ≤ C' * (y ^ (1 / 2 : ℝ) / (1 / 2)) := by gcongr; linarith
      _ = 2 * C' * (y ^ (1 / 2 : ℝ) * 1) := by ring
      _ ≤ 2 * C' * (y ^ (1 / 2 : ℝ) * Real.log y) := by gcongr
  let C₀ : ℝ := |2 / Real.log 2 - TauCeti.Real.logIntegral 2|
  have hconst : (fun _ : ℝ ↦ 2 / Real.log 2 - TauCeti.Real.logIntegral 2) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y := by
    refine IsBigO.of_bound C₀ ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
    have hy1 : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
    have hy_pos : 0 < y := by linarith
    have hlogy1 : 1 ≤ Real.log y :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hy)
    have hy_half : 1 ≤ y ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have hC₀_nn : 0 ≤ C₀ := abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |2 / Real.log 2 - TauCeti.Real.logIntegral 2| = C₀ * (1 * 1) := by dsimp only [C₀]; ring
      _ ≤ C₀ * (y ^ (1 / 2 : ℝ) * Real.log y) := by gcongr
  have hk_ne : (0 : ℝ) ≠ -1 := by norm_num
  have htot := hpi_pi.add (hpsi_div.add (hI1.add hconst))
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  rw [primePowerCountingPow_eq_abel_psiPow hk_ne hy]
  simp only [zero_add, Real.rpow_zero, Real.rpow_one, div_one, one_mul]
  rw [hli_int y hy]
  ring

/-- Conditional Riemann Hypothesis bound for $\pi(\lfloor y \rfloor_+) - \mathrm{Li}(y)$,
aliasing `schoenfeld_primeCounting_sub_logIntegral`. -/
theorem schoenfeld_primeCounting_sub_logIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) - TauCeti.Real.logIntegral y) =O[atTop]
      fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.log y :=
  schoenfeld_primeCounting_sub_logIntegral hRH

/-- Integration by parts for $\int_2^x \frac{f(u)}{\log u}\,du$ via Fubini's theorem: for any
measurable function $f$ bounded on $[2, x]$ ($x \ge 2$),
$$\int_2^x \frac{f(u)}{\log u}\,du =
  \frac{\int_2^x f(u)\,du}{\log x} + \int_2^x \frac{\int_2^t f(u)\,du}{t \log^2 t}\,dt.$$ -/
theorem integral_div_log_eq_ibp {f : ℝ → ℝ} (hf_meas : Measurable f)
    {x : ℝ} (hx : 2 ≤ x) {M : ℝ} (hM : ∀ u ∈ Set.Icc (2 : ℝ) x, |f u| ≤ M) :
    (∫ u in (2 : ℝ)..x, f u / Real.log u) =
      (∫ u in (2 : ℝ)..x, f u) / Real.log x +
        ∫ t in (2 : ℝ)..x, (∫ u in (2 : ℝ)..t, f u) / (t * Real.log t ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hM_nn : 0 ≤ M := (abs_nonneg (f 2)).trans (hM 2 ⟨le_rfl, hx⟩)
  let w : ℝ → ℝ := fun t ↦ (t * Real.log t ^ 2)⁻¹
  have hw_cont : ContinuousOn w (Set.Icc 2 x) := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
      (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).continuousWithinAt
  have hw_bd : ∀ t ∈ Set.Icc (2 : ℝ) x, |w t| ≤ (2 * Real.log 2 ^ 2)⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
    rw [abs_of_pos (inv_pos.mpr (mul_pos ht_pos (sq_pos_of_pos (by linarith : 0 < Real.log t))))]
    exact inv_anti₀ (by positivity) (by gcongr; exact ht.1)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  let G : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ f p.2 * w p.1)
  have hw_meas : Measurable w :=
    (measurable_id.mul (Real.measurable_log.pow_const 2)).inv
  have hG_meas : Measurable G :=
    ((hf_meas.comp measurable_snd).mul (hw_meas.comp measurable_fst)).indicator hS_meas
  let μ : Measure ℝ := volume.restrict (Set.Ioc 2 x)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hG_int : Integrable G (μ.prod μ) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable (M * (2 * Real.log 2 ^ 2)⁻¹) ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards with p hp
    rw [Real.norm_eq_abs]
    by_cases hpS : p ∈ S
    · simp only [G, Set.indicator_of_mem hpS, abs_mul]
      exact mul_le_mul (hM p.2 (Set.Ioc_subset_Icc_self hp.2))
        (hw_bd p.1 (Set.Ioc_subset_Icc_self hp.1)) (abs_nonneg _) hM_nn
    · simp only [G, Set.indicator_of_notMem hpS, abs_zero]
      positivity
  have hswap := MeasureTheory.integral_integral_swap (f := fun t u ↦ G (t, u)) hG_int
  have hLHS : (∫ t in (2 : ℝ)..x, (∫ u in (2 : ℝ)..t, f u) / (t * Real.log t ^ 2)) =
      ∫ t : ℝ, (∫ u : ℝ, G (t, u) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ht.1.le
    have h_inner : (∫ u : ℝ, G (t, u) ∂μ) = (∫ u in (2 : ℝ)..t, f u) * w t := by
      have heq_ind : (fun u : ℝ ↦ G (t, u)) =
          (Set.Iic t).indicator (fun u : ℝ ↦ f u * w t) := by
        ext u; by_cases hu : u ≤ t <;> simp [G, S, hu]
      rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioc_of_le ht.2,
        ← intervalIntegral.integral_of_le ht2, intervalIntegral.integral_mul_const]
    rw [h_inner, div_eq_mul_inv]
  have hw_ftc : ∀ u ∈ Set.Ioc (2 : ℝ) x,
      (∫ t in u..x, w t) = (Real.log u)⁻¹ - (Real.log x)⁻¹ := by
    intro u hu
    have hu_le_x : u ≤ x := hu.2
    have hu_pos : 0 < u := by linarith [hu.1]
    have hlogu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    have hd : ∀ t ∈ Set.uIcc u x, HasDerivAt (fun s : ℝ ↦ -(Real.log s)⁻¹) (w t) t := by
      intro t ht
      rw [Set.uIcc_of_le hu_le_x] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1, hu.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1, hu.1])).ne'
      refine ((Real.hasDerivAt_log ht0).inv hlogt).neg.congr_deriv ?_
      dsimp only [w]; field_simp [ht0, hlogt]
    have hc : ContinuousOn w (Set.uIcc u x) :=
      hw_cont.mono (Set.uIcc_of_le hu_le_x ▸ Set.Icc_subset_Icc_left hu.1.le)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    ring
  have hRHS : (∫ u in (2 : ℝ)..x, f u / Real.log u) - (∫ u in (2 : ℝ)..x, f u) / Real.log x =
      ∫ u : ℝ, (∫ t : ℝ, G (t, u) ∂μ) ∂μ := by
    have hf_int : IntervalIntegrable f volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
        hf_meas.aestronglyMeasurable
        (by rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with u hu; exact hM u hu)
    have hf_div_int : IntervalIntegrable (fun u : ℝ ↦ f u / Real.log u) volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact (integrableOn_const (C := M / Real.log 2) (hs := measure_Icc_lt_top.ne)).mono'
        (hf_meas.div Real.measurable_log).aestronglyMeasurable
        (by
          rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with u hu
          have hlogu : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu.1
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < Real.log u)]
          exact (div_le_div_of_nonneg_left (abs_nonneg _) hlog2 hlogu).trans
            (div_le_div_of_nonneg_right (hM u hu) hlog2.le))
    rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hf_div_int (hf_int.mul_const _),
      intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have heq_ind : (fun t : ℝ ↦ G (t, u)) =
        (Set.Ici u).indicator (fun t : ℝ ↦ f u * w t) := by
      ext t; by_cases ht : u ≤ t <;> simp [G, S, ht]
    have hIci_inter : Set.Ici u ∩ Set.Ioc 2 x = Set.Icc u x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
    have h_inner : (∫ t : ℝ, G (t, u) ∂μ) = f u * ((Real.log u)⁻¹ - (Real.log x)⁻¹) := by
      rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hIci_inter,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hu.2,
        intervalIntegral.integral_const_mul, hw_ftc u hu]
    rw [h_inner, div_eq_mul_inv]
    ring
  linarith

private lemma hasDerivAt_logIntegral {u : ℝ} (hu1 : 1 < u) :
    HasDerivAt TauCeti.Real.logIntegral ((Real.log u)⁻¹) u := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (Real.log t)⁻¹) u :=
    (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hu1).ne'
  have hcont_on : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.Ioi 1) := by
    simpa using TauCeti.Real.continuousOn_inv_log_pow 1
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 u := by
    simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two hu1
  have heq : TauCeti.Real.logIntegral = fun t : ℝ ↦ ∫ s in (2 : ℝ)..t, (Real.log s)⁻¹ :=
    funext TauCeti.Real.logIntegral_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_on.stronglyMeasurableAtFilter isOpen_Ioi u hu1) hcont

/-- **`Lemma \ref{Lemma5}` (`main.tex:216–253`)**: assuming the Riemann Hypothesis and $k > -1$,
$$\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+) = \frac{\psi_k(x) - x^{k+1}/(k+1)}{\log x}
  + O(x^{(k+1)/2} \log x) + O\!\left(\frac{x^{k + 1/2}}{\log x}\right)$$
as $x \to \infty$. -/
theorem lemma5_piPow_sub_pi_rpow (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (psiPow k x - x ^ (k + 1) / (k + 1)) / Real.log x) =O[atTop]
      fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log x + x ^ (k + 1 / 2 : ℝ) / Real.log x := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk_ne : k ≠ -1 := by linarith
  let g : ℝ → ℝ := fun x ↦ x ^ ((k + 1) / 2) * Real.log x + x ^ (k + 1 / 2 : ℝ) / Real.log x
  have hg_pos : ∀ x : ℝ, Real.exp 1 ≤ x → 0 < g x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlogx : 0 < Real.log x := by
      have := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx); linarith
    dsimp only [g]; positivity
  have h1_le_g : ∀ x : ℝ, Real.exp 1 ≤ x → 1 ≤ g x := fun x hx ↦ by
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hlogx1 : 1 ≤ Real.log x :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
    have hpow1 : 1 ≤ x ^ ((k + 1) / 2) := Real.one_le_rpow hx1 (by positivity)
    have hterm2_nn : 0 ≤ x ^ (k + 1 / 2 : ℝ) / Real.log x := by positivity
    dsimp only [g]; nlinarith
  have hpi_pi : (fun x : ℝ ↦ piPow k x - primePowerCountingPow k x) =O[atTop] g := by
    refine ((lemma1_part2 hk).neg_left.congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl).trans
      (IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hlogx1 : 1 ≤ Real.log x :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx)
    have hpow1 : 1 ≤ x ^ ((k + 1) / 2) := Real.one_le_rpow hx1 (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hg_pos x hx).le]
    dsimp only [g]
    nlinarith [show 0 ≤ x ^ (k + 1 / 2 : ℝ) / Real.log x by positivity]
  obtain ⟨C₄, h4_bd⟩ := (lemma4_asymptotic hRH hk).bound
  obtain ⟨X₄, hX₄⟩ := Filter.eventually_atTop.mp h4_bd
  let T₄ : ℝ := max 2 X₄
  let g₀ : ℝ → ℝ := fun u ↦ psiPow k u - u ^ (k + 1) / (k + 1)
  let J : ℝ → ℝ := fun t ↦ ∫ u in (2 : ℝ)..t, g₀ u
  have hg₀_meas : Measurable g₀ := by
    have hpsi_m : Measurable (psiPow k) :=
      (measurable_of_countable (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ k)).comp
        Nat.measurable_floor
    exact hpsi_m.sub ((measurable_id.pow_const (k + 1)).div_const (k + 1))
  have hg₀_bd : ∀ x : ℝ, 2 ≤ x → ∀ u ∈ Set.Icc (2 : ℝ) x,
      |g₀ u| ≤ psiPow k x + x ^ (k + 1) / (k + 1) := by
    intro x _ u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    dsimp only [g₀]
    calc |psiPow k u - u ^ (k + 1) / (k + 1)|
        ≤ |psiPow k u| + |u ^ (k + 1) / (k + 1)| := abs_sub _ _
      _ = psiPow k u + u ^ (k + 1) / (k + 1) := by
          rw [abs_of_nonneg (psiPow_nonneg k u), abs_of_pos (by positivity)]
      _ ≤ psiPow k x + x ^ (k + 1) / (k + 1) :=
          add_le_add (psiPow_mono_right k hu.2)
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow hu_pos.le hu.2 hk1_pos.le) hk1_pos.le)
  have hJ_from2 : ∃ M₄ : ℝ, 0 < M₄ ∧ ∀ t : ℝ, 2 ≤ t → |J t| ≤ M₄ * (t ^ (k + 3 / 2 : ℝ) + t) := by
    let M_sm : ℝ := (psiPow k T₄ + T₄ ^ (k + 1) / (k + 1)) * T₄
    have hM_sm_nn : 0 ≤ M_sm := by
      have := psiPow_nonneg k T₄; dsimp only [M_sm]; positivity
    let M₄ : ℝ := max (|C₄| + 2 ^ (k + 2) / ((k + 1) * (k + 2)) + 1)
      (M_sm / ((2 : ℝ) ^ (k + 3 / 2 : ℝ) + 2) + 1)
    refine ⟨M₄, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by linarith
    rcases le_or_gt t T₄ with ht_le | ht_gt
    · have hpt : ∀ u ∈ uIoc (2 : ℝ) t,
          ‖g₀ u‖ ≤ psiPow k T₄ + T₄ ^ (k + 1) / (k + 1) := by
        intro u hu
        rw [uIoc_of_le ht, mem_Ioc] at hu
        rw [Real.norm_eq_abs]
        exact hg₀_bd T₄ (le_max_left 2 X₄) u ⟨hu.1.le, hu.2.trans ht_le⟩
      have h1 : |J t| ≤ M_sm := by
        dsimp only [J, M_sm]
        have hbase_nn : 0 ≤ psiPow k T₄ + T₄ ^ (k + 1) / (k + 1) :=
          add_nonneg (psiPow_nonneg k T₄) (by positivity)
        calc |∫ u in (2 : ℝ)..t, g₀ u|
            ≤ (psiPow k T₄ + T₄ ^ (k + 1) / (k + 1)) * |t - 2| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hpt
          _ ≤ (psiPow k T₄ + T₄ ^ (k + 1) / (k + 1)) * T₄ := by
              rw [abs_of_nonneg (by linarith)]
              exact mul_le_mul_of_nonneg_left (by linarith) hbase_nn
      have hk32_nn : 0 ≤ k + 3 / 2 := by linarith
      have hbase_le : (2 : ℝ) ^ (k + 3 / 2 : ℝ) + 2 ≤ t ^ (k + 3 / 2 : ℝ) + t :=
        add_le_add (Real.rpow_le_rpow two_pos.le ht hk32_nn) ht
      have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3 / 2 : ℝ) + 2 := by positivity
      calc |J t| ≤ M_sm := h1
        _ = (M_sm / ((2 : ℝ) ^ (k + 3 / 2 : ℝ) + 2)) * ((2 : ℝ) ^ (k + 3 / 2 : ℝ) + 2) := by
            field_simp [hbase_pos.ne']
        _ ≤ M₄ * (t ^ (k + 3 / 2 : ℝ) + t) := by
            gcongr; exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    · have hb := hX₄ t ((le_max_right 2 X₄).trans ht_gt.le)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
      have hk2_pos : 0 < k + 2 := by linarith
      have hint_eq : J t = ((∫ u in (2 : ℝ)..t, psiPow k u) - t ^ (k + 2) / ((k + 1) * (k + 2))) +
          (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) := by
        have hi1 : IntervalIntegrable (psiPow k) volume 2 t :=
          (psiPow_mono_right k).intervalIntegrable
        have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (k + 1) / (k + 1)) volume 2 t := by
          have h0 :=
            (intervalIntegrable_rpow_mul_log_rpow (k + 1) 0 (by norm_num) ht).div_const (k + 1)
          exact h0.congr fun u _ ↦ by simp
        have hpow_int : (∫ u in (2 : ℝ)..t, u ^ (k + 1) / (k + 1)) =
            (t ^ (k + 2) - (2 : ℝ) ^ (k + 2)) / ((k + 1) * (k + 2)) := by
          rw [intervalIntegral.integral_div,
            integral_rpow (Or.inl (by linarith : -1 < k + 1))]
          have : k + 1 + 1 = k + 2 := by ring
          rw [this, div_div, mul_comm]
        dsimp only [J, g₀]
        rw [intervalIntegral.integral_sub hi1 hi2, hpow_int]
        ring
      have h1_le : 1 ≤ t ^ (k + 3 / 2 : ℝ) + t := by
        linarith [Real.rpow_nonneg ht_pos.le (k + 3 / 2 : ℝ)]
      have h2_nn : 0 ≤ (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) :=
        div_nonneg (Real.rpow_nonneg two_pos.le _) (mul_nonneg hk1_pos.le hk2_pos.le)
      have habsJ : |J t| ≤ (|C₄| + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) + 1) *
          (t ^ (k + 3 / 2 : ℝ) + t) := by
        rw [hint_eq]
        calc |((∫ u in (2 : ℝ)..t, psiPow k u) - t ^ (k + 2) / ((k + 1) * (k + 2))) +
              (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))|
            ≤ |(∫ u in (2 : ℝ)..t, psiPow k u) - t ^ (k + 2) / ((k + 1) * (k + 2))| +
              |(2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))| := abs_add_le _ _
          _ ≤ |C₄| * (t ^ (k + 3 / 2 : ℝ) + t) +
              ((2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2))) * (t ^ (k + 3 / 2 : ℝ) + t) := by
              rw [abs_of_nonneg h2_nn]
              have hC₄_le := hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C₄) (by positivity))
              nlinarith [h1_le, h2_nn]
          _ ≤ (|C₄| + (2 : ℝ) ^ (k + 2) / ((k + 1) * (k + 2)) + 1) *
              (t ^ (k + 3 / 2 : ℝ) + t) := by nlinarith [h1_le]
      exact habsJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨M₄, hM₄_pos, hJ_bd⟩ := hJ_from2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hibp : ∀ x : ℝ, 2 ≤ x →
      (∫ t in (2 : ℝ)..x, g₀ t / (t * Real.log t ^ 2)) =
        J x / (x * Real.log x ^ 2) +
          ∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    let M_x : ℝ := psiPow k x + x ^ (k + 1) / (k + 1)
    have hM_x_nn : 0 ≤ M_x := by
      have := psiPow_nonneg k x; dsimp only [M_x]; positivity
    let w₂ : ℝ → ℝ := fun t ↦ (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
    have hw₂_cont : ContinuousOn w₂ (Set.Icc 2 x) := fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((continuousAt_const.add (continuousAt_const.div
        (Real.continuousAt_log ht0) hlogt)).div
        ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlogt))).continuousWithinAt
    have hw₂_bd : ∀ t ∈ Set.Icc (2 : ℝ) x, |w₂ t| ≤ 5 / (4 * Real.log 2 ^ 2) := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t := by
        have := Real.log_two_gt_d9
        linarith [Real.log_le_log two_pos ht.1]
      have h12 : 1 + 2 / Real.log t ≤ 5 := by
        have : 2 / Real.log t ≤ 4 := by rw [div_le_iff₀ hlogt_pos]; linarith
        linarith
      have hden : 4 * Real.log 2 ^ 2 ≤ t ^ 2 * Real.log t ^ 2 := by
        have hlog_le : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
        have hsq_t : 4 ≤ t ^ 2 := by nlinarith [ht.1]
        have hsq_l : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith [hlog2, hlog_le]
        nlinarith [sq_nonneg (Real.log 2)]
      dsimp only [w₂]
      rw [abs_of_pos (by positivity)]
      exact div_le_div₀ (by positivity) h12 (by positivity) hden
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
    let G₂ : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ g₀ p.2 * w₂ p.1)
    have hw₂_meas : Measurable w₂ :=
      (measurable_const.add (measurable_const.div Real.measurable_log)).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))
    have hG₂_meas : Measurable G₂ :=
      ((hg₀_meas.comp measurable_snd).mul (hw₂_meas.comp measurable_fst)).indicator hS_meas
    let μ : Measure ℝ := volume.restrict (Set.Ioc 2 x)
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    have hG₂_int : Integrable G₂ (μ.prod μ) := by
      refine Integrable.of_bound hG₂_meas.aestronglyMeasurable
        (M_x * (5 / (4 * Real.log 2 ^ 2))) ?_
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      filter_upwards with p hp
      rw [Real.norm_eq_abs]
      by_cases hpS : p ∈ S
      · simp only [G₂, Set.indicator_of_mem hpS, abs_mul]
        exact mul_le_mul (hg₀_bd x hx p.2 (Set.Ioc_subset_Icc_self hp.2))
          (hw₂_bd p.1 (Set.Ioc_subset_Icc_self hp.1)) (abs_nonneg _) hM_x_nn
      · simp only [G₂, Set.indicator_of_notMem hpS, abs_zero]
        positivity
    have hswap := MeasureTheory.integral_integral_swap (f := fun t u ↦ G₂ (t, u)) hG₂_int
    have hLHS : (∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)) =
        ∫ t : ℝ, (∫ u : ℝ, G₂ (t, u) ∂μ) ∂μ := by
      rw [intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ht.1.le
      have h_inner : (∫ u : ℝ, G₂ (t, u) ∂μ) = J t * w₂ t := by
        have heq_ind : (fun u : ℝ ↦ G₂ (t, u)) =
            (Set.Iic t).indicator (fun u : ℝ ↦ g₀ u * w₂ t) := by
          ext u; by_cases hu : u ≤ t <;> simp [G₂, S, hu]
        rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioc_of_le ht.2,
          ← intervalIntegral.integral_of_le ht2, intervalIntegral.integral_mul_const]
      rw [h_inner]; dsimp only [w₂]; ring
    have hw₂_ftc : ∀ u ∈ Set.Ioc (2 : ℝ) x,
        (∫ t in u..x, w₂ t) = (u * Real.log u ^ 2)⁻¹ - (x * Real.log x ^ 2)⁻¹ := by
      intro u hu
      have hu_le_x : u ≤ x := hu.2
      have hd : ∀ t ∈ Set.uIcc u x,
          HasDerivAt (fun s : ℝ ↦ -(s * Real.log s ^ 2)⁻¹) (w₂ t) t := by
        intro t ht
        rw [Set.uIcc_of_le hu_le_x] at ht
        have ht0 : t ≠ 0 := by linarith [hu.1, ht.1]
        have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [hu.1, ht.1])).ne'
        have hd_den : HasDerivAt (fun s : ℝ ↦ s * Real.log s ^ 2)
            (Real.log t ^ 2 + 2 * Real.log t) t := by
          have h1 := (hasDerivAt_id' t).mul ((Real.hasDerivAt_log ht0).pow 2)
          refine h1.congr_deriv ?_
          simp only [Pi.pow_apply]
          field_simp [ht0]; ring
        refine (hd_den.inv (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).neg.congr_deriv ?_
        dsimp only [w₂]; field_simp [ht0, hlogt]
      have hc : ContinuousOn w₂ (Set.uIcc u x) :=
        hw₂_cont.mono (Set.uIcc_of_le hu_le_x ▸ Set.Icc_subset_Icc_left hu.1.le)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      ring
    have hRHS : (∫ u in (2 : ℝ)..x, g₀ u / (u * Real.log u ^ 2)) - J x / (x * Real.log x ^ 2) =
        ∫ u : ℝ, (∫ t : ℝ, G₂ (t, u) ∂μ) ∂μ := by
      have hg₀_int : IntervalIntegrable g₀ volume 2 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        exact (integrableOn_const (C := M_x) (hs := measure_Icc_lt_top.ne)).mono'
          hg₀_meas.aestronglyMeasurable
          (by
            rw [ae_restrict_iff' measurableSet_Icc]
            filter_upwards with u hu; exact hg₀_bd x hx u hu)
      have hg₀_div_int :
          IntervalIntegrable (fun u : ℝ ↦ g₀ u / (u * Real.log u ^ 2)) volume 2 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
        exact (integrableOn_const (C := M_x / (2 * Real.log 2 ^ 2))
          (hs := measure_Icc_lt_top.ne)).mono'
          ((hg₀_meas.div
            (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable)
          (by
            rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards with u hu
            have hu_pos : 0 < u := by linarith [hu.1]
            have hlogu : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu.1
            rw [Real.norm_eq_abs, abs_div,
              abs_of_pos (mul_pos hu_pos (sq_pos_of_pos (by linarith [hlog2, hlogu])))]
            exact div_le_div₀ hM_x_nn (hg₀_bd x hx u hu) (by positivity) (by gcongr; exact hu.1))
      dsimp only [J]
      rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub hg₀_div_int (hg₀_int.mul_const _),
        intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have heq_ind : (fun t : ℝ ↦ G₂ (t, u)) =
          (Set.Ici u).indicator (fun t : ℝ ↦ g₀ u * w₂ t) := by
        ext t; by_cases ht : u ≤ t <;> simp [G₂, S, ht]
      have hIci_inter : Set.Ici u ∩ Set.Ioc 2 x = Set.Icc u x := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
      have h_inner :
          (∫ t : ℝ, G₂ (t, u) ∂μ) = g₀ u * ((u * Real.log u ^ 2)⁻¹ - (x * Real.log x ^ 2)⁻¹) := by
        rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici, hIci_inter,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hu.2,
          intervalIntegral.integral_const_mul, hw₂_ftc u hu]
      rw [h_inner, div_eq_mul_inv]
      ring
    linarith
  have hpow_int_bigO :
      (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) =O[atTop] g := by
    rcases lt_trichotomy (k - 1 / 2) (-1) with hlt | heq | hgt
    · have hk_half_neg : k + 1 / 2 < 0 := by linarith
      refine IsBigO.of_bound ((Real.log 2 ^ 2)⁻¹ * ((2 : ℝ) ^ (k + 1 / 2 : ℝ) / (-(k + 1 / 2)))) ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
      have hx_pos : 0 < x := by linarith
      have hdom :
          IntervalIntegrable (fun t : ℝ ↦ (Real.log 2 ^ 2)⁻¹ * t ^ (k - 1 / 2 : ℝ)) volume 2 x :=
        ((intervalIntegrable_rpow_mul_log_rpow (k - 1 / 2) 0 (by norm_num) hx2).congr
          fun t _ ↦ by simp).const_mul _
      have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) x,
          ‖t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)‖ ≤
            (Real.log 2 ^ 2)⁻¹ * t ^ (k - 1 / 2 : ℝ) := by
        intro t ht
        rw [mem_Ioc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        rw [Real.norm_of_nonneg (by positivity),
          show Real.log t ^ (-2 : ℝ) = (Real.log t ^ 2)⁻¹ by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
              Real.rpow_natCast],
          mul_comm]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (sq_pos_of_pos hlog2) (sq_le_sq.mpr (by
            rw [abs_of_pos hlog2, abs_of_pos hlogt_pos]; exact Real.log_le_log two_pos ht.1.le)))
          (by positivity)
      have hle :=
        intervalIntegral.norm_integral_le_of_norm_le hx2 (Filter.Eventually.of_forall hpt) hdom
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (2 : ℝ) x := by
        rw [Set.uIcc_of_le hx2]; intro h; linarith [h.1]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hlt.ne, h0_not_mem⟩)] at hle
      have hexp_eq : k - 1 / 2 + 1 = k + 1 / 2 := by ring
      rw [hexp_eq] at hle
      have hneg_pos : 0 < -(k + 1 / 2) := by linarith
      have hquot_le : (x ^ (k + 1 / 2 : ℝ) - (2 : ℝ) ^ (k + 1 / 2 : ℝ)) / (k + 1 / 2) ≤
          (2 : ℝ) ^ (k + 1 / 2 : ℝ) / (-(k + 1 / 2)) := by
        have heq_pos : (x ^ (k + 1 / 2 : ℝ) - (2 : ℝ) ^ (k + 1 / 2 : ℝ)) / (k + 1 / 2) =
            ((2 : ℝ) ^ (k + 1 / 2 : ℝ) - x ^ (k + 1 / 2 : ℝ)) / (-(k + 1 / 2)) := by
          field_simp [hk_half_neg.ne]; ring
        rw [heq_pos]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg hx_pos.le (k + 1 / 2 : ℝ)]) hneg_pos.le
      rw [Real.norm_of_nonneg (hg_pos x hx).le]
      calc ‖∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)‖
          ≤ (Real.log 2 ^ 2)⁻¹ *
              ((x ^ (k + 1 / 2 : ℝ) - (2 : ℝ) ^ (k + 1 / 2 : ℝ)) / (k + 1 / 2)) := hle
        _ ≤ (Real.log 2 ^ 2)⁻¹ * ((2 : ℝ) ^ (k + 1 / 2 : ℝ) / (-(k + 1 / 2))) := by gcongr
        _ ≤ ((Real.log 2 ^ 2)⁻¹ * ((2 : ℝ) ^ (k + 1 / 2 : ℝ) / (-(k + 1 / 2)))) * g x := by
            nlinarith [h1_le_g x hx, show 0 ≤ (Real.log 2 ^ 2)⁻¹ *
              ((2 : ℝ) ^ (k + 1 / 2 : ℝ) / (-(k + 1 / 2))) by positivity]
    · refine IsBigO.of_bound (Real.log 2)⁻¹ ?_
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hftc : (∫ t in (2 : ℝ)..x, t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) =
          (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
        have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
            HasDerivAt (fun s : ℝ ↦ -(Real.log s)⁻¹) (t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) t := by
          intro t ht
          rw [Set.uIcc_of_le hx2] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          refine ((Real.hasDerivAt_log ht0).inv hlogt_pos.ne').neg.congr_deriv ?_
          rw [Real.rpow_neg_one, show Real.log t ^ (-2 : ℝ) = (Real.log t ^ 2)⁻¹ by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
              Real.rpow_natCast]]
          field_simp [ht0, hlogt_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (intervalIntegrable_rpow_mul_log_rpow (-1) (-2) (by norm_num) hx2)]
        ring
      have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ) :=
        intervalIntegral.integral_nonneg hx2 fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity
      rw [heq, Real.norm_of_nonneg hint_nn, hftc, Real.norm_of_nonneg (hg_pos x hx).le]
      have h1 : (Real.log 2)⁻¹ - (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := by
        linarith [inv_nonneg.mpr hlogx_pos.le]
      nlinarith [h1_le_g x hx, inv_nonneg.mpr hlog2.le]
    · have hk_half_pos : 0 < k + 1 / 2 := by linarith
      obtain ⟨C_int, h_int⟩ :=
        (isBigO_integral_rpow_mul_log_rpow_sub (-2) hgt).bound
      obtain ⟨X_int, hX_int⟩ := Filter.eventually_atTop.mp h_int
      refine IsBigO.of_bound (1 / (k + 1 / 2) + |C_int|) ?_
      filter_upwards [eventually_ge_atTop (max (Real.exp 1) X_int)] with x hx
      have hx_e1 : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
      have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
      have hx_pos : 0 < x := by linarith
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e1)
      have hlogx_pos : 0 < Real.log x := by linarith
      have hX := hX_int x ((le_max_right _ _).trans hx)
      have hexp_eq : k - 1 / 2 + 1 = k + 1 / 2 := by ring
      have hr_eq : (-2 : ℝ) - 1 = -3 := by ring
      rw [hexp_eq, hr_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hX
      have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) :=
        intervalIntegral.integral_nonneg hx2 fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity
      have hlog_sq : Real.log x ≤ Real.log x ^ 2 := by
        nlinarith [sq_nonneg (Real.log x - 1)]
      have hlog_neg2 : Real.log x ^ (-2 : ℝ) ≤ (Real.log x)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx_pos.le,
          Real.rpow_natCast]
        exact inv_anti₀ hlogx_pos hlog_sq
      have hlog_neg3 : Real.log x ^ (-3 : ℝ) ≤ (Real.log x)⁻¹ := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogx_pos.le,
          Real.rpow_natCast]
        exact inv_anti₀ hlogx_pos (by nlinarith [hlog_sq, hlogx1])
      have h1 := (abs_le.mp hX).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C_int) (by positivity))
      rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg (hg_pos x hx_e1).le]
      calc (∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ))
          ≤ x ^ (k + 1 / 2 : ℝ) * Real.log x ^ (-2 : ℝ) / (k + 1 / 2) +
              |C_int| * (x ^ (k + 1 / 2 : ℝ) * Real.log x ^ (-3 : ℝ)) := by linarith
        _ ≤ x ^ (k + 1 / 2 : ℝ) * (Real.log x)⁻¹ / (k + 1 / 2) +
              |C_int| * (x ^ (k + 1 / 2 : ℝ) * (Real.log x)⁻¹) := by gcongr
        _ = (1 / (k + 1 / 2) + |C_int|) * (x ^ (k + 1 / 2 : ℝ) / Real.log x) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (1 / (k + 1 / 2) + |C_int|) * g x := by
            gcongr; dsimp only [g]; linarith [show 0 ≤ x ^ ((k + 1) / 2) * Real.log x by positivity]
  obtain ⟨C_pi, h_pow_int⟩ := hpow_int_bigO.bound
  obtain ⟨X_pi, hX_pi⟩ := Filter.eventually_atTop.mp h_pow_int
  have hI1_bigO : (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x,
      (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) =O[atTop] g := by
    refine IsBigO.of_bound (M₄ + 5 * M₄ * (|C_pi| + (Real.log 2)⁻¹)) ?_
    filter_upwards [eventually_ge_atTop (max (Real.exp 1) X_pi)] with x hx
    have hx_e1 : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
    have hx_pos : 0 < x := by linarith
    have hlogx1 : 1 ≤ Real.log x :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx_e1)
    have hlogx_pos : 0 < Real.log x := by linarith
    have hibp_x : (∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) =
        J x / (x * Real.log x ^ 2) +
          ∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2) := hibp x hx2
    rw [hibp_x, Real.norm_eq_abs, Real.norm_of_nonneg (hg_pos x hx_e1).le]
    have hterm1 : |J x / (x * Real.log x ^ 2)| ≤ M₄ * g x := by
      rw [abs_div, abs_of_pos (mul_pos hx_pos (sq_pos_of_pos hlogx_pos))]
      have hpow : x ^ (k + 3 / 2 : ℝ) / x = x ^ (k + 1 / 2 : ℝ) := by
        have h1 : x ^ (k + 3 / 2 : ℝ) = x ^ (k + 1 / 2 : ℝ) * x := by
          rw [show k + 3 / 2 = (k + 1 / 2) + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one]
        rw [h1]; field_simp [hx_pos.ne']
      have hdiv_le : x ^ (k + 1 / 2 : ℝ) / Real.log x ^ 2 ≤ x ^ (k + 1 / 2 : ℝ) / Real.log x := by
        rw [sq, ← div_div]
        exact div_le_self (by positivity) hlogx1
      have h1_le : 1 / Real.log x ^ 2 ≤ x ^ ((k + 1) / 2) * Real.log x := by
        have h1 : 1 / Real.log x ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hlogx_pos)]; nlinarith
        have h2 : 1 ≤ x ^ ((k + 1) / 2) := Real.one_le_rpow (by linarith) (by positivity)
        nlinarith
      calc |J x| / (x * Real.log x ^ 2)
          ≤ (M₄ * (x ^ (k + 3 / 2 : ℝ) + x)) / (x * Real.log x ^ 2) := by
            gcongr; exact hJ_bd x hx2
        _ = M₄ * (x ^ (k + 3 / 2 : ℝ) / x / Real.log x ^ 2 + (x / x) / Real.log x ^ 2) := by ring
        _ = M₄ * (x ^ (k + 1 / 2 : ℝ) / Real.log x ^ 2 + 1 / Real.log x ^ 2) := by
            rw [hpow, div_self hx_pos.ne']
        _ ≤ M₄ * g x :=
            mul_le_mul_of_nonneg_left (by dsimp only [g]; linarith) hM₄_pos.le
    have hdom : IntervalIntegrable
        (fun t : ℝ ↦ (5 * M₄) * (t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) +
          t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ))) volume 2 x :=
      ((intervalIntegrable_rpow_mul_log_rpow (k - 1 / 2) (-2) (by norm_num) hx2).add
        (intervalIntegrable_rpow_mul_log_rpow (-1) (-2) (by norm_num) hx2)).const_mul _
    have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) x,
        ‖J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)‖ ≤
          (5 * M₄) * (t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) +
            t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) := by
      intro t ht
      rw [mem_Ioc] at ht
      have ht2 : 2 ≤ t := ht.1.le
      have ht_pos : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log t := by
        have := Real.log_two_gt_d9
        linarith [Real.log_le_log two_pos ht2]
      have h12 : 1 + 2 / Real.log t ≤ 5 := by
        have : 2 / Real.log t ≤ 4 := by rw [div_le_iff₀ hlogt_pos]; linarith
        linarith
      have hpow : t ^ (k + 3 / 2 : ℝ) / t ^ 2 = t ^ (k - 1 / 2 : ℝ) := by
        have h1 : t ^ (k + 3 / 2 : ℝ) = t ^ (2 : ℝ) * t ^ (k - 1 / 2 : ℝ) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        rw [h1, Real.rpow_two]; field_simp [ht_pos.ne']
      rw [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 1 + 2 / Real.log t),
        abs_of_pos (by positivity : 0 < t ^ 2 * Real.log t ^ 2),
        show Real.log t ^ (-2 : ℝ) = (Real.log t ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
            Real.rpow_natCast]]
      calc |J t| * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
          ≤ (M₄ * (t ^ (k + 3 / 2 : ℝ) + t)) * 5 / (t ^ 2 * Real.log t ^ 2) := by
            gcongr; exact hJ_bd t ht2
        _ = (5 * M₄) * ((t ^ (k + 3 / 2 : ℝ) / t ^ 2) * (Real.log t ^ 2)⁻¹ +
              (t / t ^ 2) * (Real.log t ^ 2)⁻¹) := by ring
        _ = (5 * M₄) * (t ^ (k - 1 / 2 : ℝ) * (Real.log t ^ 2)⁻¹ +
              t ^ (-1 : ℝ) * (Real.log t ^ 2)⁻¹) := by
            rw [hpow, Real.rpow_neg_one]; field_simp [ht_pos.ne']
    have hle :=
      intervalIntegral.norm_integral_le_of_norm_le hx2 (Filter.Eventually.of_forall hpt) hdom
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (intervalIntegrable_rpow_mul_log_rpow (k - 1 / 2) (-2) (by norm_num) hx2)
        (intervalIntegrable_rpow_mul_log_rpow (-1) (-2) (by norm_num) hx2)] at hle
    have hftc2 : (∫ t in (2 : ℝ)..x, t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) ≤ (Real.log 2)⁻¹ := by
      have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
          HasDerivAt (fun s : ℝ ↦ -(Real.log s)⁻¹) (t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) t := by
        intro t ht
        rw [Set.uIcc_of_le hx2] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        refine ((Real.hasDerivAt_log ht0).inv hlogt_pos.ne').neg.congr_deriv ?_
        rw [Real.rpow_neg_one, show Real.log t ^ (-2 : ℝ) = (Real.log t ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le,
            Real.rpow_natCast]]
        field_simp [ht0, hlogt_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (intervalIntegrable_rpow_mul_log_rpow (-1) (-2) (by norm_num) hx2)]
      linarith [inv_nonneg.mpr hlogx_pos.le]
    have hX := hX_pi x ((le_max_right _ _).trans hx)
    have hint1_nn : 0 ≤ ∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ) :=
      intervalIntegral.integral_nonneg hx2 fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity
    rw [Real.norm_of_nonneg hint1_nn, Real.norm_of_nonneg (hg_pos x hx_e1).le] at hX
    have hint1_ub :
        (∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) ≤ |C_pi| * g x :=
      hX.trans (mul_le_mul_of_nonneg_right (le_abs_self C_pi) (hg_pos x hx_e1).le)
    have hterm2 : |∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)| ≤
        5 * M₄ * (|C_pi| + (Real.log 2)⁻¹) * g x := by
      calc |∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)|
          ≤ (5 * M₄) * ((∫ t in (2 : ℝ)..x, t ^ (k - 1 / 2 : ℝ) * Real.log t ^ (-2 : ℝ)) +
              ∫ t in (2 : ℝ)..x, t ^ (-1 : ℝ) * Real.log t ^ (-2 : ℝ)) := hle
        _ ≤ (5 * M₄) * (|C_pi| * g x + (Real.log 2)⁻¹ * g x) := by
            gcongr; nlinarith [h1_le_g x hx_e1, inv_nonneg.mpr hlog2.le]
        _ = 5 * M₄ * (|C_pi| + (Real.log 2)⁻¹) * g x := by ring
    calc |J x / (x * Real.log x ^ 2) +
            ∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)|
        ≤ |J x / (x * Real.log x ^ 2)| +
            |∫ t in (2 : ℝ)..x, J t * (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)| :=
          abs_add_le _ _
      _ ≤ (M₄ + 5 * M₄ * (|C_pi| + (Real.log 2)⁻¹)) * g x := by linarith
  let C_li : ℝ := (2 : ℝ) ^ (k + 1) / ((k + 1) * Real.log 2) -
    TauCeti.Real.logIntegral ((2 : ℝ) ^ (k + 1))
  have hconst_li : (fun x : ℝ ↦
      (1 / (k + 1)) * (∫ t in (2 : ℝ)..x, t ^ k / Real.log t ^ 2) +
        x ^ (k + 1) / ((k + 1) * Real.log x) -
          TauCeti.Real.logIntegral (x ^ (k + 1))) =O[atTop] g := by
    refine IsBigO.of_bound |C_li| ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx2 : 2 ≤ x := by have := Real.add_one_le_exp 1; linarith
    let Φ : ℝ → ℝ := fun u ↦ u ^ (k + 1) / ((k + 1) * Real.log u) -
      TauCeti.Real.logIntegral (u ^ (k + 1))
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt Φ (-(t ^ k / ((k + 1) * Real.log t ^ 2))) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hpow_gt1 : 1 < t ^ (k + 1) := Real.one_lt_rpow (by linarith [ht.1]) hk1_pos
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1) * Real.log u))
          (t ^ k / Real.log t - t ^ k / ((k + 1) * Real.log t ^ 2)) t := by
        have hnum := Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := k + 1)
        have hden := (Real.hasDerivAt_log ht_pos.ne').const_mul (k + 1)
        refine (hnum.div hden (mul_ne_zero hk1_pos.ne' hlogt.ne')).congr_deriv ?_
        have hpow_split : t ^ (k + 1) = t ^ k * t := by
          rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [show (k + 1) - 1 = k by ring, hpow_split]
        have halg : ∀ a : ℝ, ((k + 1) * a * ((k + 1) * Real.log t) -
            a * t * ((k + 1) * t⁻¹)) / ((k + 1) * Real.log t) ^ 2 =
            a / Real.log t - a / ((k + 1) * Real.log t ^ 2) := by
          intro a
          field_simp [hk1_pos.ne', hlogt.ne', ht_pos.ne']
        exact halg (t ^ k)
      have hd2 : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.logIntegral (u ^ (k + 1)))
          (t ^ k / Real.log t) t := by
        have hcomp := (hasDerivAt_logIntegral hpow_gt1).comp t
          (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne') (p := k + 1))
        refine hcomp.congr_deriv ?_
        rw [Real.log_rpow ht_pos, show (k + 1) - 1 = k by ring]
        field_simp [hk1_pos.ne', hlogt.ne']
      refine (hd1.sub hd2).congr_deriv ?_
      ring
    have hi :
        IntervalIntegrable (fun t : ℝ ↦ -(t ^ k / ((k + 1) * Real.log t ^ 2))) volume 2 x := by
      have hi0 : IntervalIntegrable (fun t : ℝ ↦ t ^ k / Real.log t ^ 2) volume 2 x :=
        (intervalIntegrable_rpow_mul_log_rpow k (-2) (by norm_num) hx2).congr fun t ht ↦ by
          rw [Set.uIoc_of_le hx2] at ht
          have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogt,
            Real.rpow_natCast, div_eq_mul_inv]
      exact (hi0.div_const (k + 1)).neg.congr fun t _ ↦ by
        simp only [Pi.neg_apply]; field_simp [hk1_pos.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hint_div : (∫ t in (2 : ℝ)..x, -(t ^ k / ((k + 1) * Real.log t ^ 2))) =
        -((1 / (k + 1)) * ∫ t in (2 : ℝ)..x, t ^ k / Real.log t ^ 2) := by
      rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx2] at ht
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [hk1_pos.ne', hlogt]
    rw [hint_div] at hftc
    have heq : (1 / (k + 1)) * (∫ t in (2 : ℝ)..x, t ^ k / Real.log t ^ 2) +
        x ^ (k + 1) / ((k + 1) * Real.log x) - TauCeti.Real.logIntegral (x ^ (k + 1)) = C_li := by
      dsimp only [Φ, C_li] at hftc ⊢; linarith
    rw [heq, Real.norm_eq_abs, Real.norm_of_nonneg (hg_pos x hx).le]
    nlinarith [abs_nonneg C_li, h1_le_g x hx]
  have hE_rpow : (fun x : ℝ ↦
      -((Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ) -
        TauCeti.Real.logIntegral (x ^ (k + 1)))) =O[atTop] g := by
    have hcomp := (schoenfeld_primeCounting_sub_logIntegral hRH).neg_left.comp_tendsto
      (tendsto_rpow_atTop hk1_pos)
    refine hcomp.trans (IsBigO.of_bound (k + 1) ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlogx : 0 < Real.log x := by
      have := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hx); linarith
    dsimp only [Function.comp_def, g]
    have hpow : (x ^ (k + 1)) ^ (1 / 2 : ℝ) = x ^ ((k + 1) / 2) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
    have hlog_pow : Real.log (x ^ (k + 1)) = (k + 1) * Real.log x := Real.log_rpow hx_pos _
    rw [hpow, hlog_pow, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith [show 0 ≤ x ^ (k + 1 / 2 : ℝ) / Real.log x by positivity]
  have htot := hpi_pi.add (hI1_bigO.add (hconst_li.add hE_rpow))
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [primePowerCountingPow_eq_abel_psiPow hk_ne hx]
  have hint_eq :
      (∫ t in (2 : ℝ)..x, (psiPow k t - t ^ (k + 1) / (k + 1)) / (t * Real.log t ^ 2)) =
      ∫ t in (2 : ℝ)..x,
        psiPow k t / (t * Real.log t ^ 2) - t ^ (k + 1) / ((k + 1) * t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [hk1_pos.ne', ht0, hlogt]
  have hden_eq : x ^ (k + 1) / ((k + 1) * Real.log x) = x ^ (k + 1) / (k + 1) / Real.log x := by
    rw [div_div, mul_comm]
  rw [hint_eq, hden_eq]
  ring

/-- Conditional Riemann Hypothesis asymptotic for $\pi_k(x) - \pi(\lfloor x^{k+1} \rfloor_+)$
for $k > -1$, aliasing `lemma5_piPow_sub_pi_rpow`. -/
theorem lemma5_piPow_sub_pi_rpow_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (piPow k x - (Nat.primeCounting ⌊x ^ (k + 1)⌋₊ : ℝ)) -
      (psiPow k x - x ^ (k + 1) / (k + 1)) / Real.log x) =O[atTop]
      fun x : ℝ ↦ x ^ ((k + 1) / 2) * Real.log x + x ^ (k + 1 / 2 : ℝ) / Real.log x :=
  lemma5_piPow_sub_pi_rpow hRH hk

end

end Papers.arxiv_2209_12845
