module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2212_01411.Defs
public import Papers.arxiv_2212_01411.FourierSmoothing
public import Papers.arxiv_2212_01411.PrimeMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Papers.arxiv_2212_01411.PrimeCovariance

/-!
# Characteristic Function Comparison (Lemma 9) and Prime-Sum Gaussianity (Proposition 6)

This module proves Lemma 9 and Proposition 6 of Asher Roberts (`arXiv:2212.01411`), comparing the
characteristic function and law of the truncated prime sum `SelbergCLT.vecP1` under the uniform
measure on `(T, 2T]` against the centered bivariate Gaussian with empirical covariance
`SelbergCLT.tildeCovMatrix`.

## Main declarations

- `SelbergCLT.prod_besselJ_zero_eq_tsum_diagMoment`: expansion of `∏_{p ∈ S} J₀(‖c p‖)` as an
  absolutely convergent series in `SelbergCLT.diagMoment`.
- `SelbergCLT.abs_besselJ_zero_sub_exp_le` and `SelbergCLT.abs_besselJ_zero_le_exp`: elementary
  Bessel `J₀` to Gaussian comparison and decay bounds.
- `SelbergCLT.norm_cexp_I_mul_sub_taylor_sum_le`: quantitative Taylor remainder bound for
  `x ↦ exp(i x)`.
- `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le` and
  `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le_one`: Lemma 9, proving uniform
  `O(1 / (log log T)²)` closeness of characteristic functions on `openBox2 (C₀ √(log log T))`.
- `SelbergCLT.dudleyDistRV_vecP1_tildeZ_isBigO`: Proposition 6, proving that the Dudley distance
  between the law of `vecP1` and `multivariateGaussian 0 (tildeCovMatrix ...)` is
  `O(1 / √(log log T))`.

## Source correspondence

- Lemma :
  `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le` and
  `SelbergCLT.exists_norm_charFun2_vecP1_sub_gaussian_le_one`.
- Proposition :
  `SelbergCLT.dudleyDistRV_vecP1_tildeZ_isBigO`.

## Formalization Notes
None.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Nat Real Topology RealInnerProductSpace

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.MeasureTheory
open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Bessel `J₀` Series Expansion and Gaussian Approximation -/

private def besselTerm (c : ℕ → ℂ) (p j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * ((‖c p‖ ^ 2 / 4 : ℝ) : ℂ) ^ j / ((j.factorial : ℝ) : ℂ) ^ 2

private lemma hasSum_besselTerm (c : ℕ → ℂ) (p : ℕ) :
    HasSum (besselTerm c p) (Real.besselJ 0 ‖c p‖ : ℂ) := by
  have hreal := Real.hasSum_besselJ_natCast 0 ‖c p‖
  rw [Nat.cast_zero] at hreal
  refine (Complex.ofRealCLM.hasSum hreal).congr_fun fun j ↦ ?_
  dsimp only [Complex.ofRealCLM_apply, besselTerm]
  have hpow : ((‖c p‖ : ℂ) / 2) ^ (2 * j) = ((‖c p‖ : ℂ) ^ 2 / 4) ^ j := by
    rw [pow_mul, div_pow]; norm_num
  simp only [add_zero, ← sq]; push_cast; rw [hpow]

private lemma summable_norm_besselTerm (c : ℕ → ℂ) (p : ℕ) :
    Summable fun j : ℕ ↦ ‖besselTerm c p j‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (Real.summable_pow_div_factorial (‖c p‖ ^ 2 / 4))
  dsimp only [besselTerm]
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma diagMoment_term_eq_sum_piAntidiag (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ) =
      ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, besselTerm c p (e p) := by
  rw [diagMoment_def]
  have hfact_ne : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  have h2 : (2 : ℂ) ^ (-(2 * k : ℤ)) = ((4 : ℂ)⁻¹) ^ k := by
    rw [show -(2 * k : ℤ) = -(2 * (k : ℤ)) by ring, zpow_neg, zpow_mul, zpow_natCast,
      show (2 : ℂ) ^ (2 : ℤ) = 4 by norm_num, inv_pow]
  have hcancel : (-1 : ℂ) ^ k / ((2 * k).factorial : ℂ) *
      ((2 : ℂ) ^ (-(2 * k : ℤ)) * ((2 * k).factorial : ℂ) *
        ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, ((‖c p‖ : ℂ) ^ 2) ^ e p / ((e p).factorial : ℂ) ^ 2) =
      ((-1 / 4 : ℂ) ^ k) *
        ∑ e ∈ S.piAntidiag k, ∏ p ∈ S, ((‖c p‖ : ℂ) ^ 2) ^ e p / ((e p).factorial : ℂ) ^ 2 := by
    rw [h2]; field_simp [hfact_ne]; rw [← mul_pow]; ring
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← (Finset.mem_piAntidiag.1 he).1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  dsimp only [besselTerm]; push_cast; rw [← mul_div_assoc, ← mul_pow, ← mul_pow]; congr 2; ring

private lemma diagMoment_nonneg (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    0 ≤ diagMoment S c k := by
  rw [diagMoment_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma norm_diagMoment_term_le (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    ‖((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ)‖ ≤
      ((1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (diagMoment_nonneg S c k), one_div_mul_eq_div]
  have hfact_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine (div_le_div_of_nonneg_right
    (diagMoment_le_factorial_mul_pow S c k) hfact_pos.le).trans_eq ?_
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h2k]; field_simp [hfact_pos.ne']; rw [← mul_pow]; congr 1; ring

private lemma summable_norm_diagMoment_term (S : Finset ℕ) (c : ℕ → ℂ) :
    Summable fun k : ℕ ↦
      ‖((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_diagMoment_term_le S c)
    (Real.summable_pow_div_factorial ((1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2))

/-- Product of `J₀(‖c p‖)` over a finite set `S` equals the absolutely convergent series
`∑' k, ((-1)^k / (2k)!) * diagMoment S c k`. -/
theorem prod_besselJ_zero_eq_tsum_diagMoment (S : Finset ℕ) (c : ℕ → ℂ) :
    ∏ p ∈ S, (Real.besselJ 0 ‖c p‖ : ℂ) =
      ∑' k : ℕ, ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]; symm
      rw [tsum_eq_single 0]
      · simp [diagMoment_def]
      · intro k hk; simp [diagMoment_def, Finset.piAntidiag_empty_of_ne_zero hk]
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, ← (hasSum_besselTerm c a).tsum_eq,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
          (summable_norm_besselTerm c a) (summable_norm_diagMoment_term S c)]
      refine tsum_congr fun n ↦ ?_
      simp_rw [diagMoment_term_eq_sum_piAntidiag]
      have hmul_sum : ∑ j ∈ Finset.range (n + 1),
          besselTerm c a j * ∑ e ∈ S.piAntidiag (n - j), ∏ p ∈ S, besselTerm c p (e p) =
          ∑ x ∈ (Finset.range (n + 1)).sigma (fun j ↦ S.piAntidiag (n - j)),
            besselTerm c a x.1 * ∏ p ∈ S, besselTerm c p (x.2 p) := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      rw [hmul_sum]
      refine Finset.sum_nbij' (fun x ↦ Function.update x.2 a x.1)
        (fun e ↦ ⟨e a, Function.update e a 0⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨j, f⟩ hx
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hx
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun p hp ↦ ?_⟩
        · rw [Finset.sum_insert ha, Function.update_self,
            Finset.sum_congr rfl fun p hp ↦ Function.update_of_ne (ne_of_mem_of_not_mem hp ha) j f,
            hx.2.1]; omega
        · by_cases hpa : p = a
          · subst p; exact Finset.mem_insert_self a S
          · rw [Function.update_of_ne hpa] at hp; exact Finset.mem_insert_of_mem (hx.2.2 p hp)
      · intro e he
        rw [Finset.mem_piAntidiag] at he
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
        dsimp only
        have hsum : ∑ x ∈ insert a S, e x = n := he.1
        have hea_le : e a ≤ n := by
          rw [← hsum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_insert_self a S)
        refine ⟨by omega, ?_, fun p hp ↦ ?_⟩
        · rw [Finset.sum_insert ha] at hsum
          change ∑ p ∈ S, Function.update e a 0 p = n - e a
          rw [Finset.sum_congr rfl fun p hp ↦
            Function.update_of_ne (ne_of_mem_of_not_mem hp ha) 0 e]
          change ∑ x ∈ S, e x = n - e a; omega
        · by_cases hpa : p = a
          · subst p; simp at hp
          · rw [Function.update_of_ne hpa] at hp
            exact (Finset.mem_insert.1 (he.2 p hp)).resolve_left hpa
      · rintro ⟨j, f⟩ hx
        rw [Finset.mem_sigma, Finset.mem_piAntidiag] at hx
        refine Sigma.ext (by simp) (heq_of_eq ?_)
        ext p; by_cases hpa : p = a
        · subst p; simp only [Function.update_self]; exact (not_imp_comm.1 (hx.2.2 a) ha).symm
        · simp [Function.update_of_ne hpa]
      · intro e _; ext p; by_cases hpa : p = a
        · subst p; simp
        · simp [Function.update_of_ne hpa]
      · rintro ⟨j, f⟩ _
        rw [Finset.prod_insert ha, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun p hp ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]

private lemma norm_prod_besselJ_zero_sub_sum_diagMoment_le (S : Finset ℕ) (c : ℕ → ℂ) (M : ℕ)
    (hV : (1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2 ≤ (M + 1 : ℝ)) :
    ‖(∏ p ∈ S, (Real.besselJ 0 ‖c p‖ : ℂ)) -
        ∑ k ∈ Finset.range M,
          ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ)‖ ≤
      2 * (((1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2) ^ M / (M.factorial : ℝ)) := by
  set f : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ)
  set W : ℝ := (1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2
  have hW_nn : 0 ≤ W := by positivity
  have hsum_f : Summable f := (summable_norm_diagMoment_term S c).of_norm
  rw [prod_besselJ_zero_eq_tsum_diagMoment]
  have hsplit : (∑' k : ℕ, f k) - ∑ k ∈ Finset.range M, f k = ∑' j : ℕ, f (M + j) := by
    have h := hsum_f.sum_add_tsum_nat_add M
    rw [tsum_congr fun j ↦ by rw [add_comm]] at h
    exact sub_eq_of_eq_add' h.symm
  rw [hsplit]
  have hterm_le : ∀ j : ℕ, ‖f (M + j)‖ ≤ (W ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j
    refine (norm_diagMoment_term_le S c (M + j)).trans ?_
    have hfact_ge : (M.factorial : ℝ) * ((M + 1 : ℝ) ^ j) ≤ ((M + j).factorial : ℝ) := by
      have hnat : M.factorial * (M + 1) ^ j ≤ (M + j).factorial := by
        induction j with
        | zero => simp
        | succ j ih =>
            rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
            calc M.factorial * (M + 1) ^ j * (M + 1)
                ≤ (M + j).factorial * (M + 1) := Nat.mul_le_mul_right _ ih
              _ ≤ (M + j).factorial * (M + j + 1) := Nat.mul_le_mul_left _ (by omega)
              _ = (M + j + 1) * (M + j).factorial := Nat.mul_comm _ _
      exact_mod_cast hnat
    have hW_div : W / (M + 1 : ℝ) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).2 (by dsimp [W]; linarith)
    calc W ^ (M + j) / ((M + j).factorial : ℝ)
        ≤ W ^ (M + j) / ((M.factorial : ℝ) * (M + 1 : ℝ) ^ j) :=
          div_le_div_of_nonneg_left (pow_nonneg hW_nn _) (by positivity) hfact_ge
      _ = (W ^ M / (M.factorial : ℝ)) * (W / (M + 1 : ℝ)) ^ j := by rw [pow_add, div_pow]; ring
      _ ≤ (W ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW_div j) (by positivity)
  have hgeo : Summable fun j : ℕ ↦ (W ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_s : Summable fun j : ℕ ↦ ‖f (M + j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeo
  calc ‖∑' j : ℕ, f (M + j)‖
      ≤ ∑' j : ℕ, ‖f (M + j)‖ := norm_tsum_le_tsum_norm hnorm_s
    _ ≤ ∑' j : ℕ, (W ^ M / (M.factorial : ℝ)) * (1 / 2 : ℝ) ^ j :=
        hnorm_s.tsum_le_tsum hterm_le hgeo
    _ = (W ^ M / (M.factorial : ℝ)) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * (W ^ M / (M.factorial : ℝ)) := by norm_num; ring

private lemma besselJ_zero_bounds_of_abs_le_two {x : ℝ} (hx : |x| ≤ 2) :
    1 - x ^ 2 / 4 ≤ Real.besselJ 0 x ∧ Real.besselJ 0 x ≤ 1 - x ^ 2 / 4 + x ^ 4 / 64 := by
  set u : ℝ := x ^ 2 / 4
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have : x ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    dsimp [u]; linarith
  set t : ℕ → ℝ := fun j ↦ u ^ j / ((j.factorial : ℝ) ^ 2)
  have ht_anti : ∀ j : ℕ, t (j + 1) ≤ t j := fun j ↦ by
    dsimp [t]
    have hnum : u ^ (j + 1) ≤ u ^ j := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hu0 j) hu1
    have hden : ((j.factorial : ℝ) ^ 2) ≤ (((j + 1).factorial : ℝ) ^ 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le (Nat.le_succ j)) 2
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (pow_nonneg hu0 j) (by positivity) hden)
  have hhas : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * t j) (Real.besselJ 0 x) := by
    have h0 := Real.hasSum_besselJ_natCast 0 x; rw [Nat.cast_zero] at h0
    refine h0.congr_fun fun j ↦ ?_
    dsimp [t, u]; rw [pow_mul, ← sq, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]; ring
  have htend := hhas.tendsto_sum_nat
  have hlo : ∀ n : ℕ, 1 - u ≤ ∑ j ∈ Finset.range (2 * n + 2), (-1 : ℝ) ^ j * t j := by
    intro n; induction n with
    | zero => simp [Finset.sum_range_succ, t]
    | succ n ih =>
        rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hev : (-1 : ℝ) ^ (2 * n + 2) = 1 := by
          rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
        have hodd : (-1 : ℝ) ^ (2 * n + 2 + 1) = -1 := by rw [pow_succ, hev]; norm_num
        rw [hev, hodd]; linarith [ht_anti (2 * n + 2)]
  have hhi : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n + 3), (-1 : ℝ) ^ j * t j ≤ 1 - u + u ^ 2 / 4 := by
    intro n; induction n with
    | zero => simp [Finset.sum_range_succ, t]; ring_nf; rfl
    | succ n ih =>
        rw [show 2 * (n + 1) + 3 = (2 * n + 3) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have hodd : (-1 : ℝ) ^ (2 * n + 3) = -1 := by
          rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        have hev : (-1 : ℝ) ^ (2 * n + 3 + 1) = 1 := by rw [pow_succ, hodd]; norm_num
        rw [hodd, hev]; linarith [ht_anti (2 * n + 3)]
  refine ⟨ge_of_tendsto (htend.comp (Filter.tendsto_atTop_mono
      (fun n : ℕ ↦ show n ≤ 2 * n + 2 by omega) tendsto_id)) (Eventually.of_forall hlo), ?_⟩
  have hup := le_of_tendsto (htend.comp (Filter.tendsto_atTop_mono
    (fun n : ℕ ↦ show n ≤ 2 * n + 3 by omega) tendsto_id)) (Eventually.of_forall hhi)
  rwa [show u ^ 2 / 4 = x ^ 4 / 64 by dsimp [u]; ring] at hup

/-- Universal quartic approximation error between `J₀(x)` and `exp(-x² / 4)` for all `x : ℝ`. -/
theorem abs_besselJ_zero_sub_exp_le (x : ℝ) :
    |Real.besselJ 0 x - Real.exp (-(x ^ 2) / 4)| ≤ (1 / 8) * x ^ 4 := by
  by_cases hx : |x| ≤ 2
  · obtain ⟨hJ_lo, hJ_hi⟩ := besselJ_zero_bounds_of_abs_le_two hx
    set u : ℝ := x ^ 2 / 4
    have hexp_lo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hexp_hi : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
      let g : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
      have hderiv : ∀ s : ℝ, HasDerivAt g (-1 + s + Real.exp (-s)) s := fun s ↦ by
        convert (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
          (((hasDerivAt_id' s).fun_pow 2).div_const 2)).fun_sub
          (hasDerivAt_id' s).fun_neg.exp using 1; ring
      have hg0 : g 0 ≤ g u := (monotone_of_deriv_nonneg (fun s ↦ (hderiv s).differentiableAt)
        fun s ↦ by rw [(hderiv s).deriv]; linarith [Real.add_one_le_exp (-s)]) (by positivity)
      simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, neg_zero, Real.exp_zero, sub_self] at hg0; linarith
    rw [show -(x ^ 2) / 4 = -u by dsimp [u]; ring, abs_le]
    have hu2_eq : u ^ 2 / 2 = x ^ 4 / 32 := by dsimp [u]; ring
    have hx4_nn : 0 ≤ x ^ 4 := by positivity
    constructor <;> linarith
  · push Not at hx
    have h16 : (16 : ℝ) ≤ x ^ 4 := by
      have : (4 : ℝ) ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      nlinarith
    have hJ : |Real.besselJ 0 x| ≤ 1 := by simpa using Real.abs_besselJ_natCast_le_one 0 x
    have hE : |Real.exp (-(x ^ 2) / 4)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    linarith [abs_sub (Real.besselJ 0 x) (Real.exp (-(x ^ 2) / 4))]

/-- Gaussian decay upper bound `|J₀(x)| ≤ exp(-x² / 8)` for `|x| ≤ 2`. -/
theorem abs_besselJ_zero_le_exp {x : ℝ} (hx : |x| ≤ 2) :
    |Real.besselJ 0 x| ≤ Real.exp (-(x ^ 2) / 8) := by
  obtain ⟨hJ_lo, hJ_hi⟩ := besselJ_zero_bounds_of_abs_le_two hx
  have hx2 : x ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [abs_of_nonneg (by linarith)]
  have hpoly : 1 - x ^ 2 / 4 + x ^ 4 / 64 ≤ 1 - x ^ 2 / 8 := by nlinarith [sq_nonneg x]
  exact (hJ_hi.trans hpoly).trans (by linarith [Real.add_one_le_exp (-(x ^ 2) / 8)])

private lemma abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b m : ι → ℝ)
    (ha : ∀ i ∈ S, |a i| ≤ m i) (hb : ∀ i ∈ S, |b i| ≤ m i) (hm : ∀ i ∈ S, 0 < m i) :
    |(∏ i ∈ S, a i) - ∏ i ∈ S, b i| ≤ (∏ i ∈ S, m i) * ∑ i ∈ S, |a i - b i| / m i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have haS : ∀ i ∈ S, |a i| ≤ m i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hbS : ∀ i ∈ S, |b i| ≤ m i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
      have hmS : ∀ i ∈ S, 0 < m i := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
      have hmp : 0 < m p := hm p (Finset.mem_insert_self p S)
      have hprod_a : |∏ i ∈ S, a i| ≤ ∏ i ∈ S, m i := by
        rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) haS
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp,
        show a p * (∏ i ∈ S, a i) - b p * (∏ i ∈ S, b i) =
          (a p - b p) * (∏ i ∈ S, a i) + b p * ((∏ i ∈ S, a i) - ∏ i ∈ S, b i) by ring]
      calc |(a p - b p) * (∏ i ∈ S, a i) + b p * ((∏ i ∈ S, a i) - ∏ i ∈ S, b i)|
          ≤ |a p - b p| * |∏ i ∈ S, a i| + |b p| * |(∏ i ∈ S, a i) - ∏ i ∈ S, b i| := by
            simpa [abs_mul] using abs_add_le ((a p - b p) * ∏ i ∈ S, a i)
              (b p * ((∏ i ∈ S, a i) - ∏ i ∈ S, b i))
        _ ≤ |a p - b p| * (∏ i ∈ S, m i) +
              m p * ((∏ i ∈ S, m i) * ∑ i ∈ S, |a i - b i| / m i) :=
            add_le_add (mul_le_mul_of_nonneg_left hprod_a (abs_nonneg _))
              (mul_le_mul (hb p (Finset.mem_insert_self p S)) (ih haS hbS hmS)
                (abs_nonneg _) hmp.le)
        _ = (m p * ∏ i ∈ S, m i) * (|a p - b p| / m p + ∑ i ∈ S, |a i - b i| / m i) := by
            field_simp [hmp.ne']

/-! ### Part 2: Quantitative Taylor Bound for `exp(i x)` -/

private lemma norm_cexp_I_mul_sub_taylor_sum_le_nat (N : ℕ) :
    ∀ x : ℝ,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
          ∑ m ∈ Finset.range N, (Complex.I ^ m / (m.factorial : ℂ)) * (x : ℂ) ^ m‖ ≤
        |x| ^ N / (N.factorial : ℝ) := by
  induction N with
  | zero => intro x; simp [Complex.norm_exp_I_mul_ofReal]
  | succ N ih =>
      intro x
      let R : ℕ → ℝ → ℂ := fun n t ↦
        Complex.exp (Complex.I * (t : ℂ)) -
          ∑ m ∈ Finset.range n, (Complex.I ^ m / (m.factorial : ℂ)) * (t : ℂ) ^ m
      change ‖R (N + 1) x‖ ≤ |x| ^ (N + 1) / ((N + 1).factorial : ℝ)
      have hR0 : R (N + 1) 0 = 0 := by
        dsimp only [R]
        rw [Finset.sum_range_succ', Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          Finset.sum_eq_zero fun m _ ↦ by rw [zero_pow (Nat.succ_ne_zero m), mul_zero]]
        simp
      have hderiv : ∀ t : ℝ, HasDerivAt (R (N + 1)) (Complex.I * R N t) t := fun t ↦ by
        have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
          simpa using (hasDerivAt_id' t).ofReal_comp
        have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
            (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
          simpa [mul_comm] using (hofReal.const_mul Complex.I).cexp
        have hpoly : HasDerivAt
            (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 1),
              (Complex.I ^ m / (m.factorial : ℂ)) * (s : ℂ) ^ m)
            (Complex.I * ∑ m ∈ Finset.range N,
              (Complex.I ^ m / (m.factorial : ℂ)) * (t : ℂ) ^ m) t := by
          have hsum_d : HasDerivAt
              (fun s : ℝ ↦ ∑ m ∈ Finset.range (N + 1),
                (Complex.I ^ m / (m.factorial : ℂ)) * (s : ℂ) ^ m)
              (∑ m ∈ Finset.range (N + 1),
                (Complex.I ^ m / (m.factorial : ℂ)) * ((m : ℂ) * (t : ℂ) ^ (m - 1) * 1)) t :=
            HasDerivAt.fun_sum fun m _ ↦ (hofReal.fun_pow m).const_mul _
          refine hsum_d.congr_deriv ?_
          rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, mul_zero, add_zero,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hfac : ((m + 1).factorial : ℂ) = (m + 1 : ℂ) * (m.factorial : ℂ) := by
            exact_mod_cast Nat.factorial_succ m
          have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
          rw [Nat.add_sub_cancel, pow_succ, hfac]; push_cast; field_simp [hm1, hmf]
        convert hexp.fun_sub hpoly using 1; dsimp only [R]; ring
      have hcont : Continuous fun t : ℝ ↦ Complex.I * R N t := by
        dsimp only [R]
        exact continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).sub
          (continuous_finsetSum _ fun m _ ↦
            continuous_const.mul (Complex.continuous_ofReal.pow m)))
      rw [← show ∫ t in (0 : ℝ)..x, Complex.I * R N t = R (N + 1) x by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
          (hcont.intervalIntegrable _ _), hR0, sub_zero]]
      have hfact_succ : ((N + 1).factorial : ℝ) = (N + 1 : ℝ) * (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ N
      rcases le_or_gt 0 x with hx | hx
      · have hle := intervalIntegral.norm_integral_le_of_norm_le hx (μ := volume)
          (f := fun t : ℝ ↦ Complex.I * R N t) (g := fun t : ℝ ↦ t ^ N / (N.factorial : ℝ))
          (ae_of_all _ fun t ht ↦ by
            rw [norm_mul, Complex.norm_I, one_mul]
            simpa [abs_of_nonneg ht.1.le] using ih t)
          (((continuous_pow N).div_const _).intervalIntegrable 0 x)
        rw [abs_of_nonneg hx]
        refine hle.trans_eq ?_
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N), sub_zero,
          div_div, hfact_succ, mul_comm]
      · rw [intervalIntegral.integral_symm, norm_neg, abs_of_neg hx]
        have hle := intervalIntegral.norm_integral_le_of_norm_le hx.le (μ := volume)
          (f := fun t : ℝ ↦ Complex.I * R N t) (g := fun t : ℝ ↦ (-t) ^ N / (N.factorial : ℝ))
          (ae_of_all _ fun t ht ↦ by
            rw [norm_mul, Complex.norm_I, one_mul]
            simpa [abs_of_nonpos ht.2] using ih t)
          (((continuous_neg.pow N).div_const _).intervalIntegrable x 0)
        refine hle.trans_eq ?_
        have hsub := intervalIntegral.integral_comp_neg
          (f := fun t : ℝ ↦ t ^ N / (N.factorial : ℝ)) (a := x) (b := 0)
        rw [neg_zero] at hsub
        rw [hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N),
          sub_zero, div_div, hfact_succ, mul_comm]

/-- Quantitative Taylor remainder bound for `exp(i x)` truncated at order `2 * M`. -/
theorem norm_cexp_I_mul_sub_taylor_sum_le (x : ℝ) (M : ℕ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ m ∈ Finset.range (2 * M), (Complex.I ^ m / (m.factorial : ℂ)) * (x : ℂ) ^ m‖ ≤
      |x| ^ (2 * M) / ((2 * M).factorial : ℝ) :=
  norm_cexp_I_mul_sub_taylor_sum_le_nat (2 * M) x

/-! ### Part 3: Lemma 9 — Characteristic Function Comparison -/

private lemma charFun2_eq_charFun (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun2 μ ξ = MeasureTheory.charFun μ ξ := by
  rw [charFun2_def, MeasureTheory.charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hinner : ⟪x, ξ⟫ = ξ 0 * x 0 + ξ 1 * x 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [hinner, mul_comm]

private lemma charFun2_multivariateGaussian_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun2 (multivariateGaussian 0 M) ξ = (Real.exp (-(ξ ⬝ᵥ M.mulVec ξ) / 2) : ℂ) := by
  rw [charFun2_eq_charFun, charFun_multivariateGaussian hM, inner_zero_right, Complex.ofReal_zero,
    zero_mul, zero_sub]
  have hrhs : -(((ξ ⬝ᵥ M *ᵥ ξ : ℝ) : ℂ) / 2) = ((-(ξ ⬝ᵥ M *ᵥ ξ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs, ← Complex.ofReal_exp]

private lemma combo_eq_vecP1_dot (K K' T h h' : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ξ 0 * (vecP1 K K' T h h' t) 0 + ξ 1 * (vecP1 K K' T h h' t) 1 =
      primeComboSum K K' T h h' (ξ 0 / tildeStdDev K' T) (ξ 1 / tildeStdDev K' T) t := by
  rw [vecP1_def, primeComboSum_def, euclideanPair_apply_zero, euclideanPair_apply_one,
    primeSum1_def, primeSum1_def, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

private lemma primeSumVar1_le_two_mul_norm_sq {K K' T h h' : ℝ} (hσ : 1 / 2 ≤ sigmaZero K T)
    (hstd : 0 < tildeStdDev K' T) (ξ : EuclideanSpace ℝ (Fin 2)) :
    primeSumVar1 K K' T h h' (ξ 0 / tildeStdDev K' T) (ξ 1 / tildeStdDev K' T) ≤
      2 * ((ξ 0) ^ 2 + (ξ 1) ^ 2) := by
  have hle := primeSumVar1_le_primeSumVar_half (K := K) (K' := K') (T := T) (h := h) (h' := h')
    (u := ξ 0 / tildeStdDev K' T) (u' := ξ 1 / tildeStdDev K' T) hσ
  rw [primeSumVar_half_eq, filter_Iic_prime_pos_eq] at hle
  set u := ξ 0 / tildeStdDev K' T; set u' := ξ 1 / tildeStdDev K' T
  have hsum_le : (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p) * (u ^ 2 + u' ^ 2 + 2 * u * u' * Real.cos (|h - h'| * Real.log p)) ≤
      (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p) * (2 * (u ^ 2 + u' ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
    have hab : |2 * u * u' * Real.cos (|h - h'| * Real.log p)| ≤ u ^ 2 + u' ^ 2 := by
      rw [show 2 * u * u' * Real.cos (|h - h'| * Real.log p) =
          (2 * (u * u')) * Real.cos (|h - h'| * Real.log p) by ring, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_mul]
      calc 2 * (|u| * |u'|) * |Real.cos (|h - h'| * Real.log p)|
          ≤ 2 * (|u| * |u'|) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ ≤ u ^ 2 + u' ^ 2 := by nlinarith [sq_nonneg (|u| - |u'|), sq_abs u, sq_abs u']
    linarith [le_abs_self (2 * u * u' * Real.cos (|h - h'| * Real.log p))]
  have hsq : (tildeStdDev K' T) ^ 2 =
      (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [tildeStdDev_def, Real.sq_sqrt (by positivity)]
  refine (hle.trans hsum_le).trans_eq ?_
  rw [← Finset.sum_mul, show (1 / 2) * ((∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      (1 : ℝ) / p) * (2 * (u ^ 2 + u' ^ 2))) =
      2 * (u ^ 2 + u' ^ 2) * ((1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        (1 : ℝ) / p) by ring, ← hsq]
  dsimp only [u, u']; field_simp [hstd.ne']

private lemma sum_inv_sq_le_one_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hN : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤
      1 - 1 / ((N : ℝ) + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hsub : 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) =
            1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          field_simp [h1.ne', h2.ne']; ring
        have hstep : (1 : ℝ) / ((N : ℝ) + 2) ^ 2 ≤
            1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
          rw [hsub]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by nlinarith)
        have hrew : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
        rw [hrew]; linarith
  set N : ℕ := S.sup id
  have hsub : S ⊆ (Finset.range N).image (fun k : ℕ ↦ k + 2) := fun p hp ↦ by
    have hle : p ≤ N := Finset.le_sup (f := id) hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    exact Finset.mem_image.2 ⟨p - 2, Finset.mem_range.2 (by omega), by omega⟩
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ (Finset.range N).image (fun k : ℕ ↦ k + 2), (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
        exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    _ ≤ 1 - 1 / ((N : ℝ) + 1) := hN N
    _ ≤ 1 := by linarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]

private lemma memLp_of_continuous_uniformMeasure {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {f : ℝ → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (TauCeti.Probability.uniformMeasure T (2 * T)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure T (2 * T)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hf.norm).bddAbove
  exact MemLp.of_bound hf.aestronglyMeasurable B
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun t ht ↦
      hB ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)

private lemma integrable_of_continuous_uniformMeasure {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {f : ℝ → E} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformMeasure T (2 * T)) :=
  (memLp_of_continuous_uniformMeasure hT hf 1).integrable le_rfl

private lemma quadForm_tildeCovMatrix_eq_variance {K K' T h h' : ℝ} (hT : 0 < T)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ⬝ᵥ (tildeCovMatrix K K' T h h').mulVec ξ =
      (∫ t, (primeComboSum K K' T h h' (ξ 0 / tildeStdDev K' T)
          (ξ 1 / tildeStdDev K' T) t) ^ 2 ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
        (∫ t, primeComboSum K K' T h h' (ξ 0 / tildeStdDev K' T)
          (ξ 1 / tildeStdDev K' T) t ∂(TauCeti.Probability.uniformMeasure T (2 * T))) ^ 2 := by
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hcont := continuous_vecP1 K K' T h h'
  have hmeas : AEMeasurable (vecP1 K K' T h h') μ := hcont.measurable.aemeasurable
  have hmem_coord : ∀ i : Fin 2, MemLp (fun t : ℝ ↦ vecP1 K K' T h h' t i) 2 μ := fun i ↦
    memLp_of_continuous_uniformMeasure hT ((EuclideanSpace.proj i).continuous.comp hcont) 2
  have hcov : ∀ i j : Fin 2, tildeCovMatrix K K' T h h' i j =
      (∫ t, vecP1 K K' T h h' t i * vecP1 K K' T h h' t j ∂μ) -
        (∫ t, vecP1 K K' T h h' t i ∂μ) * (∫ t, vecP1 K K' T h h' t j ∂μ) := fun i j ↦ by
    have hmi : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (μ.map (vecP1 K K' T h h')) := (EuclideanSpace.proj i).continuous.aestronglyMeasurable
    have hmj : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j)
        (μ.map (vecP1 K K' T h h')) := (EuclideanSpace.proj j).continuous.aestronglyMeasurable
    rw [tildeCovMatrix_def, TauCeti.covMatrix_apply, covariance,
      integral_map hmeas hmi, integral_map hmeas hmj]
    have hprod_m : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (z i - ∫ ω, vecP1 K K' T h h' ω i ∂μ) * (z j - ∫ ω, vecP1 K K' T h h' ω j ∂μ))
        (μ.map (vecP1 K K' T h h')) :=
      (((EuclideanSpace.proj i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj j).continuous.sub continuous_const)).aestronglyMeasurable
    rw [integral_map hmeas hprod_m]
    exact covariance_eq_sub (hmem_coord i) (hmem_coord j)
  have hZ_eq : ∀ t : ℝ, primeComboSum K K' T h h' (ξ 0 / tildeStdDev K' T)
      (ξ 1 / tildeStdDev K' T) t =
      ξ 0 * vecP1 K K' T h h' t 0 + ξ 1 * vecP1 K K' T h h' t 1 := fun t ↦
    (combo_eq_vecP1_dot K K' T h h' ξ t).symm
  simp_rw [hZ_eq]
  have hi0 := (hmem_coord 0).integrable one_le_two
  have hi1 := (hmem_coord 1).integrable one_le_two
  have hi00 : Integrable (fun t ↦ vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 0) μ :=
    (hmem_coord 0).integrable_mul (hmem_coord 0)
  have hi01 : Integrable (fun t ↦ vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 1) μ :=
    (hmem_coord 0).integrable_mul (hmem_coord 1)
  have hi11 : Integrable (fun t ↦ vecP1 K K' T h h' t 1 * vecP1 K K' T h h' t 1) μ :=
    (hmem_coord 1).integrable_mul (hmem_coord 1)
  have hlin : ∫ t, (ξ 0 * vecP1 K K' T h h' t 0 + ξ 1 * vecP1 K K' T h h' t 1) ∂μ =
      ξ 0 * (∫ t, vecP1 K K' T h h' t 0 ∂μ) + ξ 1 * (∫ t, vecP1 K K' T h h' t 1 ∂μ) := by
    rw [integral_add (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul]
  have hsq_int : ∫ t, (ξ 0 * vecP1 K K' T h h' t 0 + ξ 1 * vecP1 K K' T h h' t 1) ^ 2 ∂μ =
      (ξ 0) ^ 2 * (∫ t, vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 0 ∂μ) +
        2 * ξ 0 * ξ 1 * (∫ t, vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 1 ∂μ) +
        (ξ 1) ^ 2 * (∫ t, vecP1 K K' T h h' t 1 * vecP1 K K' T h h' t 1 ∂μ) := by
    have hexp : (fun t ↦ (ξ 0 * vecP1 K K' T h h' t 0 + ξ 1 * vecP1 K K' T h h' t 1) ^ 2) =
        fun t ↦ ((ξ 0) ^ 2 * (vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 0) +
          (2 * ξ 0 * ξ 1) * (vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 1)) +
          (ξ 1) ^ 2 * (vecP1 K K' T h h' t 1 * vecP1 K K' T h h' t 1) := by funext t; ring
    have h01 : Integrable (fun t ↦ (ξ 0) ^ 2 * (vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 0) +
        (2 * ξ 0 * ξ 1) * (vecP1 K K' T h h' t 0 * vecP1 K K' T h h' t 1)) μ :=
      (hi00.const_mul _).add (hi01.const_mul _)
    rw [hexp, integral_add h01 (hi11.const_mul _),
      integral_add (hi00.const_mul _) (hi01.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hsym : tildeCovMatrix K K' T h h' 1 0 = tildeCovMatrix K K' T h h' 0 1 :=
    TauCeti.covMatrix_apply_comm _ 1 0
  rw [hlin, hsq_int]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym, hcov 0 0, hcov 0 1, hcov 1 1]
  ring

private lemma half_sum_norm_sq_combo_eq_var (K K' T h h' u u' : ℝ) :
    (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ‖(p : ℂ) ^ (-(sigmaZero K T : ℂ)) * ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
          (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ ^ 2 =
      primeSumVar1 K K' T h h' u u' := by
  rw [primeSumVar1_def, primeSumVar_def, filter_Iic_prime_pos_eq]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpr : p.Prime := (Finset.mem_filter.1 hp).2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hpr.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpr.ne_zero
  rw [norm_mul, mul_pow, Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.neg_re,
    Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
    show -(sigmaZero K T) * (2 : ℕ) = -(2 * sigmaZero K T) by push_cast; ring]
  congr 1
  let z1 : ℂ := (u : ℂ) * (p : ℂ) ^ (-(Complex.I * (h : ℂ)))
  let z2 : ℂ := (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * (h' : ℂ)))
  have hnorm_z : ∀ a b : ℝ,
      ‖(a : ℂ) * (p : ℂ) ^ (-(Complex.I * (b : ℂ)))‖ ^ 2 = a ^ 2 := fun a b ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hpr.pos]; simp [sq_abs]
  have hcos_abs : Real.cos ((h' - h) * Real.log p) = Real.cos (|h - h'| * Real.log p) := by
    rcases le_or_gt 0 (h - h') with hle | hlt
    · rw [abs_of_nonneg hle, ← Real.cos_neg ((h - h') * Real.log p)]; congr 1; ring
    · rw [abs_of_neg hlt]; congr 1; ring
  have hz12 : (z1 * starRingEnd ℂ z2).re = u * u' * Real.cos (|h - h'| * Real.log p) := by
    dsimp [z1, z2]
    rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hp_ne,
      Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_conj, ← Complex.natCast_log,
      show starRingEnd ℂ ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h' : ℂ))) =
        (Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)) by
          simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring,
      show ((u : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (h : ℂ)))) *
        ((u' : ℂ) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (Complex.I * (h' : ℂ)))) =
        ((u * u' : ℝ) : ℂ) * Complex.exp (((h' - h) * Real.log (p : ℝ) : ℝ) * Complex.I) by
          rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; congr 2; ring,
      Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hcos_abs]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hnorm_z u h, hnorm_z u' h', hz12]; ring

private lemma diagMoment_one_combo_eq_primeSumVar1 (K K' T h h' u u' : ℝ) :
    diagMoment ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
        (fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
          ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
            (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))) 1 =
      primeSumVar1 K K' T h h' u u' := by
  rw [← half_sum_norm_sq_combo_eq_var]
  have h1 := abs_diagMoment_sub_gaussian_moment_le
    ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
    (fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
      ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))) 1
  simp only [Nat.one_lt_ofNat, ↓reduceIte, Nat.cast_one, mul_one, Nat.factorial_two,
    Nat.factorial_one, div_one, pow_one, zpow_neg_one] at h1
  linarith [abs_nonpos_iff.1 h1]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 ≤ 1 - Real.exp (-(b - a)) := by
    linarith [Real.exp_le_one_iff.2 (show -(b - a) ≤ 0 by linarith)]
  rw [h1]; nlinarith [Real.exp_pos (-a)]

private lemma norm_charFun2_sub_prod_besselJ_le {K K' T h h' : ℝ} (hT : 0 < T)
    (hσ : 0 ≤ sigmaZero K T) (hY1 : 1 ≤ paramY K' T) (M : ℕ) (u u' : ℝ)
    (hV : primeSumVar1 K K' T h h' u u' ≤ (M + 1 : ℝ)) :
    ‖(∫ t, Complex.exp (Complex.I * (primeComboSum K K' T h h' u u' t : ℂ))
        ∂(TauCeti.Probability.uniformMeasure T (2 * T))) -
      ∏ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        (Real.besselJ 0 ‖(p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
          ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) +
            (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))‖ : ℂ)‖ ≤
      3 * (((1 / 2) * primeSumVar1 K K' T h h' u u') ^ M / (M.factorial : ℝ)) +
        2 * Real.exp (|u| + |u'|) * ((paramY K' T) ^ (4 * M) / T) := by
  set S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  set Z : ℝ → ℝ := primeComboSum K K' T h h' u u'
  have hZ_cont : Continuous Z := continuous_primeComboSum K K' T h h' u u'
  have hZ_int_pow : ∀ m : ℕ, Integrable (fun t : ℝ ↦ (Z t : ℂ) ^ m) μ := fun m ↦
    integrable_of_continuous_uniformMeasure hT ((Complex.continuous_ofReal.comp hZ_cont).pow m)
  have hZ_int_real_pow : ∀ m : ℕ, Integrable (fun t : ℝ ↦ (Z t) ^ m) μ := fun m ↦
    integrable_of_continuous_uniformMeasure hT (hZ_cont.pow m)
  have hexp_int : Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * (Z t : ℂ))) μ :=
    integrable_of_continuous_uniformMeasure hT
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hZ_cont)))
  have hV_eq := half_sum_norm_sq_combo_eq_var K K' T h h' u u'
  have hpoly_int : Integrable (fun t : ℝ ↦ ∑ m ∈ Finset.range (2 * M),
      (Complex.I ^ m / (m.factorial : ℂ)) * (Z t : ℂ) ^ m) μ :=
    integrable_finsetSum _ fun m _ ↦ (hZ_int_pow m).const_mul _
  set A := ∫ t, Complex.exp (Complex.I * (Z t : ℂ)) ∂μ
  set B := ∑ m ∈ Finset.range (2 * M),
    (Complex.I ^ m / (m.factorial : ℂ)) * ((∫ t, (Z t) ^ m ∂μ : ℝ) : ℂ)
  set C := ∑ k ∈ Finset.range M,
    ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) * (diagMoment S c k : ℂ)
  set D := ∏ p ∈ S, (Real.besselJ 0 ‖c p‖ : ℂ)
  have htaylor : ‖A - B‖ ≤ (∫ t, (Z t) ^ (2 * M) ∂μ) / ((2 * M).factorial : ℝ) := by
    have hsum_int : B = ∫ t, (∑ m ∈ Finset.range (2 * M),
        (Complex.I ^ m / (m.factorial : ℂ)) * (Z t : ℂ) ^ m) ∂μ := by
      rw [integral_finsetSum _ fun m _ ↦ (hZ_int_pow m).const_mul _]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul, ← integral_complex_ofReal]; simp_rw [Complex.ofReal_pow]
    rw [show A - B = ∫ t, (Complex.exp (Complex.I * (Z t : ℂ)) - ∑ m ∈ Finset.range (2 * M),
        (Complex.I ^ m / (m.factorial : ℂ)) * (Z t : ℂ) ^ m) ∂μ by
      rw [hsum_int, ← integral_sub hexp_int hpoly_int]]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hexp_int.sub hpoly_int).norm
      ((hZ_int_real_pow (2 * M)).div_const _) fun t ↦ by
        rw [← show |Z t| ^ (2 * M) = (Z t) ^ (2 * M) by rw [pow_mul, pow_mul, sq_abs]]
        exact norm_cexp_I_mul_sub_taylor_sum_le (Z t) M).trans_eq (integral_div _ _))
  have hdiag_diff : ‖B - C‖ ≤ ∑ m ∈ Finset.range (2 * M),
      (2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T)) / (m.factorial : ℝ) := by
    have hsplit_sum : ∀ n : ℕ, ∑ m ∈ Finset.range (2 * n), (Complex.I ^ m / (m.factorial : ℂ)) *
        ((if Even m then diagMoment S c (m / 2) else 0 : ℝ) : ℂ) =
        ∑ k ∈ Finset.range n, ((-1 : ℂ) ^ k / (((2 * k).factorial : ℝ) : ℂ)) *
          (diagMoment S c k : ℂ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have hodd : ¬ Even (2 * n + 1) := by
            rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, Complex.ofReal_zero, mul_zero,
            add_zero, ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul n) h,
            show 2 * n / 2 = n by omega, pow_mul, Complex.I_sq]; push_cast; rfl
    dsimp only [B, C]; rw [← hsplit_sum M, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [← mul_sub, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hm_ev
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k) h, show 2 * k / 2 = k by omega,
        show 2 * (2 * k) = 4 * k by omega]
      exact abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
        hT hσ (by linarith) k u u' h h'
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.2 hm_odd), sub_zero]
      exact abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
        hT hσ (by linarith) hm_odd u u' h h'
  have hrem_bd : (∫ t, (Z t) ^ (2 * M) ∂μ) / ((2 * M).factorial : ℝ) ≤
      (((1 / 2) * primeSumVar1 K K' T h h' u u') ^ M / (M.factorial : ℝ)) +
        (2 * (|u| + |u'|) ^ (2 * M) * ((paramY K' T) ^ (4 * M) / T)) / ((2 * M).factorial : ℝ) := by
    have h2M := abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
      hT hσ (by linarith) M u u' h h'
    have hdm_div : diagMoment S c M / ((2 * M).factorial : ℝ) ≤
        ((1 / 2) * primeSumVar1 K K' T h h' u u') ^ M / (M.factorial : ℝ) := by
      have hn := norm_diagMoment_term_le S c M
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (diagMoment_nonneg S c M), one_div_mul_eq_div] at hn
      rwa [show (1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2 = (1 / 2) * primeSumVar1 K K' T h h' u u' by
        rw [← hV_eq]; ring] at hn
    have hle := div_le_div_of_nonneg_right (by linarith [(abs_le.1 h2M).2] :
      ∫ t, (Z t) ^ (2 * M) ∂μ ≤ diagMoment S c M +
        2 * (|u| + |u'|) ^ (2 * M) * ((paramY K' T) ^ (4 * M) / T)) (Nat.cast_nonneg (2 * M)!)
    rw [add_div] at hle; linarith
  have hbes := norm_prod_besselJ_zero_sub_sum_diagMoment_le S c M (by rwa [hV_eq])
  rw [show (1 / 4) * ∑ p ∈ S, ‖c p‖ ^ 2 = (1 / 2) * primeSumVar1 K K' T h h' u u' by
    rw [← hV_eq]; ring] at hbes
  have hoff_sum : (∑ m ∈ Finset.range (2 * M),
        (2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T)) / (m.factorial : ℝ)) +
      (2 * (|u| + |u'|) ^ (2 * M) * ((paramY K' T) ^ (4 * M) / T)) / ((2 * M).factorial : ℝ) ≤
      2 * Real.exp (|u| + |u'|) * ((paramY K' T) ^ (4 * M) / T) := by
    have hmerge := (Finset.sum_range_succ (fun m ↦
      (2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T)) / (m.factorial : ℝ)) (2 * M)).symm
    rw [show 2 * (2 * M) = 4 * M by omega] at hmerge; rw [hmerge]
    calc ∑ m ∈ Finset.range (2 * M + 1),
            (2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (2 * m) / T)) / (m.factorial : ℝ)
        ≤ ∑ m ∈ Finset.range (2 * M + 1),
            (2 * ((paramY K' T) ^ (4 * M) / T)) * ((|u| + |u'|) ^ m / (m.factorial : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ by
            have hYpow : (paramY K' T) ^ (2 * m) ≤ (paramY K' T) ^ (4 * M) :=
              pow_le_pow_right₀ hY1 (by have := Finset.mem_range.1 hm; omega)
            rw [show (2 * ((paramY K' T) ^ (4 * M) / T)) * ((|u| + |u'|) ^ m / (m.factorial : ℝ)) =
              (2 * (|u| + |u'|) ^ m * ((paramY K' T) ^ (4 * M) / T)) / (m.factorial : ℝ) by ring]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hYpow hT.le) (by positivity))
              (Nat.cast_nonneg _)
      _ = (2 * ((paramY K' T) ^ (4 * M) / T)) *
            ∑ m ∈ Finset.range (2 * M + 1), (|u| + |u'|) ^ m / (m.factorial : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * ((paramY K' T) ^ (4 * M) / T)) * Real.exp (|u| + |u'|) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
      _ = 2 * Real.exp (|u| + |u'|) * ((paramY K' T) ^ (4 * M) / T) := by ring
  have htri : ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖D - C‖ := by
    have h1 := norm_add_le (A - B) (B - D); have h2 := norm_add_le (B - C) (C - D)
    rw [sub_add_sub_cancel] at h1 h2; rw [norm_sub_rev C D] at h2; linarith
  linarith

private lemma abs_prod_besselJ_sub_exp_half_var_le {K K' T h h' C₀ c_q L : ℝ}
    (hσ : 1 / 2 ≤ sigmaZero K T) (hC₀ : 0 < C₀) (hc_q : 0 < c_q) (hL_pos : 0 < L)
    (hstd_lo : (1 / 2) * Real.sqrt L ≤ tildeStdDev K' T) (ξ : EuclideanSpace ℝ (Fin 2))
    (hu_sum : |ξ 0 / tildeStdDev K' T| + |ξ 1 / tildeStdDev K' T| ≤ 4 * C₀)
    (hV_lo : 4 * c_q * ((ξ 0) ^ 2 + (ξ 1) ^ 2) - 1 ≤
      primeSumVar1 K K' T h h' (ξ 0 / tildeStdDev K' T) (ξ 1 / tildeStdDev K' T)) :
    let S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
    let u := ξ 0 / tildeStdDev K' T; let u' := ξ 1 / tildeStdDev K' T
    let c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
      ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h')))
    |(∏ p ∈ S, Real.besselJ 0 ‖c p‖) - Real.exp (-primeSumVar1 K K' T h h' u u' / 2)| ≤
      (Real.exp (8 * C₀ ^ 4 + 1 / 4) * (2 / c_q ^ 2) * 16) / L ^ 2 := by
  intro S u u' c
  have hstd_pos : 0 < tildeStdDev K' T := lt_of_lt_of_le (by positivity) hstd_lo
  set V := primeSumVar1 K K' T h h' u u'
  have hV_sum : (1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2 = V := half_sum_norm_sq_combo_eq_var K K' T h h' u u'
  have hexp_prod : Real.exp (-V / 2) = ∏ p ∈ S, Real.exp (-(‖c p‖ ^ 2) / 4) := by
    rw [← Real.exp_sum]; congr 1
    rw [← hV_sum, show -((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) / 2 =
      ∑ p ∈ S, (-(1 / 4) * ‖c p‖ ^ 2) by rw [← Finset.mul_sum]; ring]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hexp_prod]
  let m : ℕ → ℝ := fun p ↦ if ‖c p‖ ≤ 2 then Real.exp (-(‖c p‖ ^ 2) / 8) else 1
  have hm_pos : ∀ p ∈ S, 0 < m p := fun p _ ↦ by dsimp [m]; split_ifs <;> positivity
  have hJ_le : ∀ p ∈ S, |Real.besselJ 0 ‖c p‖| ≤ m p := fun p _ ↦ by
    dsimp [m]; split_ifs with hle
    · exact abs_besselJ_zero_le_exp (by rwa [abs_of_nonneg (norm_nonneg _)])
    · simpa using Real.abs_besselJ_natCast_le_one 0 ‖c p‖
  have hE_le : ∀ p ∈ S, |Real.exp (-(‖c p‖ ^ 2) / 4)| ≤ m p := fun p _ ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; dsimp [m]; split_ifs
    · exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖c p‖])
    · exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖c p‖])
  have hc_le : ∀ p ∈ S, ‖c p‖ ≤ (|u| + |u'|) / Real.sqrt (p : ℝ) := fun p hp ↦ by
    have hpr : p.Prime := (Finset.mem_filter.1 hp).2
    have hnorm_σ : ‖(p : ℂ) ^ (-(sigmaZero K T : ℂ))‖ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.neg_re, Complex.ofReal_re,
        Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg p)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by linarith)
    have hnorm_ih : ∀ a : ℝ, ‖(p : ℂ) ^ (-(Complex.I * (a : ℂ)))‖ = 1 := fun a ↦ by
      rw [Complex.norm_natCast_cpow_of_pos hpr.pos]; simp [Real.rpow_zero]
    dsimp only [c]; rw [norm_mul, div_eq_mul_inv, mul_comm (|u| + |u'|)]
    refine mul_le_mul hnorm_σ ?_ (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _))
    exact (norm_add_le _ _).trans_eq (by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_ih]; ring)
  set r : ℝ := (ξ 0) ^ 2 + (ξ 1) ^ 2
  have hprod_m : ∏ p ∈ S, m p ≤ Real.exp (8 * C₀ ^ 4 + 1 / 4) * Real.exp (-c_q * r) := by
    have hm_exp : ∀ p : ℕ, m p = Real.exp (if ‖c p‖ ≤ 2 then -(‖c p‖ ^ 2) / 8 else 0) := fun p ↦ by
      dsimp [m]; split_ifs <;> simp
    simp_rw [hm_exp]; rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have hsplit : ∑ p ∈ S, (if ‖c p‖ ≤ 2 then -(‖c p‖ ^ 2) / 8 else 0) =
        -(1 / 4) * V + (1 / 8) * ∑ p ∈ S.filter (fun p ↦ 2 < ‖c p‖), ‖c p‖ ^ 2 := by
      rw [← hV_sum, show -(1 / 4) * ((1 / 2) * ∑ p ∈ S, ‖c p‖ ^ 2) =
          ∑ p ∈ S, (-(1 / 8) * ‖c p‖ ^ 2) by rw [← Finset.mul_sum]; ring,
        Finset.mul_sum, Finset.sum_filter (s := S) (p := fun p ↦ 2 < ‖c p‖),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h2 : ‖c p‖ ≤ 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 h2)]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_left_iff.mpr fun h ↦ absurd (not_le.1 h2) h]; ring
    rw [hsplit]
    have hbig : ∑ p ∈ S.filter (fun p ↦ 2 < ‖c p‖), ‖c p‖ ^ 2 ≤ 64 * C₀ ^ 4 := by
      have hsub : S.filter (fun p ↦ 2 < ‖c p‖) ⊆ Finset.Icc 1 ⌊4 * C₀ ^ 2⌋₊ := by
        intro p hp; rcases Finset.mem_filter.1 hp with ⟨hpS, h2c⟩
        have hpr : p.Prime := (Finset.mem_filter.1 hpS).2
        have hlt : 2 < 4 * C₀ / Real.sqrt (p : ℝ) :=
          lt_of_lt_of_le h2c ((hc_le p hpS).trans
            (div_le_div_of_nonneg_right hu_sum (by positivity)))
        have hsqp : Real.sqrt (p : ℝ) < 2 * C₀ := by
          have := (lt_div_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hpr.pos))).1 hlt; linarith
        have hp_le : (p : ℝ) ≤ 4 * C₀ ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqp.le 2
          rw [Real.sq_sqrt (Nat.cast_nonneg p)] at this; linarith
        exact Finset.mem_Icc.2 ⟨hpr.one_le, Nat.le_floor hp_le⟩
      have hcard : ((S.filter (fun p ↦ 2 < ‖c p‖)).card : ℝ) ≤ 4 * C₀ ^ 2 := by
        have hc := Finset.card_le_card hsub
        simp only [Nat.card_Icc, Nat.add_one_sub_one] at hc
        exact (Nat.cast_le.2 hc).trans (Nat.floor_le (by positivity))
      calc ∑ p ∈ S.filter (fun p ↦ 2 < ‖c p‖), ‖c p‖ ^ 2
          ≤ ∑ _p ∈ S.filter (fun p ↦ 2 < ‖c p‖), (16 * C₀ ^ 2) :=
            Finset.sum_le_sum fun p hp ↦ by
              have hpS := (Finset.mem_filter.1 hp).1
              have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
                rw [← Real.sqrt_one]
                exact Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_filter.1 hpS).2.one_le)
              have hc1 : ‖c p‖ ≤ 4 * C₀ :=
                ((hc_le p hpS).trans
                  (div_le_div₀ (by positivity) hu_sum zero_lt_one hsq1)).trans_eq (div_one _)
              nlinarith [norm_nonneg (c p)]
        _ = ((S.filter (fun p ↦ 2 < ‖c p‖)).card : ℝ) * (16 * C₀ ^ 2) := by simp
        _ ≤ (4 * C₀ ^ 2) * (16 * C₀ ^ 2) := by gcongr
        _ = 64 * C₀ ^ 4 := by ring
    linarith
  have hsum_err : ∑ p ∈ S, |Real.besselJ 0 ‖c p‖ - Real.exp (-(‖c p‖ ^ 2) / 4)| / m p ≤
      r ^ 2 * (16 / L ^ 2) := by
    have hm_inv : ∀ p ∈ S, (m p)⁻¹ ≤ 2 := fun p _ ↦ by
      dsimp [m]; split_ifs with hle
      · rw [← Real.exp_neg, neg_div, neg_neg]
        have he : Real.exp (1 / 2) ≤ 2 := by
          have h1 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have h2 := Real.exp_one_lt_d9
          nlinarith [Real.exp_pos (1 / 2)]
        exact (Real.exp_le_exp.2 (by nlinarith [norm_nonneg (c p)])).trans he
      · norm_num
    have hterm : ∀ p ∈ S, |Real.besselJ 0 ‖c p‖ - Real.exp (-(‖c p‖ ^ 2) / 4)| / m p ≤
        (1 / 4) * (|u| + |u'|) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := fun p hp ↦ by
      have hc4 : ‖c p‖ ^ 4 ≤ (|u| + |u'|) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) (hc_le p hp) 4
        rw [div_pow, show (Real.sqrt (p : ℝ)) ^ 4 = (p : ℝ) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)],
          div_eq_mul_one_div] at hpow
        exact hpow
      rw [div_eq_mul_inv]
      calc |Real.besselJ 0 ‖c p‖ - Real.exp (-(‖c p‖ ^ 2) / 4)| * (m p)⁻¹
          ≤ ((1 / 8) * ‖c p‖ ^ 4) * 2 :=
            mul_le_mul (abs_besselJ_zero_sub_exp_le ‖c p‖) (hm_inv p hp)
              (inv_nonneg.2 (hm_pos p hp).le) (by positivity)
        _ = (1 / 4) * ‖c p‖ ^ 4 := by ring
        _ ≤ (1 / 4) * ((|u| + |u'|) ^ 4 * ((1 : ℝ) / (p : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hc4 (by norm_num)
        _ = _ := by ring
    calc ∑ p ∈ S, |Real.besselJ 0 ‖c p‖ - Real.exp (-(‖c p‖ ^ 2) / 4)| / m p
        ≤ (1 / 4) * (|u| + |u'|) ^ 4 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / 4) * (|u| + |u'|) ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left
            (sum_inv_sq_le_one_of_primes fun p hp ↦ (Finset.mem_filter.1 hp).2) (by positivity)
      _ = (1 / 4) * ((|ξ 0| + |ξ 1|) ^ 4 / (tildeStdDev K' T) ^ 4) := by
          dsimp [u, u']; rw [mul_one, abs_div, abs_div, abs_of_pos hstd_pos, ← add_div, div_pow]
      _ ≤ r ^ 2 / (tildeStdDev K' T) ^ 4 := by
          rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h2 : (|ξ 0| + |ξ 1|) ^ 2 ≤ 2 * r := by
            dsimp [r]; nlinarith [sq_nonneg (|ξ 0| - |ξ 1|), sq_abs (ξ 0), sq_abs (ξ 1)]
          have h4 := pow_le_pow_left₀ (sq_nonneg _) h2 2
          rw [← pow_mul] at h4; norm_num at h4; nlinarith
      _ ≤ r ^ 2 / ((1 / 16) * L ^ 2) := by
          have hstd4 : (1 / 16) * L ^ 2 ≤ (tildeStdDev K' T) ^ 4 := by
            have h4 := pow_le_pow_left₀ (by positivity) hstd_lo 4
            rw [mul_pow, show (Real.sqrt L) ^ 4 = L ^ 2 by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hL_pos.le]] at h4
            linarith
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hstd4
      _ = r ^ 2 * (16 / L ^ 2) := by ring
  have hpoly_exp : r ^ 2 * Real.exp (-c_q * r) ≤ 2 / c_q ^ 2 := by
    have hr_nn : 0 ≤ r := by positivity
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc_q.le hr_nn) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc_q 2)]
    nlinarith [mul_nonneg hc_q.le hr_nn]
  calc |(∏ p ∈ S, Real.besselJ 0 ‖c p‖) - ∏ p ∈ S, Real.exp (-(‖c p‖ ^ 2) / 4)|
      ≤ (∏ p ∈ S, m p) * ∑ p ∈ S, |Real.besselJ 0 ‖c p‖ - Real.exp (-(‖c p‖ ^ 2) / 4)| / m p :=
        abs_prod_sub_prod_le S _ _ m hJ_le hE_le hm_pos
    _ ≤ (Real.exp (8 * C₀ ^ 4 + 1 / 4) * Real.exp (-c_q * r)) * (r ^ 2 * (16 / L ^ 2)) :=
        mul_le_mul hprod_m hsum_err
          (Finset.sum_nonneg fun p hp ↦ div_nonneg (abs_nonneg _) (hm_pos p hp).le) (by positivity)
    _ = Real.exp (8 * C₀ ^ 4 + 1 / 4) * (r ^ 2 * Real.exp (-c_q * r)) * (16 / L ^ 2) := by ring
    _ ≤ Real.exp (8 * C₀ ^ 4 + 1 / 4) * (2 / c_q ^ 2) * (16 / L ^ 2) := by gcongr
    _ = _ := by ring

private lemma tendsto_log_log_atTop_fe :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma eventually_tildeStdDev_ge_half_sqrt {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      (1 / 2) * Real.sqrt (Real.log (Real.log T)) ≤ tildeStdDev K' T := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun u ↦ by rw [Real.rpow_one]
  have hrat : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T))
      atTop (𝓝 0) := h0.comp tendsto_log_log_atTop_fe
  obtain ⟨C, hC⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  filter_upwards [hC, tendsto_log_log_atTop_fe.eventually_gt_atTop (4 * max C 0 + 1),
    hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with T hT hll hsmall
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hT
  have hll_pos : 0 < Real.log (Real.log T) := by linarith [le_max_right C 0]
  have hlll_le : Real.log (Real.log (Real.log T)) ≤ (1 / 4) * Real.log (Real.log T) :=
    ((div_lt_iff₀ hll_pos).1 hsmall).le
  have hC_le : C ≤ (1 / 4) * Real.log (Real.log T) := by linarith [le_max_left C 0]
  rw [tildeStdDev_def]
  calc (1 / 2) * Real.sqrt (Real.log (Real.log T))
      = Real.sqrt ((1 / 4) * Real.log (Real.log T)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    _ ≤ Real.sqrt ((1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) :=
        Real.sqrt_le_sqrt (by linarith [(abs_le.1 hT).1])

private lemma abs_quadForm_sub_primeSumVar1_le {K K' T h h' C₀ : ℝ}
    (hT1 : 1 < T) (hσ : 0 ≤ sigmaZero K T) (hY : 0 ≤ paramY K' T)
    (ξ : EuclideanSpace ℝ (Fin 2))
    (hu_sum : |ξ 0 / tildeStdDev K' T| + |ξ 1 / tildeStdDev K' T| ≤ 4 * C₀) :
    |ξ ⬝ᵥ (tildeCovMatrix K K' T h h').mulVec ξ -
        primeSumVar1 K K' T h h' (ξ 0 / tildeStdDev K' T) (ξ 1 / tildeStdDev K' T)| ≤
      96 * C₀ ^ 2 * ((paramY K' T) ^ 4 / T) := by
  have hTpos : 0 < T := zero_lt_one.trans hT1
  set u := ξ 0 / tildeStdDev K' T; set u' := ξ 1 / tildeStdDev K' T
  set V := primeSumVar1 K K' T h h' u u'
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  set I1 := ∫ t, primeComboSum K K' T h h' u u' t ∂μ
  set I2 := ∫ t, (primeComboSum K K' T h h' u u' t) ^ 2 ∂μ
  rw [quadForm_tildeCovMatrix_eq_variance hTpos ξ]
  have h2 := abs_integral_uniformMeasure_primeComboSum_pow_two_mul_sub_diagMoment_le_of_pos
    hTpos hσ hY 1 u u' h h'
  rw [diagMoment_one_combo_eq_primeSumVar1] at h2
  have h1 := abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
    hTpos hσ hY odd_one u u' h h'
  simp only [pow_one, mul_one] at h1 h2
  have hsq1 : I1 ^ 2 ≤ 4 * (|u| + |u'|) ^ 2 * ((paramY K' T) ^ 4 / T) := by
    have hle := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hle
    have hT2 : (paramY K' T) ^ 4 / T ^ 2 ≤ (paramY K' T) ^ 4 / T :=
      div_le_div_of_nonneg_left (by positivity) hTpos (by nlinarith)
    calc I1 ^ 2 ≤ (2 * (|u| + |u'|) * ((paramY K' T) ^ 2 / T)) ^ 2 := hle
      _ = 4 * (|u| + |u'|) ^ 2 * ((paramY K' T) ^ 4 / T ^ 2) := by ring
      _ ≤ 4 * (|u| + |u'|) ^ 2 * ((paramY K' T) ^ 4 / T) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
  have htri : |(I2 - V) - I1 ^ 2| ≤ |I2 - V| + I1 ^ 2 := by
    have h := abs_sub (I2 - V) (I1 ^ 2)
    rwa [abs_of_nonneg (sq_nonneg I1)] at h
  have hu2 : (|u| + |u'|) ^ 2 ≤ 16 * C₀ ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg u']
  have hY4_nn : 0 ≤ (paramY K' T) ^ 4 / T := by positivity
  rw [show I2 - I1 ^ 2 - V = (I2 - V) - I1 ^ 2 by ring]
  nlinarith

private lemma tendsto_rpow_neg_tenth_mul_log_log_sq :
    Tendsto (fun T : ℝ ↦ T ^ (-(1 / 10 : ℝ)) * (Real.log (Real.log T)) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ (Real.log T) ^ 2 / T ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
    have hsq := ((isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero).pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [div_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT.le]; congr 2; norm_num
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_log_atTop_fe.eventually_gt_atTop 0] with T hT1 hll; positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_log_atTop_fe.eventually_gt_atTop 0] with T hT1 hll
    have hTpos : 0 < T := zero_lt_one.trans hT1
    have hle : Real.log (Real.log T) ≤ Real.log T :=
      (Real.log_le_sub_one_of_pos (Real.log_pos hT1)).trans (by linarith)
    rw [Real.rpow_neg hTpos.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hll.le hle 2) (Real.rpow_nonneg hTpos.le _)

private lemma tendsto_exp_neg_mul_log_log_sq {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T : ℝ ↦ 3 * Real.exp (-β * Real.log (Real.log T)) *
      (Real.log (Real.log T)) ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-β * u)) atTop (𝓝 0) := by
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Filter.tendsto_id.const_mul_atTop hβ)).const_mul (β ^ 2)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq]; field_simp [hβ.ne']
  have hcomp := (h0.comp tendsto_log_log_atTop_fe).const_mul 3
  rw [mul_zero] at hcomp
  exact hcomp.congr fun T ↦ by simp only [Function.comp_apply]; ring

private lemma three_mul_half_pow_div_factorial_le {V C₀ L : ℝ} {M : ℕ}
    (hV_nn : 0 ≤ V) (hV_le : V ≤ 4 * C₀ ^ 2 * L) (hM_ge : 20 * C₀ ^ 2 * L ≤ (M : ℝ))
    (hM_pos_R : (0 : ℝ) < (M : ℝ)) :
    3 * (((1 / 2) * V) ^ M / (M.factorial : ℝ)) ≤
      3 * Real.exp (-(20 * C₀ ^ 2 * Real.log 3) * L) := by
  have hfac : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) :=
    (Finset.single_le_sum (f := fun k ↦ (M : ℝ) ^ k / (k.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self M))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1))
  have hratio : Real.exp 1 * ((1 / 2) * V) / (M : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hM_pos_R]; have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hpow_bd : ((1 / 2) * V) ^ M / (M.factorial : ℝ) ≤ (1 / 3 : ℝ) ^ M := by
    rw [show ((1 / 2) * V) ^ M / (M.factorial : ℝ) =
      (((1 / 2) * V) / (M : ℝ)) ^ M * ((M : ℝ) ^ M / (M.factorial : ℝ)) by
        rw [div_pow]; field_simp [(pow_pos hM_pos_R M).ne']]
    calc _ ≤ (((1 / 2) * V) / (M : ℝ)) ^ M * Real.exp (M : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg (by positivity) M)
      _ = (Real.exp 1 * ((1 / 2) * V) / (M : ℝ)) ^ M := by
          rw [show Real.exp (M : ℝ) = (Real.exp 1) ^ M by
            rw [← Real.exp_nat_mul, mul_one], ← mul_pow]; congr 1; ring
      _ ≤ (1 / 3 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) hratio M
  have hthird : (1 / 3 : ℝ) ^ M ≤ Real.exp (-(20 * C₀ ^ 2 * Real.log 3) * L) := by
    have h3_eq : (1 / 3 : ℝ) ^ M = Real.exp (-(M : ℝ) * Real.log 3) := by
      rw [show -(M : ℝ) * Real.log 3 = (M : ℝ) * (-Real.log 3) by ring, Real.exp_nat_mul,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
    rw [h3_eq]
    exact Real.exp_le_exp.2 (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); nlinarith)
  exact mul_le_mul_of_nonneg_left (hpow_bd.trans hthird) (by norm_num)

/-- Lemma 9: for any `K > 0`, `K' > 0`, `0 < α < 1`, and
`C₀ > 0` satisfying `100 * C₀² < K'`, the characteristic function of `vecP1` agrees with that of
the empirical-covariance Gaussian uniformly to within `O(1 / (log log T)²)` on
`openBox2 (C₀ √(log log T))`. -/
theorem exists_norm_charFun2_vecP1_sub_gaussian_le {K K' α C₀ : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1)
    (hC₀ : 0 < C₀) (hCK' : 100 * C₀ ^ 2 < K') {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ξ ∈ openBox2 (C₀ * Real.sqrt (Real.log (Real.log T))),
        ‖charFun2 ((TauCeti.Probability.uniformMeasure T (2 * T)).map
              (vecP1 K K' T (h T) (h' T))) ξ -
            charFun2 (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T))) ξ‖ ≤
          C / (Real.log (Real.log T)) ^ 2 := by
  set c_q : ℝ := (1 - α) / 8
  have hc_q : 0 < c_q := by dsimp [c_q]; linarith
  set C_bes : ℝ := Real.exp (8 * C₀ ^ 4 + 1 / 4) * (2 / c_q ^ 2) * 16
  refine ⟨C_bes + 3, by positivity, ?_⟩
  set K_off : ℝ := 2 * Real.exp (4 * C₀) + 96 * C₀ ^ 2 + 1
  have hK_off_pos : 0 < K_off := by positivity
  have hβ_pos : 0 < 20 * C₀ ^ 2 * Real.log 3 :=
    mul_pos (by positivity) (Real.log_pos (by norm_num))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_log_atTop_fe.eventually_gt_atTop (max 1 (40 / K')),
    eventually_sigmaZero_mem hK, eventually_two_le_paramY_le_paramX hK',
    eventually_tildeStdDev_ge_half_sqrt hK',
    eventually_tildeCovMatrix_quadForm_ge hK hK' hα0 hα1 hsep,
    tendsto_rpow_neg_tenth_mul_log_log_sq.eventually (gt_mem_nhds (div_pos one_pos hK_off_pos)),
    (tendsto_exp_neg_mul_log_log_sq hβ_pos).eventually (gt_mem_nhds one_pos)] with
    T hT1 hll_big ⟨hσ_lo, _⟩ ⟨h2Y, _⟩ hstd_lo hquad hT_small hdiag_small ξ hξ
  set L : ℝ := Real.log (Real.log T); have hTpos : 0 < T := zero_lt_one.trans hT1
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hll_big.le
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hstd_pos : 0 < tildeStdDev K' T := lt_of_lt_of_le (by positivity) hstd_lo
  set u : ℝ := ξ 0 / tildeStdDev K' T; set u' : ℝ := ξ 1 / tildeStdDev K' T
  set S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set c : ℕ → ℂ := fun p ↦ (p : ℂ) ^ (-(sigmaZero K T : ℂ)) *
    ((u : ℂ) * (p : ℂ) ^ (-(Complex.I * h T)) + (u' : ℂ) * (p : ℂ) ^ (-(Complex.I * h' T)))
  set V : ℝ := primeSumVar1 K K' T (h T) (h' T) u u'
  have hV_nn : 0 ≤ V := primeSumVar1_nonneg K K' T (h T) (h' T) u u'
  have hu_sum : |u| + |u'| ≤ 4 * C₀ := by
    have h0 : |u| ≤ 2 * C₀ := by
      dsimp [u]; rw [abs_div, abs_of_pos hstd_pos, div_le_iff₀ hstd_pos]; nlinarith [hξ.1]
    have h1 : |u'| ≤ 2 * C₀ := by
      dsimp [u']; rw [abs_div, abs_of_pos hstd_pos, div_le_iff₀ hstd_pos]; nlinarith [hξ.2]
    linarith
  have hV_le : V ≤ 4 * C₀ ^ 2 * L := by
    have h1 := primeSumVar1_le_two_mul_norm_sq (K := K) (K' := K') (T := T)
      (h := h T) (h' := h' T) hσ_lo.le hstd_pos ξ
    have hsq : ∀ i : Fin 2, (ξ i) ^ 2 ≤ C₀ ^ 2 * L := fun i ↦ by
      rw [← sq_abs]
      have hbi : |ξ i| ≤ C₀ * Real.sqrt L := by
        fin_cases i
        · exact hξ.1.le
        · exact hξ.2.le
      simpa [mul_pow, Real.sq_sqrt hL_pos.le] using pow_le_pow_left₀ (abs_nonneg _) hbi 2
    dsimp [V]; linarith [hsq 0, hsq 1]
  set M : ℕ := ⌈20 * C₀ ^ 2 * L⌉₊
  have hM_ge : 20 * C₀ ^ 2 * L ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < 20 * C₀ ^ 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_pos : 1 ≤ M := by have : 0 < M := Nat.cast_pos.1 hM_pos_R; omega
  have hY4M : (paramY K' T) ^ (4 * M) / T ≤ T ^ (-(1 / 10 : ℝ)) := by
    rw [paramY_def, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTpos.le,
      ← Real.rpow_sub_one hTpos.ne']
    refine Real.rpow_le_rpow_of_exponent_le hT1.le ?_
    have h40 : 40 < K' * L := (div_lt_iff₀' hK').1 (lt_of_le_of_lt (le_max_right _ _) hll_big)
    have h4M_le : ((4 * M : ℕ) : ℝ) ≤ (9 / 10) * (K' * L) := by
      push_cast; have : 80 * C₀ ^ 2 * L < (8 / 10) * (K' * L) := by nlinarith
      linarith
    have hdiv : 1 / (K' * L) * ((4 * M : ℕ) : ℝ) ≤ 9 / 10 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos hK' hL_pos)]; linarith
    linarith
  have hY4 : (paramY K' T) ^ 4 / T ≤ T ^ (-(1 / 10 : ℝ)) :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hTpos.le).trans hY4M
  have hT_bd : T ^ (-(1 / 10 : ℝ)) ≤ 1 / (K_off * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hK_off_pos).1 hT_small.le]
  set X₁ := charFun2 ((TauCeti.Probability.uniformMeasure T (2 * T)).map
    (vecP1 K K' T (h T) (h' T))) ξ
  set X₂ := ∏ p ∈ S, (Real.besselJ 0 ‖c p‖ : ℂ)
  set X₃ := (Real.exp (-V / 2) : ℂ)
  set X₄ := charFun2 (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T))) ξ
  have hstep1 : ‖X₁ - X₂‖ ≤ 2 / L ^ 2 := by
    have hchar_P1 : X₁ = ∫ t, Complex.exp
        (Complex.I * (primeComboSum K K' T (h T) (h' T) u u' t : ℂ))
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) := by
      dsimp only [X₁]; rw [charFun2_map (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [combo_eq_vecP1_dot])
    rw [hchar_P1]
    have hbes := norm_charFun2_sub_prod_besselJ_le (K := K) (K' := K') (T := T)
      (h := h T) (h' := h' T) hTpos (by linarith) (by linarith) M u u' (by linarith)
    have hdiag_term : 3 * (((1 / 2) * V) ^ M / (M.factorial : ℝ)) ≤ 1 / L ^ 2 :=
      (three_mul_half_pow_div_factorial_le hV_nn hV_le hM_ge hM_pos_R).trans
        ((le_div_iff₀ (pow_pos hL_pos 2)).2 hdiag_small.le)
    have hoff_term : 2 * Real.exp (|u| + |u'|) * ((paramY K' T) ^ (4 * M) / T) ≤ 1 / L ^ 2 := by
      have hexp_u : 2 * Real.exp (|u| + |u'|) ≤ K_off := by
        dsimp [K_off]; linarith [Real.exp_le_exp.2 hu_sum, sq_nonneg C₀]
      calc _ ≤ K_off * T ^ (-(1 / 10 : ℝ)) := mul_le_mul hexp_u hY4M (by positivity) hK_off_pos.le
        _ ≤ K_off * (1 / (K_off * L ^ 2)) := mul_le_mul_of_nonneg_left hT_bd hK_off_pos.le
        _ = 1 / L ^ 2 := by field_simp [hK_off_pos.ne', (pow_pos hL_pos 2).ne']
    have hbes' : ‖(∫ t, Complex.exp (Complex.I * (primeComboSum K K' T (h T) (h' T) u u' t : ℂ))
          ∂TauCeti.Probability.uniformMeasure T (2 * T)) - X₂‖ ≤
        3 * (((1 / 2) * V) ^ M / (M.factorial : ℝ)) +
          2 * Real.exp (|u| + |u'|) * ((paramY K' T) ^ (4 * M) / T) := hbes
    linarith [show 1 / L ^ 2 + 1 / L ^ 2 = 2 / L ^ 2 by ring]
  set Q : ℝ := ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec ξ
  have hQ_nn : 0 ≤ Q := by
    have hq := hquad ξ; dsimp [Q]
    linarith [mul_nonneg (show 0 ≤ (1 - α) / 2 by linarith)
      (add_nonneg (sq_nonneg (ξ 0)) (sq_nonneg (ξ 1)))]
  have hQV_le1 : |Q - V| ≤ 1 / L ^ 2 := by
    have hdiff := abs_quadForm_sub_primeSumVar1_le (h := h T) (h' := h' T)
      hT1 (by linarith) (by linarith) ξ hu_sum
    calc |Q - V| ≤ 96 * C₀ ^ 2 * ((paramY K' T) ^ 4 / T) := hdiff
      _ ≤ 96 * C₀ ^ 2 * T ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hY4 (by positivity)
      _ ≤ K_off * T ^ (-(1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [K_off]; linarith [Real.exp_pos (4 * C₀)])
            (by positivity)
      _ ≤ K_off * (1 / (K_off * L ^ 2)) := mul_le_mul_of_nonneg_left hT_bd hK_off_pos.le
      _ = 1 / L ^ 2 := by field_simp [hK_off_pos.ne', (pow_pos hL_pos 2).ne']
  have hstep3 : ‖X₃ - X₄‖ ≤ 1 / L ^ 2 := by
    dsimp only [X₃, X₄]
    rw [charFun2_multivariateGaussian_zero (tildeCovMatrix_posSemidef K K' T (h T) (h' T)),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show -V / 2 = -(V / 2) by ring,
      show -(ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec ξ) / 2 = -(Q / 2) by dsimp [Q]; ring]
    calc |Real.exp (-(V / 2)) - Real.exp (-(Q / 2))|
        ≤ |V / 2 - Q / 2| := abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)
      _ = |Q - V| / 2 := by
          rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (1 / L ^ 2) / 2 := div_le_div_of_nonneg_right hQV_le1 (by norm_num)
      _ ≤ 1 / L ^ 2 := by linarith [show (0 : ℝ) ≤ 1 / L ^ 2 by positivity]
  have hV_lo : 4 * c_q * ((ξ 0) ^ 2 + (ξ 1) ^ 2) - 1 ≤ V := by
    have h1 : 1 / L ^ 2 ≤ 1 := (div_le_one (pow_pos hL_pos 2)).2 (by nlinarith)
    have h2 : Q - V ≤ 1 := (le_abs_self _).trans (hQV_le1.trans h1)
    have h3 := hquad ξ; dsimp [Q, c_q] at h2 ⊢; linarith
  have hstep2 : ‖X₂ - X₃‖ ≤ C_bes / L ^ 2 := by
    dsimp only [X₂, X₃]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_prod_besselJ_sub_exp_half_var_le hσ_lo.le hC₀ hc_q hL_pos hstd_lo ξ hu_sum hV_lo
  have htri : ‖X₁ - X₄‖ ≤ ‖X₁ - X₂‖ + ‖X₂ - X₃‖ + ‖X₃ - X₄‖ := by
    have h1 := norm_add_le (X₁ - X₂) (X₂ - X₄); have h2 := norm_add_le (X₂ - X₃) (X₃ - X₄)
    rw [sub_add_sub_cancel] at h1 h2; linarith
  linarith [show 2 / L ^ 2 + C_bes / L ^ 2 + 1 / L ^ 2 = (C_bes + 3) / L ^ 2 by ring]

/-- Specialization of Lemma 9 to `C₀ = 1` and `K' > 800`. -/
theorem exists_norm_charFun2_vecP1_sub_gaussian_le_one {K K' α : ℝ}
    (hK : 0 < K) (hK' : 800 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ ξ ∈ openBox2 (Real.sqrt (Real.log (Real.log T))),
        ‖charFun2 ((TauCeti.Probability.uniformMeasure T (2 * T)).map
              (vecP1 K K' T (h T) (h' T))) ξ -
            charFun2 (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T))) ξ‖ ≤
          C / (Real.log (Real.log T)) ^ 2 := by
  simpa using exists_norm_charFun2_vecP1_sub_gaussian_le hK (by linarith) hα0 hα1
    zero_lt_one (by linarith) hsep

/-! ### Part 4: Proposition 6 — Dudley Distance between `vecP1` and the Empirical Gaussian -/

private lemma measure_openBox2_compl_le_of_sq_integrable
    (ρ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ρ] {R : ℝ} (hR : 0 < R)
    (h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) ρ)
    (h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) ρ) :
    (ρ (openBox2 R)ᶜ).toReal ≤ ((∫ x, (x 0) ^ 2 ∂ρ) + (∫ x, (x 1) ^ 2 ∂ρ)) / R ^ 2 := by
  have hmarkov : ∀ (i : Fin 2), Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2) ρ →
      (ρ { x : EuclideanSpace ℝ (Fin 2) | R ≤ |x i| }).toReal ≤
        (∫ x, (x i) ^ 2 ∂ρ) / R ^ 2 := fun i hi ↦ by
    set A : Set (EuclideanSpace ℝ (Fin 2)) := { x | R ≤ |x i| }
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const ((EuclideanSpace.proj i).continuous.abs).measurable
    have hmul : R ^ 2 * (ρ A).toReal ≤ ∫ x, (x i) ^ 2 ∂ρ := calc
      R ^ 2 * (ρ A).toReal = ∫ _x in A, R ^ 2 ∂ρ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ x in A, (x i) ^ 2 ∂ρ :=
          setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top ρ A).ne))
            hi.integrableOn hA fun x hx ↦ by
              rw [← sq_abs (x i)]; exact pow_le_pow_left₀ hR.le hx 2
      _ ≤ ∫ x, (x i) ^ 2 ∂ρ := setIntegral_le_integral hi (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (le_div_iff₀ (pow_pos hR 2)).2 (by linarith)
  have hsub : (openBox2 R)ᶜ ⊆ { x : EuclideanSpace ℝ (Fin 2) | R ≤ |x 0| } ∪
      { x : EuclideanSpace ℝ (Fin 2) | R ≤ |x 1| } := fun x hx ↦ by
    simp only [Set.mem_compl_iff, mem_openBox2, not_and_or, not_lt] at hx; exact hx
  have hto : (ρ (openBox2 R)ᶜ).toReal ≤
      (ρ { x | R ≤ |x 0| }).toReal + (ρ { x | R ≤ |x 1| }).toReal := by
    have hto' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top ρ _, measure_ne_top ρ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hto'
  rw [add_div]; exact hto.trans (add_le_add (hmarkov 0 h0) (hmarkov 1 h1))

/-- Proposition 6: for `K > 0`, `K' > 800`, `0 < α < 1`, and
shifts `h, h'` with `|h T - h' T| ~ (log T) ^ (-α)`, the Dudley distance between the law of
`vecP1` under `uniformMeasure T (2 * T)` and the centered Gaussian with covariance
`tildeCovMatrix` is `O(1 / √(log log T))`. -/
theorem dudleyDistRV_vecP1_tildeZ_isBigO {K K' α : ℝ}
    (hK : 0 < K) (hK' : 800 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ MeasureTheory.dudleyDist
        ((TauCeti.Probability.uniformMeasure T (2 * T)).map (vecP1 K K' T (h T) (h' T)))
        (multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T)))) =O[atTop]
      (fun T ↦ 1 / Real.sqrt (Real.log (Real.log T))) := by
  obtain ⟨c_f, hc_f, hfour⟩ := exists_const_abs_integral_sub_integral_le_fourier
  obtain ⟨C_cf, hC_cf, hchar_ev⟩ :=
    exists_norm_charFun2_vecP1_sub_gaussian_le_one hK hK' hα0 hα1 hsep
  have hsq_tend : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun u ↦ by
        rw [Real.rpow_one]
    simpa [div_pow] using (h0.comp tendsto_log_log_atTop_fe).pow 2
  have h00_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1) atTop (𝓝 0) :=
    (tildeCovMatrix_zero_zero_sub_one_isBigO hK (by linarith) h h').trans_tendsto hsq_tend
  have h11_t : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1) atTop (𝓝 0) :=
    (tildeCovMatrix_one_one_sub_one_isBigO hK (by linarith) h h').trans_tendsto hsq_tend
  have hY2_tend : Tendsto (fun T : ℝ ↦ (paramY K' T) ^ 2 / T) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT1; rw [paramY_def]; positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        tendsto_log_log_atTop_fe.eventually_gt_atTop (4 / K')] with T hT1 hll
      have hTpos : 0 < T := zero_lt_one.trans hT1
      have hll_pos : 0 < Real.log (Real.log T) := (div_pos (by norm_num) (by linarith)).trans hll
      rw [paramY_def, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTpos.le,
        ← Real.rpow_sub_one hTpos.ne']
      refine Real.rpow_le_rpow_of_exponent_le hT1.le ?_
      have h4 : 4 < K' * Real.log (Real.log T) := (div_lt_iff₀' (by linarith)).1 hll
      have hdiv : 1 / (K' * Real.log (Real.log T)) * (2 : ℕ) ≤ 1 / 2 := by
        push_cast; rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos (by linarith) hll_pos)]; linarith
      linarith
  refine IsBigO.of_bound (c_f * (1 + C_cf + 10)) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop_fe.eventually_gt_atTop 4,
    eventually_sigmaZero_mem hK, eventually_two_le_paramY_le_paramX (by linarith : 0 < K'),
    eventually_tildeStdDev_ge_half_sqrt (by linarith : 0 < K'), hchar_ev,
    h00_t.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    h11_t.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    hY2_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    T hT1 hll4 ⟨hσ_lo, _⟩ ⟨h2Y, _⟩ hstd_lo hchar h00_s h11_s hY2_s
  set L : ℝ := Real.log (Real.log T); have hTpos : 0 < T := zero_lt_one.trans hT1
  have hL_pos : 0 < L := by linarith
  have hstd_pos : 0 < tildeStdDev K' T := lt_of_lt_of_le (by positivity) hstd_lo
  have hstd_ge1 : 1 ≤ tildeStdDev K' T := by
    have : 2 ≤ Real.sqrt L := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have hprob_μ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  set μ_P1 := μ.map (vecP1 K K' T (h T) (h' T))
  have hprob_P1 : IsProbabilityMeasure μ_P1 :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable).2 hprob_μ
  set ν := multivariateGaussian 0 (tildeCovMatrix K K' T (h T) (h' T))
  set R : ℝ := L ^ (1 / 4 : ℝ); set F : ℝ := Real.sqrt L
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hL_pos _
  have hF_pos : 0 < F := Real.sqrt_pos.2 hL_pos
  have hR_sq : R ^ 2 = Real.sqrt L := by
    dsimp [R]; rw [← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hM_psd := tildeCovMatrix_posSemidef K K' T (h T) (h' T)
  have hC00_le : tildeCovMatrix K K' T (h T) (h' T) 0 0 ≤ 2 := by
    rw [Real.dist_eq, sub_zero] at h00_s; linarith [(abs_le.1 h00_s.le).2]
  have hC11_le : tildeCovMatrix K K' T (h T) (h' T) 1 1 ≤ 2 := by
    rw [Real.dist_eq, sub_zero] at h11_s; linarith [(abs_le.1 h11_s.le).2]
  have hν_sq : ∀ i : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2) ν ∧
      ∫ x, (x i) ^ 2 ∂ν = tildeCovMatrix K K' T (h T) (h' T) i i := fun i ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) hM_psd (i := i)
    simp only [PiLp.zero_apply] at hmp
    set g := gaussianReal 0 (tildeCovMatrix K K' T (h T) (h' T) i i).toNNReal
    have hmem : MemLp (id : ℝ → ℝ) 2 g := memLp_id_gaussianReal 2
    have hint_g : Integrable (fun u : ℝ ↦ u ^ 2) g := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
    refine ⟨hmp.integrable_comp_of_integrable hint_g, ?_⟩
    have hmeas_ev : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ν :=
      (EuclideanSpace.proj i).continuous.measurable.aemeasurable
    rw [show ∫ x, (x i) ^ 2 ∂ν = ∫ u : ℝ, u ^ 2 ∂g by
      rw [← hmp.map_eq, integral_map hmeas_ev (continuous_pow 2).aestronglyMeasurable]]
    have hvar : Var[id; g] = ((tildeCovMatrix K K' T (h T) (h' T) i i).toNNReal : ℝ) := by simp [g]
    have hmean : ∫ u : ℝ, u ∂g = 0 := by simp [g]
    rw [variance_eq_sub hmem] at hvar
    have hnn : 0 ≤ tildeCovMatrix K K' T (h T) (h' T) i i := hM_psd.diag_nonneg
    simp only [id_eq, hmean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.coe_toNNReal _ hnn] at hvar; exact hvar
  have hν_tail : (ν (openBox2 R)ᶜ).toReal ≤ 4 / Real.sqrt L := by
    have h := measure_openBox2_compl_le_of_sq_integrable ν hR_pos (hν_sq 0).1 (hν_sq 1).1
    rw [(hν_sq 0).2, (hν_sq 1).2, hR_sq] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg L))
  have hP1_sq : ∀ i : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2) μ_P1 ∧
      ∫ x, (x i) ^ 2 ∂μ_P1 ≤ 3 := fun i ↦ by
    have hint_t : Integrable (fun t : ℝ ↦ (vecP1 K K' T (h T) (h' T) t i) ^ 2) μ :=
      integrable_of_continuous_uniformMeasure hTpos
        (((EuclideanSpace.proj i).continuous.comp (continuous_vecP1 K K' T (h T) (h' T))).pow 2)
    have hmeas_sq : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2) μ_P1 :=
      ((EuclideanSpace.proj i).continuous.pow 2).aestronglyMeasurable
    refine ⟨(integrable_map_measure hmeas_sq
      (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable).2 hint_t, ?_⟩
    rw [integral_map (measurable_vecP1 K K' T (h T) (h' T)).aemeasurable hmeas_sq]
    set e_i : EuclideanSpace ℝ (Fin 2) := if i = 0 then euclideanPair 1 0 else euclideanPair 0 1
    have hq := quadForm_tildeCovMatrix_eq_variance (K := K) (K' := K') (T := T)
      (h := h T) (h' := h' T) hTpos e_i
    have hdot_eq : ∀ t : ℝ, primeComboSum K K' T (h T) (h' T)
        (e_i 0 / tildeStdDev K' T) (e_i 1 / tildeStdDev K' T) t =
        vecP1 K K' T (h T) (h' T) t i := fun t ↦ by
      rw [← combo_eq_vecP1_dot]; fin_cases i <;> simp [e_i]
    simp_rw [hdot_eq] at hq
    have hq_val : e_i ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec e_i =
        tildeCovMatrix K K' T (h T) (h' T) i i := by
      fin_cases i <;> simp [e_i, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hq_val] at hq
    have hmean_bd : |∫ t, vecP1 K K' T (h T) (h' T) t i ∂μ| ≤ 1 := by
      have h1 := abs_integral_uniformMeasure_primeComboSum_pow_odd_le_of_pos
        hTpos (by linarith) (by linarith) odd_one
        (e_i 0 / tildeStdDev K' T) (e_i 1 / tildeStdDev K' T) (h T) (h' T)
      simp only [pow_one, mul_one] at h1; simp_rw [hdot_eq] at h1
      have hsum_e : |e_i 0 / tildeStdDev K' T| + |e_i 1 / tildeStdDev K' T| ≤ 1 := by
        fin_cases i <;>
          simpa [e_i, abs_of_pos hstd_pos] using inv_le_one_of_one_le₀ hstd_ge1
      have hY2_nn : 0 ≤ (paramY K' T) ^ 2 / T := by positivity
      nlinarith
    have hsq_mean : (∫ t, vecP1 K K' T (h T) (h' T) t i ∂μ) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (∫ t, vecP1 K K' T (h T) (h' T) t i ∂μ)]
    have hCii : tildeCovMatrix K K' T (h T) (h' T) i i ≤ 2 := by fin_cases i <;> assumption
    linarith
  have hP1_tail : (μ_P1 (openBox2 R)ᶜ).toReal ≤ 6 / Real.sqrt L := by
    have h := measure_openBox2_compl_le_of_sq_integrable μ_P1 hR_pos (hP1_sq 0).1 (hP1_sq 1).1
    rw [hR_sq] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith [(hP1_sq 0).2, (hP1_sq 1).2])
      (Real.sqrt_nonneg L))
  rw [Real.norm_of_nonneg (dudleyDist_nonneg _ _), Real.norm_of_nonneg (by positivity),
    dudleyDist_le_iff]
  refine ⟨by positivity, fun f hfL hfb ↦ ?_⟩
  have hsm := hfour μ_P1 ν f 1 zero_le_one hfL hfb R F (C_cf / L ^ 2) hR_pos hF_pos
    (by positivity) hchar
  have hRF_D : (R * F) ^ 2 * (C_cf / L ^ 2) = C_cf / Real.sqrt L := by
    rw [mul_pow, hR_sq, show F ^ 2 = L from Real.sq_sqrt hL_pos.le]
    have hsq2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    field_simp [hL_pos.ne', (Real.sqrt_pos.2 hL_pos).ne']; nlinarith
  refine hsm.trans ?_; rw [one_mul, hRF_D]
  have hinner : 1 / F + (C_cf / Real.sqrt L + (μ_P1 (openBox2 R)ᶜ).toReal +
      (ν (openBox2 R)ᶜ).toReal) ≤ (1 + C_cf + 10) * (1 / Real.sqrt L) := by
    dsimp [F]
    linarith [show (1 + C_cf + 10) * (1 / Real.sqrt L) =
      1 / Real.sqrt L + (C_cf / Real.sqrt L + 6 / Real.sqrt L + 4 / Real.sqrt L) by ring]
  nlinarith [hc_f]

end

end SelbergCLT

end Papers.arxiv_2212_01411
