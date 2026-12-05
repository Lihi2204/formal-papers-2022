module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09410.Basic
public import Papers.arxiv_2207_09410.ElementaryInequalities

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2207_09410.LowerBoundSeries

/-!
# Elementary Lower Bound for $Q(n)$ (`arXiv:2207.09410`, Section 4)

Elementary inductive lower bound for the counting function $Q(n)$ (`primeExpAntitoneCount`) of
integers $1 \le q \le n$ with non-increasing prime factorization exponents, formalizing Section
4 of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Proof of a Theorem of
Hardy and Ramanujan* (`main.tex`), under standard Lean axioms.

## Main declarations

* `eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound`: inductive lower bound on
  $\log W(n)$.
* `exists_primeExpAntitoneCount_lower_bound`: global lower bound
  $Q(n) \ge \frac{1}{K} \exp\!\left((1 - \varepsilon)\frac{2\pi}{\sqrt{3}}
    \sqrt{\frac{\log(C n)}{\log\log(C n)}}\right)$ for $0 < \varepsilon < 1 / 2$ and $n \ge 1$.
* `eventually_log_primeExpAntitoneCount_ge`: eventual logarithmic lower bound
  $\log Q(n) \ge (1 - \varepsilon)\frac{2\pi}{\sqrt{3}}\sqrt{\frac{\log n}{\log\log n}}$ for every
  $\varepsilon > 0$.

## Source correspondence

* Section 4 `\label{sec:lower}`, `\label{eq:less_than_n_primes_2}` (lines 380–391):
  `eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound`.
* Section 4 `\label{sec:lower}` main lower bound (lines 371–372) and lower-bound half of
  `\eqref{eqHR}` (line 161): `exists_primeExpAntitoneCount_lower_bound`,
  `eventually_log_primeExpAntitoneCount_ge`.

## Formalization Notes

See `Papers.arxiv_2207_09410.LowerBoundSeries` for the sharp factor-$M$ tail bound used in
bounding $S_2$.
-/

public section

namespace Papers.arxiv_2207_09410

open Nat

/-! ### 1. Constants, shifted logarithms, and elementary growth estimates -/

private noncomputable def hrConst : ℝ := 2 * Real.pi / Real.sqrt 3


private noncomputable def lowerShift : ℝ := Real.exp (10 ^ 3) + 1


private noncomputable def shiftedLog (n : ℕ) : ℝ := Real.log (lowerShift * (n : ℝ))


private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]


private lemma log_two_bounds : 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  refine ⟨?_, (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)⟩
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have h2 : (9 / 16 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hsq := pow_le_pow_left₀ (by norm_num) h1 2
    rw [← Real.exp_nat_mul] at hsq
    convert hsq using 2 <;> norm_num
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hinv : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
    exact (inv_le_inv₀ zero_lt_two hexp_pos).mp hinv
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr h3


private lemma two_lt_hrConst : 2 < hrConst := by
  dsimp [hrConst]
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  rw [lt_div_iff₀ hs3_pos]
  linarith [Real.two_le_pi]


private lemma hrConst_pos : 0 < hrConst := by linarith [two_lt_hrConst]


private lemma one_lt_lowerShift : 1 < lowerShift := by
  dsimp [lowerShift]; linarith [Real.exp_pos ((10 : ℝ) ^ 3)]


private lemma lowerShift_pos : 0 < lowerShift := zero_lt_one.trans one_lt_lowerShift


private lemma thousand_lt_shiftedLog {n : ℕ} (hn : 1 ≤ n) :
    (10 : ℝ) ^ 3 < shiftedLog n := by
  dsimp [shiftedLog, lowerShift]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlt : Real.exp ((10 : ℝ) ^ 3) < (Real.exp ((10 : ℝ) ^ 3) + 1) * (n : ℝ) := by
    nlinarith [Real.exp_pos ((10 : ℝ) ^ 3)]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt


private lemma sqrtDivLogDeriv_shiftedLog_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < sqrtDivLogDeriv (shiftedLog n) :=
  sqrtDivLogDeriv_pos (Real.exp_one_lt_three.trans
    ((by norm_num : (3 : ℝ) < 10 ^ 3).trans (thousand_lt_shiftedLog hn)))


private lemma sqrtDivLogDeriv2_shiftedLog_neg {n : ℕ} (hn : 1 ≤ n) :
    sqrtDivLogDeriv2 (shiftedLog n) < 0 := by
  apply sqrtDivLogDeriv2_neg
  have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have he2 : Real.exp 2 < (10 : ℝ) ^ 3 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    calc
      Real.exp 2 = Real.exp ((2 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 2 := Real.exp_nat_mul 1 2
      _ < 3 ^ 2 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < (10 : ℝ) ^ 3 := by norm_num
  exact ((Real.exp_lt_exp.mpr hs3).trans he2).trans (thousand_lt_shiftedLog hn)


private lemma pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x / (k : ℝ)) ^ k ≤ Real.exp x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x / (k : ℝ)))
  calc
    (x / (k : ℝ)) ^ k ≤ Real.exp (x / (k : ℝ)) ^ k :=
      pow_le_pow_left₀ (div_nonneg hx hk_pos.le) hstep k
    _ = Real.exp ((k : ℝ) * (x / (k : ℝ))) := (Real.exp_nat_mul (x / (k : ℝ)) k).symm
    _ = Real.exp x := by rw [mul_div_cancel₀ x hk_pos.ne']


private lemma eventually_ge_log_log (B : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, B ≤ Real.log (Real.log (n : ℝ)) :=
  ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop B


private lemma log_pos_and_exp_log_log {n : ℕ} (hn3 : 3 ≤ n) :
    1 < Real.log (n : ℝ) ∧ 0 < Real.log (Real.log (n : ℝ)) ∧
      Real.exp (Real.log (Real.log (n : ℝ))) = Real.log (n : ℝ) := by
  have hn_gt_e : Real.exp 1 < (n : ℝ) :=
    Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3)
  have h1_lt_log : 1 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hn_gt_e
  exact ⟨h1_lt_log, Real.log_pos h1_lt_log, Real.exp_log (zero_lt_one.trans h1_lt_log)⟩


/-! ### 2. Inductive step estimates for $\log W(n)$ -/

private lemma eventually_cutoff_primorial_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ⌊Real.log (Real.log (n : ℝ))⌋₊ ≤ n ∧
      ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊ ≤ n ∧
      ∀ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
        ∀ k ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊,
          2 < (n : ℝ) / ((firstPrimesProd k ^ s : ℕ) : ℝ) ∧
          2 * ((firstPrimesProd k ^ s : ℕ) : ℝ) / (n : ℝ) ≤
            (ε / 4) * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ∧
          (1 + ε / 4) * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ≤ shiftedLog n / 10 := by
  obtain ⟨α, β, hα_pos, hαβ, hceil_bds⟩ := exists_log_firstPrimesProd_ceil_bounds
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [Filter.eventually_ge_atTop 3, eventually_ge_log_log 10,
    eventually_ge_log_log (12 * Real.log (8640 * β + 1)),
    eventually_ge_log_log (Real.log (16 / (ε * Real.log 2) + 1))]
    with n hn3 hL10 hLB₁ hLB₂
  obtain ⟨h1_lt_u, hL_pos, hexpL⟩ := log_pos_and_exp_log_log hn3
  set u := Real.log (n : ℝ)
  set L := Real.log u
  have hu_pos : 0 < u := zero_lt_one.trans h1_lt_u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_le_n : u ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  have hL_le_u : L ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hu34_le_u : u ^ (3 / 4 : ℝ) ≤ u :=
    (Real.rpow_le_rpow_of_exponent_le h1_lt_u.le (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one u)
  refine ⟨Nat.floor_le_of_le (hL_le_u.trans hu_le_n),
    Nat.floor_le_of_le (hu34_le_u.trans hu_le_n), fun s hs k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hs hk
  have hs_real : (s : ℝ) ≤ L := (Nat.cast_le.mpr hs.2).trans (Nat.floor_le hL_pos.le)
  have hk_real : (k : ℝ) ≤ u ^ (3 / 4 : ℝ) :=
    (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
  have hu16 : 16 ≤ u := by
    have he10 : 16 ≤ Real.exp 10 := by
      have := pow_div_le_exp (by norm_num : (0 : ℝ) ≤ 10) (k := 2) (by omega)
      linarith
    rw [← hexpL]; exact he10.trans (Real.exp_le_exp.mpr hL10)
  have hk1_le_u : (k : ℝ) + 1 ≤ u := by
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    have hu14 : 2 ≤ u ^ (1 / 4 : ℝ) := by
      calc
        (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
          norm_num
        _ ≤ u ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hu16 (by norm_num)
    calc
      (k : ℝ) + 1 ≤ 2 * u ^ (3 / 4 : ℝ) := by linarith
      _ ≤ u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hu14 (by positivity)
      _ = u := by rw [← Real.rpow_add hu_pos]; norm_num [Real.rpow_one]
  have hlog_ell_le : Real.log (firstPrimesProd k : ℝ) ≤ 3 * β * u ^ (3 / 4 : ℝ) * L := by
    set w := (k : ℝ) * Real.log ((k : ℝ) + 1)
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk.1
    have hlog_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log zero_lt_two (by linarith)
    have hw_ge : 1 / 2 ≤ w := by nlinarith [log_two_bounds.1]
    have hceil_le : (⌈w⌉₊ : ℝ) ≤ 3 * w := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ w)]
    have hw_le : w ≤ u ^ (3 / 4 : ℝ) * L :=
      mul_le_mul hk_real (Real.log_le_log (by linarith) hk1_le_u)
        (Real.log_nonneg (by linarith)) (by positivity)
    exact ((hceil_bds k hk.1).2.trans (mul_le_mul_of_nonneg_left
      (hceil_le.trans (by linarith : 3 * w ≤ 3 * (u ^ (3 / 4 : ℝ) * L))) hβ_pos.le)).trans_eq
      (by ring)
  have hlog_pow_le : Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ≤ u / 20 := by
    rw [Nat.cast_pow, Real.log_pow]
    have hs_mul :
        (s : ℝ) * Real.log (firstPrimesProd k : ℝ) ≤ 3 * β * u ^ (3 / 4 : ℝ) * L ^ 2 :=
      (mul_le_mul hs_real hlog_ell_le
        (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k))) hL_pos.le).trans_eq
        (by ring)
    have hL2 : L ^ 2 ≤ 144 * Real.exp (L / 6) := by
      have h := pow_div_le_exp (show 0 ≤ L / 6 by positivity) (k := 2) (by omega)
      linarith [show (L / 6 / (2 : ℝ)) ^ 2 = L ^ 2 / 144 by ring]
    have hu34_eq : u ^ (3 / 4 : ℝ) = Real.exp (3 * L / 4) := by
      rw [← hexpL, ← Real.exp_mul]; congr 1; ring
    have hexp_decay : 432 * β * Real.exp (-(L / 12)) ≤ 1 / 20 := by
      have hexp12 : 8640 * β + 1 ≤ Real.exp (L / 12) := by
        have := Real.exp_le_exp.mpr (show Real.log (8640 * β + 1) ≤ L / 12 by linarith)
        rwa [Real.exp_log (by positivity)] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hmul_exp : Real.exp (3 * L / 4) * Real.exp (L / 6) =
        Real.exp (-(L / 12)) * Real.exp L := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      (s : ℝ) * Real.log (firstPrimesProd k : ℝ)
          ≤ 3 * β * Real.exp (3 * L / 4) * (144 * Real.exp (L / 6)) := by
            rw [← hu34_eq]; exact hs_mul.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))
      _ = 432 * β * (Real.exp (3 * L / 4) * Real.exp (L / 6)) := by ring
      _ = (432 * β * Real.exp (-(L / 12))) * u := by rw [hmul_exp, hexpL]; ring
      _ ≤ u / 20 := (mul_le_mul_of_nonneg_right hexp_decay hu_pos.le).trans_eq (by ring)
  have hpow_ge_two : (2 : ℝ) ≤ ((firstPrimesProd k ^ s : ℕ) : ℝ) := by
    have h2s : 2 ≤ firstPrimesProd k ^ s :=
      le_trans (by omega : 2 ≤ 2 ^ 1) (le_trans (Nat.pow_le_pow_right (by omega) hs.1)
        (Nat.pow_le_pow_left (two_le_firstPrimesProd hk.1) s))
    exact_mod_cast h2s
  have hpow_pos : (0 : ℝ) < ((firstPrimesProd k ^ s : ℕ) : ℝ) := by linarith
  have hquot_le : ((firstPrimesProd k ^ s : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-(u / 2)) := by
    have hlog_diff : Real.log (((firstPrimesProd k ^ s : ℕ) : ℝ) / (n : ℝ)) ≤ -(u / 2) := by
      rw [Real.log_div hpow_pos.ne' hn_pos.ne']; linarith
    have hexp := Real.exp_le_exp.mpr hlog_diff
    rwa [Real.exp_log (div_pos hpow_pos hn_pos)] at hexp
  have hu_ge_B₂ : 16 / (ε * Real.log 2) + 1 ≤ u := by
    have hexp := Real.exp_le_exp.mpr hLB₂
    rwa [Real.exp_log (by positivity), hexpL] at hexp
  have hexp_half_le : Real.exp (-(u / 2)) ≤ ε * Real.log 2 / 8 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hu_ge_B₂ (mul_pos hε0 hlog2_pos).le
    have hcanc : (16 / (ε * Real.log 2) + 1) * (ε * Real.log 2) = 16 + ε * Real.log 2 := by
      have : ε * Real.log 2 ≠ 0 := (mul_pos hε0 hlog2_pos).ne'
      field_simp
    nlinarith [Real.add_one_le_exp (u / 2)]
  refine ⟨?_, ?_, ?_⟩
  · have hexp_lt_half : Real.exp (-(u / 2)) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos _) zero_lt_two]
      linarith [Real.add_one_le_exp (u / 2)]
    have hlt_half := hquot_le.trans_lt hexp_lt_half
    rw [div_lt_iff₀ hn_pos] at hlt_half; rw [lt_div_iff₀ hpow_pos]; linarith
  · calc
      2 * ((firstPrimesProd k ^ s : ℕ) : ℝ) / (n : ℝ)
          ≤ 2 * (ε * Real.log 2 / 8) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (hquot_le.trans hexp_half_le) zero_le_two
      _ = (ε / 4) * Real.log 2 := by ring
      _ ≤ (ε / 4) * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hpow_ge_two) (by positivity)
  · have hlog_pow_nn : 0 ≤ Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) :=
      Real.log_nonneg (by linarith)
    have hu_le_m : u ≤ shiftedLog n := Real.log_le_log hn_pos (by nlinarith [one_lt_lowerShift])
    nlinarith

private lemma term_lower_bound_of_ind {ε K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hK : 0 < K)
    {n s k : ℕ} (hn1 : 1 ≤ n) (hs1 : 1 ≤ s) (hk1 : 1 ≤ k)
    (hx_gt2 : 2 < (n : ℝ) / ((firstPrimesProd k ^ s : ℕ) : ℝ))
    (htwo_div : 2 * ((firstPrimesProd k ^ s : ℕ) : ℝ) / (n : ℝ) ≤
      (ε / 4) * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ))
    (ht_le_m10 : (1 + ε / 4) * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ≤ shiftedLog n / 10)
    (hind : ∀ j : ℕ, 1 ≤ j → j < n →
      (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog (shiftedLog j)) ≤
        (primeExpAntitoneCount j : ℝ)) :
    (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog (shiftedLog n)) *
        (Real.log (firstPrimesProd k : ℝ) *
          (firstPrimesProd k : ℝ) ^
            (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n))) *
          (1 + 2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
            sqrtDivLogDeriv2 (shiftedLog n))) ≤
      Real.log (firstPrimesProd k : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < hrConst := hrConst_pos
  have h1mε_pos : 0 < 1 - ε := by linarith
  let j : ℕ := n / firstPrimesProd k ^ s
  have hj_floor : j = ⌊(n : ℝ) / ((firstPrimesProd k ^ s : ℕ) : ℝ)⌋₊ := by
    dsimp [j]; rw [Nat.floor_div_eq_div]
  have hj2 : 2 ≤ j := hj_floor ▸ Nat.le_floor hx_gt2.le
  have hpow_gt1 : 1 < firstPrimesProd k ^ s :=
    lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
      (le_trans (Nat.pow_le_pow_right (by omega) hs1)
        (Nat.pow_le_pow_left (two_le_firstPrimesProd hk1) s))
  have hind_j := hind j (by omega) (Nat.div_lt_self (by omega) hpow_gt1)
  set m := shiftedLog n
  set Lks := Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ)
  set t := (1 + ε / 4) * Lks
  have hpow_pos : (0 : ℝ) < ((firstPrimesProd k ^ s : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (firstPrimesProd_pos k))
  have hLks_nn : 0 ≤ Lks :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pow_pos (firstPrimesProd_pos k)))
  have hlog_floor : m - t ≤ shiftedLog j := by
    have hfl := log_natFloor_ge_log_sub_two_div hx_gt2
    rw [← hj_floor, Real.log_div hn_pos.ne' hpow_pos.ne', div_div_eq_mul_div] at hfl
    have hm_eq : m = Real.log lowerShift + Real.log (n : ℝ) :=
      Real.log_mul lowerShift_pos.ne' hn_pos.ne'
    have hj_eq : shiftedLog j = Real.log lowerShift + Real.log (j : ℝ) :=
      Real.log_mul lowerShift_pos.ne' (by positivity : (0 : ℝ) < (j : ℝ)).ne'
    dsimp [t]; linarith [htwo_div]
  have hm_1000 : (10 : ℝ) ^ 3 ≤ m := (thousand_lt_shiftedLog hn1).le
  have he_le_mt : Real.exp 1 ≤ m - t := by linarith [Real.exp_one_lt_three]
  have hf_mono : sqrtDivLog (m - t) ≤ sqrtDivLog (shiftedLog j) :=
    sqrtDivLog_strictMonoOn.monotoneOn he_le_mt (he_le_mt.trans hlog_floor) hlog_floor
  have hf_taylor := sqrtDivLog_sub_ge hm_1000 (by positivity : 0 ≤ t) ht_le_m10
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_shiftedLog_pos hn1
  have hf''_neg : sqrtDivLogDeriv2 m < 0 := sqrtDivLogDeriv2_shiftedLog_neg hn1
  have hexp_arg_le :
      (1 - ε) * hrConst * sqrtDivLog m -
          (1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m +
          2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m ≤
        (1 - ε) * hrConst * sqrtDivLog (shiftedLog j) := by
    have hc1 : (1 - ε) * (1 + ε / 4) ≤ 1 - ε / 2 := by nlinarith
    have hc2 : (1 - ε) * (1 + ε / 4) ^ 2 ≤ 2 := by nlinarith
    have hterm1 : (1 - ε) * hrConst * (t * sqrtDivLogDeriv m) ≤
        (1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m := by
      dsimp [t]
      calc
        (1 - ε) * hrConst * ((1 + ε / 4) * Lks * sqrtDivLogDeriv m)
            = ((1 - ε) * (1 + ε / 4)) * (hrConst * Lks * sqrtDivLogDeriv m) := by ring
        _ ≤ (1 - ε / 2) * (hrConst * Lks * sqrtDivLogDeriv m) :=
              mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = (1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m := by ring
    have hterm2 : 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m ≤
        (1 - ε) * hrConst * (t ^ 2 * sqrtDivLogDeriv2 m) := by
      dsimp [t]
      have hnp : hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hf''_neg.le
      calc
        2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m
            ≤ ((1 - ε) * (1 + ε / 4) ^ 2) * (hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m) := by
              simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hc2 hnp
        _ = (1 - ε) * hrConst * (((1 + ε / 4) * Lks) ^ 2 * sqrtDivLogDeriv2 m) := by ring
    have hmul_f := mul_le_mul_of_nonneg_left (hf_taylor.trans hf_mono)
      (mul_nonneg h1mε_pos.le hc_pos.le)
    linarith
  have hrpow_eq :
      Real.exp (-((1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m)) =
        (firstPrimesProd k : ℝ) ^
          (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (firstPrimesProd_pos k))]
    dsimp [Lks]; rw [Nat.cast_pow, Real.log_pow]; congr 1; ring
  have h1 :
      (firstPrimesProd k : ℝ) ^
          (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) *
        (1 + 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m) ≤
      Real.exp (-((1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m)) *
        Real.exp (2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m) := by
    rw [← hrpow_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith [Real.add_one_le_exp (2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m)]
  have hexp_prod :
      (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog m) *
          ((firstPrimesProd k : ℝ) ^
              (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) *
            (1 + 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m)) ≤
        (primeExpAntitoneCount j : ℝ) := by
    calc
      (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog m) *
          ((firstPrimesProd k : ℝ) ^
              (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) *
            (1 + 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m))
          ≤ (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog m -
              (1 - ε / 2) * hrConst * Lks * sqrtDivLogDeriv m +
              2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m) := by
            refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
            rw [mul_assoc (1 / K), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog (shiftedLog j)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg_le) (by positivity)
      _ ≤ (primeExpAntitoneCount j : ℝ) := hind_j
  calc
    (1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog m) *
        (Real.log (firstPrimesProd k : ℝ) *
          (firstPrimesProd k : ℝ) ^
            (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) *
          (1 + 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m))
        = Real.log (firstPrimesProd k : ℝ) *
            ((1 / K) * Real.exp ((1 - ε) * hrConst * sqrtDivLog m) *
              ((firstPrimesProd k : ℝ) ^
                  (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m)) *
                (1 + 2 * hrConst * Lks ^ 2 * sqrtDivLogDeriv2 m))) := by ring
    _ ≤ Real.log (firstPrimesProd k : ℝ) * (primeExpAntitoneCount j : ℝ) :=
          mul_le_mul_of_nonneg_left hexp_prod
            (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k)))


/-! ### 3. Public lower bound theorems for $\log W(n)$, $Q(n)$, and $\log Q(n)$ -/

/-- Inductive lower bound on $\log W(n)$ for sufficiently large $n$: assuming the lower bound
$Q(j) \ge \frac{1}{K} \exp((1 - \varepsilon) \frac{2\pi}{\sqrt{3}} f(\log(C j)))$ holds for all
$1 \le j < n$ (with $0 < \varepsilon < 1 / 2$, $K > 0$, and $C = e^{10^3} + 1$), the second-order
Taylor lower bound for $f = \mathrm{sqrtDivLog}$ and $1 + u \le e^u$ yield the truncated double-sum
estimate for $\log W(n)$. -/
theorem eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {K : ℝ}, 0 < K →
      (∀ j : ℕ, 1 ≤ j → j < n →
        (1 / K) * Real.exp ((1 - ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp (10 ^ 3) + 1) * (j : ℝ)))) ≤
            (primeExpAntitoneCount j : ℝ)) →
      (1 / K) * Real.exp ((1 - ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp (10 ^ 3) + 1) * (n : ℝ)))) *
        (∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊,
            Real.log (firstPrimesProd k : ℝ) *
              (firstPrimesProd k : ℝ) ^
                (-((1 - ε / 2) * (2 * Real.pi / Real.sqrt 3) * (s : ℝ) *
                  sqrtDivLogDeriv (Real.log ((Real.exp (10 ^ 3) + 1) * (n : ℝ))))) *
              (1 + 2 * (2 * Real.pi / Real.sqrt 3) *
                Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                sqrtDivLogDeriv2 (Real.log ((Real.exp (10 ^ 3) + 1) * (n : ℝ))))) ≤
        Real.log (primeExpAntitoneProd n : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_cutoff_primorial_bounds hε0 hε1] with n hn3 ⟨hs'_le_n, hk'_le_n, hcut⟩
  intro K hK hind
  set s' := ⌊Real.log (Real.log (n : ℝ))⌋₊
  set k' := ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have htrunc :
      (∑ s ∈ Finset.Icc 1 s', ∑ k ∈ Finset.Icc 1 k',
        Real.log (firstPrimesProd k : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ)) ≤
        Real.log (primeExpAntitoneProd n : ℝ) := by
    rw [log_primeExpAntitoneProd_eq_sum_Icc, Finset.sum_comm (s := Finset.Icc 1 n)]
    refine le_trans (Finset.sum_le_sum fun s _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk'_le_n) fun k _ _ ↦
        mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k)))
          (Nat.cast_nonneg _)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hs'_le_n) fun _ _ _ ↦
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k)))
          (Nat.cast_nonneg _)
  refine le_trans ?_ htrunc
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hx_gt2, htwo_div, ht_le_m10⟩ := hcut s hs k hk
  exact term_lower_bound_of_ind hε0 hε1 hK (by omega) (Finset.mem_Icc.mp hs).1
    (Finset.mem_Icc.mp hk).1 hx_gt2 htwo_div ht_le_m10 hind


/-- Global lower bound for $Q(n)$ (`primeExpAntitoneCount`): for every
$0 < \varepsilon < 1 / 2$ there exists $K > 0$ such that for all $n \ge 1$,
$$Q(n) \ge \frac{1}{K} \exp\!\left((1 - \varepsilon)\frac{2\pi}{\sqrt{3}}
  \sqrt{\frac{\log((e^{10^3} + 1) n)}{\log\log((e^{10^3} + 1) n)}}\right).$$ -/
theorem exists_primeExpAntitoneCount_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / K) * Real.exp ((1 - ε) * (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log ((Real.exp (10 ^ 3) + 1) * n) /
          Real.log (Real.log ((Real.exp (10 ^ 3) + 1) * n)))) ≤
        (primeExpAntitoneCount n : ℝ) := by
  have hev := (Filter.eventually_ge_atTop 2).and
    ((eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound hε0 hε1).and
      (eventually_lower_bound_double_sum_ge_log hε0 hε1))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  let E : ℕ → ℝ := fun n ↦ Real.exp ((1 - ε) * hrConst * sqrtDivLog (shiftedLog n))
  let K : ℝ := E n₀
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨K, hK_pos, ?_⟩
  have hmain : ∀ n : ℕ, 1 ≤ n → (1 / K) * E n ≤ (primeExpAntitoneCount n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      rcases le_or_gt n n₀ with hle | hgt
      · have he_le_m : Real.exp 1 ≤ shiftedLog n :=
          Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 10 ^ 3).trans
            (thousand_lt_shiftedLog hn1).le)
        have hpos_Cn : 0 < lowerShift * (n : ℝ) := mul_pos lowerShift_pos (Nat.cast_pos.mpr hn1)
        have hm_mono : shiftedLog n ≤ shiftedLog n₀ :=
          Real.log_le_log hpos_Cn
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) lowerShift_pos.le)
        have hf_mono := sqrtDivLog_strictMonoOn.monotoneOn he_le_m
          (he_le_m.trans hm_mono) hm_mono
        have hEn_le : E n ≤ K :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf_mono
            (mul_nonneg (by linarith) hrConst_pos.le))
        calc
          (1 / K) * E n ≤ (1 / K) * K := mul_le_mul_of_nonneg_left hEn_le (by positivity)
          _ = 1 := one_div_mul_cancel hK_pos.ne'
          _ ≤ (primeExpAntitoneCount n : ℝ) := Nat.one_le_cast.mpr (primeExpAntitoneCount_pos hn1)
      · obtain ⟨_, hprod_lb, hsum_lb⟩ := hn₀ n hgt.le
        have hlogW_ge := hprod_lb hK_pos fun j hj1 hjn ↦ ih j hjn hj1
        have hlogn_pos : 0 < Real.log (n : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hmul_le :
            Real.log (n : ℝ) * ((1 / K) * E n) ≤
              Real.log (n : ℝ) * (primeExpAntitoneCount n : ℝ) :=
          (mul_comm (Real.log (n : ℝ)) ((1 / K) * E n)).trans_le
            ((mul_le_mul_of_nonneg_left hsum_lb (by positivity)).trans
              (hlogW_ge.trans (log_primeExpAntitoneProd_le hn1)))
        exact le_of_mul_le_mul_left hmul_le hlogn_pos
  intro n hn1
  simpa only [E, hrConst, shiftedLog, lowerShift, ← sqrtDivLog_def] using hmain n hn1

/-- Eventual logarithmic lower bound for $Q(n)$ (`primeExpAntitoneCount`): for every
$\varepsilon > 0$, eventually as $n \to \infty$,
$$(1 - \varepsilon)\frac{2\pi}{\sqrt{3}}\sqrt{\frac{\log n}{\log\log n}}
  \le \log Q(n).$$ -/
theorem eventually_log_primeExpAntitoneCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * (2 * Real.pi / Real.sqrt 3) *
        Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          Real.log (primeExpAntitoneCount n : ℝ) := by
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K, hK_pos, hQ_lb⟩ := exists_primeExpAntitoneCount_lower_bound hε'0 hε'1
  have hc_pos : 0 < hrConst := hrConst_pos
  filter_upwards [Filter.eventually_ge_atTop 3, eventually_ge_log_log 4,
    eventually_ge_log_log ((4 * max (Real.log K) 0 / (ε * hrConst)) ^ 2)]
    with n hn3 hL4 hLB_K
  obtain ⟨h1_lt_u, hL_pos, hexpL⟩ := log_pos_and_exp_log_log hn3
  set u := Real.log (n : ℝ)
  set L := Real.log u
  have hQ_n := hQ_lb n (by omega)
  rw [← sqrtDivLog_def] at hQ_n
  have hlog_Q :
      -Real.log K + (1 - ε') * hrConst * sqrtDivLog (shiftedLog n) ≤
        Real.log (primeExpAntitoneCount n : ℝ) := by
    have hlog_mono := Real.log_le_log (by positivity) hQ_n
    rwa [Real.log_mul (one_div_ne_zero hK_pos.ne') (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_exp] at hlog_mono
  have he_le_u : Real.exp 1 ≤ u := by rw [← hexpL]; exact Real.exp_le_exp.mpr (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_le_m : u ≤ shiftedLog n := Real.log_le_log hn_pos (by nlinarith [one_lt_lowerShift])
  have hf_mono : sqrtDivLog u ≤ sqrtDivLog (shiftedLog n) :=
    sqrtDivLog_strictMonoOn.monotoneOn he_le_u (he_le_u.trans hu_le_m) hu_le_m
  have hfu_ge : Real.sqrt L / 2 ≤ sqrtDivLog u := by
    rw [sqrtDivLog_def]
    have hquot : L / 4 ≤ u / L := by
      rw [← hexpL, show Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) by
        rw [← Real.exp_add]; congr 1; ring]
      rw [div_le_div_iff₀ (by norm_num) hL_pos]
      nlinarith [Real.add_one_le_exp (L / 2)]
    calc
      Real.sqrt L / 2 = Real.sqrt (L / 4) := by rw [Real.sqrt_div hL_pos.le, sqrt_four_eq_two]
      _ ≤ Real.sqrt (u / L) := Real.sqrt_le_sqrt hquot
  have hlogK_le : Real.log K ≤ (ε - ε') * hrConst * sqrtDivLog u := by
    have hε_diff : ε / 2 ≤ ε - ε' := by have : ε' ≤ ε / 2 := min_le_left _ _; linarith
    have hsL_ge : 4 * max (Real.log K) 0 / (ε * hrConst) ≤ Real.sqrt L :=
      (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt hLB_K)
    have hmax_le : max (Real.log K) 0 ≤ (ε / 2) * hrConst * (Real.sqrt L / 2) := by
      have hmul := (div_le_iff₀ (mul_pos hε hc_pos)).mp hsL_ge
      linarith
    exact (le_max_left _ _).trans (hmax_le.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hε_diff hc_pos.le) hfu_ge
        (by positivity) (mul_nonneg (by linarith) hc_pos.le)))
  rw [← sqrtDivLog_def]
  change (1 - ε) * hrConst * sqrtDivLog u ≤ Real.log (primeExpAntitoneCount n : ℝ)
  have h1mε'_nn : 0 ≤ (1 - ε') * hrConst := mul_nonneg (by linarith) hc_pos.le
  have hmul_mono := mul_le_mul_of_nonneg_left hf_mono h1mε'_nn
  have hid : (1 - ε') * hrConst * sqrtDivLog u - (1 - ε) * hrConst * sqrtDivLog u =
      (ε - ε') * hrConst * sqrtDivLog u := by ring
  linarith


end Papers.arxiv_2207_09410
