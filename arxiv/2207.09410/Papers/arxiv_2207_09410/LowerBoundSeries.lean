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
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2207_09410.TechnicalSum

/-!
# Truncated Double-Series Lower Bound Estimates (`arXiv:2207.09410`, Section 4)

Asymptotic estimates for the $S_1 - S_2 + S_3$ decomposition of the truncated double sum in the
inductive lower bound for $\log Q(n)$ (Section 4 `\label{sec:lower}` of Asaf Cohen Antonir and
Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `eventually_lower_bound_double_sum_ge_log`: eventual lower bound $\ge \log n$ for the truncated
  double sum in `\eqref{eq:less_than_n_primes_2}` via $S_1 \ge (1 + \varepsilon / 2)\log n$,
  $S_2 \le \frac{1}{4}\varepsilon \log n$, and $S_3 \ge -\frac{1}{4}\varepsilon \log n$.

## Source correspondence

* Section 4 `\label{sec:lower}`, bounding $S_1$, $S_2$, and $S_3$ (lines 392–425):
  `eventually_lower_bound_double_sum_ge_log`.

## Formalization Notes

In Section 4 (`main.tex`, line 417), the intermediate tail justification for $S_2$ writes
$\sum_{k=M}^{\infty} k x^k \le x^M / (1 - x)^2$ for $M > 0$ and $0 < x < 1$, omitting a factor of
$M$ in the numerator (see `not_tsum_Ici_mul_pow_le_without_factor` in
`Papers.arxiv_2207_09410.ElementaryInequalities`). Using the sharp bound
$\sum_{k=M}^{\infty} k x^k \le M x^M / (1 - x)^2$ (`tsum_Ici_mul_pow_le_mul`) at
$M = \lfloor (\log n)^{3/4} \rfloor + 1$, the polynomial factor $M = O((\log n)^{3/4})$ is absorbed
by $\exp(-\alpha f'(m) (\log n)^{3/4})$, so $S_2 \le \frac{1}{4}\varepsilon \log n$ holds
unchanged for sufficiently large $n$.
-/

public section

namespace Papers.arxiv_2207_09410

open Nat

/-! ### 1. Constants, shifted logarithms, and elementary growth estimates -/

private noncomputable def hrConst : ℝ := 2 * Real.pi / Real.sqrt 3

private noncomputable def lowerShift : ℝ := Real.exp (10 ^ 3) + 1

private noncomputable def shiftedLog (n : ℕ) : ℝ := Real.log (lowerShift * (n : ℝ))

private noncomputable def ceilMulLog (k : ℕ) : ℕ := ⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊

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

private lemma hrConst_sq : hrConst ^ 2 = 4 * Real.pi ^ 2 / 3 := by
  dsimp [hrConst]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma one_lt_one_sub_half_mul_hrConst {ε : ℝ} (hε1 : ε < 1 / 2) :
    1 < (1 - ε / 2) * hrConst := by
  have : 3 / 4 < 1 - ε / 2 := by linarith
  nlinarith [two_lt_hrConst]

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

private lemma six_lt_log_shiftedLog {n : ℕ} (hn : 1 ≤ n) :
    6 < Real.log (shiftedLog n) := by
  have he6 : Real.exp 6 < (10 : ℝ) ^ 3 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    calc
      Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 6 := Real.exp_nat_mul 1 6
      _ < 3 ^ 6 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < (10 : ℝ) ^ 3 := by norm_num
  simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 6) (he6.trans (thousand_lt_shiftedLog hn))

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

private lemma sqrtDivLogDeriv_shiftedLog_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) ≤
        sqrtDivLogDeriv (shiftedLog n) ∧
      sqrtDivLogDeriv (shiftedLog n) ≤
        1 / (2 * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) := by
  set m := shiftedLog n
  have hm_pos : 0 < m := by linarith [thousand_lt_shiftedLog hn]
  have hLm : 6 < Real.log m := six_lt_log_shiftedLog hn
  have hLm_pos : 0 < Real.log m := by linarith
  have hnum_lb : 1 / 2 ≤ 1 - 1 / Real.log m := by
    linarith [one_div_le_one_div_of_le zero_lt_two (by linarith : (2 : ℝ) ≤ Real.log m)]
  have hnum_ub : 1 - 1 / Real.log m ≤ 1 := by
    have : 0 ≤ 1 / Real.log m := by positivity
    linarith
  rw [sqrtDivLogDeriv_def]
  refine ⟨?_, div_le_div_of_nonneg_right hnum_ub (by positivity)⟩
  calc
    1 / (4 * Real.sqrt (m * Real.log m)) = (1 / 2) / (2 * Real.sqrt (m * Real.log m)) := by ring
    _ ≤ (1 - 1 / Real.log m) / (2 * Real.sqrt (m * Real.log m)) :=
      div_le_div_of_nonneg_right hnum_lb (by positivity)

private lemma neg_sqrtDivLogDeriv2_shiftedLog_le {n : ℕ} (hn : 1 ≤ n) :
    -sqrtDivLogDeriv2 (shiftedLog n) ≤
      1 / (4 * shiftedLog n * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) := by
  set m := shiftedLog n
  have hm_pos : 0 < m := by linarith [thousand_lt_shiftedLog hn]
  have hLm_pos : 0 < Real.log m := by linarith [six_lt_log_shiftedLog hn]
  rw [sqrtDivLogDeriv2_def, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ 3 / Real.log m ^ 2 := by positivity
  linarith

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

private lemma asymptotic_log_context {n : ℕ} (hn3 : 3 ≤ n)
    (hLB₀ : Real.log (Real.log lowerShift + 1) ≤ Real.log (Real.log (n : ℝ))) :
    0 < Real.log (n : ℝ) ∧ 1 < Real.log (n : ℝ) ∧
      0 < Real.log (Real.log (n : ℝ)) ∧
      Real.exp (Real.log (Real.log (n : ℝ))) = Real.log (n : ℝ) ∧
      0 < shiftedLog n ∧ 0 < Real.log (shiftedLog n) ∧
      Real.log (n : ℝ) < shiftedLog n ∧ shiftedLog n ≤ 2 * Real.log (n : ℝ) ∧
      Real.log (Real.log (n : ℝ)) < Real.log (shiftedLog n) ∧
      Real.log (shiftedLog n) ≤ Real.log (Real.log (n : ℝ)) + 1 ∧
      0 < sqrtDivLogDeriv (shiftedLog n) ∧
      1 / (4 * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) ≤
        sqrtDivLogDeriv (shiftedLog n) ∧
      sqrtDivLogDeriv (shiftedLog n) ≤
        1 / (2 * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨h1_lt_u, hL_pos, hexpL⟩ := log_pos_and_exp_log_log hn3
  have hu_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans h1_lt_u
  have hm_eq : shiftedLog n = Real.log lowerShift + Real.log (n : ℝ) :=
    Real.log_mul lowerShift_pos.ne' hn_pos.ne'
  have hlogC_pos : 0 < Real.log lowerShift := Real.log_pos one_lt_lowerShift
  have hu_ge : Real.log lowerShift + 1 ≤ Real.log (n : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hLB₀
    rwa [Real.exp_log (by positivity), hexpL] at hexp
  have hm_gt_u : Real.log (n : ℝ) < shiftedLog n := by linarith
  have hm_le_2u : shiftedLog n ≤ 2 * Real.log (n : ℝ) := by linarith
  have hLm_gt_L : Real.log (Real.log (n : ℝ)) < Real.log (shiftedLog n) :=
    Real.log_lt_log hu_pos hm_gt_u
  have hLm_le : Real.log (shiftedLog n) ≤ Real.log (Real.log (n : ℝ)) + 1 :=
    (Real.log_le_log (hu_pos.trans hm_gt_u) hm_le_2u).trans
      ((Real.log_mul two_ne_zero hu_pos.ne').trans_le (by linarith [log_two_bounds.2]))
  obtain ⟨hf'_lb, hf'_ub⟩ := sqrtDivLogDeriv_shiftedLog_bounds hn1
  exact ⟨hu_pos, h1_lt_u, hL_pos, hexpL, hu_pos.trans hm_gt_u, hL_pos.trans hLm_gt_L,
    hm_gt_u, hm_le_2u, hLm_gt_L, hLm_le, sqrtDivLogDeriv_shiftedLog_pos hn1, hf'_lb, hf'_ub⟩

private lemma log_log_mul_sqrtDivLogDeriv_le {n : ℕ} (hn3 : 3 ≤ n)
    (hL10 : 10 ≤ Real.log (Real.log (n : ℝ)))
    (hLB₀ : Real.log (Real.log lowerShift + 1) ≤ Real.log (Real.log (n : ℝ))) :
    Real.log (Real.log (n : ℝ)) * sqrtDivLogDeriv (shiftedLog n) ≤
      2 / Real.exp (Real.log (Real.log (n : ℝ)) / 4) ∧
      sqrtDivLogDeriv (shiftedLog n) ≤ 1 / (2 * Real.sqrt (Real.log (n : ℝ))) := by
  obtain ⟨hu_pos, _, _, hexpL, _, _, hm_gt_u, _, hLm_gt_L, _, hf'_pos, _, hf'_ub⟩ :=
    asymptotic_log_context hn3 hLB₀
  have hf'_le_u : sqrtDivLogDeriv (shiftedLog n) ≤ 1 / (2 * Real.sqrt (Real.log (n : ℝ))) :=
    hf'_ub.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two))
  refine ⟨?_, hf'_le_u⟩
  set L := Real.log (Real.log (n : ℝ))
  have hsqrt_u : Real.sqrt (Real.log (n : ℝ)) = Real.exp (L / 4) * Real.exp (L / 4) := by
    rw [← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hL_exp : L ≤ 4 * Real.exp (L / 4) := by linarith [Real.add_one_le_exp (L / 4)]
  calc
    L * sqrtDivLogDeriv (shiftedLog n)
        ≤ (4 * Real.exp (L / 4)) * (1 / (2 * Real.sqrt (Real.log (n : ℝ)))) :=
          mul_le_mul hL_exp hf'_le_u hf'_pos.le (by positivity)
    _ = 2 / Real.exp (L / 4) := by
          rw [hsqrt_u]; have : Real.exp (L / 4) ≠ 0 := (Real.exp_pos _).ne'; field_simp; ring


/-! ### 3. Bounding $S_1$, $S_2$, and $S_3$ -/

private lemma tsum_ceilMulLog_tail_le {M : ℕ} (hM : 1 ≤ M) {h : ℕ → ℝ}
    (hh_nn : ∀ m : ℕ, 0 ≤ h m) (hh_sum : Summable (fun m : ℕ ↦ h (m + M))) :
    Summable (fun i : ℕ ↦ h (ceilMulLog (i + M))) ∧
      (∑' i : ℕ, h (ceilMulLog (i + M))) ≤ ∑' m : ℕ, h (m + M) := by
  classical
  let ι : ℕ → ℕ := fun i ↦ ceilMulLog (i + M) - M
  have hι_add : ∀ i : ℕ, ι i + M = ceilMulLog (i + M) := fun i ↦ by
    have := self_le_ceil_mul_log_add_one (k := i + M) (by omega)
    dsimp [ι, ceilMulLog] at *; omega
  have hι_inj : Function.Injective ι := fun i₁ i₂ heq ↦ by
    have hceq : ceilMulLog (i₁ + M) = ceilMulLog (i₂ + M) := by
      have := hι_add i₁; have := hι_add i₂; omega
    have := ceil_mul_log_add_one_strictMonoOn.injOn
      (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hceq
    omega
  refine ⟨(hh_sum.comp_injective hι_inj).congr fun i ↦ by dsimp [Function.comp_def]; rw [hι_add],
    Real.tsum_le_of_sum_range_le (fun _ ↦ hh_nn _) fun N ↦ ?_⟩
  calc
    (∑ i ∈ Finset.range N, h (ceilMulLog (i + M)))
        = ∑ i ∈ Finset.range N, h (ι i + M) := Finset.sum_congr rfl fun i _ ↦ by rw [hι_add]
    _ = ∑ m ∈ (Finset.range N).image ι, h (m + M) :=
          (Finset.sum_image (f := fun m ↦ h (m + M)) fun _ _ _ _ heq ↦ hι_inj heq).symm
    _ ≤ ∑' m : ℕ, h (m + M) := hh_sum.sum_le_tsum _ fun m _ ↦ hh_nn (m + M)

private lemma sum_Icc_ceilMulLog_le_tsum (k' : ℕ) {h : ℕ → ℝ}
    (hh_nn : ∀ m : ℕ, 0 ≤ h m) (hh_sum : Summable h) :
    (∑ k ∈ Finset.Icc 1 k', h (ceilMulLog k)) ≤ ∑' m : ℕ, h m := by
  classical
  have hinj : Set.InjOn ceilMulLog (Finset.Icc 1 k' : Set ℕ) :=
    ceil_mul_log_add_one_strictMonoOn.injOn.mono fun k hk ↦
      Set.mem_Ici.mpr (Finset.mem_Icc.mp hk).1
  calc
    (∑ k ∈ Finset.Icc 1 k', h (ceilMulLog k))
        = ∑ m ∈ (Finset.Icc 1 k').image ceilMulLog, h m :=
          (Finset.sum_image fun _ hk₁ _ hk₂ heq ↦ hinj hk₁ hk₂ heq).symm
    _ ≤ ∑' m : ℕ, h m := hh_sum.sum_le_tsum _ fun m _ ↦ hh_nn m

private lemma primorialLogSeries_eq_sum_Icc_add_tail {δ : ℝ} (hδ : 0 < δ) (k' : ℕ) :
    primorialLogSeries δ =
      (∑ k ∈ Finset.Icc 1 k',
          Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δ)) +
        ∑' i : ℕ,
          Real.log (firstPrimesProd (i + (k' + 1)) : ℝ) *
            (firstPrimesProd (i + (k' + 1)) : ℝ) ^ (-δ) := by
  rw [primorialLogSeries_def,
    ← (summable_primorialLogSeries hδ).sum_add_tsum_nat_add k']
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m hm; rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma firstPrimesProd_rpow_le_exp_ceilMulLog {ε α : ℝ} (hε1 : ε < 1 / 2)
    (hceil_lb : ∀ k : ℕ, 1 ≤ k → α * (ceilMulLog k : ℝ) ≤ Real.log (firstPrimesProd k : ℝ))
    {n s k : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hk : 1 ≤ k) :
    (firstPrimesProd k : ℝ) ^
        (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n))) ≤
      Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) ^ ceilMulLog k := by
  set m := shiftedLog n
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_shiftedLog_pos hn
  have h1c : 1 < (1 - ε / 2) * hrConst := one_lt_one_sub_half_mul_hrConst hε1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let δs : ℝ := (1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m
  have hsf' : (s : ℝ) * sqrtDivLogDeriv m ≤ δs := by
    dsimp [δs]
    simpa only [mul_assoc] using le_mul_of_one_le_left (mul_nonneg hs_pos.le hf'_pos.le) h1c.le
  have h1 : α * (s : ℝ) * sqrtDivLogDeriv m * (ceilMulLog k : ℝ) ≤
      δs * Real.log (firstPrimesProd k : ℝ) := by
    calc
      α * (s : ℝ) * sqrtDivLogDeriv m * (ceilMulLog k : ℝ)
          ≤ ((s : ℝ) * sqrtDivLogDeriv m) * Real.log (firstPrimesProd k : ℝ) := by
            simpa only [mul_assoc, mul_left_comm] using
              mul_le_mul_of_nonneg_left (hceil_lb k hk) (by positivity :
                0 ≤ (s : ℝ) * sqrtDivLogDeriv m)
      _ ≤ δs * Real.log (firstPrimesProd k : ℝ) :=
            mul_le_mul_of_nonneg_right hsf'
              (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k)))
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (firstPrimesProd_pos k)), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by dsimp [δs] at h1; linarith)

private lemma double_sum_ge_sub_add {ε α β : ℝ} (hε1 : ε < 1 / 2)
    (hα_pos : 0 < α) (hαβ : α ≤ β)
    (hceil_bds : ∀ k : ℕ, 1 ≤ k →
      α * (ceilMulLog k : ℝ) ≤ Real.log (firstPrimesProd k : ℝ) ∧
        Real.log (firstPrimesProd k : ℝ) ≤ β * (ceilMulLog k : ℝ))
    {n s' k' : ℕ} (hn : 1 ≤ n) :
    (∑ s ∈ Finset.Icc 1 s',
        primorialLogSeries
          ((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n))) -
      (∑ s ∈ Finset.Icc 1 s',
        ∑' i : ℕ, β * ((i + (k' + 1) : ℕ) : ℝ) *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) ^ (i + (k' + 1))) +
      (∑ s ∈ Finset.Icc 1 s',
        ∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
          sqrtDivLogDeriv2 (shiftedLog n) *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) ^ j) ≤
      ∑ s ∈ Finset.Icc 1 s', ∑ k ∈ Finset.Icc 1 k',
        Real.log (firstPrimesProd k : ℝ) *
          (firstPrimesProd k : ℝ) ^
            (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n))) *
          (1 + 2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
            sqrtDivLogDeriv2 (shiftedLog n)) := by
  set m := shiftedLog n
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_shiftedLog_pos hn
  have hf''_pos : 0 < -sqrtDivLogDeriv2 m := neg_pos.mpr (sqrtDivLogDeriv2_shiftedLog_neg hn)
  have h1c : 1 < (1 - ε / 2) * hrConst := one_lt_one_sub_half_mul_hrConst hε1
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hc_pos : 0 < hrConst := hrConst_pos
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let δs : ℝ := (1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m
  let xs : ℝ := Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m)
  have hδs_pos : 0 < δs := by
    dsimp [δs]; have : 0 < (1 - ε / 2) * hrConst := zero_lt_one.trans h1c; positivity
  have hxs_pos : 0 < xs := Real.exp_pos _
  have hxs_lt1 : xs < 1 := by
    dsimp [xs]; rw [Real.exp_lt_one_iff, neg_mul, neg_mul, neg_neg_iff_pos]; positivity
  have hrpow_le_xs : ∀ k : ℕ, 1 ≤ k →
      (firstPrimesProd k : ℝ) ^ (-δs) ≤ xs ^ ceilMulLog k :=
    fun k hk ↦ firstPrimesProd_rpow_le_exp_ceilMulLog hε1 (fun j hj ↦ (hceil_bds j hj).1) hn hs1 hk
  have hsplit_rhs :
      (∑ k ∈ Finset.Icc 1 k',
        Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs) *
          (1 + 2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
            sqrtDivLogDeriv2 m)) =
        (∑ k ∈ Finset.Icc 1 k',
            Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs)) +
          ∑ k ∈ Finset.Icc 1 k',
            Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs) *
              (2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                sqrtDivLogDeriv2 m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit_rhs]
  refine add_le_add ?_ ?_
  · rw [primorialLogSeries_eq_sum_Icc_add_tail hδs_pos k']
    have hsum_left :
        Summable (fun i : ℕ ↦ Real.log (firstPrimesProd (i + (k' + 1)) : ℝ) *
          (firstPrimesProd (i + (k' + 1)) : ℝ) ^ (-δs)) :=
      (_root_.summable_nat_add_iff k').mpr (summable_primorialLogSeries hδs_pos)
    have hbase : Summable (fun j : ℕ ↦ β * ((j + (k' + 1) : ℕ) : ℝ) * xs ^ (j + (k' + 1))) :=
      ((summable_Ici_mul_pow (k' + 1) hxs_pos.le hxs_lt1).mul_left β).congr
        fun _ ↦ (mul_assoc _ _ _).symm
    obtain ⟨hsum_right, htail2⟩ := tsum_ceilMulLog_tail_le (hM := (by omega : 1 ≤ k' + 1))
      (h := fun j : ℕ ↦ β * (j : ℝ) * xs ^ j) (fun _ ↦ by positivity) hbase
    have htail1 := hsum_left.tsum_le_tsum (fun i ↦ mul_le_mul (hceil_bds _ (by omega)).2
      (hrpow_le_xs _ (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) hsum_right
    linarith [htail1.trans htail2]
  · have hcube_sum : Summable (fun j : ℕ ↦ (j : ℝ) ^ 3 * xs ^ j) :=
      summable_nat_cube_mul_pow hxs_pos.le hxs_lt1
    have htsum_pull :
        (∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
            sqrtDivLogDeriv2 m * xs ^ j) =
          -(2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
              ∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j) := by
      rw [← tsum_mul_left, ← tsum_neg]; exact tsum_congr fun _ ↦ by ring
    rw [htsum_pull]
    have hfin_neg :
        (∑ k ∈ Finset.Icc 1 k',
          -(Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs) *
              (2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                sqrtDivLogDeriv2 m))) ≤
          2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
            ∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j := by
      calc
        (∑ k ∈ Finset.Icc 1 k',
            -(Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs) *
                (2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                  sqrtDivLogDeriv2 m)))
            ≤ ∑ k ∈ Finset.Icc 1 k',
                2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
                  ((ceilMulLog k : ℝ) ^ 3 * xs ^ ceilMulLog k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hcube := pow_le_pow_left₀
                (Real.log_nonneg (Nat.one_le_cast.mpr (firstPrimesProd_pos k)))
                (hceil_bds k hk1).2 3
              have hprod := mul_le_mul hcube (hrpow_le_xs k hk1)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
              have hid :
                  -(Real.log (firstPrimesProd k : ℝ) * (firstPrimesProd k : ℝ) ^ (-δs) *
                      (2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                        sqrtDivLogDeriv2 m)) =
                    2 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
                      (Real.log (firstPrimesProd k : ℝ) ^ 3 *
                        (firstPrimesProd k : ℝ) ^ (-δs)) := by
                rw [Nat.cast_pow, Real.log_pow]; ring
              rw [hid]
              exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
        _ ≤ 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
              ∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (sum_Icc_ceilMulLog_le_tsum k' (fun _ ↦ by positivity) hcube_sum) (by positivity)
    rw [Finset.sum_neg_distrib] at hfin_neg; linarith

private lemma log_four_mul_sqrt_shiftedLog_le {n : ℕ} {ρ η : ℝ} (hn3 : 3 ≤ n)
    (hL10 : 10 ≤ Real.log (Real.log (n : ℝ)))
    (hLB₀ : Real.log (Real.log lowerShift + 1) ≤ Real.log (Real.log (n : ℝ)))
    (hη_pos : 0 < η) (hη_def : η = 1 / (2 * ρ) - 1 / 2)
    (hLB₂ : (5 / η) ^ 2 ≤ Real.log (Real.log (n : ℝ))) :
    Real.log (4 * Real.sqrt (shiftedLog n * Real.log (shiftedLog n))) ≤
      Real.log (Real.log (n : ℝ)) / (2 * ρ) := by
  obtain ⟨_, _, hL_pos, _, hm_pos, hLm_pos, _, _, _, hLm_le, _, _, _⟩ :=
    asymptotic_log_context hn3 hLB₀
  set L := Real.log (Real.log (n : ℝ))
  set m := shiftedLog n
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [log_two_bounds.2]
  have hlog_LLm : Real.log (Real.log m) ≤ 3 * Real.sqrt L := by
    have hy : Real.log (Real.log m) = 2 * Real.log (Real.sqrt (Real.log m)) := by
      rw [Real.log_sqrt hLm_pos.le]; ring
    have hly : Real.log (Real.sqrt (Real.log m)) ≤ Real.sqrt (Real.log m) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLm_pos)).trans (by linarith)
    have hsLm : Real.sqrt (Real.log m) ≤ (3 / 2) * Real.sqrt L := by
      calc
        Real.sqrt (Real.log m) ≤ Real.sqrt ((9 / 4 : ℝ) * L) := Real.sqrt_le_sqrt (by linarith)
        _ = (3 / 2) * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    linarith
  have hdecomp : Real.log (4 * Real.sqrt (m * Real.log m)) =
      Real.log 4 + (Real.log m + Real.log (Real.log m)) / 2 := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (mul_pos hm_pos hLm_pos)).ne',
      Real.log_sqrt (mul_pos hm_pos hLm_pos).le, Real.log_mul hm_pos.ne' hLm_pos.ne']
  have hsL_gt3 : 3 < Real.sqrt L := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have h5sL : 5 * Real.sqrt L ≤ η * L := by
    have hsB₂ : 5 / η ≤ Real.sqrt L :=
      (Real.sqrt_sq (by positivity : 0 ≤ 5 / η)).symm.le.trans (Real.sqrt_le_sqrt hLB₂)
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη_pos).mp hsB₂) (Real.sqrt_nonneg L)
    calc
      5 * Real.sqrt L = Real.sqrt L * 5 := by ring
      _ ≤ Real.sqrt L * (Real.sqrt L * η) := hmul
      _ = η * L := by rw [← mul_assoc, ← sq, Real.sq_sqrt hL_pos.le, mul_comm]
  have hη_id : (1 / 2 + η) * L = L / (2 * ρ) := by rw [hη_def]; ring
  linarith

private lemma eventually_s1_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε / 2) * Real.log (n : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
          primorialLogSeries
            ((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) := by
  obtain ⟨δ₀, hδ₀_pos, hPhi_lb⟩ :=
    exists_delta_le_primorialLogSeries (ε := ε / 4) (by positivity)
  have h1e4_pos : 0 < 1 - ε / 4 := by linarith
  have h1e_pos : 0 < 1 - ε / 2 := by linarith
  have hc_pos : 0 < hrConst := hrConst_pos
  set ρ : ℝ := Real.sqrt (1 - ε / 4)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1e4_pos
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hρ_sq : ρ ^ 2 = 1 - ε / 4 := Real.sq_sqrt h1e4_pos.le
  have hzeta_ev : ∀ᶠ N : ℕ in Filter.atTop,
      ρ * (Real.pi ^ 2 / 6) ≤ ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
    have hlt : ρ * (Real.pi ^ 2 / 6) < Real.pi ^ 2 / 6 :=
      mul_lt_of_lt_one_left (by positivity) hρ_lt1
    filter_upwards [(hasSum_zeta_two.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).eventually (Ici_mem_nhds hlt)] with N hN
    change ρ * (Real.pi ^ 2 / 6) ≤ ∑ s ∈ Finset.range (N + 1), (1 : ℝ) / (s : ℝ) ^ 2 at hN
    rwa [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc, Nat.cast_zero, zero_pow two_ne_zero, div_zero,
      zero_add] at hN
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hzeta_ev
  obtain ⟨η, hη_pos, hη_def⟩ : ∃ η : ℝ, 0 < η ∧ η = 1 / (2 * ρ) - 1 / 2 := by
    refine ⟨1 / (2 * ρ) - 1 / 2, ?_, rfl⟩
    rw [sub_pos, div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith
  obtain ⟨δ_cap, hδ_cap_pos, hδ_cap_def⟩ : ∃ δ_cap : ℝ, 0 < δ_cap ∧ δ_cap = min δ₀ 1 :=
    ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop 3, eventually_ge_log_log 10,
    eventually_ge_log_log (N₀ : ℝ),
    eventually_ge_log_log (Real.log (Real.log lowerShift + 1)),
    eventually_ge_log_log (4 * Real.log (2 * (1 - ε / 2) * hrConst / δ_cap + 1)),
    eventually_ge_log_log ((5 / η) ^ 2)]
    with n hn3 hL10 hLN₀ hLB₀ hLB₁ hLB₂
  obtain ⟨hu_pos, _, hL_pos, _, hm_pos, hLm_pos, hm_gt_u, _, hLm_gt_L, _,
    hf'_pos, hf'_lb, hf'_ub⟩ := asymptotic_log_context hn3 hLB₀
  set u := Real.log (n : ℝ)
  set L := Real.log u
  set m := shiftedLog n
  set s' := ⌊L⌋₊
  have h1c : 1 < (1 - ε / 2) * hrConst := one_lt_one_sub_half_mul_hrConst hε1
  have hlog_ub_base := log_four_mul_sqrt_shiftedLog_le hn3 hL10 hLB₀ hη_pos hη_def hLB₂
  have hf'_inv_sq : 4 * u * L ≤ (sqrtDivLogDeriv m)⁻¹ ^ 2 := by
    have hsq_ub : sqrtDivLogDeriv m ^ 2 ≤ 1 / (4 * (m * Real.log m)) := by
      have hsq := pow_le_pow_left₀ hf'_pos.le hf'_ub 2
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_pos hm_pos hLm_pos).le] at hsq; linarith
    have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hf'_pos) hsq_ub
    rw [one_div_one_div] at hinv; rw [inv_pow, ← one_div]; nlinarith
  have hLf'_lt : (1 - ε / 2) * hrConst * L * sqrtDivLogDeriv m < δ_cap := by
    have hLf'_le := (log_log_mul_sqrtDivLogDeriv_le hn3 hL10 hLB₀).1
    have hexp_gt : 2 * (1 - ε / 2) * hrConst / δ_cap < Real.exp (L / 4) := by
      have hexp := Real.exp_le_exp.mpr
        (show Real.log (2 * (1 - ε / 2) * hrConst / δ_cap + 1) ≤ L / 4 by linarith)
      rw [Real.exp_log (by positivity)] at hexp; linarith
    have hdiv_lt : 2 / Real.exp (L / 4) < δ_cap / ((1 - ε / 2) * hrConst) := by
      rw [div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith [(div_lt_iff₀ hδ_cap_pos).mp hexp_gt]
    have hmul := mul_lt_mul_of_pos_left (hLf'_le.trans_lt hdiv_lt)
      (by positivity : 0 < (1 - ε / 2) * hrConst)
    rwa [mul_div_cancel₀ _ (by positivity), ← mul_assoc] at hmul
  have hterm_lb : ∀ s ∈ Finset.Icc 1 s',
      (8 * (1 - ε / 4) * ρ * u / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) *
          ((1 : ℝ) / (s : ℝ) ^ 2) ≤
        primorialLogSeries
          ((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs.1
    have hsL : (s : ℝ) ≤ L := (Nat.cast_le.mpr hs.2).trans (Nat.floor_le hL_pos.le)
    let δs : ℝ := (1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m
    have hδs_pos : 0 < δs := by dsimp [δs]; positivity
    have hδs_lt_cap : δs < δ_cap :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsL (by positivity))
        hf'_pos.le).trans_lt hLf'_lt
    have hδs_lt0 : δs < δ₀ := hδs_lt_cap.trans_le (hδ_cap_def ▸ min_le_left _ _)
    have hδs_lt1 : δs < 1 := hδs_lt_cap.trans_le (hδ_cap_def ▸ min_le_right _ _)
    have hlog_inv_pos : 0 < Real.log (1 / δs) := Real.log_pos (one_lt_one_div hδs_pos hδs_lt1)
    have hinv_δs : 1 / δs ≤ 4 * Real.sqrt (m * Real.log m) := by
      have hf'_le_δs : sqrtDivLogDeriv m ≤ δs := by
        dsimp [δs]
        exact le_mul_of_one_le_left hf'_pos.le (one_le_mul_of_one_le_of_one_le h1c.le hs1)
      exact (one_div_le_one_div_of_le hf'_pos hf'_le_δs).trans
        ((one_div_le_one_div_of_le (by positivity) hf'_lb).trans_eq (one_div_one_div _))
    have hquot_ge : 8 * ρ * u ≤ (sqrtDivLogDeriv m)⁻¹ ^ 2 / Real.log (1 / δs) := by
      calc
        8 * ρ * u = (4 * u * L) / (L / (2 * ρ)) := by
          have : L ≠ 0 := hL_pos.ne'; have : ρ ≠ 0 := hρ_pos.ne'; field_simp; ring
        _ ≤ (sqrtDivLogDeriv m)⁻¹ ^ 2 / Real.log (1 / δs) :=
          div_le_div₀ (by positivity) hf'_inv_sq hlog_inv_pos
            ((Real.log_le_log (by positivity) hinv_δs).trans hlog_ub_base)
    have hphi := hPhi_lb δs hδs_pos hδs_lt0
    have hid : (1 - ε / 4) / (δs ^ 2 * Real.log (1 / δs)) =
        ((1 - ε / 4) / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) *
          ((sqrtDivLogDeriv m)⁻¹ ^ 2 / Real.log (1 / δs)) *
          ((1 : ℝ) / (s : ℝ) ^ 2) := by
      have hδs_sq : δs ^ 2 = ((1 - ε / 2) ^ 2 * hrConst ^ 2) * (s : ℝ) ^ 2 *
          sqrtDivLogDeriv m ^ 2 := by dsimp [δs]; ring
      rw [hδs_sq]
      have : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
      have : hrConst ≠ 0 := hc_pos.ne'
      have : 1 - ε / 2 ≠ 0 := h1e_pos.ne'
      have : (s : ℝ) ≠ 0 := by linarith
      have : Real.log (1 / δs) ≠ 0 := hlog_inv_pos.ne'
      field_simp
    rw [hid] at hphi
    refine le_trans ?_ hphi
    exact (show (8 * (1 - ε / 4) * ρ * u / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) *
        ((1 : ℝ) / (s : ℝ) ^ 2) =
        ((1 - ε / 4) / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) * (8 * ρ * u) *
          ((1 : ℝ) / (s : ℝ) ^ 2) by ring).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquot_ge (by positivity)) (by positivity))
  have hsum_ge :
      (8 * (1 - ε / 4) * ρ * u / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) * (ρ * (Real.pi ^ 2 / 6)) ≤
        ∑ s ∈ Finset.Icc 1 s',
          primorialLogSeries
            ((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv m) :=
    (mul_le_mul_of_nonneg_left (hN₀ s' (Nat.le_floor hLN₀)) (by positivity)).trans
      ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hterm_lb))
  have hconst_simp :
      (8 * (1 - ε / 4) * ρ * u / ((1 - ε / 2) ^ 2 * hrConst ^ 2)) * (ρ * (Real.pi ^ 2 / 6)) =
        ((1 - ε / 4) ^ 2 / (1 - ε / 2) ^ 2) * u := by
    rw [hrConst_sq]
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    have : 1 - ε / 2 ≠ 0 := h1e_pos.ne'
    calc
      (8 * (1 - ε / 4) * ρ * u / ((1 - ε / 2) ^ 2 * (4 * Real.pi ^ 2 / 3))) *
          (ρ * (Real.pi ^ 2 / 6))
          = ((1 - ε / 4) * ρ ^ 2 / (1 - ε / 2) ^ 2) * u := by field_simp; ring
      _ = ((1 - ε / 4) ^ 2 / (1 - ε / 2) ^ 2) * u := by rw [hρ_sq]; ring
  rw [hconst_simp] at hsum_ge
  have h_eps_alg : 1 + ε / 2 ≤ (1 - ε / 4) ^ 2 / (1 - ε / 2) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1e_pos)]
    have hid_eps : (1 - ε / 4) ^ 2 - (1 + ε / 2) * (1 - ε / 2) ^ 2 =
        (ε ^ 2 / 16) * (5 - 2 * ε) := by ring
    have hnn : 0 ≤ (ε ^ 2 / 16) * (5 - 2 * ε) := mul_nonneg (by positivity) (by linarith)
    linarith
  exact (mul_le_mul_of_nonneg_right h_eps_alg hu_pos.le).trans hsum_ge

private lemma s2_stretched_exp_factor_le {α β ε K₂ : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hε0 : 0 < ε) (hK₂_pos : 0 < K₂) (hK₂_def : K₂ = (512 * β / α ^ 2) * 64 * (576 / α) ^ 9)
    {n : ℕ} (hn3 : 3 ≤ n) (hL10 : 10 ≤ Real.log (Real.log (n : ℝ)))
    (hLB₀ : Real.log (Real.log lowerShift + 1) ≤ Real.log (Real.log (n : ℝ)))
    (hLB₂ : 8 * (4 * K₂ / ε) ≤ Real.log (Real.log (n : ℝ)))
    (hf'_ge_uL : 1 / (8 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
      sqrtDivLogDeriv (shiftedLog n)) :
    (512 * β / α ^ 2) *
        (Real.log (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 *
          Real.exp (-(α * sqrtDivLogDeriv (shiftedLog n) *
            Real.log (n : ℝ) ^ (3 / 4 : ℝ)))) ≤
      ε / 4 := by
  obtain ⟨hu_pos, _, hL_pos, hexpL, _, _, _, _, _, _, _, _, _⟩ := asymptotic_log_context hn3 hLB₀
  set u := Real.log (n : ℝ)
  set L := Real.log u
  set m := shiftedLog n
  let W : ℝ := α * sqrtDivLogDeriv m * u ^ (3 / 4 : ℝ)
  let T : ℝ := Real.exp (L / 8)
  have hT_pos : 0 < T := Real.exp_pos _
  have hL_le_8T : L ≤ 8 * T := by dsimp [T]; linarith [Real.add_one_le_exp (L / 8)]
  have hsL_le_8T : Real.sqrt L ≤ 8 * T :=
    ((Real.sqrt_le_sqrt (by nlinarith : L ≤ L ^ 2)).trans_eq (Real.sqrt_sq hL_pos.le)).trans
      hL_le_8T
  have hu14_eq : u ^ (1 / 4 : ℝ) = T ^ 2 := by
    dsimp [T]; rw [← hexpL, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hu34_eq : u ^ (3 / 4 : ℝ) = T ^ 6 := by
    dsimp [T]; rw [← hexpL, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hW_ge : (α / 64) * T ≤ W := by
    have h1 : 1 / (8 * Real.sqrt (u * L)) * u ^ (3 / 4 : ℝ) =
        (1 / 8) * (u ^ (1 / 4 : ℝ) / Real.sqrt L) := by
      rw [Real.sqrt_mul hu_pos.le, Real.sqrt_eq_rpow]
      have hrsub : u ^ (3 / 4 : ℝ) / u ^ (1 / 2 : ℝ) = u ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_sub hu_pos]; norm_num
      exact (show 1 / (8 * (u ^ (1 / 2 : ℝ) * Real.sqrt L)) * u ^ (3 / 4 : ℝ) =
        (1 / 8) * ((u ^ (3 / 4 : ℝ) / u ^ (1 / 2 : ℝ)) / Real.sqrt L) by ring).trans
        (by rw [hrsub])
    have hW_lb : (α / 8) * (u ^ (1 / 4 : ℝ) / Real.sqrt L) ≤ W :=
      (show (α / 8) * (u ^ (1 / 4 : ℝ) / Real.sqrt L) =
        α * (1 / (8 * Real.sqrt (u * L)) * u ^ (3 / 4 : ℝ)) by rw [h1]; ring).trans_le
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hf'_ge_uL (by positivity)) hα_pos.le).trans_eq
          (by dsimp [W]; ring))
    refine le_trans ?_ hW_lb
    rw [hu14_eq]
    have hquot : T / 8 ≤ T ^ 2 / Real.sqrt L := by
      rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr hL_pos)]; nlinarith
    exact (show (α / 64) * T = (α / 8) * (T / 8) by ring).trans_le
      (mul_le_mul_of_nonneg_left hquot (by positivity))
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hexp_W_ub : Real.exp (-W) ≤ (576 / α) ^ 9 / T ^ 9 := by
    have h2 : ((α / 576) * T) ^ 9 ≤ Real.exp W :=
      (pow_le_pow_left₀ (by positivity) (by linarith : (α / 576) * T ≤ W / 9) 9).trans
        (pow_div_le_exp hW_pos.le (k := 9) (by omega))
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos W) (by positivity)]
    have hid : 1 * T ^ 9 = (576 / α) ^ 9 * ((α / 576) * T) ^ 9 := by
      have : α ≠ 0 := hα_pos.ne'; field_simp
    rw [hid]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hL2_T : L ^ 2 ≤ 64 * T ^ 2 :=
    (pow_le_pow_left₀ hL_pos.le hL_le_8T 2).trans_eq (by ring)
  have h1 : u ^ (3 / 4 : ℝ) * L ^ 2 * Real.exp (-W) ≤ 64 * (576 / α) ^ 9 / T := by
    rw [hu34_eq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hL2_T (by positivity)) hexp_W_ub
      (Real.exp_pos _).le (by positivity)).trans_eq ?_
    have : T ≠ 0 := hT_pos.ne'; field_simp
  have hT_ge : 4 * K₂ / ε ≤ T := by dsimp [T]; linarith [Real.add_one_le_exp (L / 8)]
  calc
    (512 * β / α ^ 2) * (u ^ (3 / 4 : ℝ) * L ^ 2 * Real.exp (-W))
        ≤ K₂ / T := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (by rw [hK₂_def]; ring)
    _ ≤ K₂ / (4 * K₂ / ε) := div_le_div_of_nonneg_left hK₂_pos.le (by positivity) hT_ge
    _ = ε / 4 := by have : K₂ ≠ 0 := hK₂_pos.ne'; have : ε ≠ 0 := hε0.ne'; field_simp

private lemma eventually_s2_le {α β ε : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β) (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
        ∑' i : ℕ, β *
          ((i + (⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊ + 1) : ℕ) : ℝ) *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) ^
            (i + (⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊ + 1))) ≤
        (ε / 4) * Real.log (n : ℝ) := by
  obtain ⟨K₂, hK₂_pos, hK₂_def⟩ :
      ∃ K₂ : ℝ, 0 < K₂ ∧ K₂ = (512 * β / α ^ 2) * 64 * (576 / α) ^ 9 :=
    ⟨_, by positivity, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop 3, eventually_ge_log_log 10,
    eventually_ge_log_log (Real.log (Real.log lowerShift + 1)),
    eventually_ge_log_log (2 * α + 2),
    eventually_ge_log_log (8 * (4 * K₂ / ε))]
    with n hn3 hL10 hLB₀ hLB₁ hLB₂
  obtain ⟨hu_pos, h1_lt_u, hL_pos, hexpL, hm_pos, hLm_pos, _, hm_le_2u, _, hLm_le,
    hf'_pos, hf'_lb, _⟩ := asymptotic_log_context hn3 hLB₀
  set u := Real.log (n : ℝ)
  set L := Real.log u
  set m := shiftedLog n
  set s' := ⌊L⌋₊
  set k' := ⌊u ^ (3 / 4 : ℝ)⌋₊
  let M : ℕ := k' + 1
  have hf'_ge_uL : 1 / (8 * Real.sqrt (u * L)) ≤ sqrtDivLogDeriv m := by
    refine le_trans ?_ hf'_lb
    have hs : Real.sqrt (m * Real.log m) ≤ 2 * Real.sqrt (u * L) := by
      calc
        Real.sqrt (m * Real.log m) ≤ Real.sqrt (4 * (u * L)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * Real.sqrt (u * L) := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hf'_inv_sq_ub : (sqrtDivLogDeriv m)⁻¹ ^ 2 ≤ 64 * u * L := by
    have hinv : (sqrtDivLogDeriv m)⁻¹ ≤ 8 * Real.sqrt (u * L) := by
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hf'_ge_uL
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hf'_pos.le) hinv 2
    rw [mul_pow, Real.sq_sqrt (mul_pos hu_pos hL_pos).le] at hsq; linarith
  have hαf'_lt_half : α * sqrtDivLogDeriv m < 1 / 2 := by
    have hf'_le_u := (log_log_mul_sqrtDivLogDeriv_le hn3 hL10 hLB₀).2
    have hsu_gt : α < Real.sqrt u := by
      rw [← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul, show L * (1 / 2 : ℝ) = L / 2 by ring]
      linarith [Real.add_one_le_exp (L / 2)]
    calc
      α * sqrtDivLogDeriv m ≤ α * (1 / (2 * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left hf'_le_u hα_pos.le
      _ = (α / Real.sqrt u) / 2 := by ring
      _ < 1 / 2 := by linarith [(div_lt_one (by positivity)).mpr hsu_gt]
  let x₁ : ℝ := Real.exp (-α * sqrtDivLogDeriv m)
  let W : ℝ := α * sqrtDivLogDeriv m * u ^ (3 / 4 : ℝ)
  have hx₁_lt1 : x₁ < 1 := by
    dsimp [x₁]; rw [Real.exp_lt_one_iff, neg_mul, neg_neg_iff_pos]; positivity
  have hden_lb : α ^ 2 * sqrtDivLogDeriv m ^ 2 / 4 ≤ (1 - x₁) ^ 2 := by
    set z : ℝ := α * sqrtDivLogDeriv m
    have hz_pos : 0 < z := by positivity
    have hsub_lt : (z - z ^ 2) ^ 2 < (1 - x₁) ^ 2 := by
      simpa [x₁, z, neg_mul] using sub_sq_sq_lt_one_sub_exp_neg_sq hz_pos (by linarith)
    have hz_sub : z / 2 ≤ z - z ^ 2 := by nlinarith [hαf'_lt_half]
    have hsq : (z / 2) ^ 2 ≤ (z - z ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hz_sub 2
    linarith [show (z / 2) ^ 2 = α ^ 2 * sqrtDivLogDeriv m ^ 2 / 4 by dsimp [z]; ring]
  have hM_gt : u ^ (3 / 4 : ℝ) < (M : ℝ) := by
    dsimp [M, k']; exact_mod_cast Nat.lt_floor_add_one (u ^ (3 / 4 : ℝ))
  have hM_le : (M : ℝ) ≤ 2 * u ^ (3 / 4 : ℝ) := by
    have hk'_le : (k' : ℝ) ≤ u ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h1_le : 1 ≤ u ^ (3 / 4 : ℝ) := Real.one_le_rpow h1_lt_u.le (by norm_num)
    dsimp [M]; push_cast; linarith
  have hterm_s : ∀ s ∈ Finset.Icc 1 s',
      (∑' i : ℕ, β * ((i + M : ℕ) : ℝ) *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ (i + M)) ≤
        (8 * β / α ^ 2) * u ^ (3 / 4 : ℝ) * (sqrtDivLogDeriv m)⁻¹ ^ 2 *
          Real.exp (-W) := fun s hs ↦ by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hs).1
    let xs : ℝ := Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m)
    have hxs_pos : 0 < xs := Real.exp_pos _
    have hxs_le_x₁ : xs ≤ x₁ := by
      dsimp [xs, x₁]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα_pos.le hs1) hf'_pos.le
      linarith
    have hxs_lt1 : xs < 1 := hxs_le_x₁.trans_lt hx₁_lt1
    have hpull : (∑' i : ℕ, β * ((i + M : ℕ) : ℝ) * xs ^ (i + M)) =
        β * ∑' i : ℕ, ((i + M : ℕ) : ℝ) * xs ^ (i + M) := by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    rw [hpull]
    have htail := tsum_Ici_mul_pow_le_mul (M := M) (by dsimp [M]; omega) hxs_pos.le hxs_lt1
    have hxM_le : xs ^ M ≤ Real.exp (-W) := by
      refine (pow_le_pow_left₀ hxs_pos.le hxs_le_x₁ M).trans ?_
      rw [← Real.exp_nat_mul]; dsimp [W]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hM_gt.le (mul_nonneg hα_pos.le hf'_pos.le)
      linarith
    have h1mxs : (1 - x₁) ^ 2 ≤ (1 - xs) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hquot := div_le_div₀ (by positivity)
      (mul_le_mul hM_le hxM_le (by positivity) (by positivity))
      (by positivity) (hden_lb.trans h1mxs)
    calc
      β * ∑' i : ℕ, ((i + M : ℕ) : ℝ) * xs ^ (i + M)
          ≤ β * ((2 * u ^ (3 / 4 : ℝ) * Real.exp (-W)) /
              (α ^ 2 * sqrtDivLogDeriv m ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left (htail.trans hquot) hβ_pos.le
      _ = (8 * β / α ^ 2) * u ^ (3 / 4 : ℝ) * (sqrtDivLogDeriv m)⁻¹ ^ 2 * Real.exp (-W) := by
            have : α ≠ 0 := hα_pos.ne'; have : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
            field_simp; ring
  have hcard : ((Finset.Icc 1 s').card : ℝ) ≤ L := by
    rw [Nat.card_Icc]
    exact (Nat.cast_le.mpr (by omega : s' + 1 - 1 ≤ s')).trans (Nat.floor_le hL_pos.le)
  have hsum_s2 :
      (∑ s ∈ Finset.Icc 1 s',
        ∑' i : ℕ, β * ((i + M : ℕ) : ℝ) *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ (i + M)) ≤
        ((512 * β / α ^ 2) * (u ^ (3 / 4 : ℝ) * L ^ 2 * Real.exp (-W))) * u := by
    calc
      (∑ s ∈ Finset.Icc 1 s',
          ∑' i : ℕ, β * ((i + M : ℕ) : ℝ) *
            Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ (i + M))
          ≤ ((Finset.Icc 1 s').card : ℝ) *
              ((8 * β / α ^ 2) * u ^ (3 / 4 : ℝ) *
                (sqrtDivLogDeriv m)⁻¹ ^ 2 * Real.exp (-W)) := by
            simpa using Finset.sum_le_sum hterm_s
      _ ≤ L * ((8 * β / α ^ 2) * u ^ (3 / 4 : ℝ) * (64 * u * L) * Real.exp (-W)) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hf'_inv_sq_ub (by positivity)) (Real.exp_pos _).le)
              (by positivity) hL_pos.le
      _ = ((512 * β / α ^ 2) * (u ^ (3 / 4 : ℝ) * L ^ 2 * Real.exp (-W))) * u := by ring
  exact hsum_s2.trans (mul_le_mul_of_nonneg_right
    (s2_stretched_exp_factor_le hα_pos hβ_pos hε0 hK₂_pos hK₂_def hn3 hL10 hLB₀ hLB₂ hf'_ge_uL)
    hu_pos.le)

private lemma neg_sqrtDivLogDeriv2_div_pow_four_le {n : ℕ} (hn3 : 3 ≤ n)
    (hL10 : 10 ≤ Real.log (Real.log (n : ℝ)))
    (hLB₀ : Real.log (Real.log lowerShift + 1) ≤ Real.log (Real.log (n : ℝ))) :
    -sqrtDivLogDeriv2 (shiftedLog n) / sqrtDivLogDeriv (shiftedLog n) ^ 4 ≤
      18432 * Real.exp (-(Real.log (Real.log (n : ℝ)) / 6)) * Real.log (n : ℝ) := by
  obtain ⟨_, _, hL_pos, hexpL, hm_pos, hLm_pos, _, hm_le_2u, _, hLm_le, _, hf'_lb, _⟩ :=
    asymptotic_log_context hn3 hLB₀
  have hf''_ub := neg_sqrtDivLogDeriv2_shiftedLog_le (by omega : 1 ≤ n)
  set u := Real.log (n : ℝ)
  set L := Real.log u
  set m := shiftedLog n
  have hinv4 : 1 / sqrtDivLogDeriv m ^ 4 ≤ 256 * m ^ 2 * Real.log m ^ 2 := by
    have h1 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hf'_lb 4)
    have hsq2 : Real.sqrt (m * Real.log m) ^ 4 = m ^ 2 * Real.log m ^ 2 := by
      calc
        Real.sqrt (m * Real.log m) ^ 4 = (Real.sqrt (m * Real.log m) ^ 2) ^ 2 := by ring
        _ = m ^ 2 * Real.log m ^ 2 := by rw [Real.sq_sqrt (mul_pos hm_pos hLm_pos).le]; ring
    rwa [div_pow, one_pow, one_div_one_div, mul_pow, hsq2,
      show (4 : ℝ) ^ 4 * (m ^ 2 * Real.log m ^ 2) = 256 * m ^ 2 * Real.log m ^ 2 by ring] at h1
  have hstep1 : -sqrtDivLogDeriv2 m / sqrtDivLogDeriv m ^ 4 ≤
      64 * Real.sqrt m * (Real.log m * Real.sqrt (Real.log m)) := by
    calc
      -sqrtDivLogDeriv2 m / sqrtDivLogDeriv m ^ 4
          ≤ (1 / (4 * m * Real.sqrt (m * Real.log m))) * (256 * m ^ 2 * Real.log m ^ 2) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul hf''_ub hinv4 (by positivity) (by positivity)
      _ = 64 * Real.sqrt m * (Real.log m * Real.sqrt (Real.log m)) := by
            rw [Real.sqrt_mul hm_pos.le]
            have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
            have : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.mpr hLm_pos
            field_simp; rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hLm_pos.le]; ring
  have hsm_le : Real.sqrt m ≤ 2 * Real.exp (L / 2) := by
    calc
      Real.sqrt m ≤ Real.sqrt (4 * u) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt u := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
      _ = 2 * Real.exp (L / 2) := by
        rw [← hexpL, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 2; ring
  have hsLm_le_2L : Real.sqrt (Real.log m) ≤ 2 * L :=
    (Real.sqrt_le_sqrt (by nlinarith : Real.log m ≤ (2 * L) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hL2_exp : L ^ 2 ≤ 36 * Real.exp (L / 3) := by
    have h := pow_div_le_exp (show 0 ≤ L / 3 by positivity) (k := 2) (by omega)
    linarith [show (L / 3 / (2 : ℝ)) ^ 2 = L ^ 2 / 36 by ring]
  have hexp_split : Real.exp (L / 2) * Real.exp (L / 3) =
      Real.exp (-(L / 6)) * Real.exp L := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    -sqrtDivLogDeriv2 m / sqrtDivLogDeriv m ^ 4
        ≤ 64 * (2 * Real.exp (L / 2)) * ((2 * L) * (2 * L)) :=
          hstep1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsm_le (by norm_num))
            (mul_le_mul (by linarith : Real.log m ≤ 2 * L) hsLm_le_2L
              (by positivity) (by positivity)) (by positivity) (by positivity))
    _ = 512 * Real.exp (L / 2) * L ^ 2 := by ring
    _ ≤ 512 * Real.exp (L / 2) * (36 * Real.exp (L / 3)) :=
          mul_le_mul_of_nonneg_left hL2_exp (by positivity)
    _ = 18432 * (Real.exp (L / 2) * Real.exp (L / 3)) := by ring
    _ = 18432 * Real.exp (-(L / 6)) * u := by rw [hexp_split, hexpL]; ring

private lemma eventually_s3_ge {α β ε : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β) (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      -((ε / 4) * Real.log (n : ℝ)) ≤
        ∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
          ∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
            sqrtDivLogDeriv2 (shiftedLog n) *
            Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n)) ^ j := by
  have hc_pos : 0 < hrConst := hrConst_pos
  obtain ⟨K₃, hK₃_pos, hK₃_def⟩ :
      ∃ K₃ : ℝ, 0 < K₃ ∧ K₃ = (6 * Real.pi ^ 2 * β ^ 3 * hrConst / α ^ 4) * 18432 :=
    ⟨_, by positivity, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop 3, eventually_ge_log_log 10,
    eventually_ge_log_log (Real.log (Real.log lowerShift + 1)),
    eventually_ge_log_log (4 * Real.log (2 * α + 1)),
    eventually_ge_log_log (6 * (4 * K₃ / ε))]
    with n hn3 hL10 hLB₀ hLB₁ hLB₂
  obtain ⟨hu_pos, _, hL_pos, _, _, _, _, _, _, _, hf'_pos, _, _⟩ :=
    asymptotic_log_context hn3 hLB₀
  have hf''_pos : 0 < -sqrtDivLogDeriv2 (shiftedLog n) :=
    neg_pos.mpr (sqrtDivLogDeriv2_shiftedLog_neg (by omega))
  set u := Real.log (n : ℝ)
  set L := Real.log u
  set m := shiftedLog n
  set s' := ⌊L⌋₊
  have hαLf'_lt1 : α * L * sqrtDivLogDeriv m < 1 := by
    have hLf'_le := (log_log_mul_sqrtDivLogDeriv_le hn3 hL10 hLB₀).1
    have hexp_gt : 2 * α < Real.exp (L / 4) := by
      have hexp := Real.exp_le_exp.mpr (show Real.log (2 * α + 1) ≤ L / 4 by linarith)
      rw [Real.exp_log (by positivity)] at hexp; linarith
    calc
      α * L * sqrtDivLogDeriv m = α * (L * sqrtDivLogDeriv m) := by ring
      _ ≤ α * (2 / Real.exp (L / 4)) := mul_le_mul_of_nonneg_left hLf'_le hα_pos.le
      _ = (2 * α) / Real.exp (L / 4) := by ring
      _ < 1 := (div_lt_one (Real.exp_pos _)).mpr hexp_gt
  have hterm_s3 : ∀ s ∈ Finset.Icc 1 s',
      -(∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
          sqrtDivLogDeriv2 m *
          Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ j) ≤
        (36 * β ^ 3 * hrConst * (-sqrtDivLogDeriv2 m) /
          (α ^ 4 * sqrtDivLogDeriv m ^ 4)) * ((1 : ℝ) / (s : ℝ) ^ 2) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs.1
    have hsL : (s : ℝ) ≤ L := (Nat.cast_le.mpr hs.2).trans (Nat.floor_le hL_pos.le)
    let zs : ℝ := α * (s : ℝ) * sqrtDivLogDeriv m
    let xs : ℝ := Real.exp (-zs)
    have hzs_pos : 0 < zs := by dsimp [zs]; positivity
    have hzs_lt1 : zs < 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsL hα_pos.le)
        hf'_pos.le).trans_lt hαLf'_lt1
    have hxs_pos : 0 < xs := Real.exp_pos _
    have hxs_lt1 : xs < 1 := by dsimp [xs]; rw [Real.exp_lt_one_iff]; linarith
    have hpull :
        -(∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
            sqrtDivLogDeriv2 m *
            Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ j) =
          2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
            ∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun j ↦ ?_; dsimp [xs, zs]; rw [neg_mul, neg_mul]; ring
    rw [hpull]
    have htsum_ub : (∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j) ≤ 18 / zs ^ 4 := by
      calc
        (∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j) ≤ 6 * (xs / (1 - xs) ^ 4) :=
          (tsum_nat_cube_mul_pow_le hxs_pos.le hxs_lt1).trans_eq (by ring)
        _ ≤ 6 * (3 / zs ^ 4) := mul_le_mul_of_nonneg_left
          (exp_neg_div_one_sub_exp_neg_pow_four_le hzs_pos hzs_lt1) (by norm_num)
        _ = 18 / zs ^ 4 := by ring
    calc
      2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) *
          ∑' j : ℕ, (j : ℝ) ^ 3 * xs ^ j
          ≤ 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (-sqrtDivLogDeriv2 m) * (18 / zs ^ 4) :=
            mul_le_mul_of_nonneg_left htsum_ub (by positivity)
      _ = (36 * β ^ 3 * hrConst * (-sqrtDivLogDeriv2 m) /
            (α ^ 4 * sqrtDivLogDeriv m ^ 4)) * ((1 : ℝ) / (s : ℝ) ^ 2) := by
            dsimp [zs]
            have : α ≠ 0 := hα_pos.ne'; have : (s : ℝ) ≠ 0 := by linarith
            have : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
            field_simp; ring
  have hzeta_le : (∑ s ∈ Finset.Icc 1 s', (1 : ℝ) / (s : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ fun _ _ ↦ by positivity
  have hderiv_ratio := neg_sqrtDivLogDeriv2_div_pow_four_le hn3 hL10 hLB₀
  have hneg_sum_le :
      -(∑ s ∈ Finset.Icc 1 s',
          ∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
            sqrtDivLogDeriv2 m *
            Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ j) ≤
        (ε / 4) * u := by
    rw [← Finset.sum_neg_distrib]
    have h1 :
        (∑ s ∈ Finset.Icc 1 s',
            -(∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
                sqrtDivLogDeriv2 m *
                Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ j)) ≤
          K₃ * Real.exp (-(L / 6)) * u := by
      calc
        (∑ s ∈ Finset.Icc 1 s',
            -(∑' j : ℕ, 2 * β ^ 3 * hrConst * (s : ℝ) ^ 2 * (j : ℝ) ^ 3 *
                sqrtDivLogDeriv2 m *
                Real.exp (-α * (s : ℝ) * sqrtDivLogDeriv m) ^ j))
            ≤ (36 * β ^ 3 * hrConst * (-sqrtDivLogDeriv2 m) /
                (α ^ 4 * sqrtDivLogDeriv m ^ 4)) * (Real.pi ^ 2 / 6) :=
              (Finset.sum_le_sum hterm_s3).trans ((Finset.mul_sum _ _ _).symm.trans_le
                (mul_le_mul_of_nonneg_left hzeta_le (by positivity)))
        _ = (6 * Real.pi ^ 2 * β ^ 3 * hrConst / α ^ 4) *
              (-sqrtDivLogDeriv2 m / sqrtDivLogDeriv m ^ 4) := by ring
        _ ≤ K₃ * Real.exp (-(L / 6)) * u := by
              rw [hK₃_def]
              exact (mul_le_mul_of_nonneg_left hderiv_ratio (by positivity)).trans_eq (by ring)
    have hexp_L6 : K₃ * Real.exp (-(L / 6)) ≤ ε / 4 := by
      have hge : 4 * K₃ / ε ≤ Real.exp (L / 6) := by linarith [Real.add_one_le_exp (L / 6)]
      rw [Real.exp_neg, ← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_left hK₃_pos.le (by positivity) hge).trans_eq ?_
      have : K₃ ≠ 0 := hK₃_pos.ne'; have : ε ≠ 0 := hε0.ne'; field_simp
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_L6 hu_pos.le)
  linarith


/-- Eventual lower bound $\ge \log n$ for the truncated double sum appearing in
`eventually_log_primeExpAntitoneProd_ge_sum_of_lower_bound`, obtained by decomposing into
$S_1 - S_2 + S_3$ and combining $S_1 \ge (1 + \varepsilon / 2) \log n$,
$S_2 \le \frac{1}{4}\varepsilon \log n$, and $S_3 \ge -\frac{1}{4}\varepsilon \log n$. -/
theorem eventually_lower_bound_double_sum_ge_log {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊,
            Real.log (firstPrimesProd k : ℝ) *
              (firstPrimesProd k : ℝ) ^
                (-((1 - ε / 2) * (2 * Real.pi / Real.sqrt 3) * (s : ℝ) *
                  sqrtDivLogDeriv (Real.log ((Real.exp (10 ^ 3) + 1) * (n : ℝ))))) *
              (1 + 2 * (2 * Real.pi / Real.sqrt 3) *
                Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
                sqrtDivLogDeriv2 (Real.log ((Real.exp (10 ^ 3) + 1) * (n : ℝ)))) := by
  obtain ⟨α, β, hα_pos, hαβ, hceil_bds⟩ := exists_log_firstPrimesProd_ceil_bounds
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_s1_ge hε0 hε1,
    eventually_s2_le hα_pos hβ_pos hε0, eventually_s3_ge hα_pos hβ_pos hε0]
    with n hn1 hs1 hs2 hs3
  have hdecomp := double_sum_ge_sub_add hε1 hα_pos hαβ hceil_bds hn1
    (s' := ⌊Real.log (Real.log (n : ℝ))⌋₊) (k' := ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊)
  change Real.log (n : ℝ) ≤
    ∑ s ∈ Finset.Icc 1 ⌊Real.log (Real.log (n : ℝ))⌋₊,
      ∑ k ∈ Finset.Icc 1 ⌊Real.log (n : ℝ) ^ (3 / 4 : ℝ)⌋₊,
        Real.log (firstPrimesProd k : ℝ) *
          (firstPrimesProd k : ℝ) ^
            (-((1 - ε / 2) * hrConst * (s : ℝ) * sqrtDivLogDeriv (shiftedLog n))) *
          (1 + 2 * hrConst * Real.log ((firstPrimesProd k ^ s : ℕ) : ℝ) ^ 2 *
            sqrtDivLogDeriv2 (shiftedLog n))
  linarith


end Papers.arxiv_2207_09410
