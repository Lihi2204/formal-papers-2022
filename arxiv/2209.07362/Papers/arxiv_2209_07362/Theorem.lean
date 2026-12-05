module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Petrov, "Asymptotics of Landau--Okhotin
   function", arXiv:2209.07362 (v1), https://arxiv.org/abs/2209.07362. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07362.Defs
public import Papers.arxiv_2209_07362.LowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_07362.UpperBound

/-!
# Sharp Logarithmic Asymptotics of the Landau--Okhotin Function

This module establishes the main asymptotic theorem, prior bounds of Okhotin, asymptotic separation
from Landau's classical function, and concrete multi-block and small-input benchmarks from
F. Petrov, *Asymptotics of Landau--Okhotin function* (`arXiv:2209.07362v1`), proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_07362.isEquivalent_log_pow_three_landauOkhotin`,
  `Papers.arxiv_2209_07362.tendsto_log_pow_three_landauOkhotin_div`: Petrov's sharp cubed
  logarithmic asymptotic $(\log \tilde{g}(n))^3 \sim \frac{1}{4} n \log^2 n$ and its ratio limit.
- `Papers.arxiv_2209_07362.isEquivalent_log_landauOkhotin`,
  `Papers.arxiv_2209_07362.tendsto_log_landauOkhotin_div`,
  `Papers.arxiv_2209_07362.tendsto_landauOkhotin_atTop`: un-cubed sharp logarithmic asymptotic
  $\log \tilde{g}(n) \sim (1 / 4)^{1 / 3} n^{1 / 3} (\log n)^{2 / 3}$, its ratio limit, and
  divergence $\tilde{g}(n) \to +\infty$.
- `Papers.arxiv_2209_07362.okhotin_lower_bound_landauOkhotin`,
  `Papers.arxiv_2209_07362.okhotin_upper_bound_landauOkhotin`,
  `Papers.arxiv_2209_07362.okhotin_bounds_landauOkhotin`: Okhotin's two-sided asymptotic bounds
  $\frac{2}{9} n \log^2 n \preccurlyeq (\log \tilde{g}(n))^3 \preccurlyeq 2 n \log^2 n$.
- `Papers.arxiv_2209_07362.isLittleO_log_landauOkhotin_log_landau`,
  `Papers.arxiv_2209_07362.tendsto_log_landauOkhotin_div_log_landau`: asymptotic separation
  $\log \tilde{g}(n) = o(\log g(n))$ between the Landau--Okhotin function and Landau's function.
- `Papers.arxiv_2209_07362.blockRatio_two_one`, `Papers.arxiv_2209_07362.blockRatio_two_two`,
  `Papers.arxiv_2209_07362.blockLcm_two`, `Papers.arxiv_2209_07362.blockWeight_two`,
  `Papers.arxiv_2209_07362.kappa_two`, `Papers.arxiv_2209_07362.landauOkhotin_ten`,
  `Papers.arxiv_2209_07362.landau_ten`: exact evaluations of the two-block parameters at $s = 2$
  and exact values $\tilde{g}(10) = 12 < 30 = g(10)$.

## Source correspondence

- Okhotin's prior bounds (`main.tex`, lines 67--69, equation `(1)`):
  `okhotin_lower_bound_landauOkhotin`, `okhotin_upper_bound_landauOkhotin`,
  `okhotin_bounds_landauOkhotin`.
- Asymptotic comparison of $\log \tilde{g}(n)$ against $\log g(n) \sim \sqrt{n \log n}$
  (`main.tex`, lines 71--78): `isLittleO_log_landauOkhotin_log_landau`,
  `tendsto_log_landauOkhotin_div_log_landau`.
- Main theorem $(\log \tilde{g}(n))^3 \sim \frac{1}{4} n \log^2 n$ (`main.tex`, lines 83--86,
  equation `(2)`): `isEquivalent_log_pow_three_landauOkhotin`,
  `tendsto_log_pow_three_landauOkhotin_div`, `isEquivalent_log_landauOkhotin`,
  `tendsto_log_landauOkhotin_div`, `tendsto_landauOkhotin_atTop`.
- Concrete two-block parameters at $s = 2$ and values at $n = 10$ (`main.tex`, lines 43--63,
  126--134, 177): `blockRatio_two_one`, `blockRatio_two_two`, `blockLcm_two`, `blockWeight_two`,
  `kappa_two`, `landauOkhotin_ten`, `landau_ten`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07362

open Asymptotics Filter

/-! ### Sharp logarithmic asymptotics of the Landau--Okhotin function -/

/-- Petrov's sharp cubed logarithmic asymptotic for the Landau--Okhotin function:
$(\log \tilde{g}(n))^3 \sim \frac{1}{4} n \log^2 n$ as $n \to +\infty$. -/
theorem isEquivalent_log_pow_three_landauOkhotin :
    (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3) ~[Filter.atTop]
      fun n : ℕ ↦ (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  refine (isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE ?_).mpr
    ⟨asymptoticallyLE_log_pow_three_landauOkhotin, asymptoticallyGE_log_pow_three_landauOkhotin⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  positivity

/-- Ratio-limit form of the cubed logarithmic asymptotic for the Landau--Okhotin function:
$(\log \tilde{g}(n))^3 / (\frac{1}{4} n \log^2 n) \to 1$ as $n \to +\infty$. -/
theorem tendsto_log_pow_three_landauOkhotin_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (landauOkhotin n : ℝ)) ^ 3 /
          ((1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2))
      Filter.atTop (nhds 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_pow_three_landauOkhotin
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  positivity

/-- Un-cubed sharp logarithmic asymptotic for the Landau--Okhotin function:
$\log \tilde{g}(n) \sim (1 / 4)^{1 / 3} n^{1 / 3} (\log n)^{2 / 3}$ as $n \to +\infty$. -/
theorem isEquivalent_log_landauOkhotin :
    (fun n : ℕ ↦ Real.log (landauOkhotin n : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦
        (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
  have hv_pos : ∀ᶠ n : ℕ in atTop, 0 < (1 / 4 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    positivity
  have hrpow := isEquivalent_rpow_of_isEquivalent
    isEquivalent_log_pow_three_landauOkhotin hv_pos (1 / 3 : ℝ)
  refine (hrpow.congr_left ?_).congr_right ?_
  · filter_upwards with n
    have hlog_nn : 0 ≤ Real.log (landauOkhotin n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast one_le_landauOkhotin n)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_nn]
    norm_num
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn2)).le
    rw [Real.mul_rpow (by positivity) (pow_nonneg hlog_nn 2),
      Real.mul_rpow (by norm_num) hn_nn, ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
      ← Real.rpow_mul hlog_nn]
    norm_num

/-- Ratio-limit form of the un-cubed logarithmic asymptotic for the Landau--Okhotin function:
$\log \tilde{g}(n) / ((1 / 4)^{1 / 3} n^{1 / 3} (\log n)^{2 / 3}) \to 1$ as $n \to +\infty$. -/
theorem tendsto_log_landauOkhotin_div :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (landauOkhotin n : ℝ) /
          ((1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (n : ℝ)) ^ (2 / 3 : ℝ)))
      Filter.atTop (nhds 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_landauOkhotin
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  positivity

/-- The Landau--Okhotin function diverges to $+\infty$ as $n \to +\infty$. -/
theorem tendsto_landauOkhotin_atTop :
    Filter.Tendsto landauOkhotin Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact self_le_landauOkhotin hn

/-! ### Okhotin's prior asymptotic bounds -/

/-- Okhotin's asymptotic lower bound on the Landau--Okhotin function:
$\frac{2}{9} n \log^2 n \preccurlyeq (\log \tilde{g}(n))^3$ as $n \to +\infty$. -/
theorem okhotin_lower_bound_landauOkhotin :
    AsymptoticallyLE Filter.atTop
      (fun n : ℕ ↦ (2 / 9 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)
      (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3) := by
  have hX : ∀ᶠ n : ℕ in atTop, 0 ≤ (2 / 9 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    Eventually.of_forall fun n ↦ by positivity
  have hY : ∀ᶠ n : ℕ in atTop, 0 ≤ (Real.log (landauOkhotin n : ℝ)) ^ 3 :=
    Eventually.of_forall fun n ↦
      pow_nonneg (Real.log_nonneg (by exact_mod_cast one_le_landauOkhotin n)) 3
  rw [asymptoticallyLE_iff_asymptoticallyGE hX hY]
  have hge := asymptoticallyGE_log_pow_three_landauOkhotin
  simp_rw [mul_assoc (1 / 4 : ℝ)] at hge
  simp_rw [mul_assoc (2 / 9 : ℝ)]
  exact hge.of_const_le (by norm_num) (by norm_num) (Eventually.of_forall fun n ↦ by positivity)

/-- Okhotin's asymptotic upper bound on the Landau--Okhotin function:
$(\log \tilde{g}(n))^3 \preccurlyeq 2 n \log^2 n$ as $n \to +\infty$. -/
theorem okhotin_upper_bound_landauOkhotin :
    AsymptoticallyLE Filter.atTop
      (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3)
      (fun n : ℕ ↦ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
  have hle := asymptoticallyLE_log_pow_three_landauOkhotin
  simp_rw [mul_assoc (1 / 4 : ℝ)] at hle
  simp_rw [mul_assoc (2 : ℝ)]
  exact hle.of_const_le (by norm_num) (by norm_num) (Eventually.of_forall fun n ↦ by positivity)

/-- Okhotin's two-sided asymptotic bounds on the Landau--Okhotin function:
$\frac{2}{9} n \log^2 n \preccurlyeq (\log \tilde{g}(n))^3 \preccurlyeq 2 n \log^2 n$ as
$n \to +\infty$. -/
theorem okhotin_bounds_landauOkhotin :
    AsymptoticallyLE Filter.atTop
        (fun n : ℕ ↦ (2 / 9 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2)
        (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3) ∧
      AsymptoticallyLE Filter.atTop
        (fun n : ℕ ↦ (Real.log (landauOkhotin n : ℝ)) ^ 3)
        (fun n : ℕ ↦ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
  ⟨okhotin_lower_bound_landauOkhotin, okhotin_upper_bound_landauOkhotin⟩

/-! ### Asymptotic separation between $\log \tilde{g}(n)$ and $\log g(n)$ -/

/-- Disjointness of arithmetic progressions forces $\log \tilde{g}(n)$ to grow strictly slower than
$\log g(n)$: $\log \tilde{g}(n) = o(\log g(n))$ as $n \to +\infty$. -/
theorem isLittleO_log_landauOkhotin_log_landau :
    (fun n : ℕ ↦ Real.log (landauOkhotin n : ℝ)) =o[Filter.atTop]
      fun n : ℕ ↦ Real.log (landau n : ℝ) := by
  have hbase : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / 6 : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 : ℝ) :=
    (isLittleO_log_rpow_rpow_atTop (1 / 6 : ℝ) (by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hmul := (hbase.mul_isBigO
    (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ))
      atTop)).const_mul_left ((1 / 4 : ℝ) ^ (1 / 3 : ℝ))
  have hmodel :
      (fun n : ℕ ↦
          (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (2 / 3 : ℝ))
        =o[atTop] fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    refine hmul.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      calc
        (1 / 4 : ℝ) ^ (1 / 3 : ℝ) *
            ((Real.log (n : ℝ)) ^ (1 / 6 : ℝ) *
              ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ))) =
            (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
              ((Real.log (n : ℝ)) ^ (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by ring
        _ = (1 / 4 : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
              (Real.log (n : ℝ)) ^ (2 / 3 : ℝ) := by
          congr 1; rw [← Real.rpow_add hlog]; norm_num
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hn : 0 < (n : ℝ) := by positivity
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      calc
        (n : ℝ) ^ (1 / 6 : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) =
            ((n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) *
              (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by ring
        _ = (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := by
          congr 1; rw [← Real.rpow_add hn]; norm_num
        _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.mul_rpow hn.le hlog.le, ← Real.sqrt_eq_rpow]
  exact isEquivalent_log_landauOkhotin.isBigO.trans_isLittleO
    (hmodel.trans_isBigO isEquivalent_log_landau.symm.isBigO)

/-- Ratio-limit form of the asymptotic separation between $\log \tilde{g}(n)$ and $\log g(n)$:
$\log \tilde{g}(n) / \log g(n) \to 0$ as $n \to +\infty$. -/
theorem tendsto_log_landauOkhotin_div_log_landau :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (landauOkhotin n : ℝ) / Real.log (landau n : ℝ))
      Filter.atTop (nhds 0) :=
  isLittleO_log_landauOkhotin_log_landau.tendsto_div_nhds_zero

/-! ### Concrete two-block parameters ($s = 2$) and exact values at $n = 10$ -/

private lemma sqrtSum_two : sqrtSum 2 = 1 + Real.sqrt 2 := by
  rw [sqrtSum_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num

private lemma one_lt_sqrt_two_and_le_two : 1 < Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- For $s = 2$ blocks, the first ceiling step ratio $r_1 = \lceil (1 + \sqrt{2}) / \sqrt{1} \rceil$
equals `3`. -/
theorem blockRatio_two_one : blockRatio 2 1 = 3 := by
  rw [blockRatio_def, sqrtSum_two, Nat.cast_one, Real.sqrt_one, div_one]
  obtain ⟨hgt, hle⟩ := one_lt_sqrt_two_and_le_two
  exact (Nat.ceil_eq_iff (by decide)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- For $s = 2$ blocks, the second ceiling step ratio
$r_2 = \lceil (1 + \sqrt{2}) / \sqrt{2} \rceil$ equals `2`. -/
theorem blockRatio_two_two : blockRatio 2 2 = 2 := by
  rw [blockRatio_def, sqrtSum_two]
  obtain ⟨hgt, _⟩ := one_lt_sqrt_two_and_le_two
  have hpos : 0 < Real.sqrt (2 : ℝ) := by linarith
  refine (Nat.ceil_eq_iff (by decide)).mpr ⟨?_, ?_⟩
  · push_cast
    rw [lt_div_iff₀ hpos]
    linarith
  · push_cast
    rw [div_le_iff₀ hpos]
    linarith

/-- For $s = 2$ blocks, the step least common multiple $\mathrm{lcm}(r_1, r_2) = \mathrm{lcm}(3, 2)$
equals `6`. -/
theorem blockLcm_two : blockLcm 2 = 6 := by
  rw [blockLcm_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.lcm_insert,
    Finset.lcm_singleton, blockRatio_two_one, blockRatio_two_two]
  decide

/-- For $s = 2$ blocks, the weighted block sum $r_1 + 3 r_2 = 3 + 3 \cdot 2$ equals `9`. -/
theorem blockWeight_two : blockWeight 2 = 9 := by
  rw [blockWeight_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    blockRatio_two_one, blockRatio_two_two]

/-- For $s = 2$ blocks, the efficiency ratio $\kappa(2) = 2^3 / (r_1 + 3 r_2)$ equals `8 / 9`. -/
theorem kappa_two : kappa 2 = 8 / 9 := by
  rw [kappa_def, blockWeight_two]
  norm_num

private lemma pair_sum_le_ten {k n : ℕ} {π : Fin k → ℕ} (hsum : ∑ i, π i ≤ n) {i j : Fin k}
    (hij : i ≠ j) : π i + π j ≤ n := by
  calc
    π i + π j = ∑ x ∈ ({i, j} : Finset (Fin k)), π x := (Finset.sum_pair hij).symm
    _ ≤ ∑ x, π x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ n := hsum

private lemma triple_sum_le_ten {k n : ℕ} {π : Fin k → ℕ} (hsum : ∑ i, π i ≤ n)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    π i + π j + π l ≤ n := by
  have himem : i ∉ ({j, l} : Finset (Fin k)) := by simp [hij, hil]
  calc
    π i + π j + π l = π i + (π j + π l) := by omega
    _ = ∑ x ∈ insert i ({j, l} : Finset (Fin k)), π x := by
      rw [Finset.sum_insert himem, Finset.sum_pair hjl]
    _ ≤ ∑ x, π x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ n := hsum

private lemma lcm_le_twelve_of_reduced_ten {k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple 10 π) (hq : ∀ i, 1 < coprimeQuotient π i) :
    Finset.univ.lcm π ≤ 12 := by
  obtain ⟨hL, hD⟩ := isLandauOkhotinTuple_iff.mp h
  obtain ⟨hpos, hsum⟩ := isLandauTuple_iff.mp hL
  obtain ⟨f, hdisj⟩ := hasDisjointArithProgs_iff.mp hD
  have hgcd_ne1 : ∀ i j : Fin k, i ≠ j → Nat.gcd (π i) (π j) ≠ 1 := by
    intro i j hij h1
    refine disjoint_arithProg_iff_not_modEq_gcd.mp (hdisj hij) ?_
    rw [h1, Nat.cast_one]
    exact Int.modEq_one
  rcases lt_or_ge k 3 with hk_lt3 | hk_ge3
  · interval_cases k
    · simp
    · have h0 : π 0 ≤ 10 :=
        (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (π i)) (Finset.mem_univ 0)).trans hsum
      have hlcm : Finset.univ.lcm π = π 0 := by
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.lcm_singleton, normalize_eq]
      omega
    · let x := π 0
      let y := π 1
      let g := Nat.gcd x y
      have hxy : x + y ≤ 10 := pair_sum_le_ten hsum (by decide : (0 : Fin 2) ≠ 1)
      have hx_pos : 0 < x := hpos 0
      have hy_pos : 0 < y := hpos 1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx_pos
      have hg_ne1 : g ≠ 1 := hgcd_ne1 0 1 (by decide)
      have hg_ge2 : 2 ≤ g := by omega
      obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
      obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
      have ha_pos : 0 < a := by nlinarith
      have hb_pos : 0 < b := by nlinarith
      have hgab_sum : g * (a + b) ≤ 10 := by linarith
      have hg_le5 : g ≤ 5 := by nlinarith
      have hlcm_univ : Finset.univ.lcm π = Nat.lcm x y := by
        rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.lcm_insert,
          Finset.lcm_singleton, normalize_eq]
        rfl
      have hlcm_eq : g * Nat.lcm x y = g * (g * a * b) := by
        calc
          g * Nat.lcm x y = x * y := Nat.gcd_mul_lcm x y
          _ = (g * a) * (g * b) := by rw [← ha, ← hb]
          _ = g * (g * a * b) := by ring
      have hgab : Nat.lcm x y = g * a * b := Nat.eq_of_mul_eq_mul_left hg_pos hlcm_eq
      rw [hlcm_univ, hgab]
      have ha_le4 : a ≤ 4 := by nlinarith
      interval_cases g <;> interval_cases a <;> omega
  · exfalso
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    let i₂ : Fin k := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
    have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
    have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₁, i₂])
    have hw_ge2 : ∀ i j : Fin k, i ≠ j → 2 ≤ sharedFactor π i := by
      intro i j hij
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hdvd : Nat.gcd (π i) (π j) ∣ sharedFactor π i := by
        rw [sharedFactor_apply]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          ((Nat.gcd_dvd_right _ _).trans (Finset.dvd_lcm hmem))
      have hsp : 0 < sharedFactor π i := sharedFactor_pos hpos i
      have hne1 : sharedFactor π i ≠ 1 := fun h1 ↦
        hgcd_ne1 i j hij (Nat.dvd_one.mp (h1 ▸ hdvd))
      omega
    have hcop := pairwise_coprime_coprimeQuotient hpos
    have hq_ne : ∀ i j : Fin k, i ≠ j → coprimeQuotient π i ≠ coprimeQuotient π j := by
      intro i j hij heq
      have hgc : Nat.gcd (coprimeQuotient π i) (coprimeQuotient π j) = 1 := hcop hij
      rw [heq, Nat.gcd_self] at hgc
      have := hq j
      omega
    have hq0 := hq i₀; have hq1 := hq i₁; have hq2 := hq i₂
    have hne01 := hq_ne i₀ i₁ h01
    have hne02 := hq_ne i₀ i₂ h02
    have hne12 := hq_ne i₁ i₂ h12
    have hq_sum : 9 ≤ coprimeQuotient π i₀ + coprimeQuotient π i₁ + coprimeQuotient π i₂ := by
      omega
    have hpi0 : 2 * coprimeQuotient π i₀ ≤ π i₀ := by
      rw [← coprimeQuotient_mul_sharedFactor hpos i₀]
      exact Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (hw_ge2 i₀ i₁ h01)
    have hpi1 : 2 * coprimeQuotient π i₁ ≤ π i₁ := by
      rw [← coprimeQuotient_mul_sharedFactor hpos i₁]
      exact Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (hw_ge2 i₁ i₀ h01.symm)
    have hpi2 : 2 * coprimeQuotient π i₂ ≤ π i₂ := by
      rw [← coprimeQuotient_mul_sharedFactor hpos i₂]
      exact Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (hw_ge2 i₂ i₀ h02.symm)
    have h3sum := triple_sum_le_ten hsum h01 h02 h12
    omega

/-- At `n = 10`, the Landau--Okhotin function equals `12`, achieved by $\pi = (4, 6)$ with disjoint
progressions $4\mathbb{Z}$ and $1 + 6\mathbb{Z}$, strictly exceeding `10` while remaining strictly
below $g(10) = 30$. -/
theorem landauOkhotin_ten : landauOkhotin 10 = 12 := by
  apply le_antisymm _ twelve_le_landauOkhotin_ten
  obtain ⟨hmem, _⟩ := isGreatest_landauOkhotin 10
  obtain ⟨k₀, π₀, hπ₀, hlcm₀⟩ := mem_landauOkhotinSet_iff.mp hmem
  obtain ⟨k, π, hπ, hlcm_eq, hq⟩ := exists_reduced_isLandauOkhotinTuple hπ₀
  rw [← hlcm₀, ← hlcm_eq]
  exact lcm_le_twelve_of_reduced_ten hπ hq

private lemma lcm_le_thirty_of_isLandauTuple_ten {k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauTuple 10 π) : Finset.univ.lcm π ≤ 30 := by
  obtain ⟨hpos, hsum⟩ := isLandauTuple_iff.mp h
  have hle10 : ∀ i, π i ≤ 10 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (π j)) (Finset.mem_univ i)).trans hsum
  by_cases hex9 : ∃ i, π i = 9
  · obtain ⟨i₀, hi₀⟩ := hex9
    have hdvd : Finset.univ.lcm π ∣ 9 := Finset.lcm_dvd fun j _ ↦ by
      by_cases hj : j = i₀
      · rw [hj, hi₀]
      · have := pair_sum_le_ten hsum (Ne.symm hj); have := hpos j
        have h1 : π j = 1 := by omega
        rw [h1]; decide
    exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
  · by_cases hex8 : ∃ i, π i = 8
    · obtain ⟨i₀, hi₀⟩ := hex8
      have hdvd : Finset.univ.lcm π ∣ 8 := Finset.lcm_dvd fun j _ ↦ by
        by_cases hj : j = i₀
        · rw [hj, hi₀]
        · have := pair_sum_le_ten hsum (Ne.symm hj); have := hpos j
          rcases (by omega : π j = 1 ∨ π j = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
      exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
    · by_cases hex7 : ∃ i, π i = 7
      · obtain ⟨i₀, hi₀⟩ := hex7
        by_cases hex3 : ∃ j, j ≠ i₀ ∧ π j = 3
        · obtain ⟨j₁, hj₁_ne, hj₁⟩ := hex3
          have hdvd : Finset.univ.lcm π ∣ 21 := Finset.lcm_dvd fun j _ ↦ by
            by_cases hji₀ : j = i₀
            · rw [hji₀, hi₀]; decide
            · by_cases hjj₁ : j = j₁
              · rw [hjj₁, hj₁]; decide
              · have := triple_sum_le_ten hsum hj₁_ne.symm (Ne.symm hji₀) (Ne.symm hjj₁)
                have := hpos j; omega
          exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
        · have hdvd : Finset.univ.lcm π ∣ 14 := Finset.lcm_dvd fun j _ ↦ by
            by_cases hj : j = i₀
            · rw [hj, hi₀]; decide
            · have := pair_sum_le_ten hsum (Ne.symm hj); have := hpos j
              have hne3 : π j ≠ 3 := fun h3 ↦ hex3 ⟨j, hj, h3⟩
              rcases (by omega : π j = 1 ∨ π j = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
          exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
      · by_cases hex4 : ∃ i, π i = 4
        · obtain ⟨i₀, hi₀⟩ := hex4
          by_cases hex5 : ∃ j, j ≠ i₀ ∧ π j = 5
          · obtain ⟨j₁, hj₁_ne, hj₁⟩ := hex5
            have hdvd : Finset.univ.lcm π ∣ 20 := Finset.lcm_dvd fun j _ ↦ by
              by_cases hji₀ : j = i₀
              · rw [hji₀, hi₀]; decide
              · by_cases hjj₁ : j = j₁
                · rw [hjj₁, hj₁]; decide
                · have := triple_sum_le_ten hsum hj₁_ne.symm (Ne.symm hji₀) (Ne.symm hjj₁)
                  have := hpos j
                  have h1 : π j = 1 := by omega
                  rw [h1]; decide
            exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
          · have hdvd : Finset.univ.lcm π ∣ 12 := Finset.lcm_dvd fun j _ ↦ by
              by_cases hj : j = i₀
              · rw [hj, hi₀]; decide
              · have := pair_sum_le_ten hsum (Ne.symm hj); have := hpos j
                have hne5 : π j ≠ 5 := fun h5 ↦ hex5 ⟨j, hj, h5⟩
                rcases (by omega : π j = 1 ∨ π j = 2 ∨ π j = 3 ∨ π j = 4 ∨ π j = 6) with
                  h1 | h2 | h3 | h4 | h6 <;>
                  [rw [h1]; rw [h2]; rw [h3]; rw [h4]; rw [h6]] <;> decide
            exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
        · have hdvd : Finset.univ.lcm π ∣ 30 := Finset.lcm_dvd fun j _ ↦ by
            have hpj := hpos j; have hlej := hle10 j
            have hne9 : π j ≠ 9 := fun h9 ↦ hex9 ⟨j, h9⟩
            have hne8 : π j ≠ 8 := fun h8 ↦ hex8 ⟨j, h8⟩
            have hne7 : π j ≠ 7 := fun h7 ↦ hex7 ⟨j, h7⟩
            have hne4 : π j ≠ 4 := fun h4 ↦ hex4 ⟨j, h4⟩
            rcases (by omega : π j = 1 ∨ π j = 2 ∨ π j = 3 ∨ π j = 5 ∨ π j = 6 ∨ π j = 10) with
              h1 | h2 | h3 | h5 | h6 | h10 <;>
              [rw [h1]; rw [h2]; rw [h3]; rw [h5]; rw [h6]; rw [h10]] <;> decide
          exact Nat.le_of_dvd (by decide) hdvd

/-- At `n = 10`, the classical Landau function equals `30`, achieved by the prime triple
`(2, 3, 5)`. -/
theorem landau_ten : landau 10 = 30 := by
  apply le_antisymm
  · obtain ⟨hmem, _⟩ := isGreatest_landau 10
    obtain ⟨k, π, hπ, hlcm⟩ := mem_landauSet_iff.mp hmem
    exact hlcm ▸ lcm_le_thirty_of_isLandauTuple_ten hπ
  · let π : Fin 3 → ℕ := ![2, 3, 5]
    have hπ : IsLandauTuple 10 π :=
      isLandauTuple_iff.mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
    have hle : Finset.univ.lcm π ≤ landau 10 := lcm_le_landau hπ
    have hlcm : Finset.univ.lcm π = 30 := by decide
    rwa [hlcm] at hle

end Papers.arxiv_2209_07362
