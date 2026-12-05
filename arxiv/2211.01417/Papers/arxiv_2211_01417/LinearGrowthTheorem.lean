module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2211_01417.Moments

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Growth Distortion Theorem and Square-Free Covering Systems

Formalization of Section 5 (proof of Theorem 2.1, `\label{thm:GMM}`, `\label{eq:GMMcondition}`),
Section 2 Corollary 2.2 (`\label{cor:MM}`), and Remark 5.1 from Balister, Bollobás, Morris,
Sahasrabudhe, and Tiba, *Erdős covering systems* (`arXiv:2211.01417v1`), proved under standard
Lean axioms:

- Algebraic and analytic estimates for constant distortion `δ = ε / 6`: cubic comparison, harmonic
  tail bound, product bound on moment-expansion factors, tail-sum comparison, and an elementary
  mean-value `p`-series tail bound.
- Theorem 2.1 (`\label{thm:GMM}`) in explicit quantitative `(N, ε, C)` form
  (`exists_const_of_linear_growth`) and asymptotic `ENNReal` `Filter.liminf > 3` form
  (`theorem_GMM`).
- Prime-growth lower bounds (`four_mul_succ_le_nth_prime_of_thirty_le`,
  `three_lt_liminf_nth_prime_div`) via `Nat.rosser_nth_prime_lower_bound`.
- Corollary 2.2 (`\label{cor:MM}`, `corollary_MM`) and Remark 5.1
  (`remark51_explicit_squarefree_bound`, with `ε = 1`, `N = 31`, `C = 10^200`) via Chinese
  Remainder Theorem reduction to hyperplane box coverings.
- Joint non-vacuity witness `squarefreeCoveringSystem210` on moduli dividing `210`.

## Source correspondence

- `main.tex` (`arXiv:2211.01417v1`, Section 2, lines 110–128:
  `\label{thm:GMM}`, `\label{eq:GMMcondition}`, `\label{cor:MM}`; Section 5, lines 307–331: proof
  of `\label{thm:GMM}` and Remark 5.1).
-/

public section

namespace Papers.arxiv_2211_01417

universe u

/-! ### 1. Algebraic and Analytic Estimates -/

section AnalyticBounds

/-- Cubic comparison `(1 - ε / 6) * (3 + ε) * (1 - ε / 10) ≥ 3` for `ε ∈ [0, 1]`. -/
theorem three_le_one_sub_div_six_mul_three_add_mul_one_sub_div_ten
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    3 ≤ (1 - ε / 6) * (3 + ε) * (1 - ε / 10) := by
  have hdiff : (1 - ε / 6) * (3 + ε) * (1 - ε / 10) - 3 = ε * (1 - ε) * (12 - ε) / 60 := by ring
  have hnn : 0 ≤ ε * (1 - ε) * (12 - ε) / 60 := by
    have : 0 ≤ 1 - ε := by linarith
    have : 0 ≤ 12 - ε := by linarith
    positivity
  linarith

private lemma inv_nat_le_log_sub_log_pred {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
  have hrhs : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -(m : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp [hm_pos.ne']; ring
  linarith

private lemma sum_Ico_sub_pred (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (f m - f (m - 1)) = f (b - 1) - f (a - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih, Nat.add_sub_cancel]
    ring

/-- Harmonic tail sum bound: for `N ≥ 2` and any `k : ℕ`,
`∑ j ∈ Finset.Ico N k, (j : ℝ)⁻¹ ≤ Real.log k`. -/
theorem sum_Ico_inv_le_log {N k : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Ico N k, (j : ℝ)⁻¹ ≤ Real.log (k : ℝ) := by
  by_cases hNk : k ≤ N
  · rw [Finset.Ico_eq_empty (not_lt.mpr hNk), Finset.sum_empty]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hkpos)
  · have hlt : N < k := lt_of_not_ge hNk
    have hstep : ∑ j ∈ Finset.Ico N k, (j : ℝ)⁻¹ ≤
        ∑ j ∈ Finset.Ico N k, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun j hj ↦ inv_nat_le_log_sub_log_pred (hN.trans (Finset.mem_Ico.mp hj).1)
    have htel := sum_Ico_sub_pred (fun m ↦ Real.log (m : ℝ)) hlt.le
    have hlogN : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N - 1))
    have hlogk : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k - 1 ≤ k))
    linarith

/-- Product bound on the moment-expansion factors under linear growth of `|S_k|`. -/
theorem prod_one_add_three_div_le {S : ℕ → Type u} [∀ k, Fintype (S k)]
    (hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (S k)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ} (hN : 2 ≤ N)
    (hgrow : ∀ k : ℕ, N ≤ k + 1 → (3 + ε) * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (S k) : ℝ))
    (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤
      (4 : ℝ) ^ N * ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) := by
  have h1δ_pos : 0 < 1 - ε / 6 := by linarith
  have hfac_nn : ∀ j : ℕ, 0 ≤ 1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)) := fun j ↦ by
    have : (0 : ℝ) ≤ (Fintype.card (S j) : ℝ) := Nat.cast_nonneg _
    positivity
  have hfac_le4 : ∀ j : ℕ, 1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)) ≤ 4 := fun j ↦ by
    have hcard : (2 : ℝ) ≤ (Fintype.card (S j) : ℝ) := by exact_mod_cast hS2 j
    have hden : (1 : ℝ) ≤ (1 - ε / 6) * (Fintype.card (S j) : ℝ) := by nlinarith
    have hdiv : 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)) ≤ 3 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hprefix_le : ∀ m : ℕ, m ≤ N →
      ∏ j ∈ Finset.range m, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤ (4 : ℝ) ^ N :=
    fun m hm ↦ calc ∏ j ∈ Finset.range m, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)))
        ≤ ∏ _ ∈ Finset.range m, (4 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hfac_nn j) (fun j _ ↦ hfac_le4 j)
      _ = (4 : ℝ) ^ m := by simp
      _ ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm
  by_cases hk : k ≤ N - 1
  · have hrpow : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) (by linarith)
    calc ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)))
        ≤ (4 : ℝ) ^ N * 1 := by simpa using hprefix_le k (by omega)
      _ ≤ (4 : ℝ) ^ N * ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
  · have hsplit : Finset.range k = Finset.range (N - 1) ∪ Finset.Ico (N - 1) k := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - 1)) (Finset.Ico (N - 1) k) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hcoeff : 3 / ((1 - ε / 6) * (3 + ε)) ≤ 1 - ε / 10 :=
      (div_le_iff₀ (by positivity)).mpr (by
        linarith [three_le_one_sub_div_six_mul_three_add_mul_one_sub_div_ten hε0.le hε1])
    have hterm : ∀ j ∈ Finset.Ico (N - 1) k,
        1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)) ≤
          Real.exp ((1 - ε / 10) * ((j + 1 : ℕ) : ℝ)⁻¹) := fun j hj ↦ by
      have hg := hgrow j (by have := (Finset.mem_Ico.mp hj).1; omega)
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hdiv : 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)) ≤
          (1 - ε / 10) * ((j + 1 : ℕ) : ℝ)⁻¹ :=
        calc 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))
            ≤ 3 / ((1 - ε / 6) * ((3 + ε) * ((j + 1 : ℕ) : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hg h1δ_pos.le)
          _ = (3 / ((1 - ε / 6) * (3 + ε))) * ((j + 1 : ℕ) : ℝ)⁻¹ := by
              field_simp [h1δ_pos.ne', (by linarith : 3 + ε ≠ 0), hj_pos.ne']
          _ ≤ (1 - ε / 10) * ((j + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith [Real.add_one_le_exp ((1 - ε / 10) * ((j + 1 : ℕ) : ℝ)⁻¹)]
    have hreindex : ∑ j ∈ Finset.Ico (N - 1) k, ((j + 1 : ℕ) : ℝ)⁻¹ =
        ∑ m ∈ Finset.Ico N (k + 1), (m : ℝ)⁻¹ := by
      have h := Finset.sum_Ico_add (f := fun m : ℕ ↦ (m : ℝ)⁻¹) (N - 1) k 1
      have hN1 : N - 1 + 1 = N := by omega
      simpa only [hN1, add_comm 1] using h
    have htail : ∏ j ∈ Finset.Ico (N - 1) k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤
        ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) :=
      calc ∏ j ∈ Finset.Ico (N - 1) k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)))
          ≤ ∏ j ∈ Finset.Ico (N - 1) k, Real.exp ((1 - ε / 10) * ((j + 1 : ℕ) : ℝ)⁻¹) :=
            Finset.prod_le_prod₀ (fun j _ ↦ hfac_nn j) hterm
        _ = Real.exp ((1 - ε / 10) * ∑ j ∈ Finset.Ico (N - 1) k, ((j + 1 : ℕ) : ℝ)⁻¹) := by
            rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp ((1 - ε / 10) * Real.log ((k + 1 : ℕ) : ℝ)) := by
            rw [hreindex]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Ico_inv_le_log hN)
              (by linarith))
        _ = ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) := by
            rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)), mul_comm]
    exact mul_le_mul (hprefix_le (N - 1) (by omega)) htail
      (Finset.prod_nonneg fun j _ ↦ hfac_nn j) (by positivity)

/-- Tail-sum comparison bounding the constant-distortion moment sum by a `p`-series tail. -/
theorem tail_sum_moment_bound_le {S : ℕ → Type u} [∀ k, Fintype (S k)]
    (hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (S k)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ} (hN : 2 ≤ N)
    (hgrow : ∀ k : ℕ, N ≤ k + 1 → (3 + ε) * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (S k) : ℝ))
    {C : ℕ} (hNC : N ≤ C) (n : ℕ) :
    (1 / (4 * (ε / 6) * (1 - ε / 6))) *
        ∑ k ∈ Finset.Ico C n, ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
          ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤
      (4 : ℝ) ^ N / ε * ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := by
  have h1δ_pos : 0 < 1 - ε / 6 := by linarith
  have hterm : ∀ k ∈ Finset.Ico C n,
      ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
          ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤
        ((4 : ℝ) ^ N / 9) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := fun k hk ↦ by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hg := hgrow k (by have := (Finset.mem_Ico.mp hk).1; omega)
    have hcard_ge : 3 * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (S k) : ℝ) := by nlinarith
    have hinv_le : ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ ≤ (9 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range k,
        (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) :=
      Finset.prod_nonneg fun j _ ↦ by
        have : (0 : ℝ) ≤ (Fintype.card (S j) : ℝ) := Nat.cast_nonneg _; positivity
    have hrpow_eq : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10) =
        ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_add hk1_pos]; congr 1; ring
    calc ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
            ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)))
        ≤ (9 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((4 : ℝ) ^ N * ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10)) :=
          mul_le_mul hinv_le (prod_one_add_three_div_le hS2 hε0 hε1 hN hgrow k) hprod_nn
            (by positivity)
      _ = ((4 : ℝ) ^ N / 9) * ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (1 - ε / 10)) := by
          ring
      _ = ((4 : ℝ) ^ N / 9) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := by rw [hrpow_eq]
  have hsum_le : ∑ k ∈ Finset.Ico C n, ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
        ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) ≤
      ((4 : ℝ) ^ N / 9) * ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hcoeff : (1 / (4 * (ε / 6) * (1 - ε / 6))) * ((4 : ℝ) ^ N / 9) ≤ (4 : ℝ) ^ N / ε :=
    calc (1 / (4 * (ε / 6) * (1 - ε / 6))) * ((4 : ℝ) ^ N / 9)
        = (4 : ℝ) ^ N / (4 * (ε / 6) * (1 - ε / 6) * 9) := by field_simp [hε0.ne', h1δ_pos.ne']
      _ ≤ (4 : ℝ) ^ N / ε := div_le_div_of_nonneg_left (by positivity) hε0 (by nlinarith)
  calc (1 / (4 * (ε / 6) * (1 - ε / 6))) *
          ∑ k ∈ Finset.Ico C n, ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
            ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ)))
      ≤ (1 / (4 * (ε / 6) * (1 - ε / 6))) *
          (((4 : ℝ) ^ N / 9) * ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 / (4 * (ε / 6) * (1 - ε / 6))) * ((4 : ℝ) ^ N / 9)) *
          ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) := by ring
    _ ≤ (4 : ℝ) ^ N / ε * ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) :=
        mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma rpow_neg_one_add_le_sub {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ (k : ℝ) ^ (-α) / α - ((k + 1 : ℕ) : ℝ) ^ (-α) / α := by
  let g : ℝ → ℝ := fun t ↦ -(t ^ (-α)) / α
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (t ^ (-(1 + α))) t := fun t ht ↦ by
    have h2 := ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).neg).div_const α
    have hval : -((-α) * t ^ (-α - 1)) / α = t ^ (-(1 + α)) := by
      rw [show -α - 1 = -(1 + α) by ring]; field_simp [hα.ne']
    rwa [hval] at h2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t ^ (-(1 + α)))
    (by exact_mod_cast Nat.lt_succ_self k : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
    (fun t ht ↦ (hderiv t (lt_of_lt_of_le hk_pos ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (lt_trans hk_pos ht.1))
  rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hle := Real.rpow_le_rpow_of_nonpos (lt_trans hk_pos hc1) hc2.le
    (by linarith : -(1 + α) ≤ 0)
  have hgdiff : g ((k + 1 : ℕ) : ℝ) - g (k : ℝ) =
      (k : ℝ) ^ (-α) / α - ((k + 1 : ℕ) : ℝ) ^ (-α) / α := by dsimp [g]; ring
  linarith

/-- Quantitative `p`-series tail bound via the mean value theorem: for `α > 0` and `C ≥ 1`,
`∑ k ∈ Finset.Ico C n, (k + 1)^(-(1 + α)) ≤ C^(-α) / α`. -/
theorem sum_Ico_rpow_neg_one_add_le {α : ℝ} (hα : 0 < α) {C : ℕ} (hC : 1 ≤ C) (n : ℕ) :
    ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ (C : ℝ) ^ (-α) / α := by
  by_cases hCn : n ≤ C
  · rw [Finset.Ico_eq_empty (not_lt.mpr hCn), Finset.sum_empty]; positivity
  · have hle : C ≤ n := le_of_not_ge hCn
    have htel : ∑ k ∈ Finset.Ico C n, ((k : ℝ) ^ (-α) / α - ((k + 1 : ℕ) : ℝ) ^ (-α) / α) =
        (C : ℝ) ^ (-α) / α - (n : ℝ) ^ (-α) / α := by
      clear hCn
      induction n, hle using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    have hstep : ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤
        ∑ k ∈ Finset.Ico C n, ((k : ℝ) ^ (-α) / α - ((k + 1 : ℕ) : ℝ) ^ (-α) / α) :=
      Finset.sum_le_sum fun k hk ↦ rpow_neg_one_add_le_sub hα (hC.trans (Finset.mem_Ico.mp hk).1)
    have hn_nn : 0 ≤ (n : ℝ) ^ (-α) / α := by positivity
    linarith

end AnalyticBounds

/-! ### 2. Linear-Growth Distortion Theorem -/

section LinearGrowth

/-- Explicit quantitative form of the linear-growth hyperplane-covering theorem: if `|S_k| ≥ 2`
for all `k`, `|S_k| ≥ (3 + ε) * (k + 1)` for `k + 1 ≥ N`, and `C ≥ N` satisfies
`4^N / ε * (C^(-ε/10) / (ε/10)) < 1`, then every finite hyperplane cover of `S_0 × ⋯ × S_{n-1}`
either contains two distinct parallel hyperplanes or contains a hyperplane with all fixed
coordinates strictly below `C`. -/
theorem exists_const_of_linear_growth {S : ℕ → Type u} [∀ k, Fintype (S k)]
    (hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (S k)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ} (hN : 2 ≤ N)
    (hgrow : ∀ k : ℕ, N ≤ k + 1 → (3 + ε) * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (S k) : ℝ))
    {C : ℕ} (hNC : N ≤ C)
    (hC : (4 : ℝ) ^ N / ε * ((C : ℝ) ^ (-(ε / 10)) / (ε / 10)) < 1)
    (n : ℕ) (𝒜 : Finset (BoxCover.Hyperplane (fun i : Fin n ↦ S i.1)))
    (hcov : BoxCover.CoversBox 𝒜) :
    (∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ A₁.Parallel A₂) ∨
      ∃ A ∈ 𝒜, ∀ i ∈ A.fixedCoords, i.1 < C := by
  classical
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hnp_raw, hfar⟩
  have h1δ_pos : 0 < 1 - ε / 6 := by linarith
  have hnp : BoxCover.NoParallel 𝒜 := fun A₁ h₁ A₂ h₂ hne ↦ hnp_raw A₁ h₁ A₂ h₂ hne
  have hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty := fun A hA ↦
    let ⟨i, hi, _⟩ := hfar A hA; ⟨i, hi⟩
  have hmt : ∀ k : ℕ, k < C → BoxCover.roundHyperplanes 𝒜 k = ∅ := fun k hk ↦ by
    ext A
    simp only [BoxCover.mem_roundHyperplanes_iff, Finset.notMem_empty, iff_false, not_and]
    intro hA _ hle; obtain ⟨i, hi, _⟩ := hfar A hA; have := hle i hi; omega
  have hzero : ∀ k : Fin n, k.1 < C →
      BoxCover.distortionExpectation 𝒜 (fun _ ↦ ε / 6) k.1 (Nat.le_of_lt k.2)
        (fun x ↦ (BoxCover.alphaRound 𝒜 k.2 x) ^ 2) = 0 := fun k hk ↦ by
    rw [BoxCover.distortionExpectation_def]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp [BoxCover.alphaRound_eq_zero_of_empty k.2 (hmt k.1 hk) x]
  have hsum_split :
      ∑ k : Fin n, BoxCover.distortionExpectation 𝒜 (fun _ ↦ ε / 6) k.1 (Nat.le_of_lt k.2)
          (fun x ↦ (BoxCover.alphaRound 𝒜 k.2 x) ^ 2) ≤
        ∑ k ∈ Finset.Ico C n, ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
          ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ C ≤ k.1),
      Finset.sum_eq_zero (fun k hk ↦
        hzero k (lt_of_not_ge (Finset.mem_filter.mp hk).2)), add_zero]
    refine (Finset.sum_le_sum fun k _ ↦
      BoxCover.distortionExpectation_alphaRound_sq_le_prod_const
        (fun i ↦ hS2 i.1) 𝒜 hnp (by linarith) (by linarith) k.2).trans_eq ?_
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun k _ ↦ congrArg _ <| Finset.prod_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (BoxCover.Hyperplane.mem_prefixCoords_iff.mp hj))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_trans (Finset.mem_range.mp hj) k.2⟩,
          BoxCover.Hyperplane.mem_prefixCoords_iff.mpr (Finset.mem_range.mp hj), rfl⟩)
        (fun _ _ ↦ rfl))
  have hlt : (1 / (4 * (ε / 6) * (1 - ε / 6))) *
      ∑ k : Fin n, BoxCover.distortionExpectation 𝒜 (fun _ ↦ ε / 6) k.1 (Nat.le_of_lt k.2)
        (fun x ↦ (BoxCover.alphaRound 𝒜 k.2 x) ^ 2) < 1 :=
    calc _ ≤ (1 / (4 * (ε / 6) * (1 - ε / 6))) *
            ∑ k ∈ Finset.Ico C n, ((Fintype.card (S k) : ℝ) ^ 2)⁻¹ *
              ∏ j ∈ Finset.range k, (1 + 3 / ((1 - ε / 6) * (Fintype.card (S j) : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_split (by positivity)
      _ ≤ (4 : ℝ) ^ N / ε * ∑ k ∈ Finset.Ico C n, ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε / 10)) :=
          tail_sum_moment_bound_le hS2 hε0 hε1 hN hgrow hNC n
      _ ≤ (4 : ℝ) ^ N / ε * ((C : ℝ) ^ (-(ε / 10)) / (ε / 10)) :=
          mul_le_mul_of_nonneg_left
            (sum_Ico_rpow_neg_one_add_le (by positivity) (by omega) n) (by positivity)
      _ < 1 := hC
  exact BoxCover.not_coversBox_of_const_distortion_lt_one
    (fun i ↦ hS2 i.1) 𝒜 hne (by linarith) (by linarith) hlt hcov

/-- Linear-growth hyperplane-covering theorem: for any sequence of finite sets `(S_k)` with
`|S_k| ≥ 2` and `liminf_{k → ∞} |S_k| / (k + 1) > 3` in `ℝ≥0∞`, there exists `C : ℕ` such that
every finite hyperplane cover of `S_0 × ⋯ × S_{n-1}` either contains two distinct parallel
hyperplanes or contains a hyperplane with all fixed coordinates strictly below `C`. -/
theorem theorem_GMM {S : ℕ → Type u} [∀ k, Fintype (S k)]
    (hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (S k))
    (hlim : (3 : ENNReal) <
      Filter.liminf (fun k : ℕ ↦ (Fintype.card (S k) : ENNReal) / ((k + 1 : ℕ) : ENNReal))
        Filter.atTop) :
    ∃ C : ℕ, ∀ (n : ℕ) (𝒜 : Finset (BoxCover.Hyperplane (fun i : Fin n ↦ S i.1))),
      BoxCover.CoversBox 𝒜 →
        (∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ A₁.Parallel A₂) ∨
          ∃ A ∈ 𝒜, ∀ i ∈ A.fixedCoords, i.1 < C := by
  obtain ⟨b, hb3, hblim⟩ := exists_between hlim
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hblim
  have hr3 : 3 < b.toReal := by simpa using ENNReal.toReal_strict_mono hb_ne_top hb3
  let ε : ℝ := min 1 (b.toReal - 3)
  have hε0 : 0 < ε := lt_min zero_lt_one (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have h3ε_lt : ENNReal.ofReal (3 + ε) <
      Filter.liminf (fun k : ℕ ↦ (Fintype.card (S k) : ENNReal) / ((k + 1 : ℕ) : ENNReal))
        Filter.atTop :=
    lt_of_le_of_lt (by
      rw [← ENNReal.ofReal_toReal hb_ne_top]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp [ε]; linarith [min_le_right (1 : ℝ) (b.toReal - 3)]))
      hblim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf h3ε_lt)
  let N : ℕ := max 2 (K + 1)
  have hgrow : ∀ k : ℕ, N ≤ k + 1 → (3 + ε) * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (S k) : ℝ) := by
    intro k hkN
    have hkK : K ≤ k := by have : K + 1 ≤ N := le_max_right _ _; omega
    have hmul : ENNReal.ofReal (3 + ε) * ((k + 1 : ℕ) : ENNReal) ≤
        (Fintype.card (S k) : ENNReal) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
        (Or.inl (ENNReal.natCast_ne_top _))).mp (hK k hkK).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
      at hmul
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hmul
  let M : ℝ := (4 : ℝ) ^ N / ε / (ε / 10) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (M ^ (10 / ε))
  let C : ℕ := max N C₀
  have hC_gt : M ^ (10 / ε) < (C : ℝ) := lt_of_lt_of_le hC₀ (by exact_mod_cast le_max_right N C₀)
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_trans (Real.rpow_pos_of_pos hM_pos _) hC_gt
  have hC_pow : M < (C : ℝ) ^ (ε / 10) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hM_pos _).le hC_gt
      (by positivity : 0 < ε / 10)
    rwa [← Real.rpow_mul hM_pos.le, show (10 / ε) * (ε / 10) = 1 by field_simp [hε0.ne'],
      Real.rpow_one] at h1
  have hC_lt : (4 : ℝ) ^ N / ε * ((C : ℝ) ^ (-(ε / 10)) / (ε / 10)) < 1 := by
    rw [show (4 : ℝ) ^ N / ε * ((C : ℝ) ^ (-(ε / 10)) / (ε / 10)) =
        ((4 : ℝ) ^ N / ε / (ε / 10)) / (C : ℝ) ^ (ε / 10) by rw [Real.rpow_neg hC_pos.le]; ring,
      div_lt_one (Real.rpow_pos_of_pos hC_pos _)]
    dsimp [M] at hC_pow; linarith
  exact ⟨C, exists_const_of_linear_growth hS2 hε0 hε1 (le_max_left _ _) hgrow
    (le_max_left _ _) hC_lt⟩

end LinearGrowth

/-! ### 3. Prime Growth Bounds, Square-Free CRT Reduction, and Explicit Thresholds -/

section CoveringSystems

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211]

private def isCandPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
    (1 < p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma isCandPrime_of_prime {p : ℕ} (hp : p.Prime) : isCandPrime p = true := by
  have hm : ∀ q : ℕ, q.Prime → p % q = 0 → p = q := fun q hq h ↦
    ((hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).resolve_left hq.ne_one).symm
  unfold isCandPrime
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
  by_cases h2 : p = 2; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
  by_cases h3 : p = 3; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
  by_cases h5 : p = 5; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))
  by_cases h7 : p = 7; · exact Or.inl (Or.inl (Or.inl (Or.inr h7)))
  by_cases h11 : p = 11; · exact Or.inl (Or.inl (Or.inr h11))
  by_cases h13 : p = 13; · exact Or.inl (Or.inr h13)
  exact Or.inr ⟨⟨⟨⟨⟨⟨hp.one_lt, fun h ↦ h2 (hm 2 (by decide) h)⟩,
    fun h ↦ h3 (hm 3 (by decide) h)⟩, fun h ↦ h5 (hm 5 (by decide) h)⟩,
    fun h ↦ h7 (hm 7 (by decide) h)⟩, fun h ↦ h11 (hm 11 (by decide) h)⟩,
    fun h ↦ h13 (hm 13 (by decide) h)⟩

private lemma mem_smallPrimes_of_cand :
    ∀ a : Fin 14, ∀ b : Fin 16, 16 * a.1 + b.1 < 216 →
      isCandPrime (16 * a.1 + b.1) = true → 16 * a.1 + b.1 ∈ smallPrimes := by decide

private lemma smallPrimes_count_le :
    ∀ k : Fin 24, (smallPrimes.filter (· < 4 * (k.1 + 31))).length ≤ k.1 + 30 := by decide

private lemma le_nth_prime_of_card_filter_le {k m : ℕ}
    (h : ((Finset.range m).filter Nat.Prime).card ≤ k) : m ≤ Nat.nth Nat.Prime k := by
  by_contra hlt
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsub : (Finset.range (k + 1)).image (Nat.nth Nat.Prime) ⊆
      (Finset.range m).filter Nat.Prime := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_le_of_lt (hmono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (lt_of_not_ge hlt)), Nat.prime_nth_prime j⟩
  have hcard : k + 1 ≤ ((Finset.range m).filter Nat.Prime).card := by
    calc k + 1 = ((Finset.range (k + 1)).image (Nat.nth Nat.Prime)).card := by
          rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
      _ ≤ ((Finset.range m).filter Nat.Prime).card := Finset.card_le_card hsub
  omega

/-- Linear lower bound `4 * (k + 1) ≤ p_k` for every prime index `k ≥ 30` (`p_30 = 127 ≥ 124`). -/
theorem four_mul_succ_le_nth_prime_of_thirty_le {k : ℕ} (hk : 30 ≤ k) :
    4 * (k + 1) ≤ Nat.nth Nat.Prime k := by
  by_cases h54 : 54 ≤ k
  · have hexp4 : Real.exp 4 < 55 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
      linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]
    have hlog4 : (4 : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp 4]
      exact Real.log_le_log (Real.exp_pos 4) (by
        have : (55 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 55 ≤ k + 1)
        linarith)
    have hrosser := Nat.rosser_nth_prime_lower_bound k
    have hreal : (4 * (k + 1) : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      have h1 : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [mul_comm (4 : ℝ)]; exact mul_le_mul_of_nonneg_left hlog4 (by positivity)
      push_cast at h1 ⊢; linarith
    exact_mod_cast hreal
  · refine le_nth_prime_of_card_filter_le ?_
    have hsub : (Finset.range (4 * (k + 1))).filter Nat.Prime ⊆
        (smallPrimes.filter (· < 4 * (k + 1))).toFinset := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_lt, hp_pr⟩
      have hp_lt' : p < 4 * (k + 1) := Finset.mem_range.mp hp_lt
      have hp_216 : p < 216 := by omega
      have hmem : p ∈ smallPrimes := by
        have h := mem_smallPrimes_of_cand ⟨p / 16, by omega⟩ ⟨p % 16, Nat.mod_lt _ (by decide)⟩
          (by dsimp; rw [Nat.div_add_mod]; exact hp_216)
          (by dsimp; rw [Nat.div_add_mod]; exact isCandPrime_of_prime hp_pr)
        rwa [Nat.div_add_mod] at h
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hp_lt'⟩)
    calc ((Finset.range (4 * (k + 1))).filter Nat.Prime).card
        ≤ (smallPrimes.filter (· < 4 * (k + 1))).toFinset.card := Finset.card_le_card hsub
      _ ≤ (smallPrimes.filter (· < 4 * (k + 1))).length := List.toFinset_card_le _
      _ ≤ k := by
          have hk' := smallPrimes_count_le ⟨k - 30, by omega⟩
          simpa [show k - 30 + 31 = k + 1 by omega, show k - 30 + 30 = k by omega] using hk'

/-- The sequence of prime-size sets `S_k = Fin (p_k)` satisfies the `liminf > 3` growth hypothesis
of the linear-growth hyperplane-covering theorem in `ℝ≥0∞`. -/
theorem three_lt_liminf_nth_prime_div :
    (3 : ENNReal) <
      Filter.liminf
        (fun k : ℕ ↦ (Fintype.card (Fin (Nat.nth Nat.Prime k)) : ENNReal) /
          ((k + 1 : ℕ) : ENNReal))
        Filter.atTop := by
  have hge4 : (4 : ENNReal) ≤
      Filter.liminf
        (fun k : ℕ ↦ (Fintype.card (Fin (Nat.nth Nat.Prime k)) : ENNReal) /
          ((k + 1 : ℕ) : ENNReal))
        Filter.atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr ⟨30, ?_⟩)
    intro k hk
    rw [Fintype.card_fin, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast four_mul_succ_le_nth_prime_of_thirty_le hk
  exact lt_of_lt_of_le (by norm_num : (3 : ENNReal) < 4) hge4

private noncomputable def classToHyperplane (n : ℕ) (c : Int.CongruenceClass) :
    BoxCover.Hyperplane (fun i : Fin n ↦ Fin (Nat.nth Nat.Prime i.1)) where
  coord i :=
    if Nat.nth Nat.Prime i.1 ∣ c.modulus then
      some ⟨(c.residue % (Nat.nth Nat.Prime i.1 : ℤ)).toNat, by
        have hp_pos : 0 < (Nat.nth Nat.Prime i.1 : ℤ) := by
          exact_mod_cast (Nat.prime_nth_prime i.1).pos
        exact (Int.toNat_lt (Int.emod_nonneg _ hp_pos.ne')).mpr (Int.emod_lt_of_pos _ hp_pos)⟩
    else none

private lemma mem_fixedCoords_classToHyperplane_iff
    (n : ℕ) (c : Int.CongruenceClass) (i : Fin n) :
    i ∈ (classToHyperplane n c).fixedCoords ↔ Nat.nth Nat.Prime i.1 ∣ c.modulus := by
  rw [BoxCover.Hyperplane.mem_fixedCoords_iff]; dsimp [classToHyperplane]; split_ifs <;> simp [*]

private lemma prod_fixedCoords_classToHyperplane {n : ℕ} {c : Int.CongruenceClass}
    (hc_pos : 0 < c.modulus) (hc_sqf : Squarefree c.modulus)
    (hcover : ∀ p : ℕ, p.Prime → p ∣ c.modulus → ∃ i : Fin n, Nat.nth Nat.Prime i.1 = p) :
    ∏ i ∈ (classToHyperplane n c).fixedCoords, Nat.nth Nat.Prime i.1 = c.modulus := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have himg : (classToHyperplane n c).fixedCoords.image (fun i : Fin n ↦ Nat.nth Nat.Prime i.1) =
      c.modulus.primeFactors := by
    ext p
    simp only [Finset.mem_image, mem_fixedCoords_classToHyperplane_iff, Nat.mem_primeFactors,
      ne_eq, hc_pos.ne', not_false_eq_true, and_true]
    exact ⟨fun ⟨i, hdvd, h⟩ ↦ h ▸ ⟨Nat.prime_nth_prime i.1, hdvd⟩,
      fun ⟨hp, hdvd⟩ ↦ let ⟨i, hi⟩ := hcover p hp hdvd; ⟨i, hi ▸ hdvd, hi⟩⟩
  rw [show ∏ i ∈ (classToHyperplane n c).fixedCoords, Nat.nth Nat.Prime i.1 =
      ∏ p ∈ c.modulus.primeFactors, p by
    rw [← himg, Finset.prod_image fun i _ j _ h ↦ Fin.ext (hmono.injective h)]]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc_pos.ne']
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h1 := hc_sqf.natFactorization_le_one p
  have h2 := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hc_pos.ne'
    (Nat.mem_primeFactors.mp hp).2.1
  rw [show c.modulus.factorization p = 1 by omega, pow_one]

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnodup : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hfab : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hfab.symm⟩ hnodup.1
    · exact absurd ⟨a, ha', hfab⟩ hnodup.1
    · exact ih hnodup.2 ha' hb'

private lemma exists_modulus_le_primorial_of_box_bound {C : ℕ}
    (hC : ∀ (n : ℕ)
        (𝒜 : Finset (BoxCover.Hyperplane (fun i : Fin n ↦ Fin (Nat.nth Nat.Prime i.1)))),
      BoxCover.CoversBox 𝒜 →
        (∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ A₁.Parallel A₂) ∨
          ∃ A ∈ 𝒜, ∀ i ∈ A.fixedCoords, i.1 < C)
    (S : List Int.CongruenceClass)
    (hcov : Int.CongruenceClass.IsCoveringSystem S)
    (hnodup : (Int.CongruenceClass.moduli S).Nodup)
    (hsqf : ∀ c ∈ S, Squarefree c.modulus) :
    ∃ c ∈ S, c.modulus ≤ ∏ k ∈ Finset.range C, Nat.nth Nat.Prime k := by
  classical
  rcases (Int.CongruenceClass.isCoveringSystem_iff S).mp hcov with ⟨hpos, hcovInt⟩
  let M : ℕ := Int.CongruenceClass.lcmModuli S
  have hM_pos : 0 < M := Int.CongruenceClass.lcmModuli_pos hpos
  have hcover_prime : ∀ p : ℕ, p.Prime → p ∣ M → ∃ i : Fin M, Nat.nth Nat.Prime i.1 = p := by
    intro p hp hdvd
    have hp_le : p ≤ M := Nat.le_of_dvd hM_pos hdvd
    have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have hlt : Nat.count Nat.Prime p < M := by
      have := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p); omega
    exact ⟨⟨Nat.count Nat.Prime p, hlt⟩, hnth⟩
  let 𝒜 : Finset (BoxCover.Hyperplane (fun i : Fin M ↦ Fin (Nat.nth Nat.Prime i.1))) :=
    S.toFinset.image (classToHyperplane M)
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcov_box : BoxCover.CoversBox 𝒜 := fun x ↦ by
    have hpp : Set.Pairwise (Finset.univ : Finset (Fin M))
        (Function.onFun Nat.Coprime (fun i : Fin M ↦ Nat.nth Nat.Prime i.1)) := fun i _ j _ hij ↦
      (Nat.coprime_primes (Nat.prime_nth_prime i.1) (Nat.prime_nth_prime j.1)).mpr
        (fun h ↦ hij (Fin.ext (hmono.injective h)))
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun i : Fin M ↦ (x i).1)
      (fun i : Fin M ↦ Nat.nth Nat.Prime i.1) Finset.univ
      (fun i _ ↦ (Nat.prime_nth_prime i.1).ne_zero) hpp
    obtain ⟨idx, hidx⟩ := (Int.CongruenceClass.coversAllInt_iff S).mp hcovInt (k : ℤ)
    let c := S.get idx
    refine ⟨classToHyperplane M c, Finset.mem_image_of_mem _
      (List.mem_toFinset.mpr (List.get_mem S idx)), ?_⟩
    rw [BoxCover.Hyperplane.mem_iff]
    intro i y hy
    dsimp [classToHyperplane] at hy
    split_ifs at hy with hdvd
    · rw [Option.mem_def, Option.some.injEq] at hy
      have hmod_p : (k : ℤ) ≡ c.residue [ZMOD (Nat.nth Nat.Prime i.1 : ℤ)] :=
        ((Int.CongruenceClass.covers_iff c (k : ℤ)).mp hidx).of_dvd (Int.ofNat_dvd.mpr hdvd)
      have hcrt : k % Nat.nth Nat.Prime i.1 = (x i).1 :=
        Eq.trans (hk i (Finset.mem_univ i)) (Nat.mod_eq_of_lt (x i).2)
      have hp_pos : (0 : ℤ) < (Nat.nth Nat.Prime i.1 : ℤ) := by
        exact_mod_cast (Nat.prime_nth_prime i.1).pos
      have hy_val : (y.1 : ℤ) = c.residue % (Nat.nth Nat.Prime i.1 : ℤ) := by
        rw [← hy]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp_pos.ne')
      exact Fin.ext (Int.natCast_inj.mp (by rw [← hcrt, Int.natCast_emod, hy_val]; exact hmod_p))
    · simp at hy
  have hno_par : ¬ (∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ A₁.Parallel A₂) := by
    rintro ⟨A₁, hA₁, A₂, hA₂, hne, hpar⟩
    rcases Finset.mem_image.mp hA₁ with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨c₂, hc₂, rfl⟩
    have hc₁S := List.mem_toFinset.mp hc₁; have hc₂S := List.mem_toFinset.mp hc₂
    have hm_eq : c₁.modulus = c₂.modulus := by
      rw [← prod_fixedCoords_classToHyperplane (hpos c₁ hc₁S) (hsqf c₁ hc₁S)
            (fun p hp h ↦ hcover_prime p hp (h.trans (Int.CongruenceClass.dvd_lcmModuli hc₁S))),
          ← prod_fixedCoords_classToHyperplane (hpos c₂ hc₂S) (hsqf c₂ hc₂S)
            (fun p hp h ↦ hcover_prime p hp (h.trans (Int.CongruenceClass.dvd_lcmModuli hc₂S))),
          (BoxCover.Hyperplane.parallel_iff _ _).mp hpar]
    rw [Int.CongruenceClass.moduli_def] at hnodup
    exact hne (congrArg (classToHyperplane M) (eq_of_nodup_map hnodup hc₁S hc₂S hm_eq))
  rcases hC M 𝒜 hcov_box with hpar | ⟨A, hA, hltC⟩
  · exact absurd hpar hno_par
  · rcases Finset.mem_image.mp hA with ⟨c, hc, rfl⟩
    have hcS := List.mem_toFinset.mp hc
    refine ⟨c, hcS, Nat.le_of_dvd (Finset.prod_pos fun k _ ↦ (Nat.prime_nth_prime k).pos) ?_⟩
    rw [← prod_fixedCoords_classToHyperplane (hpos c hcS) (hsqf c hcS)
      (fun p hp h ↦ hcover_prime p hp (h.trans (Int.CongruenceClass.dvd_lcmModuli hcS))),
      ← Finset.prod_image (f := Nat.nth Nat.Prime) (fun i _ j _ h ↦ Fin.ext h)]
    exact Finset.prod_dvd_prod_of_subset _ _ (Nat.nth Nat.Prime) fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (hltC i hi)

/-- Square-free minimum modulus theorem: there exists an absolute constant `B` such that every
covering system of the integers with distinct square-free moduli contains a congruence class of
modulus at most `B`. -/
theorem corollary_MM :
    ∃ B : ℕ, ∀ S : List Int.CongruenceClass,
      Int.CongruenceClass.IsCoveringSystem S →
      (Int.CongruenceClass.moduli S).Nodup →
      (∀ c ∈ S, Squarefree c.modulus) →
      ∃ c ∈ S, c.modulus ≤ B := by
  have hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (Fin (Nat.nth Nat.Prime k)) := fun k ↦ by
    rw [Fintype.card_fin]; exact (Nat.prime_nth_prime k).two_le
  obtain ⟨C, hC⟩ := theorem_GMM hS2 three_lt_liminf_nth_prime_div
  exact ⟨∏ k ∈ Finset.range C, Nat.nth Nat.Prime k,
    fun S hcov hnodup hsqf ↦ exists_modulus_le_primorial_of_box_bound hC S hcov hnodup hsqf⟩

/-- Explicit quantitative square-free minimum modulus bound obtained with `ε = 1`, `N = 31`, and
`C = 10^200`: every covering system of the integers with distinct square-free moduli has a
congruence class of modulus at most `∏_{k < 10^200} p_k`. -/
theorem remark51_explicit_squarefree_bound (S : List Int.CongruenceClass)
    (hcov : Int.CongruenceClass.IsCoveringSystem S)
    (hnodup : (Int.CongruenceClass.moduli S).Nodup)
    (hsqf : ∀ c ∈ S, Squarefree c.modulus) :
    ∃ c ∈ S, c.modulus ≤ ∏ k ∈ Finset.range (10 ^ 200), Nat.nth Nat.Prime k := by
  have hS2 : ∀ k : ℕ, 2 ≤ Fintype.card (Fin (Nat.nth Nat.Prime k)) := fun k ↦ by
    rw [Fintype.card_fin]; exact (Nat.prime_nth_prime k).two_le
  have hgrow : ∀ k : ℕ, 31 ≤ k + 1 →
      (3 + (1 : ℝ)) * ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card (Fin (Nat.nth Nat.Prime k)) : ℝ) := by
    intro k hk
    rw [Fintype.card_fin]
    have hreal : ((4 * (k + 1) : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast four_mul_succ_le_nth_prime_of_thirty_le (by omega : 30 ≤ k)
    push_cast at hreal ⊢; linarith
  have hC_lt : (4 : ℝ) ^ 31 / 1 *
      ((((10 ^ 200 : ℕ) : ℝ) ^ (-((1 : ℝ) / 10))) / ((1 : ℝ) / 10)) < 1 := by
    have hbase : ((10 ^ 200 : ℕ) : ℝ) = ((10 : ℝ) ^ 20) ^ ((10 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_mul]; norm_num
    have hpow : (((10 ^ 200 : ℕ) : ℝ) ^ (-((1 : ℝ) / 10))) = ((10 : ℝ) ^ 20)⁻¹ := by
      rw [hbase, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
    rw [hpow]; norm_num
  exact exists_modulus_le_primorial_of_box_bound
    (exists_const_of_linear_growth hS2 zero_lt_one le_rfl (by omega : 2 ≤ 31) hgrow
      (by norm_num : 31 ≤ 10 ^ 200) hC_lt) S hcov hnodup hsqf

end CoveringSystems

/-! ### 4. Concrete Square-Free Covering System Witness -/

section NonVacuity

/-- Concrete covering system of `ℤ` with `14` distinct square-free moduli dividing `210`. -/
def squarefreeCoveringSystem210 : List Int.CongruenceClass :=
  [⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨1, 6⟩, ⟨0, 7⟩, ⟨1, 10⟩, ⟨1, 14⟩, ⟨2, 15⟩, ⟨2, 21⟩, ⟨23, 30⟩,
   ⟨4, 35⟩, ⟨5, 42⟩, ⟨59, 70⟩, ⟨104, 105⟩]

/-- Definitional unfolding of `squarefreeCoveringSystem210`. -/
lemma squarefreeCoveringSystem210_def :
    squarefreeCoveringSystem210 =
      [⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨1, 6⟩, ⟨0, 7⟩, ⟨1, 10⟩, ⟨1, 14⟩, ⟨2, 15⟩, ⟨2, 21⟩, ⟨23, 30⟩,
       ⟨4, 35⟩, ⟨5, 42⟩, ⟨59, 70⟩, ⟨104, 105⟩] := by
  unfold squarefreeCoveringSystem210; rfl

private lemma coversAllGrid_squarefreeCoveringSystem210 :
    ∀ q : Fin 14, ∀ r : Fin 15, ∃ i : Fin squarefreeCoveringSystem210.length,
      (squarefreeCoveringSystem210.get i).Covers ((15 * q.1 + r.1 : ℕ) : ℤ) := by
  rw [squarefreeCoveringSystem210_def]; decide

private lemma dvd_210_squarefreeCoveringSystem210 :
    ∀ c ∈ squarefreeCoveringSystem210, c.modulus ∣ 210 := by
  rw [squarefreeCoveringSystem210_def]; decide

private lemma squarefree_210 : Squarefree (210 : ℕ) := by
  have h23 : Squarefree (2 * 3 : ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩
  have h65 : Squarefree ((2 * 3) * 5 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime (2 * 3) 5)).mpr
      ⟨h23, (by decide : Nat.Prime 5).squarefree⟩
  exact (Nat.squarefree_mul (by decide : Nat.Coprime ((2 * 3) * 5) 7)).mpr
    ⟨h65, (by decide : Nat.Prime 7).squarefree⟩

/-- `squarefreeCoveringSystem210` is a valid covering system of `ℤ`. -/
theorem isCoveringSystem_squarefreeCoveringSystem210 :
    Int.CongruenceClass.IsCoveringSystem squarefreeCoveringSystem210 := by
  rw [Int.CongruenceClass.isCoveringSystem_iff]
  refine ⟨by rw [squarefreeCoveringSystem210_def]; decide, ?_⟩
  rw [Int.CongruenceClass.coversAllInt_iff]
  intro z
  have hlt : (z % (210 : ℤ)).toNat < 210 :=
    (Int.toNat_lt (Int.emod_nonneg z (by decide))).mpr (Int.emod_lt_of_pos z (by decide))
  let m : ℕ := (z % (210 : ℤ)).toNat
  obtain ⟨i, hi⟩ := coversAllGrid_squarefreeCoveringSystem210 ⟨m / 15, by omega⟩
    ⟨m % 15, Nat.mod_lt _ (by decide)⟩
  rw [Nat.div_add_mod] at hi
  exact ⟨i, (Int.CongruenceClass.covers_emod_toNat_iff (by decide : 0 < 210)
    (dvd_210_squarefreeCoveringSystem210 _ (List.get_mem _ i)) z).mp hi⟩

/-- All `14` moduli of `squarefreeCoveringSystem210` are pairwise distinct. -/
theorem nodup_moduli_squarefreeCoveringSystem210 :
    (Int.CongruenceClass.moduli squarefreeCoveringSystem210).Nodup := by
  rw [Int.CongruenceClass.moduli_def, squarefreeCoveringSystem210_def]; decide

/-- Every modulus of `squarefreeCoveringSystem210` is square-free. -/
theorem squarefree_squarefreeCoveringSystem210 :
    ∀ c ∈ squarefreeCoveringSystem210, Squarefree c.modulus :=
  fun c hc ↦ squarefree_210.squarefree_of_dvd (dvd_210_squarefreeCoveringSystem210 c hc)

/-- Every modulus of `squarefreeCoveringSystem210` is at least `2`. -/
theorem two_le_modulus_squarefreeCoveringSystem210 :
    ∀ c ∈ squarefreeCoveringSystem210, 2 ≤ c.modulus := by
  rw [squarefreeCoveringSystem210_def]; decide

/-- Concrete non-vacuity witness instantiating `theorem_GMM` on `S_k = Fin p_k`. -/
example :
    ∃ C : ℕ, ∀ (n : ℕ)
      (𝒜 : Finset (BoxCover.Hyperplane (fun i : Fin n ↦ Fin (Nat.nth Nat.Prime i.1)))),
      BoxCover.CoversBox 𝒜 →
        (∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ A₁.Parallel A₂) ∨
          ∃ A ∈ 𝒜, ∀ i ∈ A.fixedCoords, i.1 < C :=
  theorem_GMM (fun k ↦ by rw [Fintype.card_fin]; exact (Nat.prime_nth_prime k).two_le)
    three_lt_liminf_nth_prime_div

/-- Concrete non-vacuity witness instantiating `corollary_MM` on `squarefreeCoveringSystem210`. -/
example : ∃ B : ℕ, ∃ c ∈ squarefreeCoveringSystem210, c.modulus ≤ B := by
  obtain ⟨B, hB⟩ := corollary_MM
  exact ⟨B, hB squarefreeCoveringSystem210 isCoveringSystem_squarefreeCoveringSystem210
    nodup_moduli_squarefreeCoveringSystem210 squarefree_squarefreeCoveringSystem210⟩

end NonVacuity

end Papers.arxiv_2211_01417
