module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Hypergeometric Degree Elevation and Bernstein Polynomial Identities

This module defines dyadic grid sizes `dyadicSize`, binomial point masses `binomProb`, Bernstein
expectations `bernEval`, and the hypergeometric degree-elevation operator `hgAvg`, and proves the
exact variance, `L¹` concentration, and Hoeffding tail bounds needed for the Nacu–Peres dyadic
Bernstein-envelope construction.

## Main definitions

* `Papers.arxiv_2211_04981.BernsteinEnvelope.dyadicSize`, `binomProb`, `bernEval`: dyadic grid
  sizes `n₀ * 2 ^ m`, binomial point masses, and Bernstein polynomial evaluations.
* `Papers.arxiv_2211_04981.BernsteinEnvelope.hgWeight`, `hgAvg`: hypergeometric degree-elevation
  weights and operator lifting functions on `{0, …, n}` to `{0, …, 2n}`.

## Main results

* `hgAvg_sq_sub_le` and `hgAvg_l1_le`: exact hypergeometric second-moment bound `≤ n / 4` and
  `L¹` deviation `≤ 1 / (2 * √n)`.
* `hgWeight_tail_le`: hypergeometric Hoeffding tail bound `≤ 2 * (2n + 1) * exp(-2 n t^2)` via
  `Cslib.choose_mul_pow_le_mode` and `Cslib.sum_filter_le_abs_sub_choose_mul_pow_le`.
* `bernEval_hgAvg`: exact invariance `bernEval (2 * n) (hgAvg n h) p = bernEval n h p`.
* `pascal_conv_step`: one-step Pascal convolution identity for binomial-weighted sums.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2211_04981

namespace BernsteinEnvelope

/-! ### Binomial probabilities and Bernstein polynomial evaluation -/

/-- Dyadic grid size `n₀ * 2 ^ m` at stage `m`. -/
@[expose] def dyadicSize (n₀ m : ℕ) : ℕ :=
  n₀ * 2 ^ m

/-- Binomial point mass `C(n, k) * p ^ k * (1 - p) ^ (n - k)`. -/
@[expose] def binomProb (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Bernstein expectation `∑_{k=0}^n binomProb n p k * h k`. -/
@[expose] def bernEval (n : ℕ) (h : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), binomProb n p k * h k

/-- Hypergeometric degree-elevation weight `C(n, i) * C(n, k - i) / C(2n, k)` for `i ≤ k`. -/
@[expose] noncomputable def hgWeight (n k i : ℕ) : ℝ :=
  if i ≤ k then (n.choose i : ℝ) * (n.choose (k - i) : ℝ) / ((2 * n).choose k : ℝ) else 0

/-- Hypergeometric degree-elevation operator lifting a function on `{0, …, n}` to `{0, …, 2n}`. -/
@[expose] noncomputable def hgAvg (n : ℕ) (h : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), hgWeight n k i * h i

theorem dyadicSize_eq_mul_two_pow (n₀ m : ℕ) : dyadicSize n₀ m = n₀ * 2 ^ m := rfl

theorem dyadicSize_zero (n₀ : ℕ) : dyadicSize n₀ 0 = n₀ := by
  simp [dyadicSize]

theorem le_dyadicSize (n₀ m : ℕ) : n₀ ≤ dyadicSize n₀ m :=
  Nat.le_mul_of_pos_right n₀ (Nat.one_le_pow m 2 (by norm_num))

theorem binomProb_eq_choose_mul (n : ℕ) (p : ℝ) (k : ℕ) :
    binomProb n p k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := rfl

theorem binomProb_zero_zero (p : ℝ) : binomProb 0 p 0 = 1 := by
  simp [binomProb]

theorem binomProb_eq_zero_of_lt {n k : ℕ} (h : n < k) (p : ℝ) : binomProb n p k = 0 := by
  simp [binomProb, Nat.choose_eq_zero_of_lt h]

theorem bernEval_eq_sum (n : ℕ) (h : ℕ → ℝ) (p : ℝ) :
    bernEval n h p = ∑ k ∈ range (n + 1), binomProb n p k * h k := rfl

theorem bernEval_sub (n : ℕ) (f g : ℕ → ℝ) (p : ℝ) :
    bernEval n (fun k ↦ f k - g k) p = bernEval n f p - bernEval n g p := by
  simp [bernEval, mul_sub, sum_sub_distrib]

theorem hgWeight_eq_ite (n k i : ℕ) :
    hgWeight n k i =
      if i ≤ k then (n.choose i : ℝ) * (n.choose (k - i) : ℝ) / ((2 * n).choose k : ℝ)
      else 0 := rfl

theorem hgWeight_eq_zero_of_gt {n k i : ℕ} (h : ¬ i ≤ k) : hgWeight n k i = 0 := by
  simp [hgWeight, h]

theorem hgAvg_eq_sum (n : ℕ) (h : ℕ → ℝ) (k : ℕ) :
    hgAvg n h k = ∑ i ∈ range (n + 1), hgWeight n k i * h i := rfl

theorem dyadicSize_pos {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (m : ℕ) : 1 ≤ dyadicSize n₀ m := by
  dsimp [dyadicSize]
  exact Nat.mul_le_mul hn₀ (Nat.one_le_pow m 2 (by norm_num))

theorem dyadicSize_succ (n₀ m : ℕ) : dyadicSize n₀ (m + 1) = 2 * dyadicSize n₀ m := by
  dsimp [dyadicSize]; ring

theorem binomProb_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomProb n p k := by
  dsimp [binomProb]
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

theorem sum_binomProb_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomProb n p k = 1 :=
  Cslib.sum_choose_mul_pow_eq_one n p

theorem binomProb_le_one {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk : k ≤ n) :
    binomProb n p k ≤ 1 := by
  rw [← sum_binomProb_eq_one n p]
  exact single_le_sum (f := binomProb n p) (fun j _ ↦ binomProb_nonneg hp0 hp1)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem bernEval_const (n : ℕ) (c p : ℝ) : bernEval n (fun _ ↦ c) p = c := by
  simp [bernEval, ← sum_mul, sum_binomProb_eq_one]

theorem bernEval_linear (n : ℕ) (p : ℝ) :
    bernEval n (fun k ↦ (k : ℝ)) p = (n : ℝ) * p := by
  cases n with
  | zero => simp [bernEval, binomProb]
  | succ n =>
    rw [bernEval, sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ k ∈ range (n + 1),
        binomProb (n + 1) p (k + 1) * ((k + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have hch : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        linarith [Nat.add_one_mul_choose_eq n k]
      have hchR : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
      dsimp [binomProb]
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']
      calc
        ((n + 1).choose (k + 1) : ℝ) * (p * p ^ k) * (1 - p) ^ (n - k) * ((k + 1 : ℕ) : ℝ)
            = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) *
                (p * p ^ k * (1 - p) ^ (n - k)) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) * (p * p ^ k * (1 - p) ^ (n - k)) := by
              rw [hchR]
        _ = ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    rw [sum_congr rfl hterm, ← mul_sum, Cslib.sum_choose_mul_pow_eq_one, mul_one]

theorem bernEval_div (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    bernEval n (fun k ↦ (k : ℝ) / n) p = p := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [bernEval, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [show (∑ k ∈ range (n + 1), binomProb n p k * (k : ℝ)) = (n : ℝ) * p from
    bernEval_linear n p]
  field_simp [hn0]

/-! ### Hypergeometric identities, `L¹` deviation, and Hoeffding tail -/

theorem hgWeight_nonneg (n k i : ℕ) : 0 ≤ hgWeight n k i := by
  dsimp [hgWeight]
  split_ifs <;> positivity

theorem hgWeight_symm {n k i : ℕ} (hi : i ≤ k) : hgWeight n k (k - i) = hgWeight n k i := by
  have hki : k - i ≤ k := Nat.sub_le k i
  simp only [hgWeight, hi, hki, ↓reduceIte, Nat.sub_sub_self hi]
  ring

private theorem sum_choose_vandermonde (n k : ℕ) :
    ∑ i ∈ range (n + 1), (if i ≤ k then n.choose i * n.choose (k - i) else 0) =
      (2 * n).choose k := by
  have hv := Nat.add_choose_eq n n k
  rw [show n + n = 2 * n by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ n.choose a * n.choose b) k] at hv
  rw [hv]
  by_cases hkn : k ≤ n
  · rw [← sum_subset (range_mono (Nat.succ_le_succ hkn))]
    · refine sum_congr rfl fun i hi ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hi)]
    · intro i _ hi
      simp [show ¬ i ≤ k by intro h; exact hi (mem_range.mpr (Nat.lt_succ_of_le h))]
  · rw [← sum_subset (range_mono (show n + 1 ≤ k + 1 by omega))]
    · refine sum_congr rfl fun i hi ↦ by
        simp [show i ≤ k by have := mem_range.mp hi; omega]
    · intro i _ hi
      have hgt : n < i := by by_contra h; exact hi (mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt hgt]

theorem sum_hgWeight_eq_one {n k : ℕ} (hk : k ≤ 2 * n) :
    ∑ i ∈ range (n + 1), hgWeight n k i = 1 := by
  have hpos : (0 : ℝ) < ((2 * n).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hsum : ∑ i ∈ range (n + 1), hgWeight n k i =
      (∑ i ∈ range (n + 1), if i ≤ k then (n.choose i : ℝ) * (n.choose (k - i) : ℝ) else 0) /
        ((2 * n).choose k : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [hgWeight]; split_ifs <;> simp
  rw [hsum]
  have hv : ∑ i ∈ range (n + 1), (if i ≤ k then (n.choose i : ℝ) * (n.choose (k - i) : ℝ) else 0) =
      ((2 * n).choose k : ℝ) := by
    have hcast : ((∑ i ∈ range (n + 1),
        if i ≤ k then n.choose i * n.choose (k - i) else 0 : ℕ) : ℝ) = ((2 * n).choose k : ℝ) := by
      exact_mod_cast sum_choose_vandermonde n k
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero] using hcast
  rw [hv, div_self hpos.ne']

theorem hgAvg_const {n k : ℕ} (hk : k ≤ 2 * n) (c : ℝ) :
    hgAvg n (fun _ ↦ c) k = c := by
  simp [hgAvg, ← sum_mul, sum_hgWeight_eq_one hk]

theorem hgAvg_add (n : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    hgAvg n (fun i ↦ f i + g i) k = hgAvg n f k + hgAvg n g k := by
  simp [hgAvg, mul_add, sum_add_distrib]

theorem hgAvg_sub (n : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    hgAvg n (fun i ↦ f i - g i) k = hgAvg n f k - hgAvg n g k := by
  simp [hgAvg, mul_sub, sum_sub_distrib]

theorem hgAvg_mul_const (n : ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    hgAvg n (fun i ↦ c * f i) k = c * hgAvg n f k := by
  simp only [hgAvg, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_; ring

theorem hgAvg_mono {n k : ℕ} {f g : ℕ → ℝ} (hfg : ∀ i ≤ n, f i ≤ g i) :
    hgAvg n f k ≤ hgAvg n g k :=
  sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (hfg i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (hgWeight_nonneg n k i)

private theorem sum_hgWeight_range_eq (n k : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), hgWeight n k i * g i =
      ∑ i ∈ range (k + 1), hgWeight n k i * g i := by
  by_cases hkn : k ≤ n
  · rw [← sum_subset (range_mono (Nat.succ_le_succ hkn))]
    intro i _ hi
    simp [hgWeight, show ¬ i ≤ k by intro h; exact hi (mem_range.mpr (Nat.lt_succ_of_le h))]
  · rw [sum_subset (range_mono (show n + 1 ≤ k + 1 by omega))]
    intro i _ hi
    have hgt : n < i := by by_contra h; exact hi (mem_range.mpr (by omega))
    simp [hgWeight, Nat.choose_eq_zero_of_lt hgt]

theorem hgAvg_linear {n k : ℕ} (hk : k ≤ 2 * n) :
    hgAvg n (fun i ↦ (i : ℝ)) k = (k : ℝ) / 2 := by
  dsimp [hgAvg]
  rw [sum_hgWeight_range_eq]
  have hrev : ∑ i ∈ range (k + 1), hgWeight n k i * (i : ℝ) =
      ∑ i ∈ range (k + 1), hgWeight n k i * ((k : ℝ) - (i : ℝ)) := by
    rw [← sum_range_reflect (fun i ↦ hgWeight n k i * (i : ℝ)) (k + 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show k + 1 - 1 - i = k - i by omega, hgWeight_symm hik, Nat.cast_sub hik]
  have hsum1 : ∑ i ∈ range (k + 1), hgWeight n k i = 1 := by
    have := sum_hgWeight_range_eq n k (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at this
    rw [← this, sum_hgWeight_eq_one hk]
  have h2 : 2 * ∑ i ∈ range (k + 1), hgWeight n k i * (i : ℝ) = (k : ℝ) := by
    calc
      2 * ∑ i ∈ range (k + 1), hgWeight n k i * (i : ℝ)
          = (∑ i ∈ range (k + 1), hgWeight n k i * (i : ℝ)) +
              (∑ i ∈ range (k + 1), hgWeight n k i * ((k : ℝ) - (i : ℝ))) := by
            rw [← hrev]; ring
      _ = ∑ i ∈ range (k + 1), hgWeight n k i * (k : ℝ) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ ?_; ring
      _ = (k : ℝ) := by rw [← sum_mul, hsum1, one_mul]
  linarith

private theorem sum_fall2_choose (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∑ i ∈ range (n + 1), (if i ≤ k then i * (i - 1) * n.choose i * n.choose (k - i) else 0) =
      n * (n - 1) * (2 * n - 2).choose (k - 2) := by
  have hv := Nat.add_choose_eq (n - 2) n (k - 2)
  rw [show n - 2 + n = 2 * n - 2 by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (n - 2).choose a * n.choose b)
      (k - 2)] at hv
  have hrew : ∑ i ∈ range (n + 1),
        (if i ≤ k then i * (i - 1) * n.choose i * n.choose (k - i) else 0) =
      n * (n - 1) * ∑ j ∈ range (n - 2 + 1),
        (if j ≤ k - 2 then (n - 2).choose j * n.choose (k - 2 - j) else 0) := by
    rw [mul_sum]
    have hsplit : n + 1 = 2 + (n - 2 + 1) := by omega
    rw [hsplit, sum_range_add]
    have h01 : ∑ i ∈ range 2,
        (if i ≤ k then i * (i - 1) * n.choose i * n.choose (k - i) else 0) = 0 := by
      simp [sum_range_succ]
    rw [h01, zero_add]
    refine sum_congr rfl fun j _ ↦ ?_
    have hle : 2 + j ≤ k ↔ j ≤ k - 2 := by omega
    by_cases hj : j ≤ k - 2
    · have hj' : 2 + j ≤ k := hle.mpr hj
      simp only [hj, hj', ↓reduceIte]
      have h1 : (j + 2) * n.choose (j + 2) = n * (n - 1).choose (j + 1) := by
        have := Nat.add_one_mul_choose_eq (n - 1) (j + 1)
        rw [show n - 1 + 1 = n by omega] at this
        linarith
      have h2 : (j + 1) * (n - 1).choose (j + 1) = (n - 1) * (n - 2).choose j := by
        have := Nat.add_one_mul_choose_eq (n - 2) j
        rw [show n - 2 + 1 = n - 1 by omega] at this
        linarith
      have h3 : (j + 2) * (j + 1) * n.choose (j + 2) = n * (n - 1) * (n - 2).choose j := by
        calc
          (j + 2) * (j + 1) * n.choose (j + 2)
              = (j + 1) * ((j + 2) * n.choose (j + 2)) := by ring
          _ = (j + 1) * (n * (n - 1).choose (j + 1)) := by rw [h1]
          _ = n * ((j + 1) * (n - 1).choose (j + 1)) := by ring
          _ = n * ((n - 1) * (n - 2).choose j) := by rw [h2]
          _ = n * (n - 1) * (n - 2).choose j := by ring
      rw [show 2 + j = j + 2 by omega, show j + 2 - 1 = j + 1 by omega,
        show k - (j + 2) = k - 2 - j by omega, h3]
      ring
    · simp [hj, show ¬ 2 + j ≤ k by omega]
  rw [hrew, hv]
  congr 1
  by_cases hkn : k - 2 ≤ n - 2
  · rw [← sum_subset (range_mono (Nat.succ_le_succ hkn))]
    · refine sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hj)]
    · intro j _ hj
      simp [show ¬ j ≤ k - 2 by intro h; exact hj (mem_range.mpr (Nat.lt_succ_of_le h))]
  · rw [← sum_subset (range_mono (show n - 2 + 1 ≤ k - 2 + 1 by omega))]
    · refine sum_congr rfl fun j hj ↦ by
        simp [show j ≤ k - 2 by have := mem_range.mp hj; omega]
    · intro j _ hj
      have hgt : n - 2 < j := by by_contra h; exact hj (mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt hgt]

theorem hgAvg_sq_sub_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2 ≤ (n : ℝ) / 4 := by
  by_cases hsmall : n < 2 ∨ k < 2
  · have hpt : ∀ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2 ≤
        hgWeight n k i * ((n : ℝ) / 4) := by
      intro i hi
      by_cases hw : hgWeight n k i = 0
      · simp [hw]
      · have hik : i ≤ k := by
          by_contra h
          exact hw (by simp [hgWeight, h])
        have hkin : k - i ≤ n := by
          by_contra h
          have hz : n.choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          exact hw (by simp [hgWeight, hik, hz])
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        refine mul_le_mul_of_nonneg_left ?_ (hgWeight_nonneg n k i)
        rcases hsmall with hn1 | hk1
        · have hn_eq : n = 1 := by omega
          subst hn_eq
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
            first | (exfalso; omega) | norm_num
        · have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hsq : ((i : ℝ) - (k : ℝ) / 2) ^ 2 ≤ 1 / 4 := by
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
              rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
              first | (exfalso; omega) | norm_num
          linarith
    calc
      ∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2
          ≤ ∑ i ∈ range (n + 1), hgWeight n k i * ((n : ℝ) / 4) := sum_le_sum hpt
      _ = (∑ i ∈ range (n + 1), hgWeight n k i) * ((n : ℝ) / 4) := (sum_mul ..).symm
      _ = (n : ℝ) / 4 := by rw [sum_hgWeight_eq_one hk, one_mul]
  · push Not at hsmall
    obtain ⟨hn2, hk2⟩ := hsmall
    have hch_pos : (0 : ℝ) < ((2 * n).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hfall_id : k * (k - 1) * (2 * n).choose k =
        (2 * n) * (2 * n - 1) * (2 * n - 2).choose (k - 2) := by
      have h1 : k * (2 * n).choose k = (2 * n) * (2 * n - 1).choose (k - 1) := by
        have := Nat.add_one_mul_choose_eq (2 * n - 1) (k - 1)
        rw [show 2 * n - 1 + 1 = 2 * n by omega, show k - 1 + 1 = k by omega] at this
        linarith
      have h2 : (k - 1) * (2 * n - 1).choose (k - 1) =
          (2 * n - 1) * (2 * n - 2).choose (k - 2) := by
        have := Nat.add_one_mul_choose_eq (2 * n - 2) (k - 2)
        rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
        linarith
      calc
        k * (k - 1) * (2 * n).choose k = (k - 1) * (k * (2 * n).choose k) := by ring
        _ = (k - 1) * ((2 * n) * (2 * n - 1).choose (k - 1)) := by rw [h1]
        _ = (2 * n) * ((k - 1) * (2 * n - 1).choose (k - 1)) := by ring
        _ = (2 * n) * ((2 * n - 1) * (2 * n - 2).choose (k - 2)) := by rw [h2]
        _ = (2 * n) * (2 * n - 1) * (2 * n - 2).choose (k - 2) := by ring
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    have hfall : ∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) * ((i : ℝ) - 1)) =
        ((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)) := by
      have hsum_R : ∑ i ∈ range (n + 1),
          (if i ≤ k then ((i : ℝ) * ((i : ℝ) - 1)) * (n.choose i : ℝ) * (n.choose (k - i) : ℝ)
            else 0) =
          (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - 2).choose (k - 2) : ℝ) := by
        have hcast : ((∑ i ∈ range (n + 1),
            if i ≤ k then i * (i - 1) * n.choose i * n.choose (k - i) else 0 : ℕ) : ℝ) =
            ((n * (n - 1) * (2 * n - 2).choose (k - 2) : ℕ) : ℝ) := by
          exact_mod_cast sum_fall2_choose n k hn2 hk2
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one] at hcast
        rw [← hcast]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i ≤ k
        · simp only [hik, ↓reduceIte, Nat.cast_mul]
          cases i with
          | zero => simp
          | succ i => simp
        · simp [hik]
      have hdiv : ∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) * ((i : ℝ) - 1)) =
          (n : ℝ) * ((n : ℝ) - 1) * ((2 * n - 2).choose (k - 2) : ℝ) / ((2 * n).choose k : ℝ) := by
        rw [← hsum_R, sum_div]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp [hgWeight]; split_ifs <;> ring
      rw [hdiv]
      have hfall_R : (k : ℝ) * ((k : ℝ) - 1) * ((2 * n).choose k : ℝ) =
          (2 * (n : ℝ)) * (2 * (n : ℝ) - 1) * ((2 * n - 2).choose (k - 2) : ℝ) := by
        have hc : ((k * (k - 1) * (2 * n).choose k : ℕ) : ℝ) =
            ((2 * n * (2 * n - 1) * (2 * n - 2).choose (k - 2) : ℕ) : ℝ) := by
          exact_mod_cast hfall_id
        simpa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ 2 * n)] using hc
      rw [div_eq_div_iff hch_pos.ne' (by positivity)]
      nlinarith [hfall_R]
    have hexpand : ∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2 =
        (∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) * ((i : ℝ) - 1))) +
        (1 - (k : ℝ)) * (∑ i ∈ range (n + 1), hgWeight n k i * (i : ℝ)) +
        ((k : ℝ) / 2) ^ 2 * (∑ i ∈ range (n + 1), hgWeight n k i) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_; ring
    rw [hexpand, hfall,
      show (∑ i ∈ range (n + 1), hgWeight n k i * (i : ℝ)) = (k : ℝ) / 2 from hgAvg_linear hk,
      sum_hgWeight_eq_one hk]
    have hvar : ((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)) +
        (1 - (k : ℝ)) * ((k : ℝ) / 2) + ((k : ℝ) / 2) ^ 2 * 1 =
        (k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) / (4 * (2 * (n : ℝ) - 1)) := by
      have hden4 : (4 : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
      have hden2 : (2 : ℝ) * (2 * (n : ℝ) - 1) ≠ 0 := by linarith
      apply mul_left_cancel₀ hden4
      calc
        4 * (2 * (n : ℝ) - 1) *
            (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)) +
              (1 - (k : ℝ)) * ((k : ℝ) / 2) + ((k : ℝ) / 2) ^ 2 * 1)
            = 2 * ((2 * (2 * (n : ℝ) - 1)) *
                (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1) / (2 * (2 * (n : ℝ) - 1)))) +
              4 * (2 * (n : ℝ) - 1) * ((1 - (k : ℝ)) * ((k : ℝ) / 2) + ((k : ℝ) / 2) ^ 2 * 1) := by
                ring
        _ = 2 * (((n : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1)) +
              4 * (2 * (n : ℝ) - 1) * ((1 - (k : ℝ)) * ((k : ℝ) / 2) + ((k : ℝ) / 2) ^ 2 * 1) := by
                rw [mul_div_cancel₀ _ hden2]
        _ = (k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) := by ring
        _ = 4 * (2 * (n : ℝ) - 1) *
              ((k : ℝ) * (2 * (n : ℝ) - (k : ℝ)) / (4 * (2 * (n : ℝ) - 1))) := by
                rw [mul_div_cancel₀ _ hden4]
    rw [hvar, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg ((k : ℝ) - (n : ℝ))]

theorem hgAvg_l1_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ∑ i ∈ range (n + 1), hgWeight n k i * |(i : ℝ) / n - (k : ℝ) / (2 * n)| ≤
      1 / (2 * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsq : (∑ i ∈ range (n + 1), hgWeight n k i * |(i : ℝ) / n - (k : ℝ) / (2 * n)|) ^ 2 ≤
      1 / (4 * (n : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (n + 1))
      (fun i ↦ Real.sqrt (hgWeight n k i))
      (fun i ↦ Real.sqrt (hgWeight n k i) * |(i : ℝ) / n - (k : ℝ) / (2 * n)|)
    have hL : ∑ i ∈ range (n + 1),
        Real.sqrt (hgWeight n k i) *
          (Real.sqrt (hgWeight n k i) * |(i : ℝ) / n - (k : ℝ) / (2 * n)|) =
        ∑ i ∈ range (n + 1), hgWeight n k i * |(i : ℝ) / n - (k : ℝ) / (2 * n)| := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hgWeight_nonneg n k i)]
    have hR1 : ∑ i ∈ range (n + 1), Real.sqrt (hgWeight n k i) ^ 2 = 1 := by
      rw [← sum_hgWeight_eq_one hk]
      exact sum_congr rfl fun i _ ↦ Real.sq_sqrt (hgWeight_nonneg n k i)
    have hR2 : ∑ i ∈ range (n + 1),
        (Real.sqrt (hgWeight n k i) * |(i : ℝ) / n - (k : ℝ) / (2 * n)|) ^ 2 ≤
        1 / (4 * (n : ℝ)) := by
      have hrew : ∑ i ∈ range (n + 1),
          (Real.sqrt (hgWeight n k i) * |(i : ℝ) / n - (k : ℝ) / (2 * n)|) ^ 2 =
          (∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2) / (n : ℝ) ^ 2 := by
        rw [sum_div]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hgWeight_nonneg n k i), sq_abs]
        field_simp [hn_pos.ne']
      rw [hrew]
      calc
        (∑ i ∈ range (n + 1), hgWeight n k i * ((i : ℝ) - (k : ℝ) / 2) ^ 2) / (n : ℝ) ^ 2
            ≤ ((n : ℝ) / 4) / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (hgAvg_sq_sub_le hn hk) (by positivity)
        _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
    rw [hL, hR1, one_mul] at hcs
    exact le_trans hcs hR2
  have hnonneg : 0 ≤ ∑ i ∈ range (n + 1), hgWeight n k i * |(i : ℝ) / n - (k : ℝ) / (2 * n)| :=
    sum_nonneg fun i _ ↦ mul_nonneg (hgWeight_nonneg n k i) (abs_nonneg _)
  have hrt := Real.sqrt_le_sqrt hsq
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_sq hnonneg, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hrt4] at hrt
  exact hrt

/-- Hypergeometric Hoeffding tail bound via binomial conditioning and
`Cslib.choose_mul_pow_le_mode`. -/
theorem hgWeight_tail_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ t ≤ |(i : ℝ) / n - (k : ℝ) / (2 * n)|),
        hgWeight n k i ≤
      2 * (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set p₀ : ℝ := (k : ℝ) / (2 * (n : ℝ))
  have hp₀0 : 0 ≤ p₀ := by positivity
  have hp₀1 : p₀ ≤ 1 := by
    dsimp [p₀]; rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hnp : ((2 * n : ℕ) : ℝ) * p₀ = (k : ℝ) := by
    dsimp [p₀]; push_cast; field_simp [hn_pos.ne']
  have hmode : 1 / (2 * (n : ℝ) + 1) ≤ binomProb (2 * n) p₀ k := by
    have hsum1 : (1 : ℝ) = ∑ j ∈ range (2 * n + 1), binomProb (2 * n) p₀ j :=
      (sum_binomProb_eq_one (2 * n) p₀).symm
    have hle : ∑ j ∈ range (2 * n + 1), binomProb (2 * n) p₀ j ≤
        (2 * (n : ℝ) + 1) * binomProb (2 * n) p₀ k := by
      calc
        ∑ j ∈ range (2 * n + 1), binomProb (2 * n) p₀ j
            ≤ ∑ _j ∈ range (2 * n + 1), binomProb (2 * n) p₀ k :=
              sum_le_sum fun j hj ↦ Cslib.choose_mul_pow_le_mode hk hnp hp₀0 hp₀1
                (Nat.lt_succ_iff.mp (mem_range.mp hj))
        _ = (2 * (n : ℝ) + 1) * binomProb (2 * n) p₀ k := by simp [Nat.cast_add, Nat.cast_mul]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmode_pos : 0 < binomProb (2 * n) p₀ k := lt_of_lt_of_le (by positivity) hmode
  have hpt : ∀ i ∈ range (n + 1), hgWeight n k i ≤ (2 * (n : ℝ) + 1) * binomProb n p₀ i := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hik : i ≤ k
    · by_cases hkin : k - i ≤ n
      · have hmul : hgWeight n k i * binomProb (2 * n) p₀ k =
            binomProb n p₀ i * binomProb n p₀ (k - i) := by
          have hch_pos : ((2 * n).choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
          have hexp1 : p₀ ^ k = p₀ ^ i * p₀ ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hik]
          have hexp2 : (1 - p₀) ^ (2 * n - k) =
              (1 - p₀) ^ (n - i) * (1 - p₀) ^ (n - (k - i)) := by
            rw [← pow_add]; congr 1; omega
          simp only [hgWeight, hik, ↓reduceIte, binomProb]
          rw [hexp1, hexp2]
          field_simp [hch_pos]
        have hle1 : binomProb n p₀ i * binomProb n p₀ (k - i) ≤ binomProb n p₀ i :=
          mul_le_of_le_one_right (binomProb_nonneg hp₀0 hp₀1) (binomProb_le_one hp₀0 hp₀1 hkin)
        have hdiv : hgWeight n k i ≤ binomProb n p₀ i / binomProb (2 * n) p₀ k :=
          (le_div_iff₀ hmode_pos).mpr (by rw [hmul]; exact hle1)
        calc
          hgWeight n k i ≤ binomProb n p₀ i / binomProb (2 * n) p₀ k := hdiv
          _ ≤ binomProb n p₀ i / (1 / (2 * (n : ℝ) + 1)) :=
                div_le_div_of_nonneg_left (binomProb_nonneg hp₀0 hp₀1) (by positivity) hmode
          _ = (2 * (n : ℝ) + 1) * binomProb n p₀ i := by field_simp
      · have hz : n.choose (k - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [hgWeight, hik, ↓reduceIte, hz, Nat.cast_zero, mul_zero, zero_div]
        exact mul_nonneg (by positivity) (binomProb_nonneg hp₀0 hp₀1)
    · simp only [hgWeight, hik, ↓reduceIte]
      exact mul_nonneg (by positivity) (binomProb_nonneg hp₀0 hp₀1)
  have hfilt : (range (n + 1)).filter (fun i : ℕ ↦ t ≤ |(i : ℝ) / n - (k : ℝ) / (2 * n)|) =
      (range (n + 1)).filter (fun i : ℕ ↦ t * n ≤ |(i : ℝ) - (n : ℝ) * p₀|) := by
    refine filter_congr fun i _ ↦ ?_
    have hdiff : |(i : ℝ) - (n : ℝ) * p₀| = (n : ℝ) * |(i : ℝ) / n - (k : ℝ) / (2 * n)| := by
      have h1 : (i : ℝ) - (n : ℝ) * p₀ = (n : ℝ) * ((i : ℝ) / n - (k : ℝ) / (2 * n)) := by
        dsimp [p₀]; field_simp [hn_pos.ne']
      rw [h1, abs_mul, abs_of_pos hn_pos]
    rw [hdiff, mul_comm t (n : ℝ), mul_le_mul_iff_right₀ hn_pos]
  rw [hfilt]
  calc
    ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ t * n ≤ |(i : ℝ) - (n : ℝ) * p₀|), hgWeight n k i
        ≤ ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ t * n ≤ |(i : ℝ) - (n : ℝ) * p₀|),
            (2 * (n : ℝ) + 1) * binomProb n p₀ i :=
          sum_le_sum fun i hi ↦ hpt i (mem_filter.mp hi).1
    _ = (2 * (n : ℝ) + 1) *
          ∑ i ∈ (range (n + 1)).filter (fun i : ℕ ↦ t * n ≤ |(i : ℝ) - (n : ℝ) * p₀|),
            binomProb n p₀ i := (mul_sum ..).symm
    _ ≤ (2 * (n : ℝ) + 1) * (2 * Real.exp (-2 * (t * n) ^ 2 / n)) :=
          mul_le_mul_of_nonneg_left
            (Cslib.sum_filter_le_abs_sub_choose_mul_pow_le n hp₀0 hp₀1 (by positivity))
            (by positivity)
    _ = 2 * (2 * (n : ℝ) + 1) * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
          have hexp : -2 * (t * n) ^ 2 / n = -2 * (n : ℝ) * t ^ 2 := by field_simp [hn_pos.ne']
          rw [hexp]; ring

theorem bernEval_hgAvg (n : ℕ) (h : ℕ → ℝ) (p : ℝ) :
    bernEval (2 * n) (hgAvg n h) p = bernEval n h p := by
  have hterm : ∀ k ∈ range (2 * n + 1),
      binomProb (2 * n) p k * hgAvg n h k =
        ∑ i ∈ range (n + 1), if i ≤ k then
          binomProb n p i * h i * binomProb n p (k - i) else 0 := by
    intro k hk
    have hk2n : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch_pos : ((2 * n).choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk2n)).ne'
    simp only [hgAvg, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hik : i ≤ k
    · simp only [hgWeight, hik, ↓reduceIte]
      by_cases hkin : k - i ≤ n
      · simp only [binomProb]
        have hexp1 : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
        have hexp2 : (1 - p) ^ (2 * n - k) = (1 - p) ^ (n - i) * (1 - p) ^ (n - (k - i)) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp1, hexp2]; field_simp [hch_pos]
      · simp [binomProb, Nat.choose_eq_zero_of_lt (show n < k - i by omega)]
    · simp [hgWeight, hik]
  dsimp [bernEval]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hinner : ∑ k ∈ range (2 * n + 1),
        (if i ≤ k then binomProb n p i * h i * binomProb n p (k - i) else 0) =
      binomProb n p i * h i * ∑ j ∈ range (n + 1), binomProb n p j := by
    rw [mul_sum]
    set m := 2 * n + 1 - i
    have hsplit : ∑ k ∈ range (2 * n + 1),
        (if i ≤ k then binomProb n p i * h i * binomProb n p (k - i) else 0) =
        ∑ j ∈ range m, binomProb n p i * h i * binomProb n p j := by
      rw [show 2 * n + 1 = i + m by omega, sum_range_add]
      have hpre : ∑ k ∈ range i,
          (if i ≤ k then binomProb n p i * h i * binomProb n p (k - i) else 0) = 0 :=
        sum_eq_zero fun k hk ↦ by simp [show ¬ i ≤ k by have := mem_range.mp hk; omega]
      rw [hpre, zero_add]
      refine sum_congr rfl fun j _ ↦ by simp
    rw [hsplit, ← sum_subset (range_mono (show n + 1 ≤ m by omega))]
    intro j _ hj
    have hgt : n < j := by by_contra h; exact hj (mem_range.mpr (by omega))
    simp [binomProb, Nat.choose_eq_zero_of_lt hgt]
  rw [hinner, sum_binomProb_eq_one, mul_one]

/-- One-step Pascal convolution identity for binomial-weighted sums. -/
theorem pascal_conv_step (d : ℕ) (w : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    let W : ℕ → ℝ := fun k' ↦
      ∑ j ∈ range (d + 1), if j ≤ k' then w (k' - j) * binomProb d p j else 0
    (if 1 ≤ k then W (k - 1) * p else 0) + W k * (1 - p) =
      ∑ j ∈ range (d + 1 + 1), if j ≤ k then w (k - j) * binomProb (d + 1) p j else 0 := by
  intro W
  have h1 : W k * (1 - p) =
      ∑ j ∈ range (d + 1), if j ≤ k then
        w (k - j) * ((d.choose j : ℝ) * p ^ j * (1 - p) ^ (d + 1 - j)) else 0 := by
    dsimp [W]; rw [sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    split_ifs with hjk
    · simp only [binomProb, show d + 1 - j = (d - j) + 1 by omega, pow_succ]; ring
    · ring
  have h2 : (if 1 ≤ k then W (k - 1) * p else 0) =
      ∑ j ∈ range (d + 1), if j + 1 ≤ k then
        w (k - (j + 1)) * ((d.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (d - j)) else 0 := by
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      dsimp [W]; rw [sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      have hle : j ≤ k - 1 ↔ j + 1 ≤ k := by omega
      by_cases hj : j + 1 ≤ k
      · have hj' : j ≤ k - 1 := hle.mpr hj
        simp only [hj, hj', ↓reduceIte, binomProb, show k - 1 - j = k - (j + 1) by omega,
          pow_succ]; ring
      · simp [hj, show ¬ j ≤ k - 1 by omega]
    · simp only [hk1, ↓reduceIte]
      exact (sum_eq_zero fun j _ ↦ by simp [show ¬ j + 1 ≤ k by omega]).symm
  rw [h1, h2]
  rw [sum_range_succ' (fun j ↦ if j ≤ k then w (k - j) * binomProb (d + 1) p j else 0),
    sum_range_succ' (fun j ↦ if j ≤ k then
      w (k - j) * ((d.choose j : ℝ) * p ^ j * (1 - p) ^ (d + 1 - j)) else 0),
    sum_range_succ (fun j ↦ if j + 1 ≤ k then
      w (k - (j + 1)) * ((d.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (d - j)) else 0)]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, binomProb, Nat.choose_self, Nat.sub_self]
  have hcombine : (∑ x ∈ range d, if x + 1 ≤ k then
        w (k - (x + 1)) * ((d.choose x : ℝ) * p ^ (x + 1) * (1 - p) ^ (d - x)) else 0) +
      (∑ x ∈ range d, if x + 1 ≤ k then
        w (k - (x + 1)) * ((d.choose (x + 1) : ℝ) * p ^ (x + 1) *
          (1 - p) ^ (d + 1 - (x + 1))) else 0) =
      ∑ x ∈ range d, if x + 1 ≤ k then
        w (k - (x + 1)) * (((d + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
          (1 - p) ^ (d + 1 - (x + 1))) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]; ring
    · simp
  rw [sum_range_succ (fun x ↦ if x + 1 ≤ k then
    w (k - (x + 1)) * (((d + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
      (1 - p) ^ (d + 1 - (x + 1))) else 0)]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
  linarith

end BernsteinEnvelope

end Papers.arxiv_2211_04981
