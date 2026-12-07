module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v2), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Dyadic Logarithmic and Square-Root Enclosures

This module develops certified dyadic enclosures for logarithms and square roots used in the
Matveev bound estimates and Baker--Davenport reduction for the Diophantine equation
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.

All bounds are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
from Taylor remainder bounds for
$\log((1 + x) / (1 - x)) = \sum_{k=0}^{\infty} 2 x^{2k+1} / (2k + 1)$ combined with integer
floor and ceiling recurrences and structural divide-and-conquer range verification
(`Papers.arxiv_2212_06372.checkTree`).

## Main declarations

* `Papers.arxiv_2212_06372.checkTree`, `Papers.arxiv_2212_06372.checkTree_true_iff`,
  `Papers.arxiv_2212_06372.of_checkTree_true`: structural divide-and-conquer Boolean range
  verifier over `[lo, lo + len)`.
* `Papers.arxiv_2212_06372.cdiv`, `Papers.arxiv_2212_06372.artanhLowerLoop`,
  `Papers.arxiv_2212_06372.artanhLower`, `Papers.arxiv_2212_06372.artanhUpperLoop`,
  `Papers.arxiv_2212_06372.artanhUpper`,
  `Papers.arxiv_2212_06372.artanh_series_remainder_mem_Icc`,
  `Papers.arxiv_2212_06372.artanh_rat_mem_Icc`: positive-term `artanh` Taylor remainder bounds
  and scaled integer evaluators for `Real.log ((p + q) / (p - q))`.
* `Papers.arxiv_2212_06372.scale468`, `Papers.arxiv_2212_06372.scale460`,
  `Papers.arxiv_2212_06372.scale256`, `Papers.arxiv_2212_06372.newtonSqrtIter`,
  `Papers.arxiv_2212_06372.sqrtTwoL468`, `Papers.arxiv_2212_06372.sqrtTwoU468`,
  `Papers.arxiv_2212_06372.sqrtTwoL256`, `Papers.arxiv_2212_06372.sqrtTwoU256`,
  `Papers.arxiv_2212_06372.sqrtTwo256_mem_Icc`: certified dyadic enclosures on `Real.sqrt 2`.
* `Papers.arxiv_2212_06372.alphaPowPair`, `Papers.arxiv_2212_06372.alphaPowPair_spec`,
  `Papers.arxiv_2212_06372.log_one_add_beta_pow_mem_Icc`: recurrence and logarithmic enclosures
  for powers of `3 + Real.sqrt 8` and `3 - Real.sqrt 8`.
* `Papers.arxiv_2212_06372.logTwoL460`..`Papers.arxiv_2212_06372.tauU460`,
  `Papers.arxiv_2212_06372.logTwoL256`..`Papers.arxiv_2212_06372.logAlphaU256`,
  `Papers.arxiv_2212_06372.logs460_mem_Icc`, `Papers.arxiv_2212_06372.logs256_mem_Icc`,
  `Papers.arxiv_2212_06372.logTwo256_mem_Icc`,
  `Papers.arxiv_2212_06372.logAlpha460_mem_Icc`,
  `Papers.arxiv_2212_06372.logAlpha256_mem_Icc`: certified `2 ^ 460`- and `2 ^ 256`-scaled
  integer bounds on `Real.log 2`, `Real.log 3`, `Real.log 5`, `Real.log 17`, and
  `Real.log (3 + Real.sqrt 8)`.
* `Papers.arxiv_2212_06372.sqrt_two_gt_1414213`, `Papers.arxiv_2212_06372.sqrt_two_lt_1414214`,
  `Papers.arxiv_2212_06372.log_two_gt_693147`, `Papers.arxiv_2212_06372.log_two_lt_693148`,
  `Papers.arxiv_2212_06372.log_three_gt_1098612`,
  `Papers.arxiv_2212_06372.log_three_lt_1098613`,
  `Papers.arxiv_2212_06372.log_five_gt_1609437`, `Papers.arxiv_2212_06372.log_five_lt_1609438`,
  `Papers.arxiv_2212_06372.log_ten_gt_2302585`, `Papers.arxiv_2212_06372.log_ten_lt_2302586`,
  `Papers.arxiv_2212_06372.log_three_add_sqrt_eight_gt`,
  `Papers.arxiv_2212_06372.log_three_add_sqrt_eight_lt`,
  `Papers.arxiv_2212_06372.log_four_mul_sqrt_two_gt`,
  `Papers.arxiv_2212_06372.log_four_mul_sqrt_two_lt`: six-decimal rational bounds on constants
  appearing in the Matveev linear-form steps.

## Source correspondence

* `arXiv:2212.06372v2`, Section 2 (Lemma 1, Lemma 3) and Section 3.1 (numerical constants in Steps
  1--7).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_06372

/-- Structural divide-and-conquer Boolean range checker testing `p k = true` for every `k` with
`lo ≤ k` and `k < lo + len` when `len ≤ 2 ^ fuel`. -/
@[expose] def checkTree (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | 0, lo, _ => p lo
  | fuel + 1, lo, len =>
    if len ≤ 1 then p lo
    else
      let half := len / 2
      checkTree p fuel lo half && checkTree p fuel (lo + half) (len - half)

/-- Empty-range base case for `Papers.arxiv_2212_06372.checkTree`. -/
@[scoped simp]
theorem checkTree_zero_len (p : ℕ → Bool) (fuel lo : ℕ) : checkTree p fuel lo 0 = true := by
  cases fuel <;> rfl

/-- When `len ≤ 2 ^ fuel`, `checkTree p fuel lo len` evaluates to `true` if and only if
`p k = true` holds for every natural number `k` in `[lo, lo + len)`. -/
theorem checkTree_true_iff (p : ℕ → Bool) {fuel lo len : ℕ} (hlen : len ≤ 2 ^ fuel) :
    checkTree p fuel lo len = true ↔ ∀ k, lo ≤ k → k < lo + len → p k = true := by
  induction fuel generalizing lo len with
  | zero =>
    cases len with
    | zero => simp; omega
    | succ m =>
      obtain rfl : m = 0 := by omega
      simp only [checkTree]
      exact ⟨fun h k hlo hhi ↦ by rw [show k = lo by omega]; exact h,
        fun h ↦ h lo (le_refl lo) (by omega)⟩
  | succ fuel ih =>
    cases len with
    | zero => simp; omega
    | succ m =>
      simp only [checkTree]
      split_ifs with h1
      · obtain rfl : m = 0 := by omega
        exact ⟨fun h k hlo hhi ↦ by rw [show k = lo by omega]; exact h,
          fun h ↦ h lo (le_refl lo) (by omega)⟩
      · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        rw [Bool.and_eq_true, ih (by omega), ih (by omega)]
        exact ⟨fun ⟨hL, hR⟩ k hlo hhi ↦
            if hk : k < lo + (m + 1) / 2 then hL k hlo hk else hR k (by omega) (by omega),
          fun h ↦ ⟨fun k hlo hhi ↦ h k hlo (by omega),
            fun k hlo hhi ↦ h k (by omega) (by omega)⟩⟩

/-- Pointwise extraction from a verified `Papers.arxiv_2212_06372.checkTree` certificate. -/
theorem of_checkTree_true {p : ℕ → Bool} {fuel lo len k : ℕ}
    (h : checkTree p fuel lo len = true) (hlen : len ≤ 2 ^ fuel)
    (hlo : lo ≤ k) (hhi : k < lo + len) : p k = true :=
  (checkTree_true_iff p hlen).mp h k hlo hhi

/-- Ceiling integer division `(a + b - 1) / b` for positive `b : ℤ`. -/
@[expose] def cdiv (a b : ℤ) : ℤ := (a + b - 1) / b

/-- Definitional equation for `Papers.arxiv_2212_06372.cdiv`. -/
theorem cdiv_def (a b : ℤ) : cdiv a b = (a + b - 1) / b := rfl

/-- Floor integer division `(a / b : ℤ)` cast to `ℝ` is at most `(a : ℝ) / (b : ℝ)` for `0 < b`. -/
theorem cast_ediv_le_div {a b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- `(a : ℝ) / (b : ℝ)` is at most ceiling integer division `cdiv a b` cast to `ℝ` for `0 < b`. -/
theorem div_le_cast_cdiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  rw [div_le_iff₀ (Int.cast_pos.mpr hb), cdiv_def]
  have hmod := Int.emod_add_mul_ediv (a + b - 1) b
  have hlt := Int.emod_lt_of_pos (a + b - 1) hb
  exact_mod_cast (by linarith : a ≤ ((a + b - 1) / b) * b)

private lemma hasSum_artanh_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ 2 * x ^ (2 * k + 1) / (2 * k + 1)) (Real.log ((1 + x) / (1 - x))) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  rw [Real.log_div (by linarith) (by linarith)]
  convert Real.hasSum_log_sub_log_of_abs_lt_one habs using 2 with k
  ring

/-- For `0 ≤ x < 1` and `N : ℕ`, the `N`-term Taylor remainder of
`Real.log ((1 + x) / (1 - x))` is nonnegative and bounded above by
`2 * x ^ (2 * N + 1) / (1 - x ^ 2)`. -/
theorem artanh_series_remainder_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    0 ≤ Real.log ((1 + x) / (1 - x)) -
        ∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1) ∧
      Real.log ((1 + x) / (1 - x)) -
        ∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1) ≤
        2 * x ^ (2 * N + 1) / (1 - x ^ 2) := by
  have hser := hasSum_artanh_series hx0 hx1
  rw [← sub_add_cancel (Real.log ((1 + x) / (1 - x)))
    (∑ k ∈ Finset.range N, 2 * x ^ (2 * k + 1) / (2 * k + 1))] at hser
  have htail := (hasSum_nat_add_iff N).mpr hser
  have hgeom : HasSum (fun k : ℕ ↦ 2 * x ^ (2 * N + 1) * (x ^ 2) ^ k)
      (2 * x ^ (2 * N + 1) * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg x) (by nlinarith)).mul_left (2 * x ^ (2 * N + 1))
  rw [← div_eq_mul_inv] at hgeom
  refine ⟨htail.nonneg fun k ↦ by positivity, hasSum_le (fun k ↦ ?_) htail hgeom⟩
  have hexp : 2 * (k + N) + 1 = (2 * N + 1) + 2 * k := by omega
  rw [hexp, pow_add, pow_mul, ← mul_assoc]
  exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (k + N)])

/-- Tail-recursive lower accumulator for the scaled `artanh` series at `q / p`. -/
@[expose] def artanhLowerLoop (p q : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | fuel + 1, twoKPlus1, g, acc =>
    artanhLowerLoop p q fuel (twoKPlus1 + 2) (((g * q) / p * q) / p) (acc + g / twoKPlus1)

/-- Scaled integer lower bound for `Real.log ((p + q) / (p - q))` using `N` Taylor terms. -/
@[expose] def artanhLower (S p q : ℤ) (N : ℕ) : ℤ :=
  artanhLowerLoop p q N 1 ((2 * S * q) / p) 0

/-- Definitional equation for `Papers.arxiv_2212_06372.artanhLower`. -/
theorem artanhLower_def (S p q : ℤ) (N : ℕ) :
    artanhLower S p q N = artanhLowerLoop p q N 1 ((2 * S * q) / p) 0 := rfl

/-- Tail-recursive upper accumulator for the scaled `artanh` series at `q / p`, adding a geometric
tail bound at termination. -/
@[expose] def artanhUpperLoop (p q : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0, _, g, acc => acc + cdiv (g * p) (p - q)
  | fuel + 1, twoKPlus1, g, acc =>
    artanhUpperLoop p q fuel (twoKPlus1 + 2) (cdiv (cdiv (g * q) p * q) p)
      (acc + cdiv g twoKPlus1)

/-- Scaled integer upper bound for `Real.log ((p + q) / (p - q))` using `N` Taylor terms plus a
majorant of the geometric remainder. -/
@[expose] def artanhUpper (S p q : ℤ) (N : ℕ) : ℤ :=
  artanhUpperLoop p q N 1 (cdiv (2 * S * q) p) 0

/-- Definitional equation for `Papers.arxiv_2212_06372.artanhUpper`. -/
theorem artanhUpper_def (S p q : ℤ) (N : ℕ) :
    artanhUpper S p q N = artanhUpperLoop p q N 1 (cdiv (2 * S * q) p) 0 := rfl

private lemma artanhLowerLoop_nonneg {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (fuel : ℕ) :
    ∀ (t g acc : ℤ), 0 < t → 0 ≤ g → 0 ≤ acc → 0 ≤ artanhLowerLoop p q fuel t g acc := by
  induction fuel with
  | zero => intro _ _ acc _ _ hacc; exact hacc
  | succ fuel ih =>
    intro t g acc ht hg hacc
    exact ih (t + 2) _ _ (by omega)
      (Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_nonneg hg hq.le) hp.le) hq.le) hp.le)
      (add_nonneg hacc (Int.ediv_nonneg hg ht.le))

/-- Nonnegativity of `artanhLower S p q N` when `0 ≤ S`, `0 < p`, and `0 < q`. -/
theorem artanhLower_nonneg {S p q : ℤ} (hS : 0 ≤ S) (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    0 ≤ artanhLower S p q N :=
  artanhLowerLoop_nonneg hp hq N 1 ((2 * S * q) / p) 0 (by omega)
    (Int.ediv_nonneg (by positivity) hp.le) (le_refl 0)

private lemma artanhLowerLoop_le {S p q : ℤ} (hq : 0 < q) (hpq : q < p) (fuel : ℕ) :
    ∀ (j : ℕ) (g acc : ℤ), 0 ≤ g →
      (g : ℝ) ≤ 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) →
      (artanhLowerLoop p q fuel (2 * (j : ℤ) + 1) g acc : ℝ) ≤
        (acc : ℝ) + (S : ℝ) * ∑ i ∈ Finset.range fuel,
          2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + i) + 1) / (2 * ↑(j + i) + 1) := by
  have hp : 0 < p := lt_trans hq hpq
  have hx0 : (0 : ℝ) ≤ (q : ℝ) / (p : ℝ) := by positivity
  induction fuel with
  | zero => intro _ _ _ _ _; simp [artanhLowerLoop]
  | succ fuel ih =>
    intro j g acc hg0 hg
    simp only [artanhLowerLoop]
    have h2j : (0 : ℤ) < 2 * (j : ℤ) + 1 := by omega
    have h2jR : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hterm : ((g / (2 * (j : ℤ) + 1) : ℤ) : ℝ) ≤
        (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
      calc ((g / (2 * (j : ℤ) + 1) : ℤ) : ℝ)
          ≤ (g : ℝ) / ((2 * (j : ℤ) + 1 : ℤ) : ℝ) := cast_ediv_le_div h2j
        _ = (g : ℝ) / (2 * (j : ℝ) + 1) := by push_cast; rfl
        _ ≤ (2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1)) / (2 * (j : ℝ) + 1) :=
          div_le_div_of_nonneg_right hg h2jR.le
        _ = (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by ring
    let g1 := (g * q) / p
    let g2 := (g1 * q) / p
    have hg1_0 : 0 ≤ g1 := Int.ediv_nonneg (mul_nonneg hg0 hq.le) hp.le
    have hg2_0 : 0 ≤ g2 := Int.ediv_nonneg (mul_nonneg hg1_0 hq.le) hp.le
    have hg2 : (g2 : ℝ) ≤ 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1) + 1) := by
      have h1 : (g1 : ℝ) ≤ (g : ℝ) * ((q : ℝ) / (p : ℝ)) := by
        calc (g1 : ℝ) ≤ ((g * q : ℤ) : ℝ) / (p : ℝ) := cast_ediv_le_div hp
          _ = (g : ℝ) * ((q : ℝ) / (p : ℝ)) := by push_cast; ring
      have h2 : (g2 : ℝ) ≤ (g1 : ℝ) * ((q : ℝ) / (p : ℝ)) := by
        calc (g2 : ℝ) ≤ ((g1 * q : ℤ) : ℝ) / (p : ℝ) := cast_ediv_le_div hp
          _ = (g1 : ℝ) * ((q : ℝ) / (p : ℝ)) := by push_cast; ring
      calc (g2 : ℝ) ≤ (g : ℝ) * ((q : ℝ) / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) := by nlinarith [hx0]
        _ ≤ (2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1)) *
            ((q : ℝ) / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) := by gcongr
        _ = 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1) + 1) := by
            have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
            rw [hexp, pow_add]; ring
    have hstep : 2 * (j : ℤ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hstep]
    refine (ih (j + 1) g2 (acc + g / (2 * (j : ℤ) + 1)) hg2_0 hg2).trans ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [mul_add, Int.cast_add]
    have hshift : ∑ k ∈ Finset.range fuel,
        2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1 + k) + 1) / (2 * ↑(j + 1 + k) + 1) =
        ∑ k ∈ Finset.range fuel,
        2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + (k + 1)) + 1) / (2 * ↑(j + (k + 1)) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show j + 1 + k = j + (k + 1) by omega]
    rw [hshift]; linarith

private lemma le_artanhUpperLoop {S p q : ℤ} (hS : 0 < S) (hq : 0 < q) (hpq : q < p) (fuel : ℕ) :
    ∀ (j : ℕ) (g acc : ℤ),
      2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) ≤ (g : ℝ) →
      (acc : ℝ) + (S : ℝ) * (∑ i ∈ Finset.range fuel,
          2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + i) + 1) / (2 * ↑(j + i) + 1)) +
        (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + fuel) + 1) /
          (1 - ((q : ℝ) / (p : ℝ)) ^ 2)) ≤
        (artanhUpperLoop p q fuel (2 * (j : ℤ) + 1) g acc : ℝ) := by
  have hp : 0 < p := lt_trans hq hpq
  have hpq_pos : 0 < p - q := sub_pos.mpr hpq
  have hx0 : (0 : ℝ) < (q : ℝ) / (p : ℝ) := div_pos (Int.cast_pos.mpr hq) (Int.cast_pos.mpr hp)
  have hx1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one (Int.cast_pos.mpr hp)).mpr (Int.cast_lt.mpr hpq)
  induction fuel with
  | zero =>
    intro j g acc hg
    simp only [artanhUpperLoop, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      Int.cast_add]
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := le_trans (by positivity) hg
    have h1mx : 0 < 1 - (q : ℝ) / (p : ℝ) := sub_pos.mpr hx1
    have htail : (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) /
        (1 - ((q : ℝ) / (p : ℝ)) ^ 2)) ≤ (cdiv (g * p) (p - q) : ℝ) := by
      calc (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) / (1 - ((q : ℝ) / (p : ℝ)) ^ 2))
          = (2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1)) /
              (1 - ((q : ℝ) / (p : ℝ)) ^ 2) := by ring
        _ ≤ (g : ℝ) / (1 - ((q : ℝ) / (p : ℝ)) ^ 2) := div_le_div_of_nonneg_right hg (by nlinarith)
        _ ≤ (g : ℝ) / (1 - (q : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_left hg0 h1mx (by nlinarith)
        _ = ((g * p : ℤ) : ℝ) / ((p - q : ℤ) : ℝ) := by
              have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
              push_cast; field_simp
        _ ≤ (cdiv (g * p) (p - q) : ℝ) := div_le_cast_cdiv hpq_pos
    linarith
  | succ fuel ih =>
    intro j g acc hg
    simp only [artanhUpperLoop]
    have h2j : (0 : ℤ) < 2 * (j : ℤ) + 1 := by omega
    have h2jR : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hterm : (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
        (cdiv g (2 * (j : ℤ) + 1) : ℝ) := by
      calc (S : ℝ) * (2 * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
          = (2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1)) / (2 * (j : ℝ) + 1) := by ring
        _ ≤ (g : ℝ) / (2 * (j : ℝ) + 1) := div_le_div_of_nonneg_right hg h2jR.le
        _ = (g : ℝ) / ((2 * (j : ℤ) + 1 : ℤ) : ℝ) := by push_cast; rfl
        _ ≤ (cdiv g (2 * (j : ℤ) + 1) : ℝ) := div_le_cast_cdiv h2j
    let g1 := cdiv (g * q) p
    let g2 := cdiv (g1 * q) p
    have hg2 : 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1) + 1) ≤ (g2 : ℝ) := by
      have h1 : (g : ℝ) * ((q : ℝ) / (p : ℝ)) ≤ (g1 : ℝ) := by
        calc (g : ℝ) * ((q : ℝ) / (p : ℝ)) = ((g * q : ℤ) : ℝ) / (p : ℝ) := by push_cast; ring
          _ ≤ (g1 : ℝ) := div_le_cast_cdiv hp
      have h2 : (g1 : ℝ) * ((q : ℝ) / (p : ℝ)) ≤ (g2 : ℝ) := by
        calc (g1 : ℝ) * ((q : ℝ) / (p : ℝ)) = ((g1 * q : ℤ) : ℝ) / (p : ℝ) := by push_cast; ring
          _ ≤ (g2 : ℝ) := div_le_cast_cdiv hp
      calc 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1) + 1)
          = (2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * j + 1)) *
              ((q : ℝ) / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) := by
              rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]; ring
        _ ≤ (g : ℝ) * ((q : ℝ) / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) := by gcongr
        _ ≤ (g2 : ℝ) := by nlinarith [hx0]
    have hstep : 2 * (j : ℤ) + 1 + 2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hstep]
    refine le_trans ?_ (ih (j + 1) g2 (acc + cdiv g (2 * (j : ℤ) + 1)) hg2)
    have hjf : j + (fuel + 1) = j + 1 + fuel := by omega
    rw [Finset.sum_range_succ', hjf]
    simp only [Nat.add_zero]
    rw [mul_add, Int.cast_add]
    have hshift : ∑ k ∈ Finset.range fuel,
        2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + (k + 1)) + 1) / (2 * ↑(j + (k + 1)) + 1) =
        ∑ k ∈ Finset.range fuel,
        2 * ((q : ℝ) / (p : ℝ)) ^ (2 * (j + 1 + k) + 1) / (2 * ↑(j + 1 + k) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show j + (k + 1) = j + 1 + k by omega]
    rw [hshift]; linarith

/-- Symbolic enclosure of `Real.log ((p + q) / (p - q))` between `artanhLower S p q N / S` and
`artanhUpper S p q N / S` for all positive integers `S`, `0 < q < p`, and `N : ℕ`. -/
theorem artanh_rat_mem_Icc {S p q : ℤ} (hS : 0 < S) (hq : 0 < q) (hpq : q < p) (N : ℕ) :
    (artanhLower S p q N : ℝ) / (S : ℝ) ≤ Real.log (((p : ℝ) + (q : ℝ)) / ((p : ℝ) - (q : ℝ))) ∧
      Real.log (((p : ℝ) + (q : ℝ)) / ((p : ℝ) - (q : ℝ))) ≤
        (artanhUpper S p q N : ℝ) / (S : ℝ) := by
  have hp : 0 < p := lt_trans hq hpq
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hpR : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hp
  have hx0 : (0 : ℝ) ≤ (q : ℝ) / (p : ℝ) := div_nonneg (by exact_mod_cast hq.le) hpR.le
  have hx1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hpR).mpr (Int.cast_lt.mpr hpq)
  have hrat : ((p : ℝ) + (q : ℝ)) / ((p : ℝ) - (q : ℝ)) =
      (1 + (q : ℝ) / (p : ℝ)) / (1 - (q : ℝ) / (p : ℝ)) := by field_simp
  rw [hrat, div_le_iff₀ hSR, le_div_iff₀ hSR]
  obtain ⟨hremL, hremU⟩ := artanh_series_remainder_mem_Icc hx0 hx1 N
  constructor
  · have hgL : (((2 * S * q) / p : ℤ) : ℝ) ≤
        2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * 0 + 1) := by
      calc (((2 * S * q) / p : ℤ) : ℝ) ≤ ((2 * S * q : ℤ) : ℝ) / (p : ℝ) := cast_ediv_le_div hp
        _ = 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * 0 + 1) := by push_cast; ring
    have hL := artanhLowerLoop_le hq hpq N 0 ((2 * S * q) / p) 0
      (Int.ediv_nonneg (by positivity) hp.le) hgL
    simp only [Nat.cast_zero, mul_zero, zero_add, Int.cast_zero] at hL
    rw [artanhLower_def]; nlinarith
  · have hgU : 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * 0 + 1) ≤
        (cdiv (2 * S * q) p : ℝ) := by
      calc 2 * (S : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (2 * 0 + 1)
          = ((2 * S * q : ℤ) : ℝ) / (p : ℝ) := by push_cast; ring
        _ ≤ (cdiv (2 * S * q) p : ℝ) := div_le_cast_cdiv hp
    have hU := le_artanhUpperLoop hS hq hpq N 0 (cdiv (2 * S * q) p) 0 hgU
    simp only [Nat.cast_zero, mul_zero, zero_add, Int.cast_zero] at hU
    rw [artanhUpper_def]; nlinarith

/-! ### High-precision scales, Newton $\sqrt{2}$ enclosures, and Machin logarithms -/

/-- Dyadic scale `2 ^ 468` used for `Real.sqrt 2` in high-precision convergent enclosures. -/
@[expose] def scale468 : ℤ := (2 : ℤ) ^ 234 * (2 : ℤ) ^ 234

/-- Dyadic scale `2 ^ 460` used for high-precision continued-fraction convergent enclosures. -/
@[expose] def scale460 : ℤ := (2 : ℤ) ^ 230 * (2 : ℤ) ^ 230

/-- Scale `2 ^ 256` used for evaluation of `fAlphaLog` and `gTwoLog`. -/
@[expose] def scale256 : ℤ := (2 : ℤ) ^ 128 * (2 : ℤ) ^ 128

/-- Definitional equation for `Papers.arxiv_2212_06372.scale256`. -/
theorem scale256_def : scale256 = (2 : ℤ) ^ 128 * (2 : ℤ) ^ 128 := rfl

/-- Integer Newton iteration `(x + target / x) / 2` for integer square roots. -/
@[expose] def newtonSqrtIter (target : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | fuel + 1, x => newtonSqrtIter target fuel ((x + target / x) / 2)

/-- Lower `2 ^ 468`-scaled integer bound on `Real.sqrt 2`. -/
@[expose] def sqrtTwoL468 : ℤ := newtonSqrtIter (2 * scale468 * scale468) 9 ((181 * scale468) / 128)

/-- Upper `2 ^ 468`-scaled integer bound on `Real.sqrt 2`. -/
@[expose] def sqrtTwoU468 : ℤ := sqrtTwoL468 + 1

/-- Lower `2 ^ 256`-scaled integer bound on `Real.sqrt 2`. -/
@[expose] def sqrtTwoL256 : ℤ := newtonSqrtIter (2 * scale256 * scale256) 8 ((181 * scale256) / 128)

/-- Upper `2 ^ 256`-scaled integer bound on `Real.sqrt 2`. -/
@[expose] def sqrtTwoU256 : ℤ := sqrtTwoL256 + 1

private lemma sqrt_two_scaled_bounds {T sL sU : ℤ} (hT : 0 ≤ T) (hsL : 0 ≤ sL) (hsU : 0 ≤ sU)
    (hL : sL ^ 2 ≤ 2 * T ^ 2) (hU : 2 * T ^ 2 < sU ^ 2) :
    (sL : ℝ) ≤ (T : ℝ) * Real.sqrt 2 ∧ (T : ℝ) * Real.sqrt 2 ≤ (sU : ℝ) := by
  have hTR : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsLR : (0 : ℝ) ≤ (sL : ℝ) := by exact_mod_cast hsL
  have hsUR : (0 : ℝ) ≤ (sU : ℝ) := by exact_mod_cast hsU
  have hprod : 0 ≤ (T : ℝ) * Real.sqrt 2 := mul_nonneg hTR (Real.sqrt_nonneg 2)
  have hsq : ((T : ℝ) * Real.sqrt 2) ^ 2 = 2 * (T : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : (sL : ℝ) ^ 2 ≤ ((T : ℝ) * Real.sqrt 2) ^ 2 := by rw [hsq]; exact_mod_cast hL
  have h2 : ((T : ℝ) * Real.sqrt 2) ^ 2 < (sU : ℝ) ^ 2 := by rw [hsq]; exact_mod_cast hU
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sqrtTwo468_mem_Icc :
    (sqrtTwoL468 : ℝ) ≤ (scale468 : ℝ) * Real.sqrt 2 ∧
      (scale468 : ℝ) * Real.sqrt 2 ≤ (sqrtTwoU468 : ℝ) :=
  sqrt_two_scaled_bounds (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Certified `2 ^ 256`-scaled integer enclosure of `Real.sqrt 2`. -/
theorem sqrtTwo256_mem_Icc :
    (sqrtTwoL256 : ℝ) ≤ (scale256 : ℝ) * Real.sqrt 2 ∧
      (scale256 : ℝ) * Real.sqrt 2 ≤ (sqrtTwoU256 : ℝ) :=
  sqrt_two_scaled_bounds (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Integer pair `(a_n, b_n)` satisfying `(3 + Real.sqrt 8) ^ n = a_n + b_n * Real.sqrt 2`. -/
@[expose] def alphaPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := alphaPowPair n
    (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

/-- Base case `alphaPowPair 0 = (1, 0)`. -/
@[scoped simp]
theorem alphaPowPair_zero : alphaPowPair 0 = (1, 0) := rfl

/-- Recurrence equation for `alphaPowPair (n + 1)`. -/
@[scoped simp]
theorem alphaPowPair_succ (n : ℕ) :
    alphaPowPair (n + 1) =
      let p := alphaPowPair n
      (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2) := rfl

/-- Radical identity `Real.sqrt 8 = 2 * Real.sqrt 2`. -/
theorem sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- Correctness and positivity of `alphaPowPair n` representing `(3 + Real.sqrt 8) ^ n`. -/
theorem alphaPowPair_spec (n : ℕ) :
    1 ≤ (alphaPowPair n).1 ∧ 0 ≤ (alphaPowPair n).2 ∧
      ((alphaPowPair n).1 : ℝ) + ((alphaPowPair n).2 : ℝ) * Real.sqrt 2 =
        (3 + Real.sqrt 8) ^ n := by
  induction n with
  | zero => simp [alphaPowPair_zero]
  | succ n ih =>
    obtain ⟨ha, hb, heq⟩ := ih
    refine ⟨by simp [alphaPowPair_succ]; omega, by simp [alphaPowPair_succ]; omega, ?_⟩
    rw [pow_succ, ← heq, sqrt_eight_eq]
    simp only [alphaPowPair_succ]
    push_cast
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    ring_nf; rw [hsq]; ring

/-- Conjugate product `(3 + Real.sqrt 8) * (3 - Real.sqrt 8) = 1`. -/
theorem alpha_mul_beta : (3 + Real.sqrt 8) * (3 - Real.sqrt 8) = 1 := by
  have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by positivity)
  nlinarith

/-- Certified `S`-scaled enclosure of `Real.log (1 + (3 - Real.sqrt 8) ^ n)` from a `T`-scaled
enclosure `[sL, sU]` of `Real.sqrt 2`. -/
theorem log_one_add_beta_pow_mem_Icc {S T sL sU : ℤ} (hS : 0 < S) (hT : 0 < T)
    (hs : (sL : ℝ) ≤ (T : ℝ) * Real.sqrt 2 ∧ (T : ℝ) * Real.sqrt 2 ≤ (sU : ℝ))
    (hsL0 : 0 ≤ sL) (n N : ℕ) :
    let ab := alphaPowPair n
    let pL := (2 * ab.1 + 1) * T + 2 * ab.2 * sL
    let pU := (2 * ab.1 + 1) * T + 2 * ab.2 * sU
    (artanhLower S pU T N : ℝ) / (S : ℝ) ≤ Real.log (1 + (3 - Real.sqrt 8) ^ n) ∧
      Real.log (1 + (3 - Real.sqrt 8) ^ n) ≤ (artanhUpper S pL T N : ℝ) / (S : ℝ) := by
  obtain ⟨ha, hb, hab⟩ := alphaPowPair_spec n
  dsimp only
  set a := (alphaPowPair n).1
  set b := (alphaPowPair n).2
  set pL := (2 * a + 1) * T + 2 * b * sL
  set pU := (2 * a + 1) * T + 2 * b * sU
  have hTpL : T < pL := by
    have : 0 ≤ 2 * b * sL := mul_nonneg (by omega) hsL0
    nlinarith
  have hpLU : pL ≤ pU := by
    have hsLU : sL ≤ sU := Int.cast_le.mp (le_trans hs.1 hs.2)
    have : 2 * b * sL ≤ 2 * b * sU := mul_le_mul_of_nonneg_left hsLU (by omega)
    omega
  have hTpU : T < pU := lt_of_lt_of_le hTpL hpLU
  have halpha_pos : 0 < (3 + Real.sqrt 8) ^ n := by positivity
  have hbeta_inv : (3 - Real.sqrt 8) ^ n = ((3 + Real.sqrt 8) ^ n)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← mul_pow, alpha_mul_beta, one_pow])
  set y : ℝ := 2 * (3 + Real.sqrt 8) ^ n + 1
  have hy_id : 1 + (3 - Real.sqrt 8) ^ n = (y + 1) / (y - 1) := by
    rw [hbeta_inv, show y - 1 = 2 * (3 + Real.sqrt 8) ^ n by ring,
      show y + 1 = 2 * (3 + Real.sqrt 8) ^ n + 2 by ring]
    have hne : (3 + Real.sqrt 8) ^ n ≠ 0 := halpha_pos.ne'
    field_simp
  have hTy_bounds : (pL : ℝ) ≤ (T : ℝ) * y ∧ (T : ℝ) * y ≤ (pU : ℝ) := by
    have hTy_eq : (T : ℝ) * y = (2 * (a : ℝ) + 1) * (T : ℝ) +
        2 * (b : ℝ) * ((T : ℝ) * Real.sqrt 2) := by simp only [y, ← hab]; ring
    have hb0 : (0 : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : 0 ≤ 2 * b)
    exact ⟨by rw [hTy_eq]; push_cast [pL]; nlinarith [hs.1],
      by rw [hTy_eq]; push_cast [pU]; nlinarith [hs.2]⟩
  have hpLmT : (0 : ℝ) < (pL : ℝ) - (T : ℝ) := by exact_mod_cast sub_pos.mpr hTpL
  have hpUmT : (0 : ℝ) < (pU : ℝ) - (T : ℝ) := by exact_mod_cast sub_pos.mpr hTpU
  have hym1 : 0 < y - 1 := by linarith
  have hTR : (0 : ℝ) < (T : ℝ) := Int.cast_pos.mpr hT
  have hfracL : ((pU : ℝ) + (T : ℝ)) / ((pU : ℝ) - (T : ℝ)) ≤ (y + 1) / (y - 1) := by
    rw [div_le_div_iff₀ hpUmT hym1]; nlinarith [hTy_bounds.2]
  have hfracU : (y + 1) / (y - 1) ≤ ((pL : ℝ) + (T : ℝ)) / ((pL : ℝ) - (T : ℝ)) := by
    rw [div_le_div_iff₀ hym1 hpLmT]; nlinarith [hTy_bounds.1]
  rw [hy_id]
  exact ⟨le_trans (artanh_rat_mem_Icc hS hT hTpU N).1
      (Real.log_le_log (div_pos (by linarith) hpUmT) hfracL),
    le_trans (Real.log_le_log (div_pos (by linarith) hym1) hfracU)
      (artanh_rat_mem_Icc hS hT hTpL N).2⟩

private lemma machin_log_two :
    Real.log 2 = 7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
  conv_lhs => rw [show (2 : ℝ) = (16 / 15 : ℝ) ^ 7 * (25 / 24) ^ 5 * (81 / 80) ^ 3 by norm_num]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

private lemma machin_log_three :
    Real.log 3 = 11 * Real.log (16 / 15) + 8 * Real.log (25 / 24) + 5 * Real.log (81 / 80) := by
  conv_lhs => rw [show (3 : ℝ) = (16 / 15 : ℝ) ^ 11 * (25 / 24) ^ 8 * (81 / 80) ^ 5 by norm_num]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

private lemma machin_log_five :
    Real.log 5 = 16 * Real.log (16 / 15) + 12 * Real.log (25 / 24) + 7 * Real.log (81 / 80) := by
  conv_lhs => rw [show (5 : ℝ) = (16 / 15 : ℝ) ^ 16 * (25 / 24) ^ 12 * (81 / 80) ^ 7 by norm_num]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

private lemma machin_log_seventeen :
    Real.log 17 = 8 * Real.log 2 - Real.log 3 - Real.log 5 - Real.log (256 / 255) := by
  have h : (17 : ℝ) * 3 * 5 * (256 / 255) = (2 : ℝ) ^ 8 := by norm_num
  have hlog := congrArg Real.log h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog; linarith

private lemma two_mul_log_alpha :
    2 * Real.log (3 + Real.sqrt 8) =
      Real.log 2 + Real.log 17 - Real.log (1 + (3 - Real.sqrt 8) ^ 4) := by
  have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by positivity)
  have hprod : (3 + Real.sqrt 8) ^ 2 * (1 + (3 - Real.sqrt 8) ^ 4) = 2 * 17 := by
    calc (3 + Real.sqrt 8) ^ 2 * (1 + (3 - Real.sqrt 8) ^ 4)
        = (3 + Real.sqrt 8) ^ 2 +
            ((3 + Real.sqrt 8) * (3 - Real.sqrt 8)) ^ 2 * (3 - Real.sqrt 8) ^ 2 := by ring
      _ = (3 + Real.sqrt 8) ^ 2 + 1 ^ 2 * (3 - Real.sqrt 8) ^ 2 := by rw [alpha_mul_beta]
      _ = 2 * 17 := by nlinarith
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at hlog
  push_cast at hlog; linarith

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log 2`. -/
@[expose] def logTwoL460 : ℤ :=
  7 * artanhLower scale460 31 1 48 + 5 * artanhLower scale460 49 1 42 +
    3 * artanhLower scale460 161 1 34

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log 2`. -/
@[expose] def logTwoU460 : ℤ :=
  7 * artanhUpper scale460 31 1 48 + 5 * artanhUpper scale460 49 1 42 +
    3 * artanhUpper scale460 161 1 34

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log 3`. -/
@[expose] def logThreeL460 : ℤ :=
  11 * artanhLower scale460 31 1 48 + 8 * artanhLower scale460 49 1 42 +
    5 * artanhLower scale460 161 1 34

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log 3`. -/
@[expose] def logThreeU460 : ℤ :=
  11 * artanhUpper scale460 31 1 48 + 8 * artanhUpper scale460 49 1 42 +
    5 * artanhUpper scale460 161 1 34

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log 5`. -/
@[expose] def logFiveL460 : ℤ :=
  16 * artanhLower scale460 31 1 48 + 12 * artanhLower scale460 49 1 42 +
    7 * artanhLower scale460 161 1 34

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log 5`. -/
@[expose] def logFiveU460 : ℤ :=
  16 * artanhUpper scale460 31 1 48 + 12 * artanhUpper scale460 49 1 42 +
    7 * artanhUpper scale460 161 1 34

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log 17`. -/
@[expose] def logSeventeenL460 : ℤ :=
  8 * logTwoL460 - logThreeU460 - logFiveU460 - artanhUpper scale460 511 1 28

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log 17`. -/
@[expose] def logSeventeenU460 : ℤ :=
  8 * logTwoU460 - logThreeL460 - logFiveL460 - artanhLower scale460 511 1 28

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log (3 + Real.sqrt 8)`. -/
@[expose] def logAlphaL460 : ℤ :=
  let ab := alphaPowPair 4
  let pL := (2 * ab.1 + 1) * scale468 + 2 * ab.2 * sqrtTwoL468
  (logTwoL460 + logSeventeenL460 - artanhUpper scale460 pL scale468 24) / 2

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log (3 + Real.sqrt 8)`. -/
@[expose] def logAlphaU460 : ℤ :=
  let ab := alphaPowPair 4
  let pU := (2 * ab.1 + 1) * scale468 + 2 * ab.2 * sqrtTwoU468
  cdiv (logTwoU460 + logSeventeenU460 - artanhLower scale460 pU scale468 24) 2

/-- Lower `2 ^ 460`-scaled integer bound on `Real.log (3 + Real.sqrt 8) / Real.log 2`. -/
@[expose] def tauL460 : ℤ := (logAlphaL460 * scale460) / logTwoU460

/-- Upper `2 ^ 460`-scaled integer bound on `Real.log (3 + Real.sqrt 8) / Real.log 2`. -/
@[expose] def tauU460 : ℤ := cdiv (logAlphaU460 * scale460) logTwoL460

/-- Lower `2 ^ 256`-scaled integer bound on `Real.log 2`. -/
@[expose] def logTwoL256 : ℤ :=
  7 * artanhLower scale256 31 1 27 + 5 * artanhLower scale256 49 1 24 +
    3 * artanhLower scale256 161 1 19

/-- Upper `2 ^ 256`-scaled integer bound on `Real.log 2`. -/
@[expose] def logTwoU256 : ℤ :=
  7 * artanhUpper scale256 31 1 27 + 5 * artanhUpper scale256 49 1 24 +
    3 * artanhUpper scale256 161 1 19

/-- Definitional equation for `Papers.arxiv_2212_06372.logTwoL256`. -/
theorem logTwoL256_def :
    logTwoL256 = 7 * artanhLower scale256 31 1 27 + 5 * artanhLower scale256 49 1 24 +
      3 * artanhLower scale256 161 1 19 := rfl

/-- Definitional equation for `Papers.arxiv_2212_06372.logTwoU256`. -/
theorem logTwoU256_def :
    logTwoU256 = 7 * artanhUpper scale256 31 1 27 + 5 * artanhUpper scale256 49 1 24 +
      3 * artanhUpper scale256 161 1 19 := rfl

/-- Lower `2 ^ 256`-scaled integer bound on `Real.log 3`. -/
@[expose] def logThreeL256 : ℤ :=
  11 * artanhLower scale256 31 1 27 + 8 * artanhLower scale256 49 1 24 +
    5 * artanhLower scale256 161 1 19

/-- Upper `2 ^ 256`-scaled integer bound on `Real.log 3`. -/
@[expose] def logThreeU256 : ℤ :=
  11 * artanhUpper scale256 31 1 27 + 8 * artanhUpper scale256 49 1 24 +
    5 * artanhUpper scale256 161 1 19

/-- Lower `2 ^ 256`-scaled integer bound on `Real.log 5`. -/
@[expose] def logFiveL256 : ℤ :=
  16 * artanhLower scale256 31 1 27 + 12 * artanhLower scale256 49 1 24 +
    7 * artanhLower scale256 161 1 19

/-- Upper `2 ^ 256`-scaled integer bound on `Real.log 5`. -/
@[expose] def logFiveU256 : ℤ :=
  16 * artanhUpper scale256 31 1 27 + 12 * artanhUpper scale256 49 1 24 +
    7 * artanhUpper scale256 161 1 19

/-- Lower `2 ^ 256`-scaled integer bound on `Real.log 17`. -/
@[expose] def logSeventeenL256 : ℤ :=
  8 * logTwoL256 - logThreeU256 - logFiveU256 - artanhUpper scale256 511 1 16

/-- Upper `2 ^ 256`-scaled integer bound on `Real.log 17`. -/
@[expose] def logSeventeenU256 : ℤ :=
  8 * logTwoU256 - logThreeL256 - logFiveL256 - artanhLower scale256 511 1 16

/-- Lower `2 ^ 256`-scaled integer bound on `Real.log (3 + Real.sqrt 8)`. -/
@[expose] def logAlphaL256 : ℤ :=
  let ab := alphaPowPair 4
  let pL := (2 * ab.1 + 1) * scale256 + 2 * ab.2 * sqrtTwoL256
  (logTwoL256 + logSeventeenL256 - artanhUpper scale256 pL scale256 14) / 2

/-- Upper `2 ^ 256`-scaled integer bound on `Real.log (3 + Real.sqrt 8)`. -/
@[expose] def logAlphaU256 : ℤ :=
  let ab := alphaPowPair 4
  let pU := (2 * ab.1 + 1) * scale256 + 2 * ab.2 * sqrtTwoU256
  cdiv (logTwoU256 + logSeventeenU256 - artanhLower scale256 pU scale256 14) 2

private lemma machin_bundle_bounds {S : ℤ} (hS : 0 < S) (N1 N2 N3 N4 : ℕ) :
    let u16L := artanhLower S 31 1 N1; let u16U := artanhUpper S 31 1 N1
    let u25L := artanhLower S 49 1 N2; let u25U := artanhUpper S 49 1 N2
    let u81L := artanhLower S 161 1 N3; let u81U := artanhUpper S 161 1 N3
    let u256L := artanhLower S 511 1 N4; let u256U := artanhUpper S 511 1 N4
    let l2L := 7 * u16L + 5 * u25L + 3 * u81L
    let l2U := 7 * u16U + 5 * u25U + 3 * u81U
    let l3L := 11 * u16L + 8 * u25L + 5 * u81L
    let l3U := 11 * u16U + 8 * u25U + 5 * u81U
    let l5L := 16 * u16L + 12 * u25L + 7 * u81L
    let l5U := 16 * u16U + 12 * u25U + 7 * u81U
    let l17L := 8 * l2L - l3U - l5U - u256U
    let l17U := 8 * l2U - l3L - l5L - u256L
    ((l2L : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (l2U : ℝ)) ∧
      ((l3L : ℝ) ≤ (S : ℝ) * Real.log 3 ∧ (S : ℝ) * Real.log 3 ≤ (l3U : ℝ)) ∧
      ((l5L : ℝ) ≤ (S : ℝ) * Real.log 5 ∧ (S : ℝ) * Real.log 5 ≤ (l5U : ℝ)) ∧
      ((l17L : ℝ) ≤ (S : ℝ) * Real.log 17 ∧ (S : ℝ) * Real.log 17 ≤ (l17U : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have b16 := artanh_rat_mem_Icc hS (by decide : (0 : ℤ) < 1) (by decide : (1 : ℤ) < 31) N1
  have b25 := artanh_rat_mem_Icc hS (by decide : (0 : ℤ) < 1) (by decide : (1 : ℤ) < 49) N2
  have b81 := artanh_rat_mem_Icc hS (by decide : (0 : ℤ) < 1) (by decide : (1 : ℤ) < 161) N3
  have b256 := artanh_rat_mem_Icc hS (by decide : (0 : ℤ) < 1) (by decide : (1 : ℤ) < 511) N4
  rw [show (((31 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / (((31 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) = 16 / 15 by
    norm_num, div_le_iff₀ hSR, le_div_iff₀ hSR] at b16
  rw [show (((49 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / (((49 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) = 25 / 24 by
    norm_num, div_le_iff₀ hSR, le_div_iff₀ hSR] at b25
  rw [show (((161 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / (((161 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) = 81 / 80 by
    norm_num, div_le_iff₀ hSR, le_div_iff₀ hSR] at b81
  rw [show (((511 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / (((511 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)) = 256 / 255 by
    norm_num, div_le_iff₀ hSR, le_div_iff₀ hSR] at b256
  dsimp only; push_cast
  have hm2 : (S : ℝ) * Real.log 2 = 7 * (Real.log (16 / 15) * (S : ℝ)) +
      5 * (Real.log (25 / 24) * (S : ℝ)) + 3 * (Real.log (81 / 80) * (S : ℝ)) := by
    rw [machin_log_two]; ring
  have hm3 : (S : ℝ) * Real.log 3 = 11 * (Real.log (16 / 15) * (S : ℝ)) +
      8 * (Real.log (25 / 24) * (S : ℝ)) + 5 * (Real.log (81 / 80) * (S : ℝ)) := by
    rw [machin_log_three]; ring
  have hm5 : (S : ℝ) * Real.log 5 = 16 * (Real.log (16 / 15) * (S : ℝ)) +
      12 * (Real.log (25 / 24) * (S : ℝ)) + 7 * (Real.log (81 / 80) * (S : ℝ)) := by
    rw [machin_log_five]; ring
  have hm17 : (S : ℝ) * Real.log 17 = 8 * ((S : ℝ) * Real.log 2) - (S : ℝ) * Real.log 3 -
      (S : ℝ) * Real.log 5 - Real.log (256 / 255) * (S : ℝ) := by
    rw [machin_log_seventeen]; ring
  refine ⟨⟨by linarith [b16.1, b25.1, b81.1], by linarith [b16.2, b25.2, b81.2]⟩,
    ⟨by linarith [b16.1, b25.1, b81.1], by linarith [b16.2, b25.2, b81.2]⟩,
    ⟨by linarith [b16.1, b25.1, b81.1], by linarith [b16.2, b25.2, b81.2]⟩,
    ⟨by linarith [b16.1, b25.1, b81.1, b16.2, b25.2, b81.2, b256.2],
     by linarith [b16.1, b25.1, b81.1, b16.2, b25.2, b81.2, b256.1]⟩⟩

/-- Certified `2 ^ 460`-scaled integer enclosures of `Real.log 2`, `Real.log 3`, `Real.log 5`,
and `Real.log 17`. -/
theorem logs460_mem_Icc :
    ((logTwoL460 : ℝ) ≤ (scale460 : ℝ) * Real.log 2 ∧
        (scale460 : ℝ) * Real.log 2 ≤ (logTwoU460 : ℝ)) ∧
      ((logThreeL460 : ℝ) ≤ (scale460 : ℝ) * Real.log 3 ∧
        (scale460 : ℝ) * Real.log 3 ≤ (logThreeU460 : ℝ)) ∧
      ((logFiveL460 : ℝ) ≤ (scale460 : ℝ) * Real.log 5 ∧
        (scale460 : ℝ) * Real.log 5 ≤ (logFiveU460 : ℝ)) ∧
      ((logSeventeenL460 : ℝ) ≤ (scale460 : ℝ) * Real.log 17 ∧
        (scale460 : ℝ) * Real.log 17 ≤ (logSeventeenU460 : ℝ)) :=
  machin_bundle_bounds (by decide : 0 < scale460) 48 42 34 28

/-- Certified `2 ^ 256`-scaled integer enclosures of `Real.log 2`, `Real.log 3`, `Real.log 5`,
and `Real.log 17`. -/
theorem logs256_mem_Icc :
    ((logTwoL256 : ℝ) ≤ (scale256 : ℝ) * Real.log 2 ∧
        (scale256 : ℝ) * Real.log 2 ≤ (logTwoU256 : ℝ)) ∧
      ((logThreeL256 : ℝ) ≤ (scale256 : ℝ) * Real.log 3 ∧
        (scale256 : ℝ) * Real.log 3 ≤ (logThreeU256 : ℝ)) ∧
      ((logFiveL256 : ℝ) ≤ (scale256 : ℝ) * Real.log 5 ∧
        (scale256 : ℝ) * Real.log 5 ≤ (logFiveU256 : ℝ)) ∧
      ((logSeventeenL256 : ℝ) ≤ (scale256 : ℝ) * Real.log 17 ∧
        (scale256 : ℝ) * Real.log 17 ≤ (logSeventeenU256 : ℝ)) :=
  machin_bundle_bounds (by decide : 0 < scale256) 27 24 19 16

/-- Certified `2 ^ 256`-scaled integer enclosure of `Real.log 2`. -/
theorem logTwo256_mem_Icc :
    (logTwoL256 : ℝ) ≤ (scale256 : ℝ) * Real.log 2 ∧
      (scale256 : ℝ) * Real.log 2 ≤ (logTwoU256 : ℝ) :=
  logs256_mem_Icc.1

private lemma logAlpha_scaled_mem_Icc {S T sL sU l2L l2U l17L l17U : ℤ} (hS : 0 < S) (hT : 0 < T)
    (hsL0 : 0 ≤ sL) (hs : (sL : ℝ) ≤ (T : ℝ) * Real.sqrt 2 ∧ (T : ℝ) * Real.sqrt 2 ≤ (sU : ℝ))
    (hl2 : (l2L : ℝ) ≤ (S : ℝ) * Real.log 2 ∧ (S : ℝ) * Real.log 2 ≤ (l2U : ℝ))
    (hl17 : (l17L : ℝ) ≤ (S : ℝ) * Real.log 17 ∧ (S : ℝ) * Real.log 17 ≤ (l17U : ℝ)) (N : ℕ) :
    let ab := alphaPowPair 4
    let pL := (2 * ab.1 + 1) * T + 2 * ab.2 * sL
    let pU := (2 * ab.1 + 1) * T + 2 * ab.2 * sU
    (((l2L + l17L - artanhUpper S pL T N) / 2 : ℤ) : ℝ) ≤ (S : ℝ) * Real.log (3 + Real.sqrt 8) ∧
      (S : ℝ) * Real.log (3 + Real.sqrt 8) ≤
        (cdiv (l2U + l17U - artanhLower S pU T N) 2 : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hb4 := log_one_add_beta_pow_mem_Icc hS hT hs hsL0 4 N
  dsimp only at hb4 ⊢
  rw [div_le_iff₀ hSR, le_div_iff₀ hSR] at hb4
  have hid : 2 * ((S : ℝ) * Real.log (3 + Real.sqrt 8)) =
      (S : ℝ) * Real.log 2 + (S : ℝ) * Real.log 17 -
        Real.log (1 + (3 - Real.sqrt 8) ^ 4) * (S : ℝ) := by
    linear_combination (S : ℝ) * two_mul_log_alpha
  have hdL := cast_ediv_le_div (a := l2L + l17L -
    artanhUpper S ((2 * (alphaPowPair 4).1 + 1) * T + 2 * (alphaPowPair 4).2 * sL) T N)
    (by decide : (0 : ℤ) < 2)
  have hdU := div_le_cast_cdiv (a := l2U + l17U -
    artanhLower S ((2 * (alphaPowPair 4).1 + 1) * T + 2 * (alphaPowPair 4).2 * sU) T N)
    (by decide : (0 : ℤ) < 2)
  push_cast at hdL hdU
  exact ⟨by linarith [hl2.1, hl17.1, hb4.2], by linarith [hl2.2, hl17.2, hb4.1]⟩

/-- Certified `2 ^ 460`-scaled integer enclosure of `Real.log (3 + Real.sqrt 8)`. -/
theorem logAlpha460_mem_Icc :
    (logAlphaL460 : ℝ) ≤ (scale460 : ℝ) * Real.log (3 + Real.sqrt 8) ∧
      (scale460 : ℝ) * Real.log (3 + Real.sqrt 8) ≤ (logAlphaU460 : ℝ) :=
  logAlpha_scaled_mem_Icc (by decide) (by decide) (by decide) sqrtTwo468_mem_Icc
    logs460_mem_Icc.1 logs460_mem_Icc.2.2.2 24

/-- Certified `2 ^ 256`-scaled integer enclosure of `Real.log (3 + Real.sqrt 8)`. -/
theorem logAlpha256_mem_Icc :
    (logAlphaL256 : ℝ) ≤ (scale256 : ℝ) * Real.log (3 + Real.sqrt 8) ∧
      (scale256 : ℝ) * Real.log (3 + Real.sqrt 8) ≤ (logAlphaU256 : ℝ) :=
  logAlpha_scaled_mem_Icc (by decide) (by decide) (by decide) sqrtTwo256_mem_Icc
    logs256_mem_Icc.1 logs256_mem_Icc.2.2.2 14

/-! ### Six-decimal rational constant bounds for Matveev step arithmetic -/

/-- Rational lower bound `(a : ℝ) / (b : ℝ) < x` from an `S`-scaled integer lower bound
`L ≤ S * x` and `a * S < b * L`. -/
theorem gt_div_of_scaled {S L a b : ℤ} {x : ℝ} (hS : 0 < S) (hb : 0 < b)
    (hx : (L : ℝ) ≤ (S : ℝ) * x) (hcert : a * S < b * L) :
    (a : ℝ) / (b : ℝ) < x := by
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcertR : (a : ℝ) * (S : ℝ) < (b : ℝ) * (L : ℝ) := by exact_mod_cast hcert
  rw [div_lt_iff₀ hbR]; nlinarith

/-- Rational upper bound `x < (a : ℝ) / (b : ℝ)` from an `S`-scaled integer upper bound
`S * x ≤ U` and `b * U < a * S`. -/
theorem lt_div_of_scaled {S U a b : ℤ} {x : ℝ} (hS : 0 < S) (hb : 0 < b)
    (hx : (S : ℝ) * x ≤ (U : ℝ)) (hcert : b * U < a * S) :
    x < (a : ℝ) / (b : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcertR : (b : ℝ) * (U : ℝ) < (a : ℝ) * (S : ℝ) := by exact_mod_cast hcert
  rw [lt_div_iff₀ hbR]; nlinarith

/-- Lower rational bound `1.414213 < Real.sqrt 2`. -/
theorem sqrt_two_gt_1414213 : (1414213 : ℝ) / 1000000 < Real.sqrt 2 :=
  gt_div_of_scaled (a := 1414213) (b := 1000000) (by decide) (by decide)
    sqrtTwo256_mem_Icc.1 (by decide)

/-- Upper rational bound `Real.sqrt 2 < 1.414214`. -/
theorem sqrt_two_lt_1414214 : Real.sqrt 2 < (1414214 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 1414214) (b := 1000000) (by decide) (by decide)
    sqrtTwo256_mem_Icc.2 (by decide)

/-- Lower rational bound `0.693147 < Real.log 2`. -/
theorem log_two_gt_693147 : (693147 : ℝ) / 1000000 < Real.log 2 :=
  gt_div_of_scaled (a := 693147) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.1.1 (by decide)

/-- Upper rational bound `Real.log 2 < 0.693148`. -/
theorem log_two_lt_693148 : Real.log 2 < (693148 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 693148) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.1.2 (by decide)

/-- Lower rational bound `1.098612 < Real.log 3`. -/
theorem log_three_gt_1098612 : (1098612 : ℝ) / 1000000 < Real.log 3 :=
  gt_div_of_scaled (a := 1098612) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.2.1.1 (by decide)

/-- Upper rational bound `Real.log 3 < 1.098613`. -/
theorem log_three_lt_1098613 : Real.log 3 < (1098613 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 1098613) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.2.1.2 (by decide)

/-- Lower rational bound `1.609437 < Real.log 5`. -/
theorem log_five_gt_1609437 : (1609437 : ℝ) / 1000000 < Real.log 5 :=
  gt_div_of_scaled (a := 1609437) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.2.2.1.1 (by decide)

/-- Upper rational bound `Real.log 5 < 1.609438`. -/
theorem log_five_lt_1609438 : Real.log 5 < (1609438 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 1609438) (b := 1000000) (by decide) (by decide)
    logs256_mem_Icc.2.2.1.2 (by decide)

/-- Lower rational bound `2.302585 < Real.log 10`. -/
theorem log_ten_gt_2302585 : (2302585 : ℝ) / 1000000 < Real.log 10 := by
  rw [show Real.log 10 = Real.log 2 + Real.log 5 by
    rw [← Real.log_mul (by positivity) (by positivity)]; norm_num]
  exact gt_div_of_scaled (S := scale256) (L := logTwoL256 + logFiveL256)
    (a := 2302585) (b := 1000000) (by decide) (by decide)
    (by push_cast; linarith [logs256_mem_Icc.1.1, logs256_mem_Icc.2.2.1.1]) (by decide)

/-- Upper rational bound `Real.log 10 < 2.302586`. -/
theorem log_ten_lt_2302586 : Real.log 10 < (2302586 : ℝ) / 1000000 := by
  rw [show Real.log 10 = Real.log 2 + Real.log 5 by
    rw [← Real.log_mul (by positivity) (by positivity)]; norm_num]
  exact lt_div_of_scaled (S := scale256) (U := logTwoU256 + logFiveU256)
    (a := 2302586) (b := 1000000) (by decide) (by decide)
    (by push_cast; linarith [logs256_mem_Icc.1.2, logs256_mem_Icc.2.2.1.2]) (by decide)

/-- Lower rational bound `1.762747 < Real.log (3 + Real.sqrt 8)`. -/
theorem log_three_add_sqrt_eight_gt : (1762747 : ℝ) / 1000000 < Real.log (3 + Real.sqrt 8) :=
  gt_div_of_scaled (a := 1762747) (b := 1000000) (by decide) (by decide)
    logAlpha256_mem_Icc.1 (by decide)

/-- Upper rational bound `Real.log (3 + Real.sqrt 8) < 1.762748`. -/
theorem log_three_add_sqrt_eight_lt : Real.log (3 + Real.sqrt 8) < (1762748 : ℝ) / 1000000 :=
  lt_div_of_scaled (a := 1762748) (b := 1000000) (by decide) (by decide)
    logAlpha256_mem_Icc.2 (by decide)

/-- Logarithmic identity `Real.log (4 * Real.sqrt 2) = (5 / 2 : ℝ) * Real.log 2`. -/
theorem log_four_mul_sqrt_two_eq : Real.log (4 * Real.sqrt 2) = (5 / 2 : ℝ) * Real.log 2 := by
  have hlog := congrArg Real.log (show (4 * Real.sqrt 2) ^ 2 = (2 : ℝ) ^ 5 by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Lower rational bound `1.732867 < Real.log (4 * Real.sqrt 2)`. -/
theorem log_four_mul_sqrt_two_gt : (1732867 : ℝ) / 1000000 < Real.log (4 * Real.sqrt 2) := by
  rw [log_four_mul_sqrt_two_eq]
  exact gt_div_of_scaled (S := 2 * scale256) (L := 5 * logTwoL256)
    (a := 1732867) (b := 1000000) (by decide) (by decide)
    (by push_cast; linarith [logs256_mem_Icc.1.1]) (by decide)

/-- Upper rational bound `Real.log (4 * Real.sqrt 2) < 1.732868`. -/
theorem log_four_mul_sqrt_two_lt : Real.log (4 * Real.sqrt 2) < (1732868 : ℝ) / 1000000 := by
  rw [log_four_mul_sqrt_two_eq]
  exact lt_div_of_scaled (S := 2 * scale256) (U := 5 * logTwoU256)
    (a := 1732868) (b := 1000000) (by decide) (by decide)
    (by push_cast; linarith [logs256_mem_Icc.1.2]) (by decide)

end Papers.arxiv_2212_06372
