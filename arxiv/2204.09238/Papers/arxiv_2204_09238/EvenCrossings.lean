module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09238.Defs
public import Papers.arxiv_2204_09238.BinomialIdentities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Even Crossing Number Counts and Total Genera

This module formalizes Section 3.1 of Masaaki Suzuki and Anh T. Tran, *Genera and crossing
numbers of $2$-bridge knots* (`arXiv:2204.09238v1`), establishing closed forms for the
intermediate sign-change slice sums $A_l$ and $B_l$, the even crossing number case of the
Ernst–Sumners knot count formula (Theorem 2.1), and the even crossing number case of the total
genus formula (Proposition 3.1), using only standard Lean axioms.

## Main results

* `evenA`, `evenB`: intermediate slice sums $A_l$ and $B_l$ for crossing number $c = 2k$ and
  sign-change count $\ell = 2l$.
* `evenA_eq_sum`, `evenB_eq_sum`: binomial sum representations of $A_l$ and $B_l$.
* `evenA_closed`, `evenA_last`, `two_mul_evenB_closed`, `evenB_sub_two`, `evenB_last`,
  `two_mul_evenB_real`: closed-form evaluations of $A_l$ and $2 B_l$.
* `three_mul_TK_even`, `TK_even_real`: exact knot count $TK(2k) = (2^{2k-2} - 1) / 3$.
* `thirty_six_mul_TG_even`, `TG_even_real`: exact total genus
  $TG(2k) = ((3(2k) + 1) 2^{2k-2} - 16) / 36$.
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Private reindexing and power helpers -/

private theorem sum_Icc_shift_eq_range {k l : ℕ} (hl : l + 2 ≤ k) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), f (2 * m - 2 * l - 1) =
      ∑ q ∈ Finset.range ((k - l) / 2), f (2 * q + 1) := by
  refine Finset.sum_bij (fun m _ ↦ m - (l + 1)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    refine ⟨q + l + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    congr 1
    omega

private theorem sum_range_reflect_nat {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range n, f l = ∑ q ∈ Finset.range n, f (n - 1 - q) := by
  refine Finset.sum_bij (fun l _ ↦ n - 1 - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ h
    rw [Finset.mem_range] at hl₁ hl₂
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    exact ⟨n - 1 - q, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l hl
    rw [Finset.mem_range] at hl
    congr 1
    omega

private theorem four_pow_eq_two_pow_two_mul (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private theorem four_pow_real_eq_two_pow_two_mul (n : ℕ) : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-! ### Intermediate slice sums $A_l$ and $B_l$ -/

/-- The number of $2$-bridge knots with crossing number `2 * k` and `2 * l` sign changes. -/
noncomputable def evenA (k l : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), (knotsSlice (2 * k) (2 * l) m).card

/-- Definitional formula for `evenA`. -/
theorem evenA_def (k l : ℕ) :
    evenA k l = ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), (knotsSlice (2 * k) (2 * l) m).card := by
  rfl

/-- The sum of genera of $2$-bridge knots with crossing number `2 * k` and `2 * l` sign changes. -/
noncomputable def evenB (k l : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), m * (knotsSlice (2 * k) (2 * l) m).card

/-- Definitional formula for `evenB`. -/
theorem evenB_def (k l : ℕ) :
    evenB k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2), m * (knotsSlice (2 * k) (2 * l) m).card := by
  rfl

/-- Decomposition of `TK (2 * k)` as the sum of `evenA k l` over `l < k`. -/
theorem TK_even_eq_sum_evenA {k : ℕ} (hk : 2 ≤ k) :
    TK (2 * k) = ∑ l ∈ Finset.range k, evenA k l :=
  TK_even_eq_sum hk

/-- Decomposition of `TG (2 * k)` as the sum of `evenB k l` over `l < k`. -/
theorem TG_even_eq_sum_evenB {k : ℕ} (hk : 2 ≤ k) :
    TG (2 * k) = ∑ l ∈ Finset.range k, evenB k l :=
  TG_even_eq_sum hk

/-- Binomial sum formula for `evenA k l`. -/
theorem evenA_eq_sum {k l : ℕ} (hk : 2 ≤ k) :
    evenA k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        (k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1) := by
  rw [evenA_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [card_knotsSlice_even hk (by omega), choose_mul_choose_eq (k + l - 1) (2 * m - 1) (2 * l)
    (by omega)]
  have h1 : k + l - 1 - 2 * l = k - l - 1 := by omega
  have h2 : 2 * m - 1 - 2 * l = 2 * m - 2 * l - 1 := by omega
  rw [h1, h2]

/-- Binomial sum formula for `evenB k l`. -/
theorem evenB_eq_sum {k l : ℕ} (hk : 2 ≤ k) :
    evenB k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
        m * ((k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1)) := by
  rw [evenB_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [card_knotsSlice_even hk (by omega), choose_mul_choose_eq (k + l - 1) (2 * m - 1) (2 * l)
    (by omega)]
  have h1 : k + l - 1 - 2 * l = k - l - 1 := by omega
  have h2 : 2 * m - 1 - 2 * l = 2 * m - 2 * l - 1 := by omega
  rw [h1, h2]

/-! ### Closed forms for `evenA` and `evenB` -/

/-- Closed form of `evenA k l` for `l + 2 ≤ k`. -/
theorem evenA_closed {k l : ℕ} (hk : 2 ≤ k) (hl : l + 2 ≤ k) :
    evenA k l = 2 ^ (k - l - 2) * (k + l - 1).choose (k - l - 1) := by
  rw [evenA_eq_sum hk, ← Finset.mul_sum, sum_Icc_shift_eq_range hl]
  have hsymm : (k + l - 1).choose (2 * l) = (k + l - 1).choose (k - l - 1) := by
    rw [← Nat.choose_symm (by omega : 2 * l ≤ k + l - 1)]
    congr 1
    omega
  have hidx : (k - l) / 2 = (k - l - 1 + 1) / 2 := by omega
  have hexp : k - l - 1 - 1 = k - l - 2 := by omega
  rw [hsymm, hidx, sum_choose_odd (k - l - 1) (by omega), hexp, mul_comm]

/-- Vanishing of the boundary term `evenA k (k - 1)`. -/
theorem evenA_last {k : ℕ} (hk : 2 ≤ k) : evenA k (k - 1) = 0 := by
  rw [evenA_def]
  have hempty : Finset.Icc (k - 1 + 1) ((k + (k - 1)) / 2) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    omega
  rw [hempty, Finset.sum_empty]

/-- Relation expressing `2 * evenB k l` in terms of `evenA k l` and the odd-weighted binomial
sum. -/
private theorem two_mul_evenB_eq_add_weighted {k l : ℕ} (hk : 2 ≤ k) :
    2 * evenB k l =
      (2 * l + 1) * evenA k l +
        (k + l - 1).choose (2 * l) *
          ∑ m ∈ Finset.Icc (l + 1) ((k + l) / 2),
            (2 * m - 2 * l - 1) * (k - l - 1).choose (2 * m - 2 * l - 1) := by
  rw [evenB_eq_sum hk, evenA_eq_sum hk, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have h2m : 2 * m = (2 * l + 1) + (2 * m - 2 * l - 1) := by omega
  calc
    2 * (m * ((k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1)))
      = (2 * m) * ((k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1)) := by
          ring
    _ = ((2 * l + 1) + (2 * m - 2 * l - 1)) *
          ((k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1)) :=
          congrArg (· * _) h2m
    _ = (2 * l + 1) * ((k + l - 1).choose (2 * l) * (k - l - 1).choose (2 * m - 2 * l - 1)) +
          (k + l - 1).choose (2 * l) *
            ((2 * m - 2 * l - 1) * (k - l - 1).choose (2 * m - 2 * l - 1)) := by ring

/-- Natural-number closed form for `2 * evenB k l` when `l + 3 ≤ k`. -/
theorem two_mul_evenB_closed {k l : ℕ} (hk : 2 ≤ k) (hl : l + 3 ≤ k) :
    2 * evenB k l = (k + 3 * l + 1) * 2 ^ (k - l - 3) * (k + l - 1).choose (k - l - 1) := by
  rw [two_mul_evenB_eq_add_weighted hk, evenA_closed hk (by omega),
    sum_Icc_shift_eq_range (by omega) (fun t ↦ t * (k - l - 1).choose t)]
  have hsymm : (k + l - 1).choose (2 * l) = (k + l - 1).choose (k - l - 1) := by
    rw [← Nat.choose_symm (by omega : 2 * l ≤ k + l - 1)]
    congr 1
    omega
  have hidx : (k - l) / 2 = (k - l - 1 + 1) / 2 := by omega
  have hexp1 : k - l - 1 - 2 = k - l - 3 := by omega
  have hexp2 : 2 ^ (k - l - 2) = 2 * 2 ^ (k - l - 3) := by
    have : k - l - 2 = (k - l - 3) + 1 := by omega
    rw [this, pow_succ']
  rw [hsymm, hidx, sum_odd_mul_choose (k - l - 1) (by omega), hexp1, hexp2]
  have hcoeff : (2 * l + 1) * 2 + (k - l - 1) = k + 3 * l + 1 := by omega
  calc
    (2 * l + 1) * (2 * 2 ^ (k - l - 3) * (k + l - 1).choose (k - l - 1)) +
        (k + l - 1).choose (k - l - 1) * ((k - l - 1) * 2 ^ (k - l - 3))
      = ((2 * l + 1) * 2 + (k - l - 1)) * 2 ^ (k - l - 3) * (k + l - 1).choose (k - l - 1) := by
          ring
    _ = (k + 3 * l + 1) * 2 ^ (k - l - 3) * (k + l - 1).choose (k - l - 1) := by rw [hcoeff]

/-- Exact value of `evenB k (k - 2)`. -/
theorem evenB_sub_two {k : ℕ} (hk : 2 ≤ k) : evenB k (k - 2) = (k - 1) * (2 * k - 3) := by
  rw [evenB_eq_sum hk]
  have hIcc : Finset.Icc (k - 2 + 1) ((k + (k - 2)) / 2) = {k - 1} := by
    have h1 : k - 2 + 1 = k - 1 := by omega
    have h2 : (k + (k - 2)) / 2 = k - 1 := by omega
    rw [h1, h2, Finset.Icc_self]
  rw [hIcc, Finset.sum_singleton]
  have h1 : k + (k - 2) - 1 = 2 * k - 3 := by omega
  have h2 : 2 * (k - 2) = (2 * k - 3) - 1 := by omega
  have h3 : k - (k - 2) - 1 = 1 := by omega
  have h4 : 2 * (k - 1) - 2 * (k - 2) - 1 = 1 := by omega
  rw [h1, h3, h4, h2, Nat.choose_self, mul_one, Nat.choose_symm (by omega : 1 ≤ 2 * k - 3),
    Nat.choose_one_right]

/-- Vanishing of the boundary term `evenB k (k - 1)`. -/
theorem evenB_last {k : ℕ} (hk : 2 ≤ k) : evenB k (k - 1) = 0 := by
  rw [evenB_def]
  have hempty : Finset.Icc (k - 1 + 1) ((k + (k - 1)) / 2) = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    omega
  rw [hempty, Finset.sum_empty]

/-- Unified real-valued closed form for `2 * evenB k l` across all `l < k`. -/
theorem two_mul_evenB_real {k l : ℕ} (hk : 2 ≤ k) (hl : l < k) :
    (2 * evenB k l : ℝ) =
      ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3) *
          ((k + l - 1).choose (k - l - 1) : ℝ) +
        (if l = k - 2 then (2 * (k : ℝ) - 3) / 2
          else if l = k - 1 then -((2 * (k : ℝ) - 1) / 2)
          else 0) := by
  split_ifs with h2 h1
  · subst h2
    have hcast :
        (2 * evenB k (k - 2) : ℝ) = (2 : ℝ) * ((k - 1 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ) := by
      have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (evenB_sub_two hk)
      push_cast at h ⊢
      linarith
    have hexp : ((k : ℤ) - ((k - 2 : ℕ) : ℤ) - 3) = -1 := by omega
    have hchoose : (k + (k - 2) - 1).choose (k - (k - 2) - 1) = 2 * k - 3 := by
      have h1 : k + (k - 2) - 1 = 2 * k - 3 := by omega
      have h2 : k - (k - 2) - 1 = 1 := by omega
      rw [h1, h2, Nat.choose_one_right]
    have hcoeff : k + 3 * (k - 2) + 1 = 4 * k - 5 := by omega
    rw [hcast, hexp, hchoose, hcoeff]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk3 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]
      push_cast
      ring
    have hk5 : ((4 * k - 5 : ℕ) : ℝ) = 4 * (k : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega : 5 ≤ 4 * k)]
      push_cast
      ring
    rw [hk1, hk3, hk5]
    norm_num
    ring
  · subst h1
    rw [evenB_last hk]
    have hexp : ((k : ℤ) - ((k - 1 : ℕ) : ℤ) - 3) = -2 := by omega
    have hchoose : (k + (k - 1) - 1).choose (k - (k - 1) - 1) = 1 := by
      have h0 : k - (k - 1) - 1 = 0 := by omega
      rw [h0, Nat.choose_zero_right]
    have hcoeff : k + 3 * (k - 1) + 1 = 4 * k - 2 := by omega
    rw [hexp, hchoose, hcoeff]
    have hk2 : ((4 * k - 2 : ℕ) : ℝ) = 4 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]
      push_cast
      ring
    rw [hk2]
    norm_num
    ring
  · have hl3 : l + 3 ≤ k := by omega
    rw [add_zero]
    have hnat := two_mul_evenB_closed hk hl3
    have hreal :
        (2 * evenB k l : ℝ) =
          ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 3) *
            ((k + l - 1).choose (k - l - 1) : ℝ) := by
      exact_mod_cast hnat
    have hexp : ((k : ℤ) - (l : ℤ) - 3) = ((k - l - 3 : ℕ) : ℤ) := by omega
    rw [hreal, hexp, zpow_natCast]

/-! ### Main results for even crossing numbers -/

/-- Exact integer identity `3 * TK (2 * k) = 2 ^ (2 * k - 2) - 1` for `k ≥ 2`. -/
theorem three_mul_TK_even {k : ℕ} (hk : 2 ≤ k) :
    3 * TK (2 * k) = 2 ^ (2 * k - 2) - 1 := by
  have hTK : 2 * TK (2 * k) + 1 =
      ∑ q ∈ Finset.range k, 2 ^ q * (2 * (k - 1) - q).choose q := by
    have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by
      congr 1
      omega
    have hsplit :
        TK (2 * k) = ∑ l ∈ Finset.range (k - 1), evenA k l := by
      rw [TK_even_eq_sum_evenA hk, hrange, Finset.sum_range_succ, evenA_last hk, add_zero]
    have hsum1 :
        2 * TK (2 * k) =
          ∑ l ∈ Finset.range (k - 1),
            2 ^ (k - l - 1) * (k + l - 1).choose (k - l - 1) := by
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [evenA_closed hk (by omega)]
      have hexp : 2 * 2 ^ (k - l - 2) = 2 ^ (k - l - 1) := by
        have : k - l - 1 = (k - l - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [← mul_assoc, hexp]
    have hsum2 :
        ∑ q ∈ Finset.range k, 2 ^ q * (2 * (k - 1) - q).choose q =
          1 + ∑ l ∈ Finset.range (k - 1),
            2 ^ (k - l - 1) * (k + l - 1).choose (k - l - 1) := by
      rw [hrange, Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one]
      rw [add_comm]
      congr 1
      rw [sum_range_reflect_nat (k - 1)]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have h1 : k - 1 - 1 - l + 1 = k - l - 1 := by omega
      have h2 : 2 * (k - 1) - (k - l - 1) = k + l - 1 := by omega
      rw [h1, h2]
    omega
  have hbeta := three_mul_sum_beta_two (k - 1)
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq, ← hTK, four_pow_eq_two_pow_two_mul] at hbeta
  have h2k : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [h2k] at hbeta
  omega

/-- Real-valued closed form `TK (2 * k) = (2 ^ (2 * k - 2) - 1) / 3` for `k ≥ 2`. -/
theorem TK_even_real {k : ℕ} (hk : 2 ≤ k) :
    (TK (2 * k) : ℝ) = ((2 : ℝ) ^ (2 * k - 2) - 1) / 3 := by
  have hnat := three_mul_TK_even hk
  have hge : 1 ≤ 2 ^ (2 * k - 2) := Nat.one_le_pow _ _ (by omega)
  have hadd : 3 * TK (2 * k) + 1 = 2 ^ (2 * k - 2) := by omega
  have hreal : (3 : ℝ) * (TK (2 * k) : ℝ) + 1 = (2 : ℝ) ^ (2 * k - 2) := by
    exact_mod_cast hadd
  linarith

/-- Exact real-valued identity relating `36 * TG (2 * k)` to `(3 * (2 * k) + 1) * 2 ^ (2 * k - 2)`
for `k ≥ 2`. -/
private theorem thirty_six_mul_TG_even_real {k : ℕ} (hk : 2 ≤ k) :
    (36 : ℝ) * (TG (2 * k) : ℝ) + 16 =
      (3 * ((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * k - 2) := by
  have h2TG :
      (2 : ℝ) * (TG (2 * k) : ℝ) =
        ∑ l ∈ Finset.range k, (2 * evenB k l : ℝ) := by
    rw [TG_even_eq_sum_evenB hk]
    push_cast
    rw [Finset.mul_sum]
  have hsum_split :
      ∑ l ∈ Finset.range k, (2 * evenB k l : ℝ) =
        (∑ l ∈ Finset.range k,
          ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3) *
            ((k + l - 1).choose (k - l - 1) : ℝ)) +
        ∑ l ∈ Finset.range k,
          (if l = k - 2 then (2 * (k : ℝ) - 3) / 2
            else if l = k - 1 then -((2 * (k : ℝ) - 1) / 2)
            else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    exact two_mul_evenB_real hk (Finset.mem_range.mp hl)
  have hcorr :
      ∑ l ∈ Finset.range k,
        (if l = k - 2 then (2 * (k : ℝ) - 3) / 2
          else if l = k - 1 then -((2 * (k : ℝ) - 1) / 2)
          else 0) = -1 := by
    have hrange : Finset.range k = Finset.range ((k - 2) + 2) := by
      congr 1
      omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero :
        ∑ l ∈ Finset.range (k - 2),
          (if l = k - 2 then (2 * (k : ℝ) - 3) / 2
            else if l = k - 1 then -((2 * (k : ℝ) - 1) / 2)
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      split_ifs <;> first | rfl | omega
    rw [hzero, zero_add]
    split_ifs <;> try omega
    ring
  have h8TG :
      (8 : ℝ) * (TG (2 * k) : ℝ) =
        (∑ l ∈ Finset.range k,
          ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
            ((k + l - 1).choose (k - l - 1) : ℝ)) - 4 := by
    have hmul :
        (4 : ℝ) *
          ∑ l ∈ Finset.range k,
            ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3) *
              ((k + l - 1).choose (k - l - 1) : ℝ) =
          ∑ l ∈ Finset.range k,
            ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
              ((k + l - 1).choose (k - l - 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have hpow : (4 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3) = (2 : ℝ) ^ (k - l - 1) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
        have hexp : (2 : ℤ) + ((k : ℤ) - (l : ℤ) - 3) = ((k - l - 1 : ℕ) : ℤ) := by omega
        rw [h4, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hexp, zpow_natCast]
      calc
        (4 : ℝ) *
            (((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3) *
              ((k + l - 1).choose (k - l - 1) : ℝ))
          = ((k + 3 * l + 1 : ℕ) : ℝ) * ((4 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (l : ℤ) - 3)) *
              ((k + l - 1).choose (k - l - 1) : ℝ) := by ring
        _ = ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
              ((k + l - 1).choose (k - l - 1) : ℝ) := by rw [hpow]
    linarith
  have hreflect :
      ∑ l ∈ Finset.range k,
        ((k + 3 * l + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
          ((k + l - 1).choose (k - l - 1) : ℝ) =
        (4 * (k : ℝ) - 2) *
          ∑ q ∈ Finset.range k, (2 : ℝ) ^ q * ((2 * (k - 1) - q).choose q : ℝ) -
        3 * ∑ q ∈ Finset.range k, (q : ℝ) * (2 : ℝ) ^ q * ((2 * (k - 1) - q).choose q : ℝ) := by
    rw [sum_range_reflect_nat k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : k - (k - 1 - q) - 1 = q := by omega
    have h2 : k + (k - 1 - q) - 1 = 2 * (k - 1) - q := by omega
    have h3 : ((k + 3 * (k - 1 - q) + 1 : ℕ) : ℝ) = 4 * (k : ℝ) - 2 - 3 * (q : ℝ) := by
      have hnat : k + 3 * (k - 1 - q) + 1 + 3 * q + 2 = 4 * k := by omega
      have hreal : ((k + 3 * (k - 1 - q) + 1 : ℕ) : ℝ) + 3 * (q : ℝ) + 2 = 4 * (k : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [h1, h2, h3]
    ring
  have hbeta0 := lemma_2_2_beta_two (k - 1)
  have hbeta1 := lemma_2_3_beta (k - 1)
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hbeta0 hbeta1
  rw [hreflect, hbeta0, hbeta1] at h8TG
  have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hpow : (4 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (2 * k - 2) := by
    rw [four_pow_real_eq_two_pow_two_mul]
    congr 1
    omega
  rw [hksub, hpow] at h8TG
  push_cast
  linarith

/-- Exact integer identity `36 * TG (2 * k) = (3 * (2 * k) + 1) * 2 ^ (2 * k - 2) - 16` for
`k ≥ 2`. -/
theorem thirty_six_mul_TG_even {k : ℕ} (hk : 2 ≤ k) :
    36 * TG (2 * k) = (3 * (2 * k) + 1) * 2 ^ (2 * k - 2) - 16 := by
  have hreal := thirty_six_mul_TG_even_real hk
  have hnat : 36 * TG (2 * k) + 16 = (3 * (2 * k) + 1) * 2 ^ (2 * k - 2) := by
    exact_mod_cast hreal
  omega

/-- Real-valued closed form
`TG (2 * k) = ((3 * (2 * k) + 1) * 2 ^ (2 * k - 2) - 16) / 36` for `k ≥ 2`. -/
theorem TG_even_real {k : ℕ} (hk : 2 ≤ k) :
    (TG (2 * k) : ℝ) = ((3 * ((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 * k - 2) - 16) / 36 := by
  linarith [thirty_six_mul_TG_even_real hk]

end

end Papers.arxiv_2204_09238
