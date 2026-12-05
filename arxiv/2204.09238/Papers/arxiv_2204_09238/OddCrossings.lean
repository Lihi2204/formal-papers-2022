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
# Odd Crossing Number Counts and Total Genera

This module formalizes Section 3.2 of Masaaki Suzuki and Anh T. Tran, *Genera and crossing
numbers of $2$-bridge knots* (`arXiv:2204.09238v1`), establishing binomial sum decompositions for
the intermediate sign-change slice sums $A_l$ and $B_l$, the odd crossing number cases
($c \equiv 1, 3 \pmod 4$) of the Ernst–Sumners knot count formula (Theorem 2.1), and the odd
crossing number cases of the total genus formula (Proposition 3.1), using only standard Lean
axioms.

## Main results

* `oddA`, `oddB`: intermediate slice sums $A_l$ and $B_l$ for crossing number $c = 2k + 1$ and
  sign-change count $\ell = 2l + 1$.
* `oddA_eq_sum`, `oddB_eq_sum`: binomial sum representations of $A_l$ and $B_l$.
* `three_mul_TK_mod4_one`, `three_mul_TK_mod4_three`, `TK_mod4_one_real`, `TK_mod4_three_real`:
  exact knot counts $TK(4n + 1)$ and $TK(4n + 3)$.
* `thirty_six_mul_TG_mod4_one`, `thirty_six_mul_TG_mod4_three`, `TG_mod4_one_real`,
  `TG_mod4_three_real`: exact total genera $TG(4n + 1)$ and $TG(4n + 3)$.
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Private reindexing, parity, and power helpers -/

private theorem sum_Icc_eq_sum_range {k l : ℕ} (hl : l < k) (g : ℕ → ℕ) :
    ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2), g m =
      ∑ q ∈ Finset.range ((k - l - 1) / 2 + 1), g (q + l + 1) := by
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

private theorem sum_range_reflect {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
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

private theorem sum_range_two_mul_ite_odd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (2 * n), (if Odd l then f l else 0) =
      ∑ p ∈ Finset.range n, f (2 * p + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hev : ¬Odd (2 * m) := by
      rintro ⟨r, hr⟩
      omega
    have hodd : Odd (2 * m + 1) := ⟨m, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), ite_eq_left_iff.mpr (fun h ↦ absurd hodd h),
      add_zero]

private theorem sum_range_two_mul_add_one_ite_even {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.range (2 * n + 1), (if Even l then f l else 0) =
      ∑ p ∈ Finset.range (n + 1), f (2 * p) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hodd : ¬Even (2 * m + 1) := by
      rintro ⟨r, hr⟩
      omega
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
      add_zero]
    have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h2]

private theorem even_two_mul_add_add_one_iff (n l : ℕ) :
    Even (2 * n + l + 1) ↔ Odd l := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - n - 1, by omega⟩
  · rintro ⟨r, hr⟩
    exact ⟨n + r + 1, by omega⟩

private theorem even_two_mul_add_one_add_add_one_iff (n l : ℕ) :
    Even (2 * n + 1 + l + 1) ↔ Even l := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - n - 1, by omega⟩
  · rintro ⟨r, hr⟩
    exact ⟨n + r + 1, by omega⟩

private theorem four_pow_eq_two_pow_two_mul (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private theorem four_pow_real_eq_two_pow_two_mul (n : ℕ) : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

/-! ### Intermediate slice sums $A_l$ and $B_l$ -/

/-- The number of $2$-bridge knots with crossing number `2 * k + 1` and `2 * l + 1` sign
changes. -/
noncomputable def oddA (k l : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2), (knotsSlice (2 * k + 1) (2 * l + 1) m).card

/-- Definitional formula for `oddA`. -/
theorem oddA_def (k l : ℕ) :
    oddA k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2), (knotsSlice (2 * k + 1) (2 * l + 1) m).card := by
  rfl

/-- The sum of genera of $2$-bridge knots with crossing number `2 * k + 1` and `2 * l + 1` sign
changes. -/
noncomputable def oddB (k l : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2), m * (knotsSlice (2 * k + 1) (2 * l + 1) m).card

/-- Definitional formula for `oddB`. -/
theorem oddB_def (k l : ℕ) :
    oddB k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * (knotsSlice (2 * k + 1) (2 * l + 1) m).card := by
  rfl

/-- Decomposition of `TK (2 * k + 1)` as the sum of `oddA k l` over `l < k`. -/
theorem TK_odd_eq_sum_oddA {k : ℕ} (hk : 1 ≤ k) :
    TK (2 * k + 1) = ∑ l ∈ Finset.range k, oddA k l :=
  TK_odd_eq_sum hk

/-- Decomposition of `TG (2 * k + 1)` as the sum of `oddB k l` over `l < k`. -/
theorem TG_odd_eq_sum_oddB {k : ℕ} (hk : 1 ≤ k) :
    TG (2 * k + 1) = ∑ l ∈ Finset.range k, oddB k l :=
  TG_odd_eq_sum hk

private theorem card_knotsSlice_odd_rewritten {k l m : ℕ} (hk : 1 ≤ k)
    (hm : m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2)) :
    (knotsSlice (2 * k + 1) (2 * l + 1) m).card =
      (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) +
        if Even (k + l + 1) then
          ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
        else 0 := by
  rw [Finset.mem_Icc] at hm
  rw [card_knotsSlice_odd hk (by omega)]
  have h1 :
      (k + l).choose (2 * m - 1) * (2 * m - 1).choose (2 * l + 1) =
        (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) := by
    rw [choose_mul_choose_eq (k + l) (2 * m - 1) (2 * l + 1) (by omega)]
    have ha : k + l - (2 * l + 1) = k - l - 1 := by omega
    have hb : 2 * m - 1 - (2 * l + 1) = 2 * m - 2 * l - 2 := by omega
    rw [ha, hb]
  rw [h1]
  congr 1
  split_ifs with he
  · obtain ⟨M, hM⟩ := he
    rw [choose_mul_choose_eq ((k + l - 1) / 2) (m - 1) l (by omega)]
    have ha : (k + l - 1) / 2 - l = (k - l - 1) / 2 := by omega
    have hb : m - 1 - l = m - l - 1 := by omega
    rw [ha, hb]
  · rfl

/-- Binomial sum formula for `oddA k l`. -/
theorem oddA_eq_sum {k l : ℕ} (hk : 1 ≤ k) :
    oddA k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) +
          if Even (k + l + 1) then
            ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
          else 0) := by
  rw [oddA_def]
  exact Finset.sum_congr rfl fun m hm ↦ card_knotsSlice_odd_rewritten hk hm

/-- Binomial sum formula for `oddB k l`. -/
theorem oddB_eq_sum {k l : ℕ} (hk : 1 ≤ k) :
    oddB k l =
      ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) +
          if Even (k + l + 1) then
            ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
          else 0) := by
  rw [oddB_def]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [card_knotsSlice_odd_rewritten hk hm]

/-! ### Ernst–Sumners knot count for odd crossing numbers (Theorem 2.1) -/

private theorem two_mul_inner_A1_of_lt {k l : ℕ} (hl : l + 1 < k) :
    2 * ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) =
      (k + l).choose (2 * l + 1) * 2 ^ (k - l - 1) := by
  rw [sum_Icc_eq_sum_range (by omega)]
  have hterm :
      ∀ q, (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * (q + l + 1) - 2 * l - 2) =
        (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * q) := fun q ↦ by
    congr 2
    omega
  simp_rw [hterm, ← Finset.mul_sum, sum_choose_even (k - l - 1) (by omega)]
  have hpow : 2 * 2 ^ (k - l - 1 - 1) = 2 ^ (k - l - 1) := by
    have hsub : k - l - 1 = (k - l - 1 - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ']
  calc
    2 * ((k + l).choose (2 * l + 1) * 2 ^ (k - l - 1 - 1))
      = (k + l).choose (2 * l + 1) * (2 * 2 ^ (k - l - 1 - 1)) := by ring
    _ = (k + l).choose (2 * l + 1) * 2 ^ (k - l - 1) := by rw [hpow]

private theorem inner_A1_last {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc (k - 1 + 1) ((k + (k - 1) + 1) / 2),
        (k + (k - 1)).choose (2 * (k - 1) + 1) *
          (k - (k - 1) - 1).choose (2 * m - 2 * (k - 1) - 2) = 1 := by
  have ha : k - 1 + 1 = k := by omega
  have hb : (k + (k - 1) + 1) / 2 = k := by omega
  have hc : k + (k - 1) = 2 * (k - 1) + 1 := by omega
  have hd : k - (k - 1) - 1 = 0 := by omega
  have he : 2 * k - 2 * (k - 1) - 2 = 0 := by omega
  rw [ha, hb, Finset.Icc_self, Finset.sum_singleton, hc, hd, he, Nat.choose_self,
    Nat.choose_zero_right, mul_one]

private theorem three_mul_sum_A1 {k : ℕ} (hk : 1 ≤ k) :
    3 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) =
      2 ^ (2 * k - 1) + 1 := by
  have h2 :
      2 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) =
        (∑ l ∈ Finset.range k, (k + l).choose (2 * l + 1) * 2 ^ (k - l - 1)) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hbody :
        ∑ l ∈ Finset.range m, 2 * ∑ j ∈ Finset.Icc (l + 1) ((m + 1 + l + 1) / 2),
            (m + 1 + l).choose (2 * l + 1) * (m + 1 - l - 1).choose (2 * j - 2 * l - 2) =
          ∑ l ∈ Finset.range m, (m + 1 + l).choose (2 * l + 1) * 2 ^ (m + 1 - l - 1) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      exact two_mul_inner_A1_of_lt (by omega)
    have hlast_lhs :
        ∑ j ∈ Finset.Icc (m + 1) ((m + 1 + m + 1) / 2),
            (m + 1 + m).choose (2 * m + 1) * (m + 1 - m - 1).choose (2 * j - 2 * m - 2) = 1 := by
      simpa using inner_A1_last (k := m + 1) (by omega)
    have hlast_rhs : (m + 1 + m).choose (2 * m + 1) * 2 ^ (m + 1 - m - 1) = 1 := by
      have ha : m + 1 + m = 2 * m + 1 := by omega
      have hb : m + 1 - m - 1 = 0 := by omega
      rw [ha, hb, Nat.choose_self, pow_zero, mul_one]
    rw [hbody, hlast_lhs, hlast_rhs]
  have hrefl :
      ∑ l ∈ Finset.range k, (k + l).choose (2 * l + 1) * 2 ^ (k - l - 1) =
        ∑ q ∈ Finset.range k, 2 ^ q * (2 * k - 1 - q).choose q := by
    rw [sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : k + (k - 1 - q) = 2 * k - 1 - q := by omega
    have h2' : k - (k - 1 - q) - 1 = q := by omega
    have h3 : 2 * (k - 1 - q) + 1 = (2 * k - 1 - q) - q := by omega
    rw [h1, h2', h3, Nat.choose_symm (by omega), mul_comm]
  have h6 :
      6 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) =
        2 ^ (2 * k) + 2 := by
    have halpha := three_mul_sum_alpha_two k
    rw [four_pow_eq_two_pow_two_mul] at halpha
    have hpow_ge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    calc
      6 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)
        = 3 * (2 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
            (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) := by ring
      _ = 3 * ((∑ q ∈ Finset.range k, 2 ^ q * (2 * k - 1 - q).choose q) + 1) := by
            rw [h2, hrefl]
      _ = (3 * ∑ q ∈ Finset.range k, 2 ^ q * (2 * k - 1 - q).choose q) + 3 := by ring
      _ = (2 ^ (2 * k) - 1) + 3 := by rw [halpha]
      _ = 2 ^ (2 * k) + 2 := by omega
  have hpow : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    have hsub : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  omega

private theorem inner_A2 {k l : ℕ} (hl : l < k) :
    ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1) =
      ((k + l - 1) / 2).choose l * 2 ^ ((k - l - 1) / 2) := by
  rw [sum_Icc_eq_sum_range hl]
  have hterm :
      ∀ q, ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (q + l + 1 - l - 1) =
        ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose q := fun q ↦ by
    congr 2
    omega
  simp_rw [hterm, ← Finset.mul_sum, sum_choose_eq_two_pow]

private theorem three_mul_sum_A2_even (n : ℕ) :
    3 * ∑ l ∈ Finset.range (2 * n),
        (if Even (2 * n + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
            ((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1)
        else 0) =
      2 ^ (2 * n) - 1 := by
  have hrew :
      ∑ l ∈ Finset.range (2 * n),
          (if Even (2 * n + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
              ((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1)
          else 0) =
        ∑ l ∈ Finset.range (2 * n),
          (if Odd l then ((2 * n + l - 1) / 2).choose l * 2 ^ ((2 * n - l - 1) / 2) else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    simp only [even_two_mul_add_add_one_iff]
    split_ifs
    · exact inner_A2 hl
    · rfl
  rw [hrew, sum_range_two_mul_ite_odd]
  have hrefl :
      ∑ p ∈ Finset.range n,
          ((2 * n + (2 * p + 1) - 1) / 2).choose (2 * p + 1) *
            2 ^ ((2 * n - (2 * p + 1) - 1) / 2) =
        ∑ q ∈ Finset.range n, 2 ^ q * (2 * n - 1 - q).choose q := by
    rw [sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : (2 * n + (2 * (n - 1 - q) + 1) - 1) / 2 = 2 * n - 1 - q := by omega
    have h2 : (2 * n - (2 * (n - 1 - q) + 1) - 1) / 2 = q := by omega
    have h3 : 2 * (n - 1 - q) + 1 = (2 * n - 1 - q) - q := by omega
    rw [h1, h2, h3, Nat.choose_symm (by omega), mul_comm]
  rw [hrefl, three_mul_sum_alpha_two n, four_pow_eq_two_pow_two_mul]

private theorem three_mul_sum_A2_odd (n : ℕ) :
    3 * ∑ l ∈ Finset.range (2 * n + 1),
        (if Even (2 * n + 1 + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
            ((2 * n + 1 + l - 1) / 2).choose l * ((2 * n + 1 - l - 1) / 2).choose (m - l - 1)
        else 0) =
      2 ^ (2 * n + 1) + 1 := by
  have hrew :
      ∑ l ∈ Finset.range (2 * n + 1),
          (if Even (2 * n + 1 + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
              ((2 * n + 1 + l - 1) / 2).choose l * ((2 * n + 1 - l - 1) / 2).choose (m - l - 1)
          else 0) =
        ∑ l ∈ Finset.range (2 * n + 1),
          (if Even l then
            ((2 * n + 1 + l - 1) / 2).choose l * 2 ^ ((2 * n + 1 - l - 1) / 2)
          else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    simp only [even_two_mul_add_one_add_add_one_iff]
    split_ifs
    · exact inner_A2 hl
    · rfl
  rw [hrew, sum_range_two_mul_add_one_ite_even]
  have hrefl :
      ∑ p ∈ Finset.range (n + 1),
          ((2 * n + 1 + 2 * p - 1) / 2).choose (2 * p) * 2 ^ ((2 * n + 1 - 2 * p - 1) / 2) =
        ∑ q ∈ Finset.range (n + 1), 2 ^ q * (2 * n - q).choose q := by
    rw [sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : (2 * n + 1 + 2 * (n + 1 - 1 - q) - 1) / 2 = 2 * n - q := by omega
    have h2 : (2 * n + 1 - 2 * (n + 1 - 1 - q) - 1) / 2 = q := by omega
    have h3 : 2 * (n + 1 - 1 - q) = (2 * n - q) - q := by omega
    rw [h1, h2, h3, Nat.choose_symm (by omega), mul_comm]
  rw [hrefl, three_mul_sum_beta_two n, four_pow_eq_two_pow_two_mul]
  have hpow : 2 * 2 ^ (2 * n) = 2 ^ (2 * n + 1) := by rw [pow_succ']
  rw [hpow]

private theorem TK_odd_split {k : ℕ} (hk : 1 ≤ k) :
    TK (2 * k + 1) =
      (∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        (k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) +
      ∑ l ∈ Finset.range k,
        if Even (k + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
            ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
        else 0 := by
  rw [TK_odd_eq_sum_oddA hk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [oddA_eq_sum hk, Finset.sum_add_distrib]
  congr 1
  split_ifs
  · rfl
  · simp

/-- Exact Ernst–Sumners knot count in `ℕ` for $c \equiv 1 \pmod 4$:
$3 \cdot TK(4n + 1) = 2^{4n - 1} + 2^{2n}$ for $n \ge 1$. -/
theorem three_mul_TK_mod4_one {n : ℕ} (hn : 1 ≤ n) :
    3 * TK (4 * n + 1) = 2 ^ (4 * n - 1) + 2 ^ (2 * n) := by
  have hk : 1 ≤ 2 * n := by omega
  have h4 : 4 * n + 1 = 2 * (2 * n) + 1 := by omega
  rw [h4, TK_odd_split hk, mul_add, three_mul_sum_A1 hk, three_mul_sum_A2_even n]
  have h1 : 2 * (2 * n) - 1 = 4 * n - 1 := by omega
  have hpow_ge : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  rw [h1]
  omega

/-- Exact Ernst–Sumners knot count in `ℕ` for $c \equiv 3 \pmod 4$:
$3 \cdot TK(4n + 3) = 2^{4n + 1} + 2^{2n + 1} + 2$. -/
theorem three_mul_TK_mod4_three (n : ℕ) :
    3 * TK (4 * n + 3) = 2 ^ (4 * n + 1) + 2 ^ (2 * n + 1) + 2 := by
  have hk : 1 ≤ 2 * n + 1 := by omega
  have h4 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
  rw [h4, TK_odd_split hk, mul_add, three_mul_sum_A1 hk, three_mul_sum_A2_odd n]
  have h1 : 2 * (2 * n + 1) - 1 = 4 * n + 1 := by omega
  rw [h1]
  omega

/-- Ernst–Sumners knot count in `ℝ` for $c \equiv 1 \pmod 4$ ($n \ge 1$). -/
theorem TK_mod4_one_real {n : ℕ} (hn : 1 ≤ n) :
    (TK (4 * n + 1) : ℝ) = ((2 : ℝ) ^ (4 * n - 1) + (2 : ℝ) ^ (2 * n)) / 3 := by
  have h : (3 : ℝ) * (TK (4 * n + 1) : ℝ) = (2 : ℝ) ^ (4 * n - 1) + (2 : ℝ) ^ (2 * n) := by
    exact_mod_cast three_mul_TK_mod4_one hn
  linarith

/-- Ernst–Sumners knot count in `ℝ` for $c \equiv 3 \pmod 4$. -/
theorem TK_mod4_three_real (n : ℕ) :
    (TK (4 * n + 3) : ℝ) = ((2 : ℝ) ^ (4 * n + 1) + (2 : ℝ) ^ (2 * n + 1) + 2) / 3 := by
  have h : (3 : ℝ) * (TK (4 * n + 3) : ℝ) = (2 : ℝ) ^ (4 * n + 1) + (2 : ℝ) ^ (2 * n + 1) + 2 := by
    exact_mod_cast three_mul_TK_mod4_three n
  linarith

/-! ### Total genus for odd crossing numbers (Proposition 3.1) -/

private theorem eight_mul_inner_B1_of_lt {k l : ℕ} (hl : l + 2 < k) :
    8 * ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) =
      (k + 3 * l + 3) * 2 ^ (k - l - 1) * (k + l).choose (2 * l + 1) := by
  set d := k - l - 1 with hd_def
  have hd2 : 2 ≤ d := by omega
  rw [sum_Icc_eq_sum_range (by omega)]
  have hsplit :
      ∑ q ∈ Finset.range (d / 2 + 1),
          (q + l + 1) *
            ((k + l).choose (2 * l + 1) * d.choose (2 * (q + l + 1) - 2 * l - 2)) =
        (k + l).choose (2 * l + 1) *
          ((∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
            (l + 1) * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have harg : 2 * (q + l + 1) - 2 * l - 2 = 2 * q := by omega
    rw [harg]
    ring
  rw [hsplit]
  have hhalf := two_mul_sum_half_even_mul_choose d hd2
  have heven := sum_choose_even d (by omega)
  have hpow1 : 4 * 2 ^ (d - 2) = 2 ^ d := by
    have hsub : d = (d - 2) + 2 := by omega
    conv_rhs => rw [hsub, pow_add]
    ring
  have hpow2 : 8 * 2 ^ (d - 1) = 4 * 2 ^ d := by
    have hsub : d = (d - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ']
    ring
  have hsum8 :
      8 * ((∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
          (l + 1) * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q)) =
        (d + 4 * (l + 1)) * 2 ^ d := by
    calc
      8 * ((∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
          (l + 1) * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q))
        = 4 * (2 * ∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
            (l + 1) * (8 * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q)) := by ring
      _ = 4 * (d * 2 ^ (d - 2)) + (l + 1) * (8 * 2 ^ (d - 1)) := by rw [hhalf, heven]
      _ = d * (4 * 2 ^ (d - 2)) + (l + 1) * (4 * 2 ^ d) := by rw [hpow2]; ring
      _ = d * 2 ^ d + (l + 1) * (4 * 2 ^ d) := by rw [hpow1]
      _ = (d + 4 * (l + 1)) * 2 ^ d := by ring
  have hcoeff : d + 4 * (l + 1) = k + 3 * l + 3 := by omega
  calc
    8 * ((k + l).choose (2 * l + 1) *
        ((∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
          (l + 1) * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q)))
      = (k + l).choose (2 * l + 1) *
          (8 * ((∑ q ∈ Finset.range (d / 2 + 1), q * d.choose (2 * q)) +
            (l + 1) * ∑ q ∈ Finset.range (d / 2 + 1), d.choose (2 * q))) := by ring
    _ = (k + l).choose (2 * l + 1) * ((d + 4 * (l + 1)) * 2 ^ d) := by rw [hsum8]
    _ = (k + 3 * l + 3) * 2 ^ d * (k + l).choose (2 * l + 1) := by rw [hcoeff]; ring

private theorem eight_mul_sum_B1 {k : ℕ} (hk : 1 ≤ k) :
    8 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) =
      (∑ l ∈ Finset.range k, (k + 3 * l + 3) * 2 ^ (k - l - 1) * (k + l).choose (2 * l + 1)) +
        4 := by
  by_cases hk1 : k = 1
  · subst hk1
    simp
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, mul_add, Finset.mul_sum]
    have hbody :
        ∑ l ∈ Finset.range r, 8 * ∑ m ∈ Finset.Icc (l + 1) ((r + 2 + l + 1) / 2),
            m * ((r + 2 + l).choose (2 * l + 1) * (r + 2 - l - 1).choose (2 * m - 2 * l - 2)) =
          ∑ l ∈ Finset.range r,
            (r + 2 + 3 * l + 3) * 2 ^ (r + 2 - l - 1) * (r + 2 + l).choose (2 * l + 1) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      exact eight_mul_inner_B1_of_lt (by omega)
    have hpen_lhs :
        ∑ m ∈ Finset.Icc (r + 1) ((r + 2 + r + 1) / 2),
            m * ((r + 2 + r).choose (2 * r + 1) * (r + 2 - r - 1).choose (2 * m - 2 * r - 2)) =
          (r + 1) * (2 * r + 2) := by
      have ha : (r + 2 + r + 1) / 2 = r + 1 := by omega
      have hb : r + 2 + r = (2 * r + 1) + 1 := by omega
      have hc : r + 2 - r - 1 = 1 := by omega
      have hd : 2 * (r + 1) - 2 * r - 2 = 0 := by omega
      rw [ha, Finset.Icc_self, Finset.sum_singleton, hb, hc, hd, Nat.choose_succ_self_right,
        Nat.choose_zero_right, mul_one]
    have hpen_rhs :
        (r + 2 + 3 * r + 3) * 2 ^ (r + 2 - r - 1) * (r + 2 + r).choose (2 * r + 1) =
          (4 * r + 5) * 2 * (2 * r + 2) := by
      have ha : r + 2 - r - 1 = 1 := by omega
      have hb : r + 2 + r = (2 * r + 1) + 1 := by omega
      rw [ha, hb, pow_one, Nat.choose_succ_self_right]
      ring
    have hlast_lhs :
        ∑ m ∈ Finset.Icc (r + 1 + 1) ((r + 2 + (r + 1) + 1) / 2),
            m * ((r + 2 + (r + 1)).choose (2 * (r + 1) + 1) *
              (r + 2 - (r + 1) - 1).choose (2 * m - 2 * (r + 1) - 2)) = r + 2 := by
      have ha : (r + 2 + (r + 1) + 1) / 2 = r + 1 + 1 := by omega
      have hb : r + 2 + (r + 1) = 2 * (r + 1) + 1 := by omega
      have hc : r + 2 - (r + 1) - 1 = 0 := by omega
      have hd : 2 * (r + 1 + 1) - 2 * (r + 1) - 2 = 0 := by omega
      rw [ha, Finset.Icc_self, Finset.sum_singleton, hb, hc, hd, Nat.choose_self,
        Nat.choose_zero_right, mul_one, mul_one]
    have hlast_rhs :
        (r + 2 + 3 * (r + 1) + 3) * 2 ^ (r + 2 - (r + 1) - 1) *
            (r + 2 + (r + 1)).choose (2 * (r + 1) + 1) = 4 * (r + 2) := by
      have ha : r + 2 - (r + 1) - 1 = 0 := by omega
      have hb : r + 2 + (r + 1) = 2 * (r + 1) + 1 := by omega
      rw [ha, hb, pow_zero, Nat.choose_self, mul_one, mul_one]
      ring
    rw [hbody, hpen_lhs, hpen_rhs, hlast_lhs, hlast_rhs]
    ring

private theorem sum_B1_main_real (k : ℕ) :
    ∑ l ∈ Finset.range k,
        ((k + 3 * l + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) * ((k + l).choose (2 * l + 1) : ℝ) =
      ((6 * (k : ℝ) + 4) * (4 : ℝ) ^ k - 4) / 9 := by
  have hrefl :
      ∑ l ∈ Finset.range k,
          ((k + 3 * l + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
            ((k + l).choose (2 * l + 1) : ℝ) =
        ∑ q ∈ Finset.range k,
          (4 * (k : ℝ) * ((2 : ℝ) ^ q * ((2 * k - 1 - q).choose q : ℝ)) -
            3 * ((q : ℝ) * (2 : ℝ) ^ q * ((2 * k - 1 - q).choose q : ℝ))) := by
    rw [sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : k + (k - 1 - q) = 2 * k - 1 - q := by omega
    have h2 : k - (k - 1 - q) - 1 = q := by omega
    have h3 : 2 * (k - 1 - q) + 1 = (2 * k - 1 - q) - q := by omega
    have h4 : ((k + 3 * (k - 1 - q) + 3 : ℕ) : ℝ) = 4 * (k : ℝ) - 3 * (q : ℝ) := by
      have hnat : k + 3 * (k - 1 - q) + 3 + 3 * q = 4 * k := by omega
      have hreal : ((k + 3 * (k - 1 - q) + 3 : ℕ) : ℝ) + 3 * (q : ℝ) = 4 * (k : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [h1, h2, h3, Nat.choose_symm (by omega), h4]
    ring
  rw [hrefl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    lemma_2_2_alpha_two k, lemma_2_3_alpha k]
  ring

private theorem thirty_six_mul_sum_B1 {k : ℕ} (hk : 1 ≤ k) :
    36 * ∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) =
      (6 * k + 4) * 2 ^ (2 * k - 1) + 16 := by
  have h8 :
      (8 : ℝ) * (∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) : ℕ) =
        (∑ l ∈ Finset.range k,
          ((k + 3 * l + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (k - l - 1) *
            ((k + l).choose (2 * l + 1) : ℝ)) + 4 := by
    exact_mod_cast eight_mul_sum_B1 hk
  rw [sum_B1_main_real k, four_pow_real_eq_two_pow_two_mul] at h8
  have hpow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    have hsub : 2 * k = (2 * k - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  rw [hpow] at h8
  have h36 :
      (36 : ℝ) * (∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2)) : ℕ) =
        (6 * (k : ℝ) + 4) * (2 : ℝ) ^ (2 * k - 1) + 16 := by
    linarith
  exact_mod_cast h36

private theorem four_mul_inner_B2 {k l : ℕ} (hl : l < k) (he : Even (k + l + 1)) :
    4 * ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * (((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)) =
      (k + 3 * l + 3) * 2 ^ ((k - l - 1) / 2) * ((k + l - 1) / 2).choose l := by
  set r := (k - l - 1) / 2 with hr_def
  obtain ⟨M, hM⟩ := he
  have h2r : 2 * r = k - l - 1 := by omega
  rw [sum_Icc_eq_sum_range hl]
  have hsplit :
      ∑ q ∈ Finset.range (r + 1),
          (q + l + 1) *
            (((k + l - 1) / 2).choose l * r.choose (q + l + 1 - l - 1)) =
        ((k + l - 1) / 2).choose l *
          ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
            (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have harg : q + l + 1 - l - 1 = q := by omega
    rw [harg]
    ring
  rw [hsplit]
  have hsum4 :
      4 * ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
          (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q) =
        (2 * r + 4 * (l + 1)) * 2 ^ r := by
    rw [sum_choose_eq_two_pow]
    cases r with
    | zero => simp
    | succ r' =>
      rw [sum_mul_choose (r' + 1) (by omega), Nat.add_sub_cancel]
      have hpow : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
      rw [hpow]
      ring
  have hcoeff : 2 * r + 4 * (l + 1) = k + 3 * l + 3 := by omega
  calc
    4 * (((k + l - 1) / 2).choose l *
        ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
          (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q))
      = ((k + l - 1) / 2).choose l *
          (4 * ((∑ q ∈ Finset.range (r + 1), q * r.choose q) +
            (l + 1) * ∑ q ∈ Finset.range (r + 1), r.choose q)) := by ring
    _ = ((k + l - 1) / 2).choose l * ((2 * r + 4 * (l + 1)) * 2 ^ r) := by rw [hsum4]
    _ = (k + 3 * l + 3) * 2 ^ r * ((k + l - 1) / 2).choose l := by rw [hcoeff]; ring

private theorem thirty_six_mul_sum_B2_even_add_eight (n : ℕ) :
    36 * ∑ l ∈ Finset.range (2 * n),
        (if Even (2 * n + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
            m * (((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1))
        else 0) + 8 =
      (12 * n + 8) * 2 ^ (2 * n) := by
  have h4 :
      4 * ∑ l ∈ Finset.range (2 * n),
          (if Even (2 * n + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
              m * (((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1))
          else 0) =
        2 * ∑ p ∈ Finset.range n,
          (n + 3 * p + 3) * 2 ^ (n - p - 1) * (n + p).choose (2 * p + 1) := by
    rw [Finset.mul_sum]
    have hrew :
        ∑ l ∈ Finset.range (2 * n),
            4 * (if Even (2 * n + l + 1) then
              ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
                m * (((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1))
            else 0) =
          ∑ l ∈ Finset.range (2 * n),
            (if Odd l then
              (2 * n + 3 * l + 3) * 2 ^ ((2 * n - l - 1) / 2) * ((2 * n + l - 1) / 2).choose l
            else 0) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      split_ifs with he hodd hodd
      · exact four_mul_inner_B2 hl he
      · exact absurd ((even_two_mul_add_add_one_iff n l).mp he) hodd
      · exact absurd ((even_two_mul_add_add_one_iff n l).mpr hodd) he
      · simp
    rw [hrew, sum_range_two_mul_ite_odd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have h1 : (2 * n - (2 * p + 1) - 1) / 2 = n - p - 1 := by omega
    have h2 : (2 * n + (2 * p + 1) - 1) / 2 = n + p := by omega
    have h3 : 2 * n + 3 * (2 * p + 1) + 3 = 2 * (n + 3 * p + 3) := by omega
    rw [h1, h2, h3]
    ring
  have h4_real :
      (4 : ℝ) * (∑ l ∈ Finset.range (2 * n),
          (if Even (2 * n + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
              m * (((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1))
          else 0) : ℕ) =
        2 * ∑ p ∈ Finset.range n,
          ((n + 3 * p + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p - 1) *
            ((n + p).choose (2 * p + 1) : ℝ) := by
    exact_mod_cast h4
  rw [sum_B1_main_real n, four_pow_real_eq_two_pow_two_mul] at h4_real
  have h36 :
      (36 : ℝ) * (∑ l ∈ Finset.range (2 * n),
          (if Even (2 * n + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + l + 1) / 2),
              m * (((2 * n + l - 1) / 2).choose l * ((2 * n - l - 1) / 2).choose (m - l - 1))
          else 0) : ℕ) + 8 =
        (12 * (n : ℝ) + 8) * (2 : ℝ) ^ (2 * n) := by
    linarith
  exact_mod_cast h36

private theorem thirty_six_mul_sum_B2_odd (n : ℕ) :
    36 * ∑ l ∈ Finset.range (2 * n + 1),
        (if Even (2 * n + 1 + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
            m * (((2 * n + 1 + l - 1) / 2).choose l * ((2 * n + 1 - l - 1) / 2).choose (m - l - 1))
        else 0) =
      (12 * n + 14) * 2 ^ (2 * n + 1) + 8 := by
  have h4 :
      4 * ∑ l ∈ Finset.range (2 * n + 1),
          (if Even (2 * n + 1 + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
              m * (((2 * n + 1 + l - 1) / 2).choose l *
                ((2 * n + 1 - l - 1) / 2).choose (m - l - 1))
          else 0) =
        2 * ∑ p ∈ Finset.range (n + 1),
          (n + 3 * p + 2) * 2 ^ (n - p) * (n + p).choose (2 * p) := by
    rw [Finset.mul_sum]
    have hrew :
        ∑ l ∈ Finset.range (2 * n + 1),
            4 * (if Even (2 * n + 1 + l + 1) then
              ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
                m * (((2 * n + 1 + l - 1) / 2).choose l *
                  ((2 * n + 1 - l - 1) / 2).choose (m - l - 1))
            else 0) =
          ∑ l ∈ Finset.range (2 * n + 1),
            (if Even l then
              (2 * n + 1 + 3 * l + 3) * 2 ^ ((2 * n + 1 - l - 1) / 2) *
                ((2 * n + 1 + l - 1) / 2).choose l
            else 0) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      split_ifs with he hev hev
      · exact four_mul_inner_B2 hl he
      · exact absurd ((even_two_mul_add_one_add_add_one_iff n l).mp he) hev
      · exact absurd ((even_two_mul_add_one_add_add_one_iff n l).mpr hev) he
      · simp
    rw [hrew, sum_range_two_mul_add_one_ite_even, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have h1 : (2 * n + 1 - 2 * p - 1) / 2 = n - p := by omega
    have h2 : (2 * n + 1 + 2 * p - 1) / 2 = n + p := by omega
    have h3 : 2 * n + 1 + 3 * (2 * p) + 3 = 2 * (n + 3 * p + 2) := by omega
    rw [h1, h2, h3]
    ring
  have hrefl :
      ∑ p ∈ Finset.range (n + 1),
          ((n + 3 * p + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p) * ((n + p).choose (2 * p) : ℝ) =
        ∑ q ∈ Finset.range (n + 1),
          ((4 * (n : ℝ) + 2) * ((2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ)) -
            3 * ((q : ℝ) * (2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ))) := by
    rw [sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have h1 : n - (n + 1 - 1 - q) = q := by omega
    have h2 : n + (n + 1 - 1 - q) = 2 * n - q := by omega
    have h3 : 2 * (n + 1 - 1 - q) = (2 * n - q) - q := by omega
    have h4' : ((n + 3 * (n + 1 - 1 - q) + 2 : ℕ) : ℝ) = 4 * (n : ℝ) + 2 - 3 * (q : ℝ) := by
      have hnat : n + 3 * (n + 1 - 1 - q) + 2 + 3 * q = 4 * n + 2 := by omega
      have hreal : ((n + 3 * (n + 1 - 1 - q) + 2 : ℕ) : ℝ) + 3 * (q : ℝ) = 4 * (n : ℝ) + 2 := by
        exact_mod_cast hnat
      linarith
    rw [h1, h2, h3, Nat.choose_symm (by omega), h4']
    ring
  have h4_real :
      (4 : ℝ) * (∑ l ∈ Finset.range (2 * n + 1),
          (if Even (2 * n + 1 + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
              m * (((2 * n + 1 + l - 1) / 2).choose l *
                ((2 * n + 1 - l - 1) / 2).choose (m - l - 1))
          else 0) : ℕ) =
        2 * ∑ p ∈ Finset.range (n + 1),
          ((n + 3 * p + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - p) * ((n + p).choose (2 * p) : ℝ) := by
    exact_mod_cast h4
  rw [hrefl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    lemma_2_2_beta_two n, lemma_2_3_beta n, four_pow_real_eq_two_pow_two_mul] at h4_real
  have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ (2 * n) := by rw [pow_succ']
  have h36 :
      (36 : ℝ) * (∑ l ∈ Finset.range (2 * n + 1),
          (if Even (2 * n + 1 + l + 1) then
            ∑ m ∈ Finset.Icc (l + 1) ((2 * n + 1 + l + 1) / 2),
              m * (((2 * n + 1 + l - 1) / 2).choose l *
                ((2 * n + 1 - l - 1) / 2).choose (m - l - 1))
          else 0) : ℕ) =
        (12 * (n : ℝ) + 14) * (2 : ℝ) ^ (2 * n + 1) + 8 := by
    rw [hpow]
    linarith
  exact_mod_cast h36

private theorem TG_odd_split {k : ℕ} (hk : 1 ≤ k) :
    TG (2 * k + 1) =
      (∑ l ∈ Finset.range k, ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
        m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2))) +
      ∑ l ∈ Finset.range k,
        if Even (k + l + 1) then
          ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
            m * (((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1))
        else 0 := by
  rw [TG_odd_eq_sum_oddB hk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [oddB_eq_sum hk]
  have hmul :
      ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2) +
            if Even (k + l + 1) then
              ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
            else 0) =
        (∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          m * ((k + l).choose (2 * l + 1) * (k - l - 1).choose (2 * m - 2 * l - 2))) +
        ∑ m ∈ Finset.Icc (l + 1) ((k + l + 1) / 2),
          m * (if Even (k + l + 1) then
            ((k + l - 1) / 2).choose l * ((k - l - 1) / 2).choose (m - l - 1)
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hmul]
  congr 1
  split_ifs
  · rfl
  · simp

/-- Exact total genus in `ℕ` for $c \equiv 1 \pmod 4$:
$36 \cdot TG(4n + 1) = (3(4n + 1) + 1) 2^{4n - 1} + (3(4n + 1) + 5) 2^{2n} + 8$ for $n \ge 1$. -/
theorem thirty_six_mul_TG_mod4_one {n : ℕ} (hn : 1 ≤ n) :
    36 * TG (4 * n + 1) =
      (3 * (4 * n + 1) + 1) * 2 ^ (4 * n - 1) + (3 * (4 * n + 1) + 5) * 2 ^ (2 * n) + 8 := by
  have hk : 1 ≤ 2 * n := by omega
  have hTG : TG (4 * n + 1) = TG (2 * (2 * n) + 1) := by
    congr 1
    omega
  rw [hTG, TG_odd_split hk, mul_add, thirty_six_mul_sum_B1 hk]
  have hB2 := thirty_six_mul_sum_B2_even_add_eight n
  have h1 : 2 * (2 * n) - 1 = 4 * n - 1 := by omega
  have h2 : 6 * (2 * n) + 4 = 3 * (4 * n + 1) + 1 := by omega
  have h3 : 12 * n + 8 = 3 * (4 * n + 1) + 5 := by omega
  rw [h1, h2]
  rw [h3] at hB2
  omega

/-- Exact total genus in `ℕ` for $c \equiv 3 \pmod 4$:
$36 \cdot TG(4n + 3) = (3(4n + 3) + 1) 2^{4n + 1} + (3(4n + 3) + 5) 2^{2n + 1} + 24$. -/
theorem thirty_six_mul_TG_mod4_three (n : ℕ) :
    36 * TG (4 * n + 3) =
      (3 * (4 * n + 3) + 1) * 2 ^ (4 * n + 1) + (3 * (4 * n + 3) + 5) * 2 ^ (2 * n + 1) + 24 := by
  have hk : 1 ≤ 2 * n + 1 := by omega
  have hTG : TG (4 * n + 3) = TG (2 * (2 * n + 1) + 1) := by
    congr 1
    omega
  rw [hTG, TG_odd_split hk, mul_add, thirty_six_mul_sum_B1 hk, thirty_six_mul_sum_B2_odd n]
  have h1 : 2 * (2 * n + 1) - 1 = 4 * n + 1 := by omega
  have h2 : 6 * (2 * n + 1) + 4 = 3 * (4 * n + 3) + 1 := by omega
  have h3 : 12 * n + 14 = 3 * (4 * n + 3) + 5 := by omega
  rw [h1, h2, h3]
  omega

/-- Total genus in `ℝ` for $c \equiv 1 \pmod 4$ ($n \ge 1$). -/
theorem TG_mod4_one_real {n : ℕ} (hn : 1 ≤ n) :
    (TG (4 * n + 1) : ℝ) =
      ((3 * ((4 * n + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * n - 1) +
        (3 * ((4 * n + 1 : ℕ) : ℝ) + 5) * (2 : ℝ) ^ (2 * n) + 8) / 36 := by
  have h :
      (36 : ℝ) * (TG (4 * n + 1) : ℝ) =
        (3 * ((4 * n + 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * n - 1) +
          (3 * ((4 * n + 1 : ℕ) : ℝ) + 5) * (2 : ℝ) ^ (2 * n) + 8 := by
    exact_mod_cast thirty_six_mul_TG_mod4_one hn
  linarith

/-- Total genus in `ℝ` for $c \equiv 3 \pmod 4$. -/
theorem TG_mod4_three_real (n : ℕ) :
    (TG (4 * n + 3) : ℝ) =
      ((3 * ((4 * n + 3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * n + 1) +
        (3 * ((4 * n + 3 : ℕ) : ℝ) + 5) * (2 : ℝ) ^ (2 * n + 1) + 24) / 36 := by
  have h :
      (36 : ℝ) * (TG (4 * n + 3) : ℝ) =
        (3 * ((4 * n + 3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (4 * n + 1) +
          (3 * ((4 * n + 3 : ℕ) : ℝ) + 5) * (2 : ℝ) ^ (2 * n + 1) + 24 := by
    exact_mod_cast thirty_six_mul_TG_mod4_three n
  linarith

end

end Papers.arxiv_2204_09238
