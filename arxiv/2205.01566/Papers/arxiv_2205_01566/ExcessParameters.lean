module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v3,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01566.PascalMatrix

import Mathlib.Tactic.Positivity

/-!
# Block Parameters, Binary Offsets, Dyadic Gaps, and Pascal Excess Counts

This module formalizes the block-width, binary-offset, exceptional-free dyadic interval, and
Pascal-excess counting machinery from Section 4 (`\label{sect_d}`) of Roswitha Hofer and Gerhard
Larcher, *The exact order of discrepancy for Levin's normal number in base 2* (`arXiv:2205.01566`).

## Main declarations

- `Papers.«arxiv-2205.01566».levinM`, `Papers.«arxiv-2205.01566».levinWidth`:
  maximum block index $M = 2^{m - 7} - 1$ and odd decreasing block widths
  $w_l = 2^{m - 3} - 1 - 8 l$, together with `odd_levinWidth`, `levinWidth_pos`,
  `levinWidth_levinM_eq`, `two_pow_sub_four_lt_levinWidth`, `levinWidth_lt_two_pow_sub_three`,
  `levinWidth_lt_of_lt`, `levinWidth_pred_eq`, `two_mul_add_seven_le_levinWidth`, and
  `eight_mul_add_one_le_sub_levinWidth`.
- `Papers.«arxiv-2205.01566».levinBlockOffset`,
  `Papers.«arxiv-2205.01566».levinHighMultiplier`:
  cumulative dyadic block offsets $B_l = \sum_{r = 0}^{l - 1} 2^{w_r}$ and high-order multiplier
  $\tilde{B}_l = \sum_{s = 1}^l 2^{8 s}$, together with `levinBlockOffset_eq_mul`,
  `levinHighMultiplier_lt`, `sum_two_pow_levinWidth_lt`,
  `levinHighMultiplier_bit_eq_stackedBarVec`, `sum_inv_two_pow_levinWidth_le`, and
  `three_div_two_mul_sum_range_inv_two_pow_levinWidth_le`.
- `Papers.«arxiv-2205.01566».exists_dyadic_subinterval_disjoint_exceptional`:
  existence of a coarse dyadic interval $Z = [t / 2^{2 m}, (t + 1) / 2^{2 m}) \subseteq [0, 1)$
  disjoint from all exceptional intervals across blocks $0 \le l \le M$, together with an even
  initial endpoint $U(M) = t \cdot 2^{w_M - 2 m}$.
- `Papers.«arxiv-2205.01566».levinGammaBit`,
  `Papers.«arxiv-2205.01566».levinGammaCount`,
  `Papers.«arxiv-2205.01566».levinMaxCount`:
  coupled Pascal output bit $\gamma$, parity counts $\mathcal{A}_\delta(l)$, and maximum count
  $\mathcal{A}(l) = \max(\mathcal{A}_0(l), \mathcal{A}_1(l))$, together with
  `levinGammaBit_eq_of_mulVec`, `levinGammaBit_flip_last`,
  `eight_mul_card_filter_Ico_le_levinMaxCount`,
  `eight_mul_card_col_pascalMatrixDm_le_levinMaxCount`, `sum_levinMaxCount_ge`, and
  `sum_levinMaxCount_ge_of_twenty_le`.

## Source correspondence

- Section 4 (`\label{sect_d}`), lines 505–535, 568–576, 631, 749–751 (`\label{equ:bound_J...}`):
  block widths $w_l$, offsets $B_l$, stacked 8-block binary expansion of $B_l / 2^{w_l}$, and
  reciprocal dyadic width geometric bounds.
- Section 4 (`\label{sect_d}`), lines 537–549: pigeonhole construction of the exceptional-free
  dyadic subinterval $Z \subseteq [0, 1)$ and starting endpoint $U(M)$.
- Section 4 (`\label{sect_d}`), lines 591–601, 619–623, 698–727 (`\label{equ:sv}`): coupled Pascal
  excess bit $\gamma$, last-bit parity flip $\tilde{\gamma} = \gamma + 1$, 8-to-1 floor fiber
  bound for $\mathcal{A}(l)$, and sum lower bounds from $D_m$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

open scoped Matrix

/-! ### 1. Block widths, binary offsets, and stacked-bar bit representation -/

/-- Maximum dyadic subblock index $M = 2^{m - 7} - 1$. -/
def levinM (m : ℕ) : ℕ :=
  2 ^ (m - 7) - 1

/-- Definitional expansion of `levinM`. -/
theorem levinM_def (m : ℕ) : levinM m = 2 ^ (m - 7) - 1 :=
  rfl

/-- For $m \ge 7$, $M + 1 = 2^{m - 7}$. -/
theorem levinM_add_one {m : ℕ} (hm : 7 ≤ m) : levinM m + 1 = 2 ^ (m - 7) := by
  rw [levinM_def]
  exact Nat.sub_add_cancel
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hm 7))

/-- For $m \ge 7$, $l \le M$ holds if and only if $l < 2^{m - 7}$. -/
theorem le_levinM_iff_lt {m l : ℕ} (hm : 7 ≤ m) : l ≤ levinM m ↔ l < 2 ^ (m - 7) := by
  rw [← levinM_add_one hm, Nat.lt_succ_iff]

/-- Block width parameter $w_l = 2^{m - 3} - 1 - 8 l$. -/
def levinWidth (m l : ℕ) : ℕ :=
  2 ^ (m - 3) - 1 - 8 * l

/-- Definitional expansion of `levinWidth`. -/
theorem levinWidth_def (m l : ℕ) : levinWidth m l = 2 ^ (m - 3) - 1 - 8 * l :=
  rfl

@[simp, grind =]
theorem levinWidth_zero (m : ℕ) : levinWidth m 0 = 2 ^ (m - 3) - 1 := by
  simp [levinWidth_def]

/-- `levinWidth m l` is antitone in the block index $l$. -/
theorem levinWidth_le_of_le {m l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) :
    levinWidth m l₂ ≤ levinWidth m l₁ := by
  rw [levinWidth_def, levinWidth_def]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 8 hl) _

private lemma two_pow_sub_three_eq {m : ℕ} (hm : 7 < m) :
    2 ^ (m - 3) = 16 * 2 ^ (m - 7) := by
  have hexp : m - 3 = (m - 7) + 4 := by omega
  rw [hexp, pow_add]
  ring

private lemma two_pow_sub_four_eq {m : ℕ} (hm : 7 < m) :
    2 ^ (m - 4) = 8 * 2 ^ (m - 7) := by
  have hexp : m - 4 = (m - 7) + 3 := by omega
  rw [hexp, pow_add]
  ring

private lemma two_pow_eq_eight_mul_sub_three {m : ℕ} (hm : 7 < m) :
    2 ^ m = 8 * 2 ^ (m - 3) := by
  have hexp : m = (m - 3) + 3 := by omega
  conv_lhs => rw [hexp, pow_add]
  ring

/-- For $m > 7$, the smallest block width $w_M$ equals $2^{m - 4} + 7$. -/
theorem levinWidth_levinM_eq {m : ℕ} (hm : 7 < m) :
    levinWidth m (levinM m) = 2 ^ (m - 4) + 7 := by
  have hpos : 1 ≤ 2 ^ (m - 7) := Nat.one_le_two_pow
  rw [levinWidth_def, levinM_def, two_pow_sub_three_eq hm, two_pow_sub_four_eq hm]
  omega

/-- For $m > 7$ and $l \le M$, the block width $w_l$ is odd. -/
theorem odd_levinWidth {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    Odd (levinWidth m l) := by
  have hl' : l < 2 ^ (m - 7) := (le_levinM_iff_lt (by omega)).mp hl
  refine ⟨2 ^ (m - 4) - 1 - 4 * l, ?_⟩
  rw [levinWidth_def, two_pow_sub_three_eq hm, two_pow_sub_four_eq hm]
  omega

/-- For $m > 7$ and $l \le M$, the block width $w_l$ satisfies $1 \le w_l$. -/
theorem levinWidth_pos {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    1 ≤ levinWidth m l :=
  (odd_levinWidth hm hl).pos

/-- For $m > 7$ and $l \le M$, $2^{m - 4} < w_l$. -/
theorem two_pow_sub_four_lt_levinWidth {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    2 ^ (m - 4) < levinWidth m l := by
  have hmin := levinWidth_levinM_eq hm
  have hmono := levinWidth_le_of_le (m := m) hl
  omega

/-- Every block width $w_l$ is strictly less than $2^{m - 3}$. -/
theorem levinWidth_lt_two_pow_sub_three (m l : ℕ) :
    levinWidth m l < 2 ^ (m - 3) := by
  have hpos : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
  rw [levinWidth_def]
  omega

/-- For $m > 7$, `levinWidth m` is strictly decreasing on $\{0, \dots, M\}$. -/
theorem levinWidth_lt_of_lt {m l₁ l₂ : ℕ} (hm : 7 < m) (hl₁₂ : l₁ < l₂) (hl₂ : l₂ ≤ levinM m) :
    levinWidth m l₂ < levinWidth m l₁ := by
  have hl₂' : l₂ < 2 ^ (m - 7) := (le_levinM_iff_lt (by omega)).mp hl₂
  rw [levinWidth_def, levinWidth_def, two_pow_sub_three_eq hm]
  omega

/-- For $m > 7$ and $l_1 \le l_2 \le M$, $w_{l_1} = w_{l_2} + 8 (l_2 - l_1)$. -/
theorem levinWidth_sub_eq {m l₁ l₂ : ℕ} (hm : 7 < m) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ ≤ levinM m) :
    levinWidth m l₁ = levinWidth m l₂ + 8 * (l₂ - l₁) := by
  have hl₂' : l₂ < 2 ^ (m - 7) := (le_levinM_iff_lt (by omega)).mp hl₂
  rw [levinWidth_def, levinWidth_def, two_pow_sub_three_eq hm]
  omega

/-- For $m > 7$ and $1 \le l \le M$, $w_{l - 1} = w_l + 8$. -/
theorem levinWidth_pred_eq {m l : ℕ} (hm : 7 < m) (hl₁ : 1 ≤ l) (hl : l ≤ levinM m) :
    levinWidth m (l - 1) = levinWidth m l + 8 := by
  have hsub := levinWidth_sub_eq hm (Nat.sub_le l 1) hl
  have hdiff : l - (l - 1) = 1 := by omega
  rw [hsub, hdiff, mul_one]

private lemma two_mul_add_sixteen_le_sixteen_mul_two_pow (k : ℕ) :
    2 * k + 16 ≤ 16 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- For $m > 7$ and $l \le M$, $2 m + 7 \le w_l$. -/
theorem two_mul_add_seven_le_levinWidth {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    2 * m + 7 ≤ levinWidth m l := by
  have hexp : m - 4 = (m - 8) + 4 := by omega
  have hbase := two_mul_add_sixteen_le_sixteen_mul_two_pow (m - 8)
  have hpow : 2 ^ (m - 4) = 16 * 2 ^ (m - 8) := by
    rw [hexp, pow_add]
    ring
  have hm8 : 2 * m = 2 * (m - 8) + 16 := by omega
  have hM := levinWidth_levinM_eq hm
  have hmono := levinWidth_le_of_le (m := m) hl
  omega

/-- For $m > 7$ and $l \le M$, $8 (l + 1) \le 2^m - w_l$. -/
theorem eight_mul_add_one_le_sub_levinWidth {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    8 * (l + 1) ≤ 2 ^ m - levinWidth m l := by
  have hl' : l < 2 ^ (m - 7) := (le_levinM_iff_lt (by omega)).mp hl
  rw [two_pow_eq_eight_mul_sub_three hm, levinWidth_def, two_pow_sub_three_eq hm]
  omega

/-- Cumulative block offset $B_l = \sum_{r = 0}^{l - 1} 2^{w_r}$ with $B_0 = 0$. -/
def levinBlockOffset (m l : ℕ) : ℕ :=
  ∑ r ∈ Finset.range l, 2 ^ levinWidth m r

/-- Definitional expansion of `levinBlockOffset`. -/
theorem levinBlockOffset_def (m l : ℕ) :
    levinBlockOffset m l = ∑ r ∈ Finset.range l, 2 ^ levinWidth m r :=
  rfl

@[simp, grind =]
theorem levinBlockOffset_zero (m : ℕ) : levinBlockOffset m 0 = 0 := by
  simp [levinBlockOffset_def]

/-- Step recurrence $B_{l + 1} = B_l + 2^{w_l}$ for cumulative block offsets. -/
theorem levinBlockOffset_succ (m l : ℕ) :
    levinBlockOffset m (l + 1) = levinBlockOffset m l + 2 ^ levinWidth m l := by
  simp [levinBlockOffset_def, Finset.sum_range_succ]

/-- High-order binary multiplier $\tilde{B}_l = \sum_{s = 1}^l 2^{8 s}$. -/
def levinHighMultiplier (l : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 l, 2 ^ (8 * s)

/-- Definitional expansion of `levinHighMultiplier`. -/
theorem levinHighMultiplier_def (l : ℕ) :
    levinHighMultiplier l = ∑ s ∈ Finset.Icc 1 l, 2 ^ (8 * s) :=
  rfl

@[simp, grind =]
theorem levinHighMultiplier_zero : levinHighMultiplier 0 = 0 := by
  simp [levinHighMultiplier_def]

/-- Step recurrence $\tilde{B}_{l + 1} = \tilde{B}_l + 2^{8 (l + 1)}$. -/
theorem levinHighMultiplier_succ (l : ℕ) :
    levinHighMultiplier (l + 1) = levinHighMultiplier l + 2 ^ (8 * (l + 1)) := by
  rw [levinHighMultiplier_def, levinHighMultiplier_def]
  have hins : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : l + 1 ∉ Finset.Icc 1 l := by simp
  rw [hins, Finset.sum_insert hnot, add_comm]

/-- For $m > 7$ and $l \le M$, $B_l = \tilde{B}_l \cdot 2^{w_l}$. -/
theorem levinBlockOffset_eq_mul {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinBlockOffset m l = levinHighMultiplier l * 2 ^ levinWidth m l := by
  rw [levinBlockOffset_def, levinHighMultiplier_def, Finset.sum_mul]
  refine Finset.sum_bij (fun r _ ↦ l - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨l - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [← pow_add, add_comm, levinWidth_sub_eq hm hr.le hl]

private lemma sum_range_two_pow_add_one (B : ℕ) :
    (∑ k ∈ Finset.range B, 2 ^ k) + 1 = 2 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma sum_two_pow_finset_lt {S : Finset ℕ} {B : ℕ} (hS : ∀ k ∈ S, k < B) :
    ∑ k ∈ S, 2 ^ k < 2 ^ B := by
  have hsub : S ⊆ Finset.range B := fun k hk ↦ Finset.mem_range.mpr (hS k hk)
  have hle : ∑ k ∈ S, 2 ^ k ≤ ∑ k ∈ Finset.range B, 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  have htot := sum_range_two_pow_add_one B
  omega

/-- For $m > 7$ and $l \le M$, $\tilde{B}_l < 2^{2^m - w_l}$. -/
theorem levinHighMultiplier_lt {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinHighMultiplier l < 2 ^ (2 ^ m - levinWidth m l) := by
  have hbound := eight_mul_add_one_le_sub_levinWidth hm hl
  rw [levinHighMultiplier_def]
  have himg : ∑ s ∈ Finset.Icc 1 l, 2 ^ (8 * s) =
      ∑ k ∈ (Finset.Icc 1 l).image (fun s ↦ 8 * s), 2 ^ k :=
    (Finset.sum_image fun s₁ _ s₂ _ h ↦ by omega).symm
  rw [himg]
  refine sum_two_pow_finset_lt fun k hk ↦ ?_
  rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
  rw [Finset.mem_Icc] at hs
  omega

/-- For $m > 7$, $\sum_{r = 0}^M 2^{w_r} < 2^{2^{m - 3}}$. -/
theorem sum_two_pow_levinWidth_lt {m : ℕ} (hm : 7 < m) :
    ∑ r ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m r < 2 ^ (2 ^ (m - 3)) := by
  have himg : ∑ r ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m r =
      ∑ k ∈ (Finset.range (levinM m + 1)).image (levinWidth m), 2 ^ k := by
    symm
    refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact absurd heq (levinWidth_lt_of_lt hm hlt (by omega)).ne'
    · rfl
    · exact absurd heq (levinWidth_lt_of_lt hm hgt (by omega)).ne
  rw [himg]
  refine sum_two_pow_finset_lt fun k hk ↦ ?_
  rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
  exact levinWidth_lt_two_pow_sub_three m r

/-- For $m > 7$, $\sum_{r = 0}^M 2^{w_r} < 2^{2^m}$. -/
theorem sum_two_pow_levinWidth_lt_two_pow_two_pow {m : ℕ} (hm : 7 < m) :
    ∑ r ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m r < 2 ^ (2 ^ m) :=
  (sum_two_pow_levinWidth_lt hm).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))

private lemma sum_two_pow_div_mod_two (S : Finset ℕ) (j : ℕ) :
    ((∑ k ∈ S, 2 ^ k) / 2 ^ j) % 2 = if j ∈ S then 1 else 0 := by
  let S_lo := S.filter (· < j)
  let S_ge := S.filter (¬ · < j)
  have hpart : ∑ k ∈ S, 2 ^ k = (∑ k ∈ S_lo, 2 ^ k) + ∑ k ∈ S_ge, 2 ^ k :=
    (Finset.sum_filter_add_sum_filter_not S (· < j) (fun k ↦ 2 ^ k)).symm
  have hlo_lt : ∑ k ∈ S_lo, 2 ^ k < 2 ^ j :=
    sum_two_pow_finset_lt fun k hk ↦ (Finset.mem_filter.mp hk).2
  let S_hi := S_ge.filter (j < ·)
  let S_eq := S_ge.filter (¬ j < ·)
  have hge_part : ∑ k ∈ S_ge, 2 ^ k = (∑ k ∈ S_hi, 2 ^ k) + ∑ k ∈ S_eq, 2 ^ k :=
    (Finset.sum_filter_add_sum_filter_not S_ge (j < ·) (fun k ↦ 2 ^ k)).symm
  have hhi_mul : ∑ k ∈ S_hi, 2 ^ k =
      (2 * ∑ k ∈ S_hi, 2 ^ (k - (j + 1))) * 2 ^ j := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    have hexp : k = (k - (j + 1)) + 1 + j := by omega
    conv_lhs => rw [hexp, pow_add, pow_succ]
    ring
  have heq_val : ∑ k ∈ S_eq, 2 ^ k = (if j ∈ S then 1 else 0) * 2 ^ j := by
    by_cases hjS : j ∈ S
    · have hsingle : S_eq = {j} := by
        ext k
        simp only [S_eq, S_ge, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ by omega, ?_⟩
        rintro rfl
        exact ⟨⟨hjS, by omega⟩, by omega⟩
      simp [hsingle, hjS]
    · have hempty : S_eq = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        simp only [S_eq, S_ge, Finset.mem_filter] at hk
        have hkj : k = j := by omega
        exact hjS (hkj ▸ hk.1.1)
      simp [hempty, hjS]
  rw [hpart, hge_part, hhi_mul, heq_val, ← add_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlo_lt, zero_add]
  split_ifs <;> omega

private lemma levinHighMultiplier_div_two_pow_mod_two (l j : ℕ) :
    (levinHighMultiplier l / 2 ^ j) % 2 =
      if j % 8 = 0 ∧ 1 ≤ j / 8 ∧ j / 8 ≤ l then 1 else 0 := by
  let S := (Finset.Icc 1 l).image (fun s ↦ 8 * s)
  have himg : levinHighMultiplier l = ∑ k ∈ S, 2 ^ k := by
    rw [levinHighMultiplier_def]
    exact (Finset.sum_image fun s₁ _ s₂ _ h ↦ by omega).symm
  rw [himg, sum_two_pow_div_mod_two]
  have hmem : j ∈ S ↔ (j % 8 = 0 ∧ 1 ≤ j / 8 ∧ j / 8 ≤ l) := by
    simp only [S, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, fun ⟨hm, h1, hl'⟩ ↦ ⟨j / 8, ⟨h1, hl'⟩, by omega⟩⟩
    rintro ⟨s, ⟨hs1, hsl⟩, rfl⟩
    exact ⟨by omega, by omega, by omega⟩
  by_cases h : j % 8 = 0 ∧ 1 ≤ j / 8 ∧ j / 8 ≤ l
  · have hjS : j ∈ S := hmem.mpr h
    simp [hjS, h]
  · have hjS : j ∉ S := mt hmem.mp h
    simp [hjS, h]

/-- Exact binary bit representation of $\tilde{B}_l$: for $m > 7$, $l \le M$, and
$0 \le u < 2^m - w_l$, bit $u$ of $\tilde{B}_l$ in $\mathrm{ZMod}\ 2$ equals entry $u$ of the
stacked 8-block vector `stackedBarVec (2 ^ m - levinWidth m l) l`. -/
theorem levinHighMultiplier_bit_eq_stackedBarVec {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m)
    (u : Fin (2 ^ m - levinWidth m l)) :
    (((levinHighMultiplier l / 2 ^ u.val) % 2 : ℕ) : ZMod 2) =
      stackedBarVec (2 ^ m - levinWidth m l) l u := by
  have hlen := eight_mul_add_one_le_sub_levinWidth hm hl
  rw [levinHighMultiplier_div_two_pow_mod_two]
  by_cases hu0 : u.val < 8
  · let r : Fin 8 := ⟨u.val, hu0⟩
    have hu_eq : u = ⟨r.val, by omega⟩ := Fin.ext rfl
    have hnot : ¬ (u.val % 8 = 0 ∧ 1 ≤ u.val / 8 ∧ u.val / 8 ≤ l) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hu_eq, stackedBarVec_block_zero hlen r,
      barZero_apply, Nat.cast_zero]
  · by_cases hu1 : u.val < 8 * (l + 1)
    · let s : ℕ := u.val / 8
      let r : Fin 8 := ⟨u.val % 8, Nat.mod_lt _ (by omega)⟩
      have hs1 : 1 ≤ s := by omega
      have hsl : s ≤ l := by omega
      have hu_eq : u = ⟨8 * s + r.val, by omega⟩ := Fin.ext (Nat.div_add_mod u.val 8).symm
      rw [hu_eq, stackedBarVec_block_barOne hlen hs1 hsl r, barOne_apply]
      have hdiv : (8 * s + r.val) / 8 = s := by omega
      have hmod : (8 * s + r.val) % 8 = r.val := by omega
      simp only [hdiv, hmod, hs1, hsl, and_self, and_true]
      split_ifs <;> simp
    · have hj : 8 * (l + 1) ≤ u.val := by omega
      have hnot : ¬ (u.val % 8 = 0 ∧ 1 ≤ u.val / 8 ∧ u.val / 8 ≤ l) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, stackedBarVec_eq_zero_of_ge u hj,
        Nat.cast_zero]

private lemma sum_range_succ_inv_two_pow_levinWidth_le {m k : ℕ} (hm : 7 < m)
    (hk : k ≤ levinM m) :
    ∑ r ∈ Finset.range (k + 1), (1 / (2 : ℝ) ^ levinWidth m r) ≤
      2 / (2 : ℝ) ^ levinWidth m k := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (by omega)
    have hw : levinWidth m k = levinWidth m (k + 1) + 8 :=
      levinWidth_pred_eq hm (by omega) hk
    have hpow : (2 : ℝ) ^ levinWidth m k = (2 : ℝ) ^ levinWidth m (k + 1) * 256 := by
      rw [hw, pow_add]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ levinWidth m (k + 1) := by positivity
    have hstep : 2 / (2 : ℝ) ^ levinWidth m k + 1 / (2 : ℝ) ^ levinWidth m (k + 1) ≤
        2 / (2 : ℝ) ^ levinWidth m (k + 1) := by
      rw [hpow]
      field_simp [hpos.ne']
      linarith
    linarith

/-- For $m > 7$, $\sum_{l = 0}^M 2^{-w_l} \le 2 \cdot 2^{-w_M}$. -/
theorem sum_inv_two_pow_levinWidth_le {m : ℕ} (hm : 7 < m) :
    ∑ l ∈ Finset.range (levinM m + 1), (1 / (2 : ℝ) ^ levinWidth m l) ≤
      2 / (2 : ℝ) ^ levinWidth m (levinM m) :=
  sum_range_succ_inv_two_pow_levinWidth_le hm le_rfl

/-- For $m > 7$, $2 \sum_{l = 0}^M 2^{-w_l} < 4 \cdot 2^{-2^{m - 4}}$. -/
theorem two_mul_sum_inv_two_pow_levinWidth_lt {m : ℕ} (hm : 7 < m) :
    2 * ∑ l ∈ Finset.range (levinM m + 1), (1 / (2 : ℝ) ^ levinWidth m l) <
      4 / (2 : ℝ) ^ (2 ^ (m - 4)) := by
  have hsum := sum_inv_two_pow_levinWidth_le hm
  have hlt_exp := two_pow_sub_four_lt_levinWidth hm (le_refl (levinM m))
  have hpow_lt : (2 : ℝ) ^ (2 ^ (m - 4)) < (2 : ℝ) ^ levinWidth m (levinM m) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt_exp
  have hdiv_lt : 4 / (2 : ℝ) ^ levinWidth m (levinM m) < 4 / (2 : ℝ) ^ (2 ^ (m - 4)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpow_lt
  have htwo_mul : 2 * (2 / (2 : ℝ) ^ levinWidth m (levinM m)) =
      4 / (2 : ℝ) ^ levinWidth m (levinM m) := by ring
  linarith

/-- For $m > 7$ and $l \le M$,
$\frac{3}{2} \sum_{r = 0}^{l - 1} 2^{-w_r} \le 3 \cdot 2^{-(w_l + 8)}$. -/
theorem three_div_two_mul_sum_range_inv_two_pow_levinWidth_le {m l : ℕ}
    (hm : 7 < m) (hl : l ≤ levinM m) :
    (3 / 2 : ℝ) * ∑ r ∈ Finset.range l, (1 / (2 : ℝ) ^ levinWidth m r) ≤
      3 / (2 : ℝ) ^ (levinWidth m l + 8) := by
  rcases l with _ | k
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    positivity
  · have hsum := sum_range_succ_inv_two_pow_levinWidth_le hm (by omega : k ≤ levinM m)
    have hw : levinWidth m k = levinWidth m (k + 1) + 8 :=
      levinWidth_pred_eq hm (by omega) hl
    rw [hw] at hsum
    have hthree : (3 / 2 : ℝ) * (2 / (2 : ℝ) ^ (levinWidth m (k + 1) + 8)) =
        3 / (2 : ℝ) ^ (levinWidth m (k + 1) + 8) := by ring
    linarith

/-! ### 2. Exceptional-free dyadic subinterval $Z \subseteq [0, 1)$ -/

/-- For $m > 7$ and any family of exceptional sets `exc` with `#(exc l) ≤ 2^{m + 1}` for all
$l \le M$, there exists a dyadic interval $Z = [t / 2^{2 m}, (t + 1) / 2^{2 m}) \subseteq [0, 1)$
of length $2^{-2 m} \ge 2^{-(2 m + 1)}$ disjoint from $[c / 2^{w_l}, (c + 1) / 2^{w_l})$ for every
$l \le M$ and $c \in \mathrm{exc}(l)$, whose rescaled left endpoint
$U(M) = t \cdot 2^{w_M - 2 m}$ is even and satisfies $U(M) + 4 < 2^{w_M}$ and
$[U(M) / 2^{w_M}, (U(M) + 4) / 2^{w_M}) \subseteq Z$. -/
theorem exists_dyadic_subinterval_disjoint_exceptional {m : ℕ} (hm : 7 < m)
    {exc : ℕ → Finset ℕ} (hexc : ∀ l ≤ levinM m, (exc l).card ≤ 2 ^ (m + 1)) :
    ∃ t : ℕ, t < 2 ^ (2 * m) ∧
      1 / (2 : ℝ) ^ (2 * m + 1) ≤
        ((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m) - (t : ℝ) / (2 : ℝ) ^ (2 * m) ∧
      Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) ⊆
        Set.Ico (0 : ℝ) 1 ∧
      (∀ l ≤ levinM m, ∀ c : ℕ,
        ¬ Disjoint
          (Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
            (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l))
          (Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m))) →
        c ∉ exc l) ∧
      (∀ l ≤ levinM m, ∀ c : ℕ,
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
            (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l) ⊆
          Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) →
        c ∉ exc l) ∧
      let uStart : ℕ := t * 2 ^ (levinWidth m (levinM m) - 2 * m)
      Even uStart ∧
      uStart + 4 < 2 ^ levinWidth m (levinM m) ∧
      (uStart : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m) = (t : ℝ) / (2 : ℝ) ^ (2 * m) ∧
      ∀ rightJ : ℝ,
        rightJ ≤ ((uStart : ℝ) + 4) / (2 : ℝ) ^ levinWidth m (levinM m) →
        Set.Ico ((uStart : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m)) rightJ ⊆
          Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) := by
  let bad : Finset ℕ :=
    (Finset.range (levinM m + 1)).biUnion fun l ↦
      (exc l).image fun c ↦ c / 2 ^ (levinWidth m l - 2 * m)
  have hbad_card : bad.card < 2 ^ (2 * m) := by
    have hbi : bad.card ≤
        ∑ l ∈ Finset.range (levinM m + 1),
          ((exc l).image fun c ↦ c / 2 ^ (levinWidth m l - 2 * m)).card :=
      Finset.card_biUnion_le
    have hsum : ∑ l ∈ Finset.range (levinM m + 1),
          ((exc l).image fun c ↦ c / 2 ^ (levinWidth m l - 2 * m)).card ≤
        ∑ _l ∈ Finset.range (levinM m + 1), 2 ^ (m + 1) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      exact Finset.card_image_le.trans (hexc l (by omega))
    conv_rhs at hsum =>
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, levinM_add_one (by omega), ← pow_add]
    have hlt_pow : 2 ^ ((m - 7) + (m + 1)) < 2 ^ (2 * m) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    exact (hbi.trans hsum).trans_lt hlt_pow
  have hex_t : ∃ t ∈ Finset.range (2 ^ (2 * m)), t ∉ bad := by
    by_contra hno
    push Not at hno
    have hsub : Finset.range (2 ^ (2 * m)) ⊆ bad := hno
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  rcases hex_t with ⟨t, ht_rg, ht_not_bad⟩
  have ht_lt : t < 2 ^ (2 * m) := Finset.mem_range.mp ht_rg
  have hpow2m : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  have hdisj_fn : ∀ l ≤ levinM m, ∀ c : ℕ,
      ¬ Disjoint
        (Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
          (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l))
        (Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m))) →
      c ∉ exc l := by
    intro l hl c hnd hc_mem
    rcases Set.not_disjoint_iff.mp hnd with ⟨x, hx_c, hx_t⟩
    have hw_ge := two_mul_add_seven_le_levinWidth hm hl
    let d := levinWidth m l - 2 * m
    have hw_eq : levinWidth m l = 2 * m + d := by omega
    have hpow_w : (2 : ℝ) ^ levinWidth m l = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ d := by
      rw [hw_eq, pow_add]
    have hpow_d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpow_w_pos : (0 : ℝ) < (2 : ℝ) ^ levinWidth m l := by positivity
    have h1R : ((t : ℝ) * (2 : ℝ) ^ d) / (2 : ℝ) ^ levinWidth m l <
        ((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l := by
      have heq1 : ((t : ℝ) * (2 : ℝ) ^ d) / (2 : ℝ) ^ levinWidth m l =
          (t : ℝ) / (2 : ℝ) ^ (2 * m) := by
        rw [hpow_w, mul_div_mul_right _ _ hpow_d.ne']
      rw [heq1]
      exact hx_t.1.trans_lt hx_c.2
    have h2R : (c : ℝ) / (2 : ℝ) ^ levinWidth m l <
        (((t : ℝ) + 1) * (2 : ℝ) ^ d) / (2 : ℝ) ^ levinWidth m l := by
      have heq2 : (((t : ℝ) + 1) * (2 : ℝ) ^ d) / (2 : ℝ) ^ levinWidth m l =
          ((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m) := by
        rw [hpow_w, mul_div_mul_right _ _ hpow_d.ne']
      rw [heq2]
      exact hx_c.1.trans_lt hx_t.2
    have h1N : t * 2 ^ d < c + 1 := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_w_pos).mp h1R
    have h2N : c < (t + 1) * 2 ^ d := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hpow_w_pos).mp h2R
    have hdiv_ge : t ≤ c / 2 ^ d :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mpr (by omega)
    have hdiv_lt : c / 2 ^ d < t + 1 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr h2N
    have hdiv_eq : c / 2 ^ d = t := by omega
    apply ht_not_bad
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨c, hc_mem, hdiv_eq⟩⟩
  refine ⟨t, ht_lt, ?_, ?_, hdisj_fn, ?_, ?_⟩
  · have hdiff : ((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m) - (t : ℝ) / (2 : ℝ) ^ (2 * m) =
        1 / (2 : ℝ) ^ (2 * m) := by ring
    rw [hdiff]
    exact one_div_le_one_div_of_le hpow2m
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  · intro x hx
    refine ⟨(div_nonneg (Nat.cast_nonneg t) hpow2m.le).trans hx.1, hx.2.trans_le ?_⟩
    rw [div_le_one hpow2m]
    exact_mod_cast Nat.succ_le_of_lt ht_lt
  · intro l hl c hsub
    refine hdisj_fn l hl c (Set.not_disjoint_iff.mpr ?_)
    have hmem_c : (c : ℝ) / (2 : ℝ) ^ levinWidth m l ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
          (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l) :=
      ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩
    exact ⟨(c : ℝ) / (2 : ℝ) ^ levinWidth m l, hmem_c, hsub hmem_c⟩
  · dsimp only
    set wM := levinWidth m (levinM m)
    set dM := wM - 2 * m
    have hwM_ge : 2 * m + 7 ≤ wM := two_mul_add_seven_le_levinWidth hm le_rfl
    have hdM_ge : 7 ≤ dM := by omega
    have hwM_eq : wM = 2 * m + dM := by omega
    have hdM_pow_ge : 128 ≤ 2 ^ dM := by
      have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
      rw [← h7]
      exact Nat.pow_le_pow_right Nat.zero_lt_two hdM_ge
    have hu_div : ((t * 2 ^ dM : ℕ) : ℝ) / (2 : ℝ) ^ wM = (t : ℝ) / (2 : ℝ) ^ (2 * m) := by
      have hpow_dM : (2 : ℝ) ^ dM ≠ 0 := by positivity
      rw [hwM_eq, pow_add]
      push_cast
      exact mul_div_mul_right (t : ℝ) ((2 : ℝ) ^ (2 * m)) hpow_dM
    refine ⟨?_, ?_, hu_div, ?_⟩
    · refine ⟨t * 2 ^ (dM - 1), ?_⟩
      have hexp : dM = (dM - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    · calc t * 2 ^ dM + 4
          < t * 2 ^ dM + 2 ^ dM := by omega
        _ = (t + 1) * 2 ^ dM := by ring
        _ ≤ 2 ^ (2 * m) * 2 ^ dM := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht_lt)
        _ = 2 ^ wM := by rw [← pow_add, ← hwM_eq]
    · intro rightJ hrightJ x hx
      have hu4_le : (((t * 2 ^ dM : ℕ) : ℝ) + 4) / (2 : ℝ) ^ wM ≤
          ((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m) := by
        have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ dM := by
          have hdR : (128 : ℝ) ≤ (2 : ℝ) ^ dM := by exact_mod_cast hdM_pow_ge
          linarith
        have hnum : ((t * 2 ^ dM : ℕ) : ℝ) + 4 ≤ ((t : ℝ) + 1) * (2 : ℝ) ^ dM := by
          push_cast
          linarith
        have hpow_wM_pos : (0 : ℝ) < (2 : ℝ) ^ wM := by positivity
        have hpow_dM_ne : (2 : ℝ) ^ dM ≠ 0 := by positivity
        calc (((t * 2 ^ dM : ℕ) : ℝ) + 4) / (2 : ℝ) ^ wM
            ≤ (((t : ℝ) + 1) * (2 : ℝ) ^ dM) / (2 : ℝ) ^ wM :=
              div_le_div_of_nonneg_right hnum hpow_wM_pos.le
          _ = ((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m) := by
              rw [hwM_eq, pow_add, mul_div_mul_right _ _ hpow_dM_ne]
      exact ⟨hu_div ▸ hx.1, hx.2.trans_le (hrightJ.trans hu4_le)⟩

/-! ### 3. Pascal excess counts $\mathcal{A}_\delta(l)$, $\mathcal{A}(l)$ and sum lower bounds -/

/-- Output bit $\gamma \in \mathrm{ZMod}\ 2$ of the coupled Pascal linear system for subblock $l$,
target prefix vector `uVec`, and intra-subblock offset $k$. -/
def levinGammaBit (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) (k : ℕ) : ZMod 2 :=
  dotProduct (xiVec (levinWidth m l)) uVec +
    ((((k + levinWidth m l) / 8 + 1 + l).choose l : ZMod 2) + 1)

/-- Definitional expansion of `levinGammaBit`. -/
theorem levinGammaBit_def (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) (k : ℕ) :
    levinGammaBit m l uVec k =
      dotProduct (xiVec (levinWidth m l)) uVec +
        ((((k + levinWidth m l) / 8 + 1 + l).choose l : ZMod 2) + 1) :=
  rfl

/-- For $m > 7$ and $l \le M$, if $e$ solves the coupled Pascal prefix system
$A_{k, w_l} e + B_{k, w_l} \mathrm{stackedBarVec} = u$, then
$c_{k + w_l, w_l} \cdot e + d_{k + w_l, w_l} \cdot \mathrm{stackedBarVec}$ equals
`levinGammaBit m l uVec k`. -/
theorem levinGammaBit_eq_of_mulVec {m l k : ℕ} {e uVec : Fin (levinWidth m l) → ZMod 2}
    (hm : 7 < m) (hl : l ≤ levinM m)
    (he : pascalBlockA k (levinWidth m l) *ᵥ e +
      pascalBlockB m k (levinWidth m l) *ᵥ stackedBarVec (2 ^ m - levinWidth m l) l = uVec) :
    dotProduct (pascalRowC (k + levinWidth m l) (levinWidth m l)) e +
      dotProduct (pascalRowD m (k + levinWidth m l) (levinWidth m l))
        (stackedBarVec (2 ^ m - levinWidth m l) l) =
      levinGammaBit m l uVec k := by
  have hbound := eight_mul_add_one_le_sub_levinWidth hm hl
  rw [levinGammaBit_def]
  exact dotProduct_pascalRowC_add_pascalRowD_of_mulVec_eq he (by omega)

/-- Flipping the last coordinate of `uVec` (while keeping all preceding coordinates fixed) flips
`levinGammaBit m l uVec k` by $+ 1$ in $\mathrm{ZMod}\ 2$ when $m > 7$ and $l \le M$. -/
theorem levinGammaBit_flip_last {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m)
    {uVec uVec' : Fin (levinWidth m l) → ZMod 2}
    (hinit : ∀ r : Fin (levinWidth m l), r.val + 1 < levinWidth m l → uVec' r = uVec r)
    (hlast : uVec' ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ =
      uVec ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ + 1)
    (k : ℕ) :
    levinGammaBit m l uVec' k = levinGammaBit m l uVec k + 1 := by
  let lastIdx : Fin (levinWidth m l) :=
    ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩
  have hu_eq : uVec' = uVec + fun r ↦ if r = lastIdx then 1 else 0 := by
    ext r
    rw [Pi.add_apply]
    by_cases hr : r = lastIdx
    · subst hr
      simpa using hlast
    · have hlt : r.val + 1 < levinWidth m l := by
        have hne : r.val ≠ levinWidth m l - 1 := fun h ↦ hr (Fin.ext h)
        have hr_lt := r.isLt
        omega
      simp [hr, hinit r hlt]
  have hdot_delta : dotProduct (xiVec (levinWidth m l))
      (fun r ↦ if r = lastIdx then (1 : ZMod 2) else 0) = 1 := by
    rw [dotProduct, Finset.sum_eq_single lastIdx]
    · simp only [↓reduceIte, mul_one]
      exact xiVec_apply_eq_one_of_odd (odd_levinWidth hm hl) rfl
    · intro r _ hr
      simp [hr]
    · simp
  rw [levinGammaBit_def, levinGammaBit_def, hu_eq, dotProduct_add, hdot_delta]
  ring

/-- Count $\mathcal{A}_\delta(l)$ of offsets $k < 2^m - w_l$ with `levinGammaBit m l uVec k = δ`. -/
def levinGammaCount (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) (δ : ZMod 2) : ℕ :=
  ((Finset.range (2 ^ m - levinWidth m l)).filter fun k ↦ levinGammaBit m l uVec k = δ).card

/-- Definitional expansion of `levinGammaCount`. -/
theorem levinGammaCount_def (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) (δ : ZMod 2) :
    levinGammaCount m l uVec δ =
      ((Finset.range (2 ^ m - levinWidth m l)).filter
        fun k ↦ levinGammaBit m l uVec k = δ).card :=
  rfl

private lemma zmod_two_eq_zero_or_one : ∀ δ : ZMod 2, δ = 0 ∨ δ = 1 := by
  decide

private lemma zmod_two_eq_one_iff_ne_zero : ∀ b : ZMod 2, b = 1 ↔ ¬ b = 0 := by
  decide

private lemma zmod_two_add_one_inj : ∀ a b : ZMod 2, a + 1 = b + 1 ↔ a = b := by
  decide

/-- The parity counts $\mathcal{A}_0(l)$ and $\mathcal{A}_1(l)$ sum to $2^m - w_l$. -/
theorem levinGammaCount_add_eq (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) :
    levinGammaCount m l uVec 0 + levinGammaCount m l uVec 1 = 2 ^ m - levinWidth m l := by
  rw [levinGammaCount_def, levinGammaCount_def]
  have hnot : ((Finset.range (2 ^ m - levinWidth m l)).filter
        fun k ↦ levinGammaBit m l uVec k = 1) =
      ((Finset.range (2 ^ m - levinWidth m l)).filter
        fun k ↦ ¬ levinGammaBit m l uVec k = 0) :=
    Finset.filter_congr fun k _ ↦ zmod_two_eq_one_iff_ne_zero _
  rw [hnot]
  exact (Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ m - levinWidth m l))
    (fun k ↦ levinGammaBit m l uVec k = 0)).trans (Finset.card_range _)

/-- Flipping the last bit of `uVec` shifts the parity count $\mathcal{A}_\delta(l)$ to
$\mathcal{A}_{\delta + 1}(l)$. -/
theorem levinGammaCount_flip_last {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m)
    {uVec uVec' : Fin (levinWidth m l) → ZMod 2}
    (hinit : ∀ r : Fin (levinWidth m l), r.val + 1 < levinWidth m l → uVec' r = uVec r)
    (hlast : uVec' ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ =
      uVec ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ + 1)
    (δ : ZMod 2) :
    levinGammaCount m l uVec' (δ + 1) = levinGammaCount m l uVec δ := by
  rw [levinGammaCount_def, levinGammaCount_def]
  congr 1
  refine Finset.filter_congr fun k _ ↦ ?_
  rw [levinGammaBit_flip_last hm hl hinit hlast k, zmod_two_add_one_inj]

/-- Maximum count $\mathcal{A}(l) = \max(\mathcal{A}_0(l), \mathcal{A}_1(l))$ of same-parity
offsets $k < 2^m - w_l$. -/
def levinMaxCount (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) : ℕ :=
  max (levinGammaCount m l uVec 0) (levinGammaCount m l uVec 1)

/-- Definitional expansion of `levinMaxCount`. -/
theorem levinMaxCount_def (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2) :
    levinMaxCount m l uVec = max (levinGammaCount m l uVec 0) (levinGammaCount m l uVec 1) :=
  rfl

/-- Each parity count $\mathcal{A}_\delta(l)$ is bounded above by $\mathcal{A}(l)$. -/
theorem levinGammaCount_le_levinMaxCount (m l : ℕ) (uVec : Fin (levinWidth m l) → ZMod 2)
    (δ : ZMod 2) :
    levinGammaCount m l uVec δ ≤ levinMaxCount m l uVec := by
  rw [levinMaxCount_def]
  rcases zmod_two_eq_zero_or_one δ with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- There exists $\delta \in \mathrm{ZMod}\ 2$ attaining
$\mathcal{A}_\delta(l) = \mathcal{A}(l)$. -/
theorem exists_delta_levinGammaCount_eq_levinMaxCount (m l : ℕ)
    (uVec : Fin (levinWidth m l) → ZMod 2) :
    ∃ δ : ZMod 2, levinGammaCount m l uVec δ = levinMaxCount m l uVec := by
  rw [levinMaxCount_def]
  rcases le_total (levinGammaCount m l uVec 0) (levinGammaCount m l uVec 1) with hle | hge
  · exact ⟨1, (max_eq_right hle).symm⟩
  · exact ⟨0, (max_eq_left hge).symm⟩

/-- Flipping the last bit of `uVec` preserves $\mathcal{A}(l)$. -/
theorem levinMaxCount_flip_last {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m)
    {uVec uVec' : Fin (levinWidth m l) → ZMod 2}
    (hinit : ∀ r : Fin (levinWidth m l), r.val + 1 < levinWidth m l → uVec' r = uVec r)
    (hlast : uVec' ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ =
      uVec ⟨levinWidth m l - 1, Nat.sub_lt (levinWidth_pos hm hl) Nat.zero_lt_one⟩ + 1) :
    levinMaxCount m l uVec' = levinMaxCount m l uVec := by
  have h0 : levinGammaCount m l uVec' 0 = levinGammaCount m l uVec 1 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← h11, levinGammaCount_flip_last hm hl hinit hlast 1]
  have h1 : levinGammaCount m l uVec' 1 = levinGammaCount m l uVec 0 := by
    simpa only [zero_add] using levinGammaCount_flip_last hm hl hinit hlast 0
  rw [levinMaxCount_def, levinMaxCount_def, h0, h1, max_comm]

/-- 8-to-1 floor fiber lower bound for $\mathcal{A}(l)$: for $m > 7$, each index
$z \in [2^{m - 3} - 14 \cdot 2^{m - 7}, 2^{m - 3})$ with $\binom{z + 1 + l}{l} + 1 = 1$ in
$\mathrm{ZMod}\ 2$ contributes $8$ distinct offsets $k < 2^m - w_l$ with the same value of
`levinGammaBit m l uVec k`. -/
theorem eight_mul_card_filter_Ico_le_levinMaxCount {m : ℕ} (hm : 7 < m) (l : ℕ)
    (uVec : Fin (levinWidth m l) → ZMod 2) :
    8 * ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
        fun z ↦ ((z + 1 + l).choose l : ZMod 2) + 1 = 1).card ≤
      levinMaxCount m l uVec := by
  let w := levinWidth m l
  let δ₀ : ZMod 2 := dotProduct (xiVec w) uVec + 1
  let Z := (Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
    fun z ↦ ((z + 1 + l).choose l : ZMod 2) + 1 = 1
  let fib (z : ℕ) : Finset ℕ := Finset.Ico (8 * z - w) (8 * z + 8 - w)
  have hw_lt : w < 2 ^ (m - 3) := levinWidth_lt_two_pow_sub_three m l
  have hz_bounds {z : ℕ} (hz : z ∈ Z) : w < 8 * z ∧ 8 * z + 8 ≤ 2 ^ m := by
    have hz_ico := (Finset.mem_filter.mp hz).1
    rw [Finset.mem_Ico] at hz_ico
    have hpow3 := two_pow_sub_three_eq hm
    have hpowm := two_pow_eq_eight_mul_sub_three hm
    omega
  have hfib_card {z : ℕ} (hz : z ∈ Z) : (fib z).card = 8 := by
    have hb := hz_bounds hz
    dsimp [fib]
    rw [Nat.card_Ico]
    omega
  have hfib_div {z k : ℕ} (hz : z ∈ Z) (hk : k ∈ fib z) : (k + w) / 8 = z := by
    have hb := hz_bounds hz
    rw [Finset.mem_Ico] at hk
    omega
  have hdisj : (Z : Set ℕ).PairwiseDisjoint fib := by
    intro z₁ hz₁ z₂ hz₂ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
    rw [← hfib_div hz₁ hk₁, hfib_div hz₂ hk₂]
  have hsub : Z.biUnion fib ⊆
      (Finset.range (2 ^ m - w)).filter fun k ↦ levinGammaBit m l uVec k = δ₀ := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨z, hz, hkz⟩
    have hb := hz_bounds hz
    have hk_ico := Finset.mem_Ico.mp hkz
    have hz_val : ((z + 1 + l).choose l : ZMod 2) + 1 = 1 := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [levinGammaBit_def, hfib_div hz hkz, hz_val]
  have hcard_eq : (Z.biUnion fib).card = 8 * Z.card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ z ∈ Z, (fib z).card = ∑ _z ∈ Z, 8 :=
      Finset.sum_congr rfl fun z hz ↦ hfib_card hz
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 8 * Z.card
      = (Z.biUnion fib).card := hcard_eq.symm
    _ ≤ ((Finset.range (2 ^ m - w)).filter fun k ↦ levinGammaBit m l uVec k = δ₀).card :=
        Finset.card_le_card hsub
    _ = levinGammaCount m l uVec δ₀ := rfl
    _ ≤ levinMaxCount m l uVec := levinGammaCount_le_levinMaxCount m l uVec δ₀

/-- Matrix-column form of the 8-to-1 floor fiber bound: for $m > 7$ and $l \le M$,
$\mathcal{A}(l)$ is at least $8$ times the number of $1$s in column $l$ of $D_m$. -/
theorem eight_mul_card_col_pascalMatrixDm_le_levinMaxCount {m l : ℕ} (hm : 7 < m)
    (hl : l ≤ levinM m) (uVec : Fin (levinWidth m l) → ZMod 2) :
    8 * ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)))).filter
        fun r ↦ pascalMatrixDm m r ⟨l, (le_levinM_iff_lt (by omega)).mp hl⟩ = 1).card ≤
      levinMaxCount m l uVec := by
  rw [← card_Ico_col_eq_card_col_pascalMatrixDm hm ⟨l, (le_levinM_iff_lt (by omega)).mp hl⟩]
  exact eight_mul_card_filter_Ico_le_levinMaxCount hm l uVec

/-- Exact-density lower bound on $\sum_{l = 0}^M \mathcal{A}(l)$ for all $m > 7$:
$2^{2 m} \frac{7}{2^{10}} \bigl(1 - (3 / 4)^{m - 7}\bigr) \le \sum_{l = 0}^M \mathcal{A}(l)$. -/
theorem sum_levinMaxCount_ge {m : ℕ} (hm : 7 < m)
    (uVecs : ∀ l, Fin (levinWidth m l) → ZMod 2) :
    (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) * (1 - (3 / 4 : ℝ) ^ (m - 7)) ≤
      ∑ l ∈ Finset.range (levinM m + 1), (levinMaxCount m l (uVecs l) : ℝ) := by
  have hcol_le :
      (8 * (((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
            Finset.range (2 ^ (m - 7))).filter
          fun p ↦ ((p.1 + 1 + p.2).choose p.2 : ZMod 2) + 1 = 1).card) : ℕ) ≤
        ∑ l ∈ Finset.range (levinM m + 1), levinMaxCount m l (uVecs l) := by
    have hprod :
        ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
            Finset.range (2 ^ (m - 7))).filter
          fun p ↦ ((p.1 + 1 + p.2).choose p.2 : ZMod 2) + 1 = 1).card =
        ∑ l ∈ Finset.range (levinM m + 1),
          ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
            fun z ↦ ((z + 1 + l).choose l : ZMod 2) + 1 = 1).card := by
      rw [levinM_add_one (by omega)]
      simp only [Finset.card_filter, Finset.sum_product_right]
    rw [hprod, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ ↦ eight_mul_card_filter_Ico_le_levinMaxCount hm l (uVecs l)
  have hcol_le_R :
      8 * (((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
            Finset.range (2 ^ (m - 7))).filter
          fun p ↦ ((p.1 + 1 + p.2).choose p.2 : ZMod 2) + 1 = 1).card : ℝ) ≤
        ∑ l ∈ Finset.range (levinM m + 1), (levinMaxCount m l (uVecs l) : ℝ) := by
    exact_mod_cast hcol_le
  rw [card_filter_Ico_choose_add_one_zmod_eq_one hm] at hcol_le_R
  have hexp : 2 * m = (m - 7) + (m - 7) + 14 := by omega
  have hpow : (2 : ℝ) ^ (2 * m) =
      (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ 14 := by
    rw [hexp, pow_add, pow_add]
  have hident :
      (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) * (1 - (3 / 4 : ℝ) ^ (m - 7)) =
        8 * (14 * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) * (1 - (3 / 4 : ℝ) ^ (m - 7))) := by
    rw [hpow]
    ring
  linarith

/-- Uniform constant lower bound on $\sum_{l = 0}^M \mathcal{A}(l)$ for $m \ge 20$:
$2^{2 m} \cdot \frac{217}{2^{15}} \le \sum_{l = 0}^M \mathcal{A}(l)$. -/
theorem sum_levinMaxCount_ge_of_twenty_le {m : ℕ} (hm : 20 ≤ m)
    (uVecs : ∀ l, Fin (levinWidth m l) → ZMod 2) :
    (2 : ℝ) ^ (2 * m) * (217 / 2 ^ 15 : ℝ) ≤
      ∑ l ∈ Finset.range (levinM m + 1), (levinMaxCount m l (uVecs l) : ℝ) := by
  have hbase := sum_levinMaxCount_ge (by omega : 7 < m) uVecs
  have hpow_le : (3 / 4 : ℝ) ^ (m - 7) ≤ (3 / 4 : ℝ) ^ 13 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h13 : (3 / 4 : ℝ) ^ 13 ≤ 1 / 32 := by norm_num
  have h31 : (31 / 32 : ℝ) ≤ 1 - (3 / 4 : ℝ) ^ (m - 7) := by linarith
  have hpos : 0 ≤ (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) := by positivity
  have hmul :
      (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) * (31 / 32 : ℝ) ≤
        (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) * (1 - (3 / 4 : ℝ) ^ (m - 7)) :=
    mul_le_mul_of_nonneg_left h31 hpos
  have hconst :
      (2 : ℝ) ^ (2 * m) * (217 / 2 ^ 15 : ℝ) =
        (2 : ℝ) ^ (2 * m) * (7 / 2 ^ 10 : ℝ) * (31 / 32 : ℝ) := by
    ring
  linarith

end Papers.arxiv_2205_01566
