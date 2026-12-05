module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2205_14996.LocalLimit
import Papers.arxiv_2205_14996.SignChanges

/-!
# Recurrence of Block-Constant Walks with Super-Exponential Block Lengths

This module formalizes the general block-walk recurrence theorem (Theorem 5, `th:logint`) from
Section 3 of Bhattacharya and Volkov (`arXiv:2205.14996`), constructing a non-trivial class of
recurrent $\mathbf{a}$-walks whose step sizes grow arbitrarily slowly through constant blocks
$B_k$ of length $L_k \ge 1$ where $a_i = k$ on block $B_k$:

1. **Block-index definitions** (`blockStart`, `blockIndex`, `blockWalkSeq`): defines the $k$-th
   block start index $i_k = \sum_{j=1}^{k-1} L_j$ (0-based, so $i_1 = 0$), the constructive
   block index function `blockIndex L i`, and the weight sequence
   `blockWalkSeq L i = blockIndex L i`.
2. **Theorem 5 (`th:logint`, `ae_isRecurrentAt_blockWalk`)**: if the block lengths $L_k \ge 1$
   satisfy $L_k / \sum_{j=1}^{k'} L_j \ge (2 + \varepsilon)\ln k$,
   $L_k / \sum_{j=k'+1}^{k-1} L_j \ge 2r$, and $L_k \ge k^4$ whenever
   $k - k' \ge \frac{k}{\ln k} - 2$ and $k, k' \ge k_0$, then the $\mathbf{a}$-walk is almost
   surely recurrent ($S(n) = 0$ i.o.). We establish the $\frac{1}{3}\ln k$-gap counterparts
   `ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three` and
   `ae_isRecurrentAt_blockWalk_of_log_div_three` and deduce the full literal Theorem 5 statements
   `ae_isRecurrentAt_int_eventually_blockWalk` and `ae_isRecurrentAt_blockWalk` via exponential
   block-sum growth (`exists_log_div_three_bounds_of_div_log_sub_two`).

## Main declarations

- `Papers.arxiv_2205_14996.blockStart`: 0-based start index $\sum_{j=1}^{k-1} L_j$ of block $k$.
- `Papers.arxiv_2205_14996.blockIndex`: block index $k \ge 1$ containing step $i$.
- `Papers.arxiv_2205_14996.blockWalkSeq`: block-constant weight sequence $a_i = k$ for
  $i \in [i_k, i_{k+1})$.
- `Papers.arxiv_2205_14996.ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three`,
  `Papers.arxiv_2205_14996.ae_isRecurrentAt_blockWalk_of_log_div_three`: $\frac{1}{3}\ln k$-gap
  block-walk recurrence theorems.
- `Papers.arxiv_2205_14996.ae_isRecurrentAt_int_eventually_blockWalk`: recurrence for integer
  walks eventually matching `blockIndex L` under $k - k' \ge k / \ln k - 2$.
- `Papers.arxiv_2205_14996.ae_isRecurrentAt_blockWalk`: Theorem 5 (`th:logint`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`):
  - Section 3:
    `blockStart`, `blockIndex`, `blockWalkSeq`, `ae_isRecurrentAt_int_eventually_blockWalk`,
    `ae_isRecurrentAt_blockWalk`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996
/-! ### Block-Constant Weight Sequences -/
section BlockDefinitions

/-- The 0-based start index `∑ j ∈ Finset.Ico 1 k, L j` of the `k`-th block `B_k`
(so `blockStart L 1 = 0` and `blockStart L (k + 1) = blockStart L k + L k` for `1 ≤ k`). -/
def blockStart (L : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.Ico 1 k, L j

/-- Definitional unfolding of `blockStart`. -/
theorem blockStart_def (L : ℕ → ℕ) (k : ℕ) :
    blockStart L k = ∑ j ∈ Finset.Ico 1 k, L j := rfl

/-- The first block starts at index `0`. -/
@[simp]
theorem blockStart_one (L : ℕ → ℕ) : blockStart L 1 = 0 := by simp [blockStart]

/-- Successor recurrence for `blockStart` when `1 ≤ k`. -/
theorem blockStart_succ (L : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockStart L (k + 1) = blockStart L k + L k := by
  simp only [blockStart]; rw [← Finset.sum_Ico_consecutive L hk (Nat.le_succ k)]; simp

/-- Monotonicity of `blockStart L`. -/
theorem blockStart_mono (L : ℕ → ℕ) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) :
    blockStart L k₁ ≤ blockStart L k₂ :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl hk₁₂)

/-- Lower bound `k - 1 ≤ blockStart L k` when every block has length at least `1`. -/
theorem blockStart_ge_sub_one {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k) (k : ℕ) :
    k - 1 ≤ blockStart L k := by
  calc k - 1 = ∑ _j ∈ Finset.Ico 1 k, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Ico 1 k, L j := Finset.sum_le_sum fun j hj ↦ hL j (Finset.mem_Ico.mp hj).1

/-- Strict monotonicity of `blockStart L` on `{k | 1 ≤ k}` when `∀ k ≥ 1, 1 ≤ L k`. -/
theorem blockStart_strictMonoOn {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k) :
    StrictMonoOn (blockStart L) {k | 1 ≤ k} := by
  intro k₁ hk₁ _k₂ _hk₂ hk₁₂
  have h1 : blockStart L k₁ < blockStart L (k₁ + 1) := by
    rw [blockStart_succ L hk₁]; have := hL k₁ hk₁; omega
  exact lt_of_lt_of_le h1 (blockStart_mono L hk₁₂)

/-- Constructive block index $k \ge 1$ containing step $i$, defined by counting how many block
endpoints `blockStart L (k + 1)` are `≤ i`. -/
def blockIndex (L : ℕ → ℕ) (i : ℕ) : ℕ :=
  1 + ((Finset.Icc 1 (i + 1)).filter fun k ↦ blockStart L (k + 1) ≤ i).card

/-- Characterization of `blockIndex L i`: it is the unique `k ≥ 1` with
`blockStart L k ≤ i < blockStart L (k + 1)`. -/
theorem blockIndex_spec {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k) (i : ℕ) :
    1 ≤ blockIndex L i ∧
      blockStart L (blockIndex L i) ≤ i ∧
      i < blockStart L (blockIndex L i + 1) := by
  let S : Finset ℕ := (Finset.Icc 1 (i + 1)).filter fun k ↦ blockStart L (k + 1) ≤ i
  have hS_sub : S ⊆ Finset.Icc 1 (i + 1) := Finset.filter_subset _ _
  have hS_down : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ∈ S → a ∈ S := by
    intro a b ha hab hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    refine ⟨⟨ha, by omega⟩, ?_⟩
    exact le_trans (blockStart_mono L (by omega : a + 1 ≤ b + 1)) hb.2
  have hS_eq : S = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_Icc]
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS_sub hx)).1
      refine ⟨hx1, ?_⟩
      have hsub : Finset.Icc 1 x ⊆ S := fun y hy ↦
        hS_down (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2 hx
      have hcard := Finset.card_le_card hsub
      simpa using hcard
    · simp
  have hcard_le : S.card ≤ i := by
    by_contra hgt
    have hmem : i + 1 ∈ S := by
      rw [hS_eq, Finset.mem_Icc]
      omega
    simp only [S, Finset.mem_filter] at hmem
    have hge := blockStart_ge_sub_one hL (i + 1 + 1)
    omega
  have hk_def : blockIndex L i = 1 + S.card := rfl
  refine ⟨by omega, ?_, ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le S.card) with h0 | hpos
    · rw [hk_def, ← h0, add_zero, blockStart_one]
      exact Nat.zero_le i
    · have hmem : S.card ∈ Finset.Icc 1 S.card := Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩
      rw [← hS_eq] at hmem
      simp only [S, Finset.mem_filter] at hmem
      have heq : blockIndex L i = S.card + 1 := by rw [hk_def]; omega
      rw [heq]
      exact hmem.2
  · by_contra hle
    have hmem : blockIndex L i ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      rw [hk_def]
      exact ⟨⟨by omega, by omega⟩, Nat.not_lt.mp (by rwa [hk_def] at hle)⟩
    rw [hS_eq, Finset.mem_Icc] at hmem
    omega

/-- Uniqueness of the block index containing `i`. -/
theorem blockIndex_eq_of_mem_Ico {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k) {k i : ℕ}
    (hi1 : blockStart L k ≤ i) (hi2 : i < blockStart L (k + 1)) :
    blockIndex L i = k := by
  obtain ⟨_hk', h1, h2⟩ := blockIndex_spec hL i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := blockStart_mono L (by omega : blockIndex L i + 1 ≤ k); omega
  · have hle := blockStart_mono L (by omega : k + 1 ≤ blockIndex L i); omega

/-- The block-constant weight sequence `a_i = blockIndex L i` taking value `k` on
`[blockStart L k, blockStart L (k + 1))`. -/
def blockWalkSeq (L : ℕ → ℕ) (i : ℕ) : ℝ := (blockIndex L i : ℝ)

/-- Definitional unfolding of `blockWalkSeq`. -/
theorem blockWalkSeq_def (L : ℕ → ℕ) (i : ℕ) :
    blockWalkSeq L i = (blockIndex L i : ℝ) := rfl

/-- On block `k` (`blockStart L k ≤ i < blockStart L (k + 1)`), `blockWalkSeq L i = k`. -/
theorem blockWalkSeq_eq_of_mem_Ico {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k) {k i : ℕ}
    (hi1 : blockStart L k ≤ i) (hi2 : i < blockStart L (k + 1)) :
    blockWalkSeq L i = (k : ℝ) := by
  rw [blockWalkSeq, blockIndex_eq_of_mem_Ico hL hi1 hi2]

end BlockDefinitions

/-! ### Helper Bounds for the Subsequence $k_m \approx (m + 3)\ln(m + 3)$ -/

section SubsequenceEstimates

private noncomputable def oddLogSeq (m : ℕ) : ℕ :=
  let n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
  if Odd n then n else n + 1

private lemma oddLogSeq_odd (m : ℕ) : Odd (oddLogSeq m) := by
  dsimp [oddLogSeq]
  split_ifs with h
  · exact h
  · exact Nat.not_odd_iff_even.mp h |>.add_one

private lemma oddLogSeq_bounds (m : ℕ) :
    (m + 3 : ℝ) * Real.log (m + 3) - 1 ≤ (oddLogSeq m : ℝ) ∧
      (oddLogSeq m : ℝ) ≤ (m + 3 : ℝ) * Real.log (m + 3) + 1 := by
  have hx_ge3 : (3 : ℝ) ≤ (m + 3 : ℝ) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m + 3) := by
    have h1 := Real.log_le_log (by norm_num) hx_ge3
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      simpa using Real.log_le_log (Real.exp_pos 1) this
    linarith
  have hx_nonneg : 0 ≤ (m + 3 : ℝ) * Real.log (m + 3) := by positivity
  let n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
  have hn_le : (n : ℝ) ≤ (m + 3 : ℝ) * Real.log (m + 3) := Nat.floor_le hx_nonneg
  have hn_gt : (m + 3 : ℝ) * Real.log (m + 3) - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one ((m + 3 : ℝ) * Real.log (m + 3)); linarith
  dsimp [oddLogSeq]; split_ifs
  · exact ⟨hn_gt.le, by linarith⟩
  · push_cast; exact ⟨by linarith, by linarith⟩

private lemma oddLogSeq_strictMono : StrictMono oddLogSeq := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hb1 := oddLogSeq_bounds m
  have hb2 := oddLogSeq_bounds (m + 1)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hdiff_gt2 : (m + 3 : ℝ) * Real.log (m + 3) + 1 <
      ((m + 1 : ℕ) + 3 : ℝ) * Real.log ((m + 1 : ℕ) + 3 : ℝ) - 1 := by
    push_cast
    have hlog4 : (19 / 15 : ℝ) ≤ Real.log ((m : ℝ) + 1 + 3) := by
      have hle4 : Real.log 4 ≤ Real.log ((m : ℝ) + 1 + 3) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
        norm_num at this; exact this
      have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
        norm_num at this; exact this
      have hlog109 : (1 / 10 : ℝ) ≤ Real.log (10 / 9) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
        norm_num at this; exact this
      have hlog2 : Real.log 2 =
          Real.log (6 / 5) + Real.log (6 / 5) + Real.log (5 / 4) + Real.log (10 / 9) := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
            ← Real.log_mul (by norm_num) (by norm_num),
            ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hstep : (3 / 4 : ℝ) ≤
        ((m : ℝ) + 3) * (Real.log ((m : ℝ) + 1 + 3) - Real.log ((m : ℝ) + 3)) := by
      have hdiv : Real.log ((m : ℝ) + 1 + 3) - Real.log ((m : ℝ) + 3) =
          Real.log (((m : ℝ) + 1 + 3) / ((m : ℝ) + 3)) :=
        (Real.log_div (by linarith) (by linarith)).symm
      rw [hdiv]
      have h1 := Real.one_sub_inv_le_log_of_pos
        (by positivity : (0 : ℝ) < ((m : ℝ) + 1 + 3) / ((m : ℝ) + 3))
      rw [inv_div] at h1
      have hmul : ((m : ℝ) + 3) * (1 - ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3)) ≤
          ((m : ℝ) + 3) * Real.log (((m : ℝ) + 1 + 3) / ((m : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hsimp : ((m : ℝ) + 3) * (1 - ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3)) =
          ((m : ℝ) + 3) / ((m : ℝ) + 4) := by field_simp; ring
      rw [hsimp] at hmul
      have h34 : (3 / 4 : ℝ) ≤ ((m : ℝ) + 3) / ((m : ℝ) + 4) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      linarith
    have hdecomp : ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) -
        ((m : ℝ) + 3) * Real.log ((m : ℝ) + 3) =
        Real.log ((m : ℝ) + 1 + 3) +
          ((m : ℝ) + 3) * (Real.log ((m : ℝ) + 1 + 3) - Real.log ((m : ℝ) + 3)) := by ring
    linarith
  exact_mod_cast (lt_of_le_of_lt hb1.2 (lt_of_lt_of_le hdiff_gt2 hb2.1))

private lemma oddLogSeq_ge_three (m : ℕ) : 3 ≤ oddLogSeq m := by
  have h0 : 3 ≤ oddLogSeq 0 := by
    have hb := oddLogSeq_bounds 0
    have h3 : (1 : ℝ) < Real.log 3 := by
      have : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
      simpa using Real.log_lt_log (Real.exp_pos 1) this
    norm_num at hb
    exact Nat.cast_lt.mp (by linarith : (2 : ℝ) < (oddLogSeq 0 : ℝ))
  exact le_trans h0 (oddLogSeq_strictMono.monotone (Nat.zero_le m))

private lemma oddLogSeq_tendsto : Tendsto oddLogSeq atTop atTop :=
  oddLogSeq_strictMono.tendsto_atTop

private lemma oddLogSeq_gap_eventually :
    ∀ᶠ m in atTop,
      Real.log (oddLogSeq (m + 1)) / 3 ≤ (oddLogSeq (m + 1) : ℝ) - (oddLogSeq m : ℝ) := by
  filter_upwards [eventually_ge_atTop 404] with m hm
  have hm_r : (404 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : (407 : ℝ) ≤ (m + 3 : ℝ) := by linarith
  have hb1 := oddLogSeq_bounds m
  have hb2 := oddLogSeq_bounds (m + 1)
  have hlog_x : (6 : ℝ) ≤ Real.log (m + 3) := by
    have hexp : Real.exp 6 ≤ (m + 3 : ℝ) := by
      have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
      rw [show Real.exp 6 = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
      have : (2.7182818286 : ℝ) ^ 6 ≤ 404 := by norm_num
      exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 6) (by linarith)
    simpa using Real.log_le_log (Real.exp_pos 6) hexp
  have hmono : Real.log (m + 3) ≤ Real.log ((m + 1 : ℕ) + 3 : ℝ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have hlog_step : Real.log (m + 3) ≤
      ((m + 1 : ℕ) + 3 : ℝ) * Real.log ((m + 1 : ℕ) + 3 : ℝ) - (m + 3 : ℝ) * Real.log (m + 3) := by
    push_cast at hmono ⊢; nlinarith
  have hlog_k_le : Real.log (oddLogSeq (m + 1)) ≤ 2 * Real.log (m + 3) := by
    have hk_pos : (0 : ℝ) < oddLogSeq (m + 1) := by have := oddLogSeq_ge_three (m + 1); positivity
    have hk_le_sq : (oddLogSeq (m + 1) : ℝ) ≤ (m + 3 : ℝ) ^ 2 := by
      have hlog_le_m : Real.log ((m + 1 : ℕ) + 3 : ℝ) ≤ (m : ℝ) := by
        push_cast
        have hsplit : Real.log ((m : ℝ) + 1 + 3) =
            Real.log 4 + Real.log (((m : ℝ) + 1 + 3) / 4) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
        have h4 : Real.log 4 ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
        have hq : Real.log (((m : ℝ) + 1 + 3) / 4) ≤ ((m : ℝ) + 1 + 3) / 4 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        linarith
      push_cast at hb2 hlog_le_m ⊢
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlog_pos : 0 ≤ Real.log ((m : ℝ) + 1 + 3) := Real.log_nonneg (by linarith)
      have hmul_le : ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) ≤
          ((m : ℝ) + 4) * (m : ℝ) :=
        mul_le_mul (by linarith) hlog_le_m hlog_pos (by linarith)
      linarith [hb2.2, show ((m : ℝ) + 4) * (m : ℝ) + 1 ≤ ((m : ℝ) + 3) ^ 2 by nlinarith]
    have h1 := Real.log_le_log hk_pos hk_le_sq
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  push_cast at hb1 hb2 hlog_step
  have hb1' := hb1.2
  have hb2' := hb2.1
  linarith

private lemma oddLogSeq_pow_summable {ε : ℝ} (hε : 0 < ε) :
    Summable fun m : ℕ ↦ 2 * ((oddLogSeq (m + 1) : ℝ) ^ (-(1 + ε / 2))) := by
  have hsum_nat : Summable fun m : ℕ ↦ 2 * (((m + 4 : ℕ) : ℝ) ^ (-(1 + ε / 2))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -(1 + ε / 2) < -1)).comp_injective
      fun _ _ h ↦ by omega).mul_left 2
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum_nat
  have hk_ge : ((m + 4 : ℕ) : ℝ) ≤ (oddLogSeq (m + 1) : ℝ) := by
    have hb := oddLogSeq_bounds (m + 1)
    have hx_ge4 : (4 : ℝ) ≤ ((m + 1 : ℕ) + 3 : ℝ) := by
      push_cast; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hlog_ge54 : (5 / 4 : ℝ) ≤ Real.log ((m + 1 : ℕ) + 3 : ℝ) := by
      have h1 := Real.log_le_log (by norm_num) hx_ge4
      have h4 : (5 / 4 : ℝ) ≤ Real.log 4 := by
        have hexp : Real.exp (5 / 4) ≤ 4 := by
          have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
          have he5 : (Real.exp (5 / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
          have hpow4 : (Real.exp (5 / 4)) ^ 4 ≤ (4 : ℝ) ^ 4 := by
            rw [he5]
            exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg 1) he1 5) (by norm_num)
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow4
        simpa using Real.log_le_log (Real.exp_pos _) hexp
      linarith
    push_cast at hb hlog_ge54 ⊢
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul_ge : ((m : ℝ) + 4) * (5 / 4) ≤
        ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) :=
      mul_le_mul (by linarith) hlog_ge54 (by norm_num) (by linarith)
    linarith [hb.1]
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk_ge (by linarith : -(1 + ε / 2) ≤ 0)
  exact mul_le_mul_of_nonneg_left hrpow (by norm_num)

private lemma not_summable_inv_oddLogSeq_shift (m₀ : ℕ) :
    ¬ Summable fun j : ℕ ↦ 1 / (oddLogSeq (m₀ + 1 + j) : ℝ) := by
  suffices h : ¬ Summable fun m : ℕ ↦ 1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) by
    intro hsum
    apply h
    have hshift : Summable fun m : ℕ ↦ 1 / ((m + m₀ + 4 : ℝ) * Real.log (m + m₀ + 4) + 1) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hsum
      · have : 0 ≤ Real.log (m + m₀ + 4) :=
          Real.log_nonneg (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m,
            show (0 : ℝ) ≤ m₀ from Nat.cast_nonneg m₀])
        positivity
      · have hb := (oddLogSeq_bounds (m₀ + 1 + m)).2
        have hpos : (0 : ℝ) < (oddLogSeq (m₀ + 1 + m) : ℝ) := by
          have := oddLogSeq_ge_three (m₀ + 1 + m); positivity
        have hcast4 : (((m₀ + 1 + m : ℕ) + 3 : ℝ)) = (m : ℝ) + (m₀ : ℝ) + 4 := by
          push_cast; ring
        rw [hcast4] at hb
        exact one_div_le_one_div_of_le hpos hb
    have hshift' : Summable fun m : ℕ ↦
        1 / (((m + m₀ : ℕ) + 4 : ℝ) * Real.log ((m + m₀ : ℕ) + 4) + 1) := by
      convert hshift using 2; push_cast; ring
    exact (summable_nat_add_iff m₀).mp hshift'
  intro hsum
  have hnot_harm : ¬ Summable fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) := by
    intro hharm
    have h1 : Summable fun n : ℕ ↦ 1 / ((n + 3 : ℕ) : ℝ) := by
      simpa using hharm.mul_left 8
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp h1)
  apply hnot_harm
  have hblock : ∀ n : ℕ, (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
        1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) := by
    intro n
    have hterm : ∀ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
        1 / (8 * (2 ^ n : ℝ) * ((n + 3 : ℕ) : ℝ)) ≤
          1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_le : (m + 4 : ℝ) ≤ 2 ^ (n + 3) := by
        have h1 : m + 4 ≤ 2 ^ (n + 3) := by
          have hp0 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
          have hp3 : 2 ^ (n + 3) = 8 * 2 ^ n := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
          omega
        exact_mod_cast h1
      have hlog_le : Real.log (m + 4) ≤ ((n + 3 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < m + 4) hm_le
        rw [Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hmul : ((n + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((n + 3 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
        push_cast at h1 hmul ⊢
        linarith
      have hden_pos : (0 : ℝ) < (m + 4 : ℝ) * Real.log (m + 4) + 1 := by
        have : (1 : ℝ) ≤ Real.log (m + 4) := by
          have : (3 : ℝ) ≤ (m : ℝ) + 4 := by
            linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
          have h1 := Real.log_le_log (by norm_num) this
          have h3 : (1 : ℝ) ≤ Real.log 3 := by
            have : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            simpa using Real.log_le_log (Real.exp_pos 1) this
          linarith
        positivity
      have hn3_ge1 : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
        push_cast; linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hm_le6 : (m + 4 : ℝ) ≤ 6 * (2 : ℝ) ^ n := by
        have h1 : m + 4 ≤ 6 * 2 ^ n := by
          have hp0 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
          omega
        exact_mod_cast h1
      have hprod_le : (m + 4 : ℝ) * Real.log (m + 4) ≤
          (6 * (2 : ℝ) ^ n) * ((n + 3 : ℕ) : ℝ) :=
        mul_le_mul hm_le6 hlog_le
          (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]))
          (by positivity)
      have hone_le : (1 : ℝ) ≤ (2 * (2 : ℝ) ^ n) * ((n + 3 : ℕ) : ℝ) := by
        have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n := by linarith
        simpa using mul_le_mul h2 hn3_ge1 zero_le_one (by positivity)
      refine one_div_le_one_div_of_le hden_pos ?_
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico,
      show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
        omega,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_ge
    have hsimp : (2 : ℝ) ^ n * (1 / (8 * (2 : ℝ) ^ n * ((n + 3 : ℕ) : ℝ))) =
        (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) := by field_simp
    linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) hblock ?_
  have hdisj : Pairwise fun a b ↦
      Disjoint (Finset.Ico (2 ^ a) (2 ^ (a + 1))) (Finset.Ico (2 ^ b) (2 ^ (b + 1))) := by
    intro a b hab; rw [Finset.disjoint_left]; intro x hxa hxb; rw [Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hf_nonneg : ∀ m : ℕ, 0 ≤ 1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) := fun m ↦ by
    have : 0 ≤ Real.log (m + 4) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    positivity
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      ∑ m ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ),
        1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) ≤
      ∑' m : ℕ, 1 / ((m + 4 : ℝ) * Real.log (m + 4) + 1) := by
    intro N
    rw [← Finset.sum_biUnion fun a _ b _ hab ↦ hdisj hab]
    exact hsum.sum_le_tsum _ (fun m _ ↦ hf_nonneg m)
  exact summable_of_sum_range_le (fun n ↦ Finset.sum_nonneg fun m _ ↦ hf_nonneg m) hbound

end SubsequenceEstimates

/-! ### Hitting Probability in a Long Constant Block -/

section BlockHitting

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma srwWalk_discrete_ivt {X : ℕ → Ω → ℝ} {m d : ℕ} {ω : Ω}
    (hpm : ∀ j < d, X (m + j) ω = 1 ∨ X (m + j) ω = -1)
    {r : ℕ} (hr : (r : ℝ) ≤ srwWalk X m d ω) :
    ∃ d₀ ≤ d, srwWalk X m d₀ ω = (r : ℝ) := by
  induction d with
  | zero =>
      rw [srwWalk_def] at hr
      simp only [Finset.range_zero, Finset.sum_empty] at hr
      have hr0 : r = 0 := by exact_mod_cast (le_antisymm hr (Nat.cast_nonneg r))
      exact ⟨0, le_rfl, by rw [srwWalk_def]; simp [hr0]⟩
  | succ d ih =>
      have hstep : srwWalk X m (d + 1) ω = srwWalk X m d ω + X (m + d) ω := by
        rw [srwWalk_def, srwWalk_def, Finset.sum_range_succ]
      rcases le_or_gt (r : ℝ) (srwWalk X m d ω) with hle | hgt
      · obtain ⟨d₀, hd₀_le, hd₀_eq⟩ := ih (fun j hj ↦ hpm j (by omega)) hle
        exact ⟨d₀, by omega, hd₀_eq⟩
      · refine ⟨d + 1, le_rfl, ?_⟩
        rcases hpm d (Nat.lt_succ_self d) with h1 | hm1
        · rw [hstep, h1] at hr ⊢
          have hr_int : ∀ k ≤ d, ∃ z : ℤ, srwWalk X m k ω = (z : ℝ) := by
            intro k hk
            induction k with
            | zero => exact ⟨0, by rw [srwWalk_def]; simp⟩
            | succ k ihk =>
                obtain ⟨z, hz⟩ := ihk (by omega)
                have hsk : srwWalk X m (k + 1) ω = srwWalk X m k ω + X (m + k) ω := by
                  rw [srwWalk_def, srwWalk_def, Finset.sum_range_succ]
                rcases hpm k (by omega) with h1' | hm1'
                · exact ⟨z + 1, by rw [hsk, hz, h1']; push_cast; ring⟩
                · exact ⟨z - 1, by rw [hsk, hz, hm1']; push_cast; ring⟩
          obtain ⟨z, hz⟩ := hr_int d le_rfl
          rw [hz] at hgt hr
          have hz_lt : z < (r : ℤ) := by exact_mod_cast hgt
          have hr_le : (r : ℤ) ≤ z + 1 := by exact_mod_cast hr
          have heq : z + 1 = (r : ℤ) := by omega
          rw [hz]; exact_mod_cast heq
        · rw [hstep, hm1] at hr; linarith

private lemma prob_hit_zero_from_bounded_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (C : ℝ) (hC : 0 < C) :
    ∃ (β : ℝ) (N : ℕ), 0 < β ∧ ∀ (m L : ℕ) (z : ℤ),
      N ≤ L → |(z : ℝ)| ≤ C * Real.sqrt L →
        β ≤ P.real {ω | ∃ d ≤ L, (z : ℝ) + srwWalk X m d ω = 0} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ_C : ℝ := ProbabilityTheory.cdf (gaussianReal 0 1) C
  have hΦ_lt1 : Φ_C < 1 := by
    dsimp [Φ_C]; rw [cdf_eq_real]
    have hcompl : (gaussianReal 0 1).real (Set.Iic C) +
        (gaussianReal 0 1).real (Set.Ioi C) = 1 := by
      rw [← measureReal_union (μ := gaussianReal 0 1)
        (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy hx)
        measurableSet_Ioi, Set.Iic_union_Ioi, probReal_univ]
    have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi C) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top _ _⟩
      rw [gaussianReal_apply 0 (by norm_num) (Set.Ioi C),
        lintegral_pos_iff_support (measurable_gaussianPDF 0 1),
        support_gaussianPDF (by norm_num), Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    linarith
  let β : ℝ := (2 - 2 * Φ_C) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hclt := tendsto_prob_max_srw_ge isRademacherSeq_eval (L := fun n ↦ n) tendsto_id
    (y := fun n ↦ C * Real.sqrt n) (tendsto_const_nhds.pos_mul_atTop hC
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) hC (by
      have h_ev : ∀ᶠ n : ℕ in atTop, C * Real.sqrt n / Real.sqrt n = C := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        field_simp
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  have h_ev := (tendsto_order.mp hclt).1 β (by dsimp [β]; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
  refine ⟨β, max N₀ 1, hβ_pos, fun m L z hL hz ↦ ?_⟩
  have hLN₀ : N₀ ≤ L := le_trans (le_max_left _ _) hL
  suffices h_nonpos : ∀ (Y : ℕ → Ω → ℝ), IsRademacherSeq Y P → ∀ z' : ℤ,
      z' ≤ 0 → |(z' : ℝ)| ≤ C * Real.sqrt L →
        β ≤ P.real {ω | ∃ d ≤ L, (z' : ℝ) + srwWalk Y m d ω = 0} by
    rcases le_total z 0 with hz0 | hz0
    · exact h_nonpos X hX z hz0 hz
    · have hres := h_nonpos (fun i ω ↦ -X i ω) hX.neg (-z) (by omega) (by simpa using hz)
      have heq : {ω | ∃ d ≤ L, ((-z : ℤ) : ℝ) + srwWalk (fun i ω ↦ -X i ω) m d ω = 0} =
          {ω | ∃ d ≤ L, (z : ℝ) + srwWalk X m d ω = 0} := by
        ext ω
        simp only [Set.mem_ofPred_eq, srwWalk_def, Finset.sum_neg_distrib, Int.cast_neg]
        constructor <;> rintro ⟨d, hd, h0⟩ <;> exact ⟨d, hd, by linarith⟩
      rwa [heq] at hres
  intro Y hY z' hz'0 hz'
  let r : ℕ := (-z').toNat
  have hr_cast : (r : ℝ) = -(z' : ℝ) := by
    have : (r : ℤ) = -z' := by dsimp [r]; omega
    exact_mod_cast this
  have hr_le : (r : ℝ) ≤ C * Real.sqrt L := by
    rw [abs_of_nonpos (by exact_mod_cast hz'0), ← hr_cast] at hz'; exact hz'
  have hshift : IsRademacherSeq (fun j ω ↦ Y (m + j) ω) P :=
    hY.comp_injective fun _ _ h ↦ by omega
  let E₀ : Set (RademacherSeq ℕ) :=
    {ξ | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋃ d ∈ Finset.Icc 1 L,
        {ξ | C * Real.sqrt L ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ} := by ext ξ; simp [E₀]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.Icc 1 L).countable_toSet fun d _ ↦
      measurableSet_le measurable_const (measurable_aWalk _ (fun j ↦ measurable_pi_apply j) d)
  have hlaw : P.real {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk Y m d ω} =
      (rademacherSeqMeasure ℕ).real E₀ := by
    have hpre : {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk Y m d ω} =
        (fun ω (j : ℕ) ↦ Y (m + j) ω) ⁻¹' E₀ := by
      ext ω; simp [E₀, srwWalk_def, aWalk_def]
    rw [hpre]; exact hshift.hasLaw_rademacherSeq.measureReal_eq hE₀_meas
  have h_ae_pm : ∀ᵐ ω ∂P, ∀ j < L, Y (m + j) ω = 1 ∨ Y (m + j) ω = -1 := by
    have h1 : ∀ᵐ ω ∂P, ∀ j ∈ (Finset.range L : Set ℕ), Y (m + j) ω = 1 ∨ Y (m + j) ω = -1 :=
      (ae_ball_iff (Finset.range L).countable_toSet).mpr fun j _ ↦ hY.ae_eq_one_or_neg_one (m + j)
    filter_upwards [h1] with ω hω j hj; exact hω j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
  have h_ae_sub : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk Y m d ω} →
        ω ∈ {ω | ∃ d ≤ L, (z' : ℝ) + srwWalk Y m d ω = 0} := by
    filter_upwards [h_ae_pm] with ω hpm hmax
    obtain ⟨d, hdIcc, hdy⟩ := hmax
    have hdL : d ≤ L := (Finset.mem_Icc.mp hdIcc).2
    obtain ⟨d₀, hd₀_le, hd₀_eq⟩ := srwWalk_discrete_ivt (fun j hj ↦ hpm j (by omega))
      (le_trans hr_le hdy)
    refine ⟨d₀, le_trans hd₀_le hdL, ?_⟩; linarith [hr_cast]
  calc β ≤ (rademacherSeqMeasure ℕ).real E₀ := (hN₀ L hLN₀).le
    _ = P.real {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk Y m d ω} := hlaw.symm
    _ ≤ P.real {ω | ∃ d ≤ L, (z' : ℝ) + srwWalk Y m d ω = 0} :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae h_ae_sub)

end BlockHitting

/-! ### Theorem 5 (`th:logint`) -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_intWalk_filtration {X : ℕ → Ω → ℝ}
    (a : ℕ → ℤ) (N j : ℕ) (hj : j ≤ N) :
    Measurable[⨆ i ∈ Finset.range N, MeasurableSpace.comap (X i) inferInstance]
      (aWalk (fun i ↦ (a i : ℝ)) X j) := by
  refine Finset.measurable_sum (Finset.range j) fun i hi ↦ ?_
  have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
  have hXi : Measurable[⨆ i ∈ Finset.range N, MeasurableSpace.comap (X i) inferInstance] (X i) :=
    (comap_measurable (X i)).mono
      (le_biSup (fun r ↦ MeasurableSpace.comap (X r) inferInstance) hiN) le_rfl
  exact (measurable_const_mul _).comp hXi

private lemma measurable_sum_Ico_filtration {X : ℕ → Ω → ℝ} (f : ℕ → ℝ) (S : Finset ℕ)
    (a b : ℕ) (hab : Finset.Ico a b ⊆ S) :
    Measurable[⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance]
      (fun ω ↦ ∑ i ∈ Finset.Ico a b, f i * X i ω) := by
  refine Finset.measurable_sum (Finset.Ico a b) fun i hi ↦ ?_
  have hXi : Measurable[⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance] (X i) :=
    (comap_measurable (X i)).mono
      (le_biSup (fun r ↦ MeasurableSpace.comap (X r) inferInstance) (hab hi)) le_rfl
  exact (measurable_const_mul _).comp hXi

private lemma iSup_comap_mono {X : ℕ → Ω → ℝ} {S T : Finset ℕ} (hST : S ⊆ T) :
    (⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance) ≤
      (⨆ i ∈ T, MeasurableSpace.comap (X i) inferInstance) :=
  biSup_mono fun _ hi ↦ hST hi

private lemma indep_finset_iSup {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P)
    {S T : Finset ℕ} (hST : Disjoint S T) :
    Indep (⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance)
      (⨆ i ∈ T, MeasurableSpace.comap (X i) inferInstance) P :=
  ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (hX.1 i).comap_le) hX.2.1.iIndep (Finset.disjoint_coe.mpr hST)

private lemma blockIndex_le_of_lt_blockStart {L : ℕ → ℕ} (hL : ∀ k ≥ 1, 1 ≤ L k)
    {K i : ℕ} (hi : i < blockStart L (K + 1)) :
    blockIndex L i ≤ K := by
  by_contra hgt
  have h1 := (blockIndex_spec hL i).2.1
  have h2 := blockStart_mono L (by omega : K + 1 ≤ blockIndex L i)
  omega

/-- Rewrite `blockStart L (K + 1)` as a sum over `Finset.Icc 1 K`. -/
theorem blockStart_eq_sum_Icc (L : ℕ → ℕ) (K : ℕ) :
    blockStart L (K + 1) = ∑ j ∈ Finset.Icc 1 K, L j := by
  rw [blockStart, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

private lemma cond_step_prob_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {r β : ℝ} (hr : 0 < r) (hβ_pos : 0 < β) (N_hit : ℕ)
    (h_hit_bound : ∀ (m L : ℕ) (z : ℤ),
      N_hit ≤ L → |(z : ℝ)| ≤ (2 * Real.sqrt r⁻¹ + 5) * Real.sqrt L →
        β ≤ P.real {ω | ∃ d ≤ L, (z : ℝ) + srwWalk X m d ω = 0})
    (k₀ : ℕ)
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)))
    (hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k)
    (a : ℕ → ℤ) (K₁ : ℕ) (_hK₁ : 1 ≤ K₁)
    (ha_eq : ∀ i ≥ blockStart L K₁, a i = (blockIndex L i : ℤ))
    (m : ℕ) (hk'0 : k₀ + 1 ≤ oddLogSeq m) (hk'_K1 : K₁ ≤ oddLogSeq m)
    (hgap : Real.log (oddLogSeq (m + 1)) / 3 ≤ (oddLogSeq (m + 1) : ℝ) - (oddLogSeq m : ℝ))
    (hk₁_404 : 404 ≤ oddLogSeq (m + 1)) (hLk₁_Nhit : N_hit + 1 ≤ L (oddLogSeq (m + 1)))
    (G : Set Ω)
    (hG : MeasurableSet[⨆ i ∈ Finset.range (blockStart L (oddLogSeq m + 1)),
      MeasurableSpace.comap (X i) inferInstance] G)
    (hGE : G ⊆ {ω | |aWalk (fun i ↦ (a i : ℝ)) X (blockStart L (oddLogSeq m + 1)) ω| <
      (oddLogSeq (m + 1) : ℝ) * Real.sqrt (L (oddLogSeq (m + 1)))}) :
    (β * localLimitConst) / (10 * (oddLogSeq (m + 1) : ℝ)) * P.real G ≤
      P.real ({ω | ∃ j ∈ Finset.Ico (blockStart L (oddLogSeq (m + 1)))
        (blockStart L (oddLogSeq (m + 1) + 1)), aWalk (fun i ↦ (a i : ℝ)) X j ω = 0} ∩ G) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let aR : ℕ → ℝ := fun i ↦ (a i : ℝ)
  let N_init : ℕ := blockStart L K₁
  let k₁ : ℕ := oddLogSeq (m + 1)
  let k' : ℕ := oddLogSeq m
  have hk₁_odd : Odd k₁ := oddLogSeq_odd (m + 1)
  have hk'_lt_k₁ : k' < k₁ := oddLogSeq_strictMono (Nat.lt_succ_self m)
  have hk₁_pow : k₁ ^ 4 ≤ L k₁ := hL_pow k₁ (le_trans (by omega : k₀ ≤ k') hk'_lt_k₁.le)
  have hk_diff_ge2 : k' + 2 ≤ k₁ := by
    obtain ⟨a', ha'⟩ := oddLogSeq_odd m
    obtain ⟨a₁, ha₁⟩ := hk₁_odd
    omega
  have hLk₁_sub1_pow : (k₁ - 1) ^ 4 ≤ L (k₁ - 1) := hL_pow (k₁ - 1) (by omega)
  have h2k2_le_Lk1 : 2 * k₁ ^ 2 ≤ L (k₁ - 1) := by
    have : 2 * k₁ ^ 2 ≤ (k₁ - 1) ^ 4 := by
      have h1 : 404 ≤ k₁ := hk₁_404
      have h2 : 2 * (k₁ : ℤ) ^ 2 ≤ ((k₁ : ℤ) - 1) ^ 4 := by
        have hk404 : (404 : ℤ) ≤ (k₁ : ℤ) := by exact_mod_cast h1
        have hsq : (400 : ℤ) * (k₁ : ℤ) ≤ ((k₁ : ℤ) - 1) ^ 2 := by
          have : (0 : ℤ) ≤ ((k₁ : ℤ) - 402) * (k₁ : ℤ) + 1 := by
            have : (0 : ℤ) ≤ (k₁ : ℤ) - 402 := by omega
            positivity
          linarith [show ((k₁ : ℤ) - 1) ^ 2 =
            400 * (k₁ : ℤ) + (((k₁ : ℤ) - 402) * (k₁ : ℤ) + 1) by ring]
        have hfourth : (160000 : ℤ) * (k₁ : ℤ) ^ 2 ≤ ((k₁ : ℤ) - 1) ^ 4 := by
          have h1' : ((400 : ℤ) * (k₁ : ℤ)) ^ 2 ≤ (((k₁ : ℤ) - 1) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsq 2
          linarith [show ((400 : ℤ) * (k₁ : ℤ)) ^ 2 = 160000 * (k₁ : ℤ) ^ 2 by ring,
            show (((k₁ : ℤ) - 1) ^ 2) ^ 2 = ((k₁ : ℤ) - 1) ^ 4 by ring]
        have : (0 : ℤ) ≤ (k₁ : ℤ) ^ 2 := sq_nonneg _
        linarith
      have hcast : ((2 * k₁ ^ 2 : ℕ) : ℤ) ≤ (((k₁ - 1) ^ 4 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega)]
        push_cast; exact h2
      exact_mod_cast hcast
    omega
  let b₁ : ℕ := blockStart L (k' + 1)
  let b₃ : ℕ := blockStart L k₁
  let b₂ : ℕ := b₃ - 2 * k₁ ^ 2
  let b₄ : ℕ := blockStart L (k₁ + 1)
  have hb₃_eq : b₃ = blockStart L (k₁ - 1) + L (k₁ - 1) := by
    have : (k₁ - 1) + 1 = k₁ := by omega
    dsimp [b₃]; conv_lhs => rw [← this]
    exact blockStart_succ L (by omega)
  have hb₁_le_b₂ : b₁ ≤ b₂ := by
    have hle : b₁ ≤ blockStart L (k₁ - 1) := blockStart_mono L (by omega)
    dsimp [b₂]; omega
  have hb₂_le_b₃ : b₂ ≤ b₃ := Nat.sub_le _ _
  have hb₄_eq : b₄ = b₃ + L k₁ := blockStart_succ L (by omega)
  have haR_eq_block : ∀ i ≥ b₁, aR i = blockWalkSeq L i := by
    intro i hi; dsimp [aR, blockWalkSeq]
    rw [ha_eq i (le_trans (blockStart_mono L (by omega) : N_init ≤ b₁) hi)]; simp
  let S₁ : Finset ℕ := Finset.range b₁
  let S₂ : Finset ℕ := Finset.Ico b₁ b₂
  let S₃ : Finset ℕ := Finset.Ico b₂ b₃
  let S₄ : Finset ℕ := Finset.Ico b₃ b₄
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  have hS₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro i hi12 hi3
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi12 hi3; omega
  have hS₁₂₃_₄ : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
    rw [Finset.disjoint_left]; intro i hi123 hi4
    simp only [S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi123 hi4
    omega
  let sum₁ : Ω → ℝ := aWalk aR X b₁
  let sum₂ : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, aR i * X i ω
  let sum₃ : Ω → ℝ := fun ω ↦ ∑ i ∈ S₃, X i ω
  let F₂ : Set Ω := {ω | |sum₂ ω| < (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r)}
  have hF₂_meas_S₂ : MeasurableSet[⨆ i ∈ S₂, MeasurableSpace.comap (X i) inferInstance] F₂ :=
    measurableSet_lt
      (measurable_norm.comp (measurable_sum_Ico_filtration _ S₂ b₁ b₂ Finset.Subset.rfl))
      measurable_const
  have hF₂_prob : 1 / 5 ≤ P.real F₂ := by
    have hL_mid_m := hL_mid k₁ k' (by omega) (by omega) hgap
    have hS_mid_pos : (0 : ℝ) < ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L (k₁ - 1) : ℝ) := by exact_mod_cast hL_pos (k₁ - 1) (by omega)
      have hle : (L (k₁ - 1) : ℝ) ≤ ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      linarith
    have hLk₁_pos : (0 : ℝ) < (L k₁ : ℝ) := by have := hL_pos k₁ (by omega); positivity
    have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
    have hvar2_le : ∑ i ∈ S₂, (aR i) ^ 2 ≤
        (k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ) := by
      calc ∑ i ∈ S₂, (aR i) ^ 2
          ≤ ∑ _i ∈ S₂, (k₁ : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_ge : b₁ ≤ i := (Finset.mem_Ico.mp hi).1
            have hi_lt : i < blockStart L ((k₁ - 1) + 1) := by
              have : (k₁ - 1) + 1 = k₁ := by omega
              rw [this]; exact lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hb₂_le_b₃
            rw [haR_eq_block i hi_ge, blockWalkSeq_def]
            have hle1 : (blockIndex L i : ℝ) ≤ ((k₁ - 1 : ℕ) : ℝ) := by
              exact_mod_cast blockIndex_le_of_lt_blockStart hL_pos hi_lt
            have hk_sub_le : ((k₁ - 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast Nat.sub_le k₁ 1
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans hle1 hk_sub_le) 2
        _ = (S₂.card : ℝ) * (k₁ : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((b₃ - b₁ : ℕ) : ℝ) * (k₁ : ℝ) ^ 2 := by
            have hcard : S₂.card ≤ b₃ - b₁ := by simp only [S₂, Nat.card_Ico]; omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
        _ = (k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ) := by
            have hsub : b₃ - b₁ = ∑ j ∈ Finset.Ico (k' + 1) k₁, L j := by
              dsimp [b₃, b₁, blockStart]
              rw [← Finset.sum_Ico_consecutive L (by omega : 1 ≤ k' + 1) (by omega : k' + 1 ≤ k₁)]
              omega
            rw [hsub, Nat.cast_sum]; ring
    have hF₂_le : P.real F₂ᶜ ≤ 4 / 5 := by
      have hF₂_compl : F₂ᶜ = {ω | (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r) ≤ |sum₂ ω|} := by
        ext ω; simp [F₂]
      rw [hF₂_compl]
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ S₂) ↦
          sq_nonneg (aR i)) with hsum0 | hsum_pos
      · have hall0 : ∀ i ∈ S₂, aR i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (aR j)).mp hsum0.symm i hi)
        have hset0 : {ω | (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r) ≤ |sum₂ ω|} = ∅ := by
          ext ω
          have hsig0 : sum₂ ω = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
          simp only [Set.mem_ofPred_eq, hsig0, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
          positivity
        rw [hset0, measureReal_empty]; norm_num
      · have hah : P.real {ω | (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r) ≤ |sum₂ ω|} ≤
            2 * Real.exp (-(((k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r)) ^ 2 /
              (2 * ∑ i ∈ S₂, (aR i) ^ 2))) := by
          simpa [neg_div] using azuma_hoeffding_rademacher hX S₂ aR
            (by positivity : 0 < (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r))
        have hexp_le : -(((k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r)) ^ 2 /
            (2 * ∑ i ∈ S₂, (aR i) ^ 2)) ≤ -1 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hdiv1 : (k₁ : ℝ) ^ 2 * ((L k₁ : ℝ) / r) /
              (2 * ((k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ))) ≤
              (k₁ : ℝ) ^ 2 * ((L k₁ : ℝ) / r) / (2 * ∑ i ∈ S₂, (aR i) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          have hdiv2 : (k₁ : ℝ) ^ 2 * ((L k₁ : ℝ) / r) /
              (2 * ((k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ))) =
              ((L k₁ : ℝ) / ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ)) / (2 * r) := by field_simp
          have hge1 : 1 ≤ ((L k₁ : ℝ) / ∑ j ∈ Finset.Ico (k' + 1) k₁, (L j : ℝ)) / (2 * r) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        have he1 : 2 * Real.exp (-1) ≤ 4 / 5 := by
          have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
            simp [Finset.sum_range_succ, Nat.factorial] at hs
            linarith
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
          linarith
        exact hah.trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)).trans he1)
    have hF₂_meas : MeasurableSet F₂ := (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ hF₂_meas_S₂
    have hunion := measureReal_add_measureReal_compl (μ := P) hF₂_meas
    linarith [probReal_univ (μ := P)]
  have hF₂G_prob : (1 / 5 : ℝ) * P.real G ≤ P.real (F₂ ∩ G) := by
    have hind := (Indep_iff _ _ P).mp (indep_finset_iSup hX hS₁₂) G F₂ hG hF₂_meas_S₂
    have hreal : P.real (F₂ ∩ G) = P.real F₂ * P.real G := by
      rw [Set.inter_comm, Measure.real, hind, ENNReal.toReal_mul, mul_comm]; rfl
    rw [hreal]; exact mul_le_mul_of_nonneg_right hF₂_prob measureReal_nonneg
  let Div_k : Set Ω :=
    {ω | ∃ q : ℤ, sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω = (k₁ : ℝ) * (q : ℝ)}
  have hDiv_prob : (localLimitConst / (2 * (k₁ : ℝ))) * P.real (F₂ ∩ G) ≤
      P.real (Div_k ∩ (F₂ ∩ G)) := by
    let B_max : ℕ := ∑ i ∈ Finset.range b₂, (a i).natAbs
    have h_ae_int12 : ∀ᵐ ω ∂P, ∃ u ∈ Finset.Icc (-(B_max : ℤ)) (B_max : ℤ),
        sum₁ ω + sum₂ ω = (u : ℝ) := by
      have h_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range b₂, X i ω = 1 ∨ X i ω = -1 :=
        (ae_ball_iff (Finset.range b₂).countable_toSet).mpr fun i _ ↦ hX.ae_eq_one_or_neg_one i
      filter_upwards [h_all] with ω hω
      have hsum_split : sum₁ ω + sum₂ ω = ∑ i ∈ Finset.range b₂, aR i * X i ω := by
        dsimp [sum₁, sum₂, aWalk_def, S₂]; rw [Finset.sum_range_add_sum_Ico _ hb₁_le_b₂]
      rw [hsum_split]
      suffices h : ∀ s : Finset ℕ, (∀ i ∈ s, X i ω = 1 ∨ X i ω = -1) →
          ∃ u : ℤ, |u| ≤ (∑ i ∈ s, (a i).natAbs : ℤ) ∧ ∑ i ∈ s, aR i * X i ω = (u : ℝ) by
        obtain ⟨u, hu_le, hu_eq⟩ := h (Finset.range b₂) hω
        refine ⟨u, Finset.mem_Icc.mpr ?_, hu_eq⟩
        have hB_cast : (∑ i ∈ Finset.range b₂, (a i).natAbs : ℤ) = (B_max : ℤ) := by simp [B_max]
        rw [hB_cast] at hu_le; exact abs_le.mp hu_le
      intro s hs; induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert x s' hx ih =>
          obtain ⟨u, hu_le, hu_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
          rw [Finset.sum_insert hx, Finset.sum_insert hx, hu_eq]
          rcases hs x (Finset.mem_insert_self x s') with h1 | hm1
          · refine ⟨u + a x, ?_, by dsimp [aR]; rw [h1]; push_cast; ring⟩
            have habs_x : |a x| = ((a x).natAbs : ℤ) := Int.abs_eq_natAbs (a x)
            push_cast at hu_le ⊢; linarith [abs_add_le u (a x)]
          · refine ⟨u - a x, ?_, by dsimp [aR]; rw [hm1]; push_cast; ring⟩
            have habs_x : |a x| = ((a x).natAbs : ℤ) := Int.abs_eq_natAbs (a x)
            push_cast at hu_le ⊢; linarith [abs_sub u (a x)]
    let U_set : Finset ℤ := Finset.Icc (-(B_max : ℤ)) (B_max : ℤ)
    let G_u : ℤ → Set Ω := fun u ↦ (F₂ ∩ G) ∩ {ω | sum₁ ω + sum₂ ω = (u : ℝ)}
    have hG_u_meas12 : ∀ u,
        MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] (G_u u) := by
      intro u
      have hG12 : MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] G :=
        iSup_comap_mono (X := X) Finset.subset_union_left _ hG
      have hF12 : MeasurableSet[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] F₂ :=
        iSup_comap_mono (X := X) Finset.subset_union_right _ hF₂_meas_S₂
      have hsum1_meas : Measurable[⨆ i ∈ S₁ ∪ S₂, MeasurableSpace.comap (X i) inferInstance] sum₁ :=
        (measurable_intWalk_filtration a b₁ b₁ le_rfl).mono
          (iSup_comap_mono (X := X) (Finset.subset_union_left (s₂ := S₂))) le_rfl
      have hsum2_meas := measurable_sum_Ico_filtration (X := X) aR (S₁ ∪ S₂) b₁ b₂
        Finset.subset_union_right
      exact (hF12.inter hG12).inter
        (measurableSet_eq_fun (hsum1_meas.add hsum2_meas) measurable_const)
    have hG_u_meas : ∀ u, MeasurableSet (G_u u) :=
      fun u ↦ (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ (hG_u_meas12 u)
    have hG_u_disj : (U_set : Set ℤ).PairwiseDisjoint G_u := by
      intro u₁ _ u₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (Int.cast_injective (h1.2.symm.trans h2.2))
    have hFG_sub : ∀ᵐ ω ∂P, ω ∈ F₂ ∩ G → ω ∈ ⋃ u ∈ U_set, G_u u := by
      filter_upwards [h_ae_int12] with ω ⟨u, huU, hu_eq⟩ hFG
      exact Set.mem_biUnion huU ⟨hFG, hu_eq⟩
    have hFG_le_sum : P.real (F₂ ∩ G) ≤ ∑ u ∈ U_set, P.real (G_u u) :=
      (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hFG_sub)).trans_eq
        (measureReal_biUnion_finset hG_u_disj (fun u _ ↦ hG_u_meas u)
          (fun _ _ ↦ measure_ne_top P _))
    have h_each_u : ∀ u ∈ U_set,
        (localLimitConst / (2 * (k₁ : ℝ))) * P.real (G_u u) ≤ P.real (Div_k ∩ G_u u) := by
      intro u _
      let D_u : Set Ω := {ω | ∃ q : ℤ, sum₃ ω - (u : ℝ) = (k₁ : ℝ) * (q : ℝ)}
      have hD_u_meas3 :
          MeasurableSet[⨆ i ∈ S₃, MeasurableSpace.comap (X i) inferInstance] D_u := by
        have heq : D_u = ⋃ q : ℤ, {ω | sum₃ ω - (u : ℝ) = (k₁ : ℝ) * (q : ℝ)} := by
          ext ω; simp [D_u]
        rw [heq]
        have hsum3_s3 : Measurable[⨆ i ∈ S₃, MeasurableSpace.comap (X i) inferInstance] sum₃ := by
          convert measurable_sum_Ico_filtration (fun _ ↦ 1) S₃ b₂ b₃ Finset.Subset.rfl using 1
          ext ω; simp [sum₃, S₃]
        exact MeasurableSet.iUnion fun q ↦
          measurableSet_eq_fun (hsum3_s3.sub measurable_const) measurable_const
      have hind3 := (Indep_iff _ _ P).mp (indep_finset_iSup hX hS₁₂_₃)
        (G_u u) D_u (hG_u_meas12 u) hD_u_meas3
      have hsub_u : D_u ∩ G_u u ⊆ Div_k ∩ G_u u := by
        rintro ω ⟨⟨q, hq⟩, hGu⟩
        refine ⟨⟨u + (k₁ - 1) * q, ?_⟩, hGu⟩
        rw [hGu.2]
        have hq' : sum₃ ω = (u : ℝ) + (k₁ : ℝ) * (q : ℝ) := by linarith
        rw [hq']; push_cast; ring
      have hY3 : IsRademacherSeq (fun j ω ↦ X (b₂ + j) ω) P :=
        hX.comp_injective fun _ _ h ↦ by omega
      have hS₃_card : b₃ - b₂ = 2 * k₁ ^ 2 := by dsimp [b₂]; omega
      have hsum3_eq : ∀ ω, sum₃ ω = aWalk (fun _ ↦ 1) (fun j η ↦ X (b₂ + j) η) (2 * k₁ ^ 2) ω := by
        intro ω; dsimp [sum₃, S₃, aWalk_def]; rw [Finset.sum_Ico_eq_sum_range, hS₃_card]; simp
      have hD_u_prob : localLimitConst / (2 * (k₁ : ℝ)) ≤ P.real D_u := by
        have heqD : D_u = {ω | ∃ q : ℤ,
            aWalk (fun _ ↦ 1) (fun j η ↦ X (b₂ + j) η) (2 * k₁ ^ 2) ω - (u : ℝ) =
              (k₁ : ℝ) * (q : ℝ)} := by ext ω; simp [D_u, hsum3_eq]
        rw [heqD]
        exact prob_srw_sub_modEq_ge hY3 (by omega : 5 ≤ k₁)
          (by nlinarith : k₁ ^ 2 ≤ 2 * k₁ ^ 2) u (Or.inl hk₁_odd)
      calc (localLimitConst / (2 * (k₁ : ℝ))) * P.real (G_u u)
          ≤ P.real D_u * P.real (G_u u) := mul_le_mul_of_nonneg_right hD_u_prob measureReal_nonneg
        _ = P.real (D_u ∩ G_u u) := by
            rw [Set.inter_comm D_u]; simp only [Measure.real, hind3, ENNReal.toReal_mul]
            exact mul_comm _ _
        _ ≤ P.real (Div_k ∩ G_u u) := measureReal_mono hsub_u (measure_ne_top P _)
    have hdisj_div : (U_set : Set ℤ).PairwiseDisjoint fun u ↦ Div_k ∩ G_u u :=
      fun u₁ hu₁ u₂ hu₂ hne ↦
        (hG_u_disj hu₁ hu₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    have hsub_div : (⋃ u ∈ U_set, Div_k ∩ G_u u) ⊆ Div_k ∩ (F₂ ∩ G) := by
      rintro ω hω; simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
      obtain ⟨u, _, hdiv, hFG, _⟩ := hω; exact ⟨hdiv, hFG⟩
    have hDiv_meas : MeasurableSet Div_k := by
      have heq : Div_k = ⋃ q : ℤ,
          {ω | sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω = (k₁ : ℝ) * (q : ℝ)} := by
        ext ω; simp [Div_k]
      rw [heq]
      refine MeasurableSet.iUnion fun q ↦ measurableSet_eq_fun ?_ measurable_const
      exact ((measurable_aWalk _ hX.1 b₁).add
        (Finset.measurable_sum S₂ fun i _ ↦ (measurable_const_mul _).comp (hX.1 i))).add
        ((measurable_const_mul _).comp (Finset.measurable_sum S₃ fun i _ ↦ hX.1 i))
    have hc_nonneg : 0 ≤ localLimitConst / (2 * (k₁ : ℝ)) := by
      have hllc := localLimitConst_pos
      have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
      positivity
    calc (localLimitConst / (2 * (k₁ : ℝ))) * P.real (F₂ ∩ G)
        ≤ (localLimitConst / (2 * (k₁ : ℝ))) * ∑ u ∈ U_set, P.real (G_u u) :=
          mul_le_mul_of_nonneg_left hFG_le_sum hc_nonneg
      _ = ∑ u ∈ U_set, (localLimitConst / (2 * (k₁ : ℝ))) * P.real (G_u u) := Finset.mul_sum _ _ _
      _ ≤ ∑ u ∈ U_set, P.real (Div_k ∩ G_u u) := Finset.sum_le_sum h_each_u
      _ = P.real (⋃ u ∈ U_set, Div_k ∩ G_u u) :=
          (measureReal_biUnion_finset hdisj_div
            (fun u _ ↦ hDiv_meas.inter (hG_u_meas u)) (fun _ _ ↦ measure_ne_top P _)).symm
      _ ≤ P.real (Div_k ∩ (F₂ ∩ G)) := measureReal_mono hsub_div (measure_ne_top P _)
  have hLk₁_ge : N_hit + 1 ≤ L k₁ := hLk₁_Nhit
  have hLk₁_ge2 : 2 ≤ L k₁ := le_trans (by norm_num : 2 ≤ 2 ^ 4)
    (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ k₁) 4) hk₁_pow)
  let L' : ℕ := L k₁ - 1
  have hL'_ge1 : 1 ≤ L' := Nat.le_sub_one_of_lt hLk₁_ge2
  have hL'_ge_Nhit : N_hit ≤ L' := by dsimp [L']; omega
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := by positivity
  let M_bound : ℤ := Nat.ceil ((2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L')
  let Z_set : Finset ℤ := Finset.Icc (-M_bound) M_bound
  let W_z : ℤ → Set Ω := fun z ↦
    Div_k ∩ (F₂ ∩ G) ∩ {ω | sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω = (k₁ : ℝ) * (z : ℝ)}
  have h_ae_abs3 : ∀ᵐ ω ∂P, ∀ i ∈ S₃, |X i ω| = 1 :=
    (ae_ball_iff S₃.countable_toSet).mpr fun i _ ↦ hX.ae_abs_eq_one i
  have hW_sub : ∀ᵐ ω ∂P, ω ∈ Div_k ∩ (F₂ ∩ G) → ω ∈ ⋃ z ∈ Z_set, W_z z := by
    filter_upwards [h_ae_abs3] with ω habs3 ⟨⟨z, hz_eq⟩, hF₂_ω, hG_ω⟩
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ?_) ⟨⟨⟨z, hz_eq⟩, hF₂_ω, hG_ω⟩, hz_eq⟩
    have hE_ω := hGE hG_ω
    simp only [Set.mem_ofPred_eq] at hE_ω
    simp only [F₂, Set.mem_ofPred_eq] at hF₂_ω
    have hsum3_le : |sum₃ ω| ≤ 2 * (k₁ : ℝ) ^ 2 := by
      calc |sum₃ ω| ≤ ∑ i ∈ S₃, |X i ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _i ∈ S₃, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ habs3 i hi
        _ = (S₃.card : ℝ) := by simp
        _ = 2 * (k₁ : ℝ) ^ 2 := by
            have : S₃.card = 2 * k₁ ^ 2 := by simp only [S₃, Nat.card_Ico]; omega
            rw [this]; push_cast; ring
    have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
    have hk₁_ge404 : (404 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_404
    have h2k2_le_sqrt : 2 * (k₁ : ℝ) ^ 2 ≤ 2 * Real.sqrt (L k₁) := by
      have h1 : (k₁ : ℝ) ^ 4 ≤ (L k₁ : ℝ) := by exact_mod_cast hk₁_pow
      have h2 : ((k₁ : ℝ) ^ 2) ^ 2 ≤ (L k₁ : ℝ) := by
        linarith [show ((k₁ : ℝ) ^ 2) ^ 2 = (k₁ : ℝ) ^ 4 by ring]
      linarith [(Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg _)).mpr h2]
    have hsqrt_rel : Real.sqrt (L k₁) ≤ (4 / 3 : ℝ) * Real.sqrt L' := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3), ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hL'_cast : (L' : ℝ) = (L k₁ : ℝ) - 1 := by
        simpa [L'] using Nat.cast_sub (by omega : 1 ≤ L k₁)
      have hLk₁_ge : (16 : ℝ) ≤ (L k₁ : ℝ) := by
        have : 16 ≤ L k₁ := le_trans (by omega : 16 ≤ 404)
          (le_trans hk₁_404 (le_trans (Nat.le_self_pow (by omega) k₁) hk₁_pow))
        exact_mod_cast this
      nlinarith
    have hr_div : Real.sqrt ((L k₁ : ℝ) / r) = Real.sqrt r⁻¹ * Real.sqrt (L k₁) := by
      rw [div_eq_inv_mul, Real.sqrt_mul (inv_nonneg.mpr hr.le)]
    have htotal_le :
        (k₁ : ℝ) * |(z : ℝ)| ≤ (k₁ : ℝ) * ((2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L') := by
      have habs_lhs : |sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω| = (k₁ : ℝ) * |(z : ℝ)| := by
        rw [hz_eq, abs_mul, abs_of_pos hk₁_pos]
      rw [← habs_lhs]
      calc |sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω|
          ≤ |sum₁ ω| + |sum₂ ω| + |((k₁ : ℝ) - 1) * sum₃ ω| :=
            le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _)
        _ ≤ (k₁ : ℝ) * Real.sqrt (L k₁) + (k₁ : ℝ) * Real.sqrt ((L k₁ : ℝ) / r) +
              (k₁ : ℝ) * (2 * (k₁ : ℝ) ^ 2) := by
            have hk1_sub : |(k₁ : ℝ) - 1| ≤ (k₁ : ℝ) := by
              rw [abs_of_pos (by linarith)]; linarith
            rw [abs_mul]
            have h3_le : |(k₁ : ℝ) - 1| * |sum₃ ω| ≤ (k₁ : ℝ) * (2 * (k₁ : ℝ) ^ 2) :=
              mul_le_mul hk1_sub hsum3_le (abs_nonneg _) hk₁_pos.le
            linarith [hE_ω.le, hF₂_ω.le]
        _ ≤ (k₁ : ℝ) * ((Real.sqrt r⁻¹ + 3) * Real.sqrt (L k₁)) := by
            rw [hr_div]
            have h1 : (k₁ : ℝ) * (2 * (k₁ : ℝ) ^ 2) ≤ (k₁ : ℝ) * (2 * Real.sqrt (L k₁)) :=
              mul_le_mul_of_nonneg_left h2k2_le_sqrt hk₁_pos.le
            linarith [show (k₁ : ℝ) * ((Real.sqrt r⁻¹ + 3) * Real.sqrt (L k₁)) =
              (k₁ : ℝ) * Real.sqrt (L k₁) + (k₁ : ℝ) * (Real.sqrt r⁻¹ * Real.sqrt (L k₁)) +
                (k₁ : ℝ) * (2 * Real.sqrt (L k₁)) by ring]
        _ ≤ (k₁ : ℝ) * ((2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L') := by
            have h1 : (Real.sqrt r⁻¹ + 3) * Real.sqrt (L k₁) ≤
                (Real.sqrt r⁻¹ + 3) * ((4 / 3 : ℝ) * Real.sqrt L') :=
              mul_le_mul_of_nonneg_left hsqrt_rel (by positivity)
            have h2 : (Real.sqrt r⁻¹ + 3) * ((4 / 3 : ℝ) * Real.sqrt L') ≤
                (2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L' := by
              have hprod : 0 ≤ Real.sqrt r⁻¹ * Real.sqrt L' := by positivity
              linarith [show (Real.sqrt r⁻¹ + 3) * ((4 / 3 : ℝ) * Real.sqrt L') =
                (4 / 3 : ℝ) * (Real.sqrt r⁻¹ * Real.sqrt L') + 4 * Real.sqrt L' by ring,
                show (2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L' =
                2 * (Real.sqrt r⁻¹ * Real.sqrt L') + 4 * Real.sqrt L' by ring]
            exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hk₁_pos.le
    have hz_abs_le : |(z : ℝ)| ≤ (2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L' :=
      le_of_mul_le_mul_left htotal_le hk₁_pos
    have hz_le_M : |z| ≤ M_bound := by
      exact_mod_cast (hz_abs_le.trans (Nat.le_ceil _) : (|z| : ℝ) ≤ (M_bound : ℝ))
    exact abs_le.mp hz_le_M
  have hW_meas123 : ∀ z,
      MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] (W_z z) := by
    intro z
    have hG123 : MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] G :=
      iSup_comap_mono (X := X) (Finset.subset_union_left.trans Finset.subset_union_left) _ hG
    have hF123 :
        MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] F₂ :=
      iSup_comap_mono (X := X)
        (Finset.subset_union_right.trans Finset.subset_union_left) _ hF₂_meas_S₂
    have hsum1 : Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] sum₁ :=
      (measurable_intWalk_filtration a b₁ b₁ le_rfl).mono
        (iSup_comap_mono (X := X) ((Finset.subset_union_left (s₂ := S₂)).trans
          (Finset.subset_union_left (s₂ := S₃)))) le_rfl
    have hsum2 := measurable_sum_Ico_filtration (X := X) aR (S₁ ∪ S₂ ∪ S₃) b₁ b₂
      (Finset.subset_union_right.trans Finset.subset_union_left)
    have hsum3 :
        Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] sum₃ := by
      convert measurable_sum_Ico_filtration (fun _ ↦ 1) (S₁ ∪ S₂ ∪ S₃) b₂ b₃
        Finset.subset_union_right using 1
      ext ω; simp [sum₃, S₃]
    have hlin123 : Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance]
        (fun ω ↦ sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω) :=
      (hsum1.add hsum2).add ((measurable_const_mul _).comp hsum3)
    have hDiv_meas123 :
        MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₃, MeasurableSpace.comap (X i) inferInstance] Div_k := by
      have heq : Div_k = ⋃ q : ℤ,
          {ω | sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω = (k₁ : ℝ) * (q : ℝ)} := by
        ext ω; simp [Div_k]
      rw [heq]; exact MeasurableSet.iUnion fun q ↦ measurableSet_eq_fun hlin123 measurable_const
    exact (hDiv_meas123.inter (hF123.inter hG123)).inter
      (measurableSet_eq_fun hlin123 measurable_const)
  have hW_meas : ∀ z, MeasurableSet (W_z z) :=
    fun z ↦ (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ (hW_meas123 z)
  have hW_disj : (Z_set : Set ℤ).PairwiseDisjoint W_z := by
    intro z₁ _ z₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    have hk₁_ne : (k₁ : ℝ) ≠ 0 := by positivity
    exact hne (Int.cast_injective (mul_left_cancel₀ hk₁_ne (h1.2.symm.trans h2.2)))
  have hDivFG_le : P.real (Div_k ∩ (F₂ ∩ G)) ≤ ∑ z ∈ Z_set, P.real (W_z z) :=
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hW_sub)).trans_eq
      (measureReal_biUnion_finset hW_disj (fun z _ ↦ hW_meas z)
        (fun _ _ ↦ measure_ne_top P _))
  let Hit_z : ℤ → Set Ω := fun z ↦ {ω | ∃ d ≤ L', (z : ℝ) + srwWalk X b₃ d ω = 0}
  have hHit_meas4 : ∀ z,
      MeasurableSet[⨆ i ∈ S₄, MeasurableSpace.comap (X i) inferInstance] (Hit_z z) := by
    intro z
    have heq : Hit_z z = ⋃ d ∈ Finset.Iic L', {ω | (z : ℝ) + srwWalk X b₃ d ω = 0} := by
      ext ω; simp [Hit_z]
    rw [heq]
    refine MeasurableSet.biUnion (Finset.Iic L').countable_toSet fun d hd ↦ ?_
    have hd_le : d ≤ L' := Finset.mem_Iic.mp hd
    have hsrw_meas :
        Measurable[⨆ i ∈ S₄, MeasurableSpace.comap (X i) inferInstance] (srwWalk X b₃ d) := by
      refine Finset.measurable_sum (Finset.range d) fun l hl ↦ ?_
      have hlS₄ : b₃ + l ∈ S₄ := by
        simp only [S₄, Finset.mem_Ico, hb₄_eq] at hl ⊢; rw [Finset.mem_range] at hl; omega
      exact (comap_measurable (X (b₃ + l))).mono
        (le_biSup (fun r ↦ MeasurableSpace.comap (X r) inferInstance) hlS₄) le_rfl
    exact measurableSet_eq_fun (measurable_const.add hsrw_meas) measurable_const
  have hHit_meas : ∀ z, MeasurableSet (Hit_z z) :=
    fun z ↦ (iSup₂_le fun i _ ↦ (hX.1 i).comap_le) _ (hHit_meas4 z)
  have h_each_z : ∀ z ∈ Z_set, β * P.real (W_z z) ≤ P.real (W_z z ∩ Hit_z z) := by
    intro z hz
    have hz_abs : |(z : ℝ)| ≤ (2 * Real.sqrt r⁻¹ + 5) * Real.sqrt L' := by
      have hz_le : |(z : ℝ)| ≤ (M_bound : ℝ) := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hz)
      have hceil_lt : (M_bound : ℝ) ≤ (2 * Real.sqrt r⁻¹ + 4) * Real.sqrt L' + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hL'_sqrt_ge1 : (1 : ℝ) ≤ Real.sqrt L' :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hL'_ge1)
      linarith
    have hhit_ge := h_hit_bound b₃ L' z hL'_ge_Nhit hz_abs
    have hind4 := (Indep_iff _ _ P).mp (indep_finset_iSup hX hS₁₂₃_₄)
      (W_z z) (Hit_z z) (hW_meas123 z) (hHit_meas4 z)
    have hreal : P.real (W_z z ∩ Hit_z z) = P.real (W_z z) * P.real (Hit_z z) := by
      rw [Measure.real, hind4, ENNReal.toReal_mul]; rfl
    rw [hreal, mul_comm]; exact mul_le_mul_of_nonneg_left hhit_ge measureReal_nonneg
  have hsub_A : (⋃ z ∈ Z_set, W_z z ∩ Hit_z z) ⊆
      {ω | ∃ j ∈ Finset.Ico b₃ b₄, aWalk aR X j ω = 0} ∩ G := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
    obtain ⟨z, _, ⟨⟨_, _, hG_ω⟩, hz_eq⟩, d, hdL', hhit_d⟩ := hω
    refine ⟨⟨b₃ + d, Finset.mem_Ico.mpr ⟨le_self_add, by dsimp [L'] at hdL'; omega⟩, ?_⟩, hG_ω⟩
    have hwalk_split : aWalk aR X (b₃ + d) ω =
        sum₁ ω + sum₂ ω + ((k₁ : ℝ) - 1) * sum₃ ω + (k₁ : ℝ) * srwWalk X b₃ d ω := by
      dsimp [sum₁, sum₂, sum₃, srwWalk_def, aWalk_def, S₂, S₃]
      rw [Finset.sum_range_add_sum_Ico _ hb₁_le_b₂,
        ← Finset.sum_range_add_sum_Ico _ (le_trans hb₂_le_b₃ le_self_add),
        ← Finset.sum_Ico_consecutive _ hb₂_le_b₃ le_self_add]
      have hS₃_term : ∑ i ∈ Finset.Ico b₂ b₃, aR i * X i ω =
          ((k₁ : ℝ) - 1) * ∑ i ∈ Finset.Ico b₂ b₃, X i ω := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi; rw [haR_eq_block i (le_trans hb₁_le_b₂ hi.1)]
        have hb_eq := blockWalkSeq_eq_of_mem_Ico hL_pos
          (by omega : blockStart L (k₁ - 1) ≤ i)
          (by
            have hsub1 : (k₁ - 1) + 1 = k₁ := by omega
            rw [hsub1]; exact hi.2)
        rw [hb_eq, Nat.cast_sub (by omega), Nat.cast_one]
      have hS₄_term : ∑ i ∈ Finset.Ico b₃ (b₃ + d), aR i * X i ω =
          (k₁ : ℝ) * ∑ l ∈ Finset.range d, X (b₃ + l) ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - b₃)
          (fun i hi ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
          (fun l hl ↦ ⟨b₃ + l, by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega,
            by omega⟩)
          (fun i hi ↦ ?_)
        simp only [Finset.mem_Ico] at hi
        rw [haR_eq_block i (le_trans hb₁_le_b₂ (le_trans hb₂_le_b₃ hi.1)),
          blockWalkSeq_eq_of_mem_Ico hL_pos hi.1 (by dsimp [L'] at hdL'; omega)]
        congr 2; omega
      rw [hS₃_term, hS₄_term]; ring
    rw [hwalk_split, hz_eq, ← mul_add, hhit_d, mul_zero]
  have hdisj_WH : (Z_set : Set ℤ).PairwiseDisjoint fun z ↦ W_z z ∩ Hit_z z :=
    fun z₁ hz₁ z₂ hz₂ hne ↦
      (hW_disj hz₁ hz₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  calc (β * localLimitConst) / (10 * (k₁ : ℝ)) * P.real G
      = β * ((localLimitConst / (2 * (k₁ : ℝ))) * ((1 / 5 : ℝ) * P.real G)) := by ring
    _ ≤ β * ((localLimitConst / (2 * (k₁ : ℝ))) * P.real (F₂ ∩ G)) := by
        have := localLimitConst_pos
        have : (0 : ℝ) < (k₁ : ℝ) := by positivity
        gcongr
    _ ≤ β * P.real (Div_k ∩ (F₂ ∩ G)) := by gcongr
    _ ≤ β * ∑ z ∈ Z_set, P.real (W_z z) := by gcongr
    _ = ∑ z ∈ Z_set, β * P.real (W_z z) := Finset.mul_sum _ _ _
    _ ≤ ∑ z ∈ Z_set, P.real (W_z z ∩ Hit_z z) := Finset.sum_le_sum h_each_z
    _ = P.real (⋃ z ∈ Z_set, W_z z ∩ Hit_z z) :=
        (measureReal_biUnion_finset hdisj_WH
          (fun z _ ↦ (hW_meas z).inter (hHit_meas z)) (fun _ _ ↦ measure_ne_top P _)).symm
    _ ≤ P.real ({ω | ∃ j ∈ Finset.Ico b₃ b₄, aWalk aR X j ω = 0} ∩ G) :=
        measureReal_mono hsub_A (measure_ne_top P _)

/-- Generalized recurrence theorem for integer-valued walks `a : ℕ → ℤ` that coincide with
`blockIndex L` from some block `K₁` onward, under the logarithmic-gap block-length growth
condition `Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ)`. -/
theorem ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k₀ : ℕ)
    (hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)))
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)))
    (hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k)
    (a : ℕ → ℤ) (K₁ : ℕ) (hK₁ : 1 ≤ K₁)
    (ha_eq : ∀ i ≥ blockStart L K₁, a i = (blockIndex L i : ℤ)) :
    ∀ᵐ ω ∂P, IsRecurrentAt (fun i ↦ (a i : ℝ)) X ω := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let aR : ℕ → ℝ := fun i ↦ (a i : ℝ)
  let N_init : ℕ := blockStart L K₁
  let A_init : ℕ := 1 + ∑ i ∈ Finset.range N_init, (a i).natAbs
  let k : ℕ → ℕ := oddLogSeq
  obtain ⟨β, N_hit, hβ_pos, h_hit_bound⟩ :=
    prob_hit_zero_from_bounded_ge hX (2 * Real.sqrt r⁻¹ + 5) (by positivity)
  have h_ev_m₀ : ∀ᶠ m in atTop,
      max (k₀ + 1) (max K₁ A_init) ≤ k m ∧
      Real.log (k (m + 1)) / 3 ≤ (k (m + 1) : ℝ) - (k m : ℝ) ∧
      404 ≤ k (m + 1) ∧
      N_hit + 1 ≤ L (k (m + 1)) := by
    have h404 : ∀ᶠ m in atTop, 404 ≤ k (m + 1) :=
      (tendsto_add_atTop_nat 1).eventually (tendsto_atTop.mp oddLogSeq_tendsto 404)
    have hN : ∀ᶠ m in atTop, max k₀ (N_hit + 1) ≤ k (m + 1) :=
      (tendsto_add_atTop_nat 1).eventually
        (tendsto_atTop.mp oddLogSeq_tendsto (max k₀ (N_hit + 1)))
    refine ((tendsto_atTop.mp oddLogSeq_tendsto (max (k₀ + 1) (max K₁ A_init))).and
      (oddLogSeq_gap_eventually.and (h404.and ?_)))
    filter_upwards [hN] with m hm
    have hk_ge_k0 : k₀ ≤ k (m + 1) := le_trans (le_max_left _ _) hm
    have hk_ge_N : N_hit + 1 ≤ k (m + 1) := le_trans (le_max_right _ _) hm
    have hk_ge1 : 1 ≤ k (m + 1) := le_trans (by omega : 1 ≤ 3) (oddLogSeq_ge_three (m + 1))
    calc N_hit + 1 ≤ k (m + 1) := hk_ge_N
      _ ≤ (k (m + 1)) ^ 4 := Nat.le_self_pow (by omega) _
      _ ≤ L (k (m + 1)) := hL_pow _ hk_ge_k0
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp h_ev_m₀
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun m ↦
        ⨆ i ∈ Finset.range (blockStart L (k m + 1)), MeasurableSpace.comap (X i) inferInstance
      mono' := fun m₁ m₂ hm ↦ by
        have hk_le : k m₁ + 1 ≤ k m₂ + 1 :=
          Nat.add_le_add_right (oddLogSeq_strictMono.monotone hm) 1
        exact biSup_mono fun i hi ↦ Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) (blockStart_mono L hk_le))
      le' := fun m ↦ iSup₂_le fun i _ ↦ (hX.1 i).comap_le }
  let A : ℕ → Set Ω := fun m ↦
    {ω | ∃ j ∈ Finset.Ico (blockStart L (k m)) (blockStart L (k m + 1)), aWalk aR X j ω = 0}
  let E : ℕ → Set Ω := fun m ↦
    {ω | |aWalk aR X (blockStart L (k m + 1)) ω| < (k (m + 1) : ℝ) * Real.sqrt (L (k (m + 1)))}
  have hA_meas : ∀ m, MeasurableSet[ℱ m] (A m) := by
    intro m
    have heq : A m = ⋃ j ∈ Finset.Ico (blockStart L (k m)) (blockStart L (k m + 1)),
        {ω | aWalk aR X j ω = 0} := by ext ω; simp [A]
    rw [heq]
    refine MeasurableSet.biUnion
      (Finset.Ico (blockStart L (k m)) (blockStart L (k m + 1))).countable_toSet fun j hj ↦ ?_
    exact measurableSet_eq_fun
      (measurable_intWalk_filtration a _ j (Finset.mem_Ico.mp hj).2.le) measurable_const
  have hE_meas : ∀ m, MeasurableSet[ℱ m] (E m) := fun m ↦
    measurableSet_lt (measurable_norm.comp (measurable_intWalk_filtration a _ _ le_rfl))
      measurable_const
  let α : ℕ → ℝ := fun m ↦ if m ≤ m₀ then 0 else (β * localLimitConst) / (10 * (k m : ℝ))
  let ε_seq : ℕ → ℝ := fun m ↦ if m < m₀ then 1 else 2 * ((k (m + 1) : ℝ) ^ (-(1 + ε / 2)))
  have hα_nonneg : ∀ m, 0 ≤ α m := by
    intro m; by_cases hm : m ≤ m₀
    · simp only [α, hm, ↓reduceIte]; exact le_rfl
    · simp only [α, hm, ↓reduceIte]
      have := oddLogSeq_ge_three m; have := localLimitConst_pos; positivity
  have hε_nonneg : ∀ m, 0 ≤ ε_seq m := by
    intro m; by_cases hm : m < m₀
    · simp only [ε_seq, hm, ↓reduceIte]; norm_num
    · simp only [ε_seq, hm, ↓reduceIte]; positivity
  have hα_div : ¬ Summable α := by
    intro hsum
    have hshift : Summable fun j : ℕ ↦ α (m₀ + 1 + j) :=
      ((summable_nat_add_iff (m₀ + 1)).mpr hsum).congr fun j ↦ by congr 1; omega
    have heq_fn : (fun j : ℕ ↦ α (m₀ + 1 + j)) =
        fun j : ℕ ↦ (β * localLimitConst / 10) * (1 / (k (m₀ + 1 + j) : ℝ)) := by
      ext j; simp only [α, show ¬ (m₀ + 1 + j ≤ m₀) by omega, ↓reduceIte]; ring
    rw [heq_fn] at hshift
    have hmul := hshift.mul_left (10 / (β * localLimitConst))
    have hne : β * localLimitConst ≠ 0 := ne_of_gt (mul_pos hβ_pos localLimitConst_pos)
    have hinv : Summable fun j : ℕ ↦ 1 / (k (m₀ + 1 + j) : ℝ) := by
      refine hmul.congr fun j ↦ ?_; field_simp [hne, localLimitConst_pos.ne']
    exact not_summable_inv_oddLogSeq_shift m₀ hinv
  have hε_sum : Summable ε_seq := by
    rw [← summable_nat_add_iff m₀]
    have htail : (fun n : ℕ ↦ ε_seq (n + m₀)) =
        fun n : ℕ ↦ 2 * ((k (n + m₀ + 1) : ℝ) ^ (-(1 + ε / 2))) := by
      ext n; simp only [ε_seq, show ¬ (n + m₀ < m₀) by omega, ↓reduceIte]
    rw [htail]; exact (summable_nat_add_iff m₀).mpr (oddLogSeq_pow_summable hε)
  have hE_prob : ∀ m, P.real (E m)ᶜ ≤ ε_seq m := by
    intro m; by_cases hm : m < m₀
    · simp only [ε_seq, hm, ↓reduceIte]; exact measureReal_le_one
    · simp only [ε_seq, hm, ↓reduceIte]
      obtain ⟨hk'_max, hgap, hk₁_404, _⟩ := hm₀ m (not_lt.mp hm)
      have hk'0 : k₀ + 1 ≤ k m := le_trans (le_max_left _ _) hk'_max
      have hk'_K1 : K₁ ≤ k m := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hk'_max
      have hk'_Ainit : A_init ≤ k m :=
        le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hk'_max
      let k₁ : ℕ := k (m + 1)
      let k' : ℕ := k m
      have hk'_le_k₁ : k' ≤ k₁ := oddLogSeq_strictMono.monotone (Nat.le_succ m)
      have hk'_ge1 : 1 ≤ k' := le_trans (by omega : 1 ≤ 3) (oddLogSeq_ge_three m)
      have hL_past_m := hL_past k₁ k' (by omega) hk'_le_k₁ hgap
      have hS_past_pos : (0 : ℝ) < ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (L 1 : ℝ) := by exact_mod_cast hL_pos 1 le_rfl
        have hle : (L 1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) :=
          Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, hk'_ge1⟩)
        linarith
      have hLk₁_pos : (0 : ℝ) < (L k₁ : ℝ) := by have := hL_pos k₁ (by omega); positivity
      have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by positivity
      have haR_le_k₁ : ∀ i < blockStart L (k' + 1), |aR i| ≤ (k₁ : ℝ) := by
        intro i hi; by_cases hiN : i < N_init
        · have habs_le : (a i).natAbs ≤ A_init := by
            have h1 : (a i).natAbs ≤ ∑ j ∈ Finset.range N_init, (a j).natAbs :=
              Finset.single_le_sum (f := fun j ↦ (a j).natAbs) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_range.mpr hiN)
            dsimp [A_init]; omega
          have habs_r : |aR i| = ((a i).natAbs : ℝ) := by
            dsimp [aR]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [habs_r]; exact_mod_cast le_trans habs_le (le_trans hk'_Ainit hk'_le_k₁)
        · have hai := ha_eq i (Nat.not_lt.mp hiN)
          have hidx := blockIndex_le_of_lt_blockStart hL_pos hi
          have hpos : (0 : ℝ) ≤ aR i := by dsimp [aR]; rw [hai]; exact_mod_cast Nat.zero_le _
          rw [abs_of_nonneg hpos]; dsimp [aR]; rw [hai]; exact_mod_cast le_trans hidx hk'_le_k₁
      have hvar_le : ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2 ≤
          (k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) := by
        calc ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2
            ≤ ∑ _i ∈ Finset.range (blockStart L (k' + 1)), (k₁ : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hsq : |aR i| ^ 2 ≤ (k₁ : ℝ) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (haR_le_k₁ i (Finset.mem_range.mp hi)) 2
              rwa [sq_abs] at hsq
          _ = ((blockStart L (k' + 1) : ℕ) : ℝ) * (k₁ : ℝ) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 k', (L j : ℝ) := by
              rw [blockStart_eq_sum_Icc, Nat.cast_sum]; ring
      have hcompl : (E m)ᶜ =
          {ω | (k₁ : ℝ) * Real.sqrt (L k₁) ≤ |aWalk aR X (blockStart L (k' + 1)) ω|} := by
        ext ω; simp [E, k₁, k']
      rw [hcompl]
      have hA_pos : 0 < (k₁ : ℝ) * Real.sqrt (L k₁) := by positivity
      have hah : P.real {ω | (k₁ : ℝ) * Real.sqrt (L k₁) ≤
            |aWalk aR X (blockStart L (k' + 1)) ω|} ≤
          2 * Real.exp (-(((k₁ : ℝ) * Real.sqrt (L k₁)) ^ 2 /
            (2 * ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2))) := by
        simpa [neg_div] using azuma_hoeffding_aWalk hX aR (blockStart L (k' + 1)) hA_pos
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (aR i)
      rcases eq_or_lt_of_le hsum_nonneg with hsum0 | hden_pos
      · have hall0 : ∀ i ∈ Finset.range (blockStart L (k' + 1)), aR i = 0 := fun i hi ↦
          sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (aR j)).mp hsum0.symm i hi)
        have hset0 : {ω | (k₁ : ℝ) * Real.sqrt (L k₁) ≤
            |aWalk aR X (blockStart L (k' + 1)) ω|} = ∅ := by
          ext ω
          have h0 : aWalk aR X (blockStart L (k' + 1)) ω = 0 := by
            rw [aWalk_def]; exact Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
          simp only [Set.mem_ofPred_eq, h0, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
          positivity
        rw [hset0, measureReal_empty]; positivity
      · have hden2_pos : 0 < 2 * ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2 := by
          linarith
        have hexp_bound : -(((k₁ : ℝ) * Real.sqrt (L k₁)) ^ 2 /
            (2 * ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2)) ≤
            -(1 + ε / 2) * Real.log k₁ := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hdiv1 : (k₁ : ℝ) ^ 2 * (L k₁ : ℝ) /
              (2 * ((k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 k', (L j : ℝ))) ≤
              (k₁ : ℝ) ^ 2 * (L k₁ : ℝ) /
                (2 * ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden2_pos (by linarith)
          have hdiv2 : (k₁ : ℝ) ^ 2 * (L k₁ : ℝ) /
              (2 * ((k₁ : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 k', (L j : ℝ))) =
              ((L k₁ : ℝ) / ∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) / 2 := by field_simp
          linarith
        calc P.real {ω | (k₁ : ℝ) * Real.sqrt (L k₁) ≤
              |aWalk aR X (blockStart L (k' + 1)) ω|}
            ≤ 2 * Real.exp (-(((k₁ : ℝ) * Real.sqrt (L k₁)) ^ 2 /
                (2 * ∑ i ∈ Finset.range (blockStart L (k' + 1)), (aR i) ^ 2))) := hah
          _ ≤ 2 * Real.exp (-(1 + ε / 2) * Real.log k₁) := by gcongr
          _ = 2 * ((k₁ : ℝ) ^ (-(1 + ε / 2))) := by
              rw [Real.rpow_def_of_pos hk₁_pos, mul_comm (Real.log k₁)]
  have hcond : ∀ m, ∀ G : Set Ω, MeasurableSet[ℱ m] G → G ⊆ E m →
      α (m + 1) * P.real G ≤ P.real (A (m + 1) ∩ G) := by
    intro m G hG hGE; by_cases hm : m + 1 ≤ m₀
    · simp only [α, hm, ↓reduceIte, zero_mul]; exact measureReal_nonneg
    · simp only [α, hm, ↓reduceIte]
      obtain ⟨hk'_max, hgap, hk₁_404, hLk₁_Nhit⟩ := hm₀ m (by omega)
      exact cond_step_prob_ge hX hL_pos hr hβ_pos N_hit h_hit_bound k₀ hL_mid hL_pow
        a K₁ hK₁ ha_eq m (le_trans (le_max_left _ _) hk'_max)
        (le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hk'_max)
        hgap hk₁_404 hLk₁_Nhit G hG hGE
  have hlimsup := prob_limsup_eq_one_of_cond_ge_of_summable hA_meas hE_meas
    hα_nonneg hε_nonneg hα_div hε_sum hE_prob hcond
  have hcompl : P {ω | ω ∉ Filter.limsup A atTop} = 0 := by
    have hlim_meas : MeasurableSet (Filter.limsup A atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun N ↦
        MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ℱ.le n _ (hA_meas n)
    have hm := measure_add_measure_compl (μ := P) hlim_meas
    rw [hlimsup, measure_univ] at hm
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hm.trans (add_zero 1).symm)
  have h_ae_lim : ∀ᵐ ω ∂P, ω ∈ Filter.limsup A atTop := by rw [ae_iff]; exact hcompl
  filter_upwards [h_ae_lim] with ω hω
  rw [isRecurrentAt_def, Filter.frequently_atTop]
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, A, Set.mem_ofPred_eq, Finset.mem_Ico] at hω
  intro N
  obtain ⟨m, hmN, j, ⟨hj1, _⟩, hj0⟩ := hω N
  refine ⟨j, ?_, hj0⟩
  have hm_le_km_sub1 : m ≤ k m - 1 := by
    have hb := (oddLogSeq_bounds m).1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hx_ge3 : (3 : ℝ) ≤ (m + 3 : ℝ) := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (m + 3) := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        simpa using Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
      linarith [Real.log_le_log (by norm_num) hx_ge3]
    have h2 : m + 1 ≤ k m :=
      Nat.cast_le.mp (by push_cast; nlinarith : ((m + 1 : ℕ) : ℝ) ≤ (k m : ℝ))
    omega
  exact le_trans hmN (le_trans hm_le_km_sub1 (le_trans (blockStart_ge_sub_one hL_pos (k m)) hj1))

/-- Logarithmic-gap variant of Theorem 5 (`th:logint`) assuming the block-length ratio bounds on
`(k : ℝ) - k' ≥ Real.log k / 3`. -/
theorem ae_isRecurrentAt_blockWalk_of_log_div_three {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k₀ : ℕ)
    (hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)))
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)))
    (hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k) :
    ∀ᵐ ω ∂P, IsRecurrentAt (blockWalkSeq L) X ω :=
  ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three hX hL_pos hε hr k₀ hL_past hL_mid
    hL_pow (fun i ↦ (blockIndex L i : ℤ)) 1 le_rfl (fun _ _ ↦ rfl)

/-- Generalized recurrence theorem for integer-valued walks `a : ℕ → ℤ` that coincide with
`blockIndex L` from some block `K₁` onward, under the exact block-length growth hypotheses of
Theorem 5 (`th:logint`, `(k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ)`). -/
theorem ae_isRecurrentAt_int_eventually_blockWalk {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k₀ : ℕ)
    (hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)))
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)))
    (hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k)
    (a : ℕ → ℤ) (K₁ : ℕ) (hK₁ : 1 ≤ K₁)
    (ha_eq : ∀ i ≥ blockStart L K₁, a i = (blockIndex L i : ℤ)) :
    ∀ᵐ ω ∂P, IsRecurrentAt (fun i ↦ (a i : ℝ)) X ω := by
  obtain ⟨k₁, hk₀₁, hL_past', hL_mid'⟩ :=
    exists_log_div_three_bounds_of_div_log_sub_two hL_pos hε hr k₀ hL_past hL_mid
  exact ae_isRecurrentAt_int_eventually_blockWalk_of_log_div_three hX hL_pos hε (half_pos hr) k₁
    hL_past' hL_mid' (fun k hk ↦ hL_pow k (le_trans hk₀₁ hk)) a K₁ hK₁ ha_eq

/-- **Theorem 5 (`th:logint`)** (Section 3): for a block-constant weight sequence
`a = blockWalkSeq L` with block lengths `L k ≥ 1`, if there exist `ε > 0`, `r > 0`, and `k₀` such
that whenever `k₀ ≤ k' ≤ k` and `(k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ)` one has
- `(L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)) ≥ (2 + ε) * Real.log k`,
- `(L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)) ≥ 2 * r`, and
- `k ^ 4 ≤ L k`,
then the $\mathbf{a}$-walk is almost surely recurrent (`IsRecurrentAt (blockWalkSeq L) X ω`). -/
theorem ae_isRecurrentAt_blockWalk {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k₀ : ℕ)
    (hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)))
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)))
    (hL_pow : ∀ k : ℕ, k₀ ≤ k → k ^ 4 ≤ L k) :
    ∀ᵐ ω ∂P, IsRecurrentAt (blockWalkSeq L) X ω :=
  ae_isRecurrentAt_int_eventually_blockWalk hX hL_pos hε hr k₀ hL_past hL_mid hL_pow
    (fun i ↦ (blockIndex L i : ℤ)) 1 le_rfl (fun _ _ ↦ rfl)

end MainTheorems

end Papers.arxiv_2205_14996
