module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity

import Mathlib.Data.Nat.Log

/-!
# Dyadic Block Partition and Buffered Task Sets of Positive Lower Density

This module constructs the dyadic-block partition of $\mathbb{N}$ with prescribed buffer lengths
$t : \mathbb{N} \to \mathbb{N}$ and activation thresholds $M_0 : \mathbb{N} \to \mathbb{N}$,
supporting the construction of frequently universal harmonic functions with positive lower
asymptotic density on every approximation task:

1. **Dyadic sub-blocks**: For $k < m$, the $m$-th dyadic shell $[2^m, 2^{m+1})$ is subdivided into
   half-open sub-blocks `dyadicBlock m k := [2^{m+1} - 2^{m-k}, 2^{m+1} - 2^{m-k-1})` of length
   $2^{m-k-1}$. These blocks are pairwise disjoint across all pairs $(m, k)$ with $k < m$.
2. **Buffered active task sets**: Given buffer lengths $t(k)$ and thresholds $M_0(k)$, a block
   $(m, k)$ is active (`IsActiveDyadicBlock t M₀ m k`) when $\max(k + 1, M_0(k)) \le m$ and
   $t(k) < 2^{m-k-1}$. Removing the initial buffer of length $t(k)$ from each active block yields
   pairwise disjoint task sets `dyadicTaskSet t M₀ k` whose buffers do not intersect any task set,
   whose shifted indices $n - 1$ stay inside the task set above the buffer, and whose lower
   asymptotic density satisfies
   $\underline{d}(\mathrm{dyadicTaskSet}(t, M_0, k)) \ge 2^{-(k+4)} > 0$.

## Main declarations

- Dyadic sub-blocks: `dyadicBlockStart`, `dyadicBlockEnd`, `dyadicBlock`, `dyadicBlockStart_def`,
  `dyadicBlockEnd_def`, `dyadicBlock_def`, `mem_dyadicBlock_iff`, `two_pow_le_dyadicBlockStart`,
  `dyadicBlockEnd_eq_add`, `dyadicBlockEnd_lt_two_pow`, `dyadicBlockStart_lt_dyadicBlockEnd`,
  `dyadicBlock_disjoint`, `eq_of_mem_dyadicBlock`, `existsUnique_dyadicBlock`.
- Buffered active task sets: `IsActiveDyadicBlock`, `dyadicTaskSet`, `isActiveDyadicBlock_def`,
  `dyadicTaskSet_def`, `mem_dyadicTaskSet_iff`, `mem_dyadicBlock_of_isActiveDyadicBlock`,
  `dyadicTaskSet_subset_dyadicBlock`, `dyadicTaskSet_pairwiseDisjoint`,
  `notMem_dyadicTaskSet_of_mem_buffer`, `sub_one_mem_dyadicTaskSet_of_gt`,
  `pow_le_lowerAsymptoticDensity_dyadicTaskSet`, `lowerAsymptoticDensity_dyadicTaskSet_pos`.

## Source correspondence

Corresponds to Section 3 (, dyadic-block partition underlying the
frequently universal harmonic function construction) of C. A. Konidas, "Double algebraic
genericity of universal harmonic functions on trees", `arXiv:2201.00268`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function ProbabilityTheory Set

namespace Papers.arxiv_2201_00268

/-! ### 1. Dyadic Sub-Blocks of `[2^m, 2^(m+1))` -/

section DyadicSubBlocks

/-- Left endpoint $2^{m+1} - 2^{m-k}$ of the $(m, k)$-th dyadic sub-block. -/
def dyadicBlockStart (m k : ℕ) : ℕ := 2 ^ (m + 1) - 2 ^ (m - k)

/-- Right endpoint $2^{m+1} - 2^{m-k-1}$ of the $(m, k)$-th dyadic sub-block. -/
def dyadicBlockEnd (m k : ℕ) : ℕ := 2 ^ (m + 1) - 2 ^ (m - k - 1)

/-- The $(m, k)$-th dyadic sub-block $[2^{m+1} - 2^{m-k}, 2^{m+1} - 2^{m-k-1}) \subseteq
\mathbb{N}$. -/
def dyadicBlock (m k : ℕ) : Set ℕ := Set.Ico (dyadicBlockStart m k) (dyadicBlockEnd m k)

/-- Definitional unfolding of `dyadicBlockStart`. -/
theorem dyadicBlockStart_def (m k : ℕ) :
    dyadicBlockStart m k = 2 ^ (m + 1) - 2 ^ (m - k) := rfl

/-- Definitional unfolding of `dyadicBlockEnd`. -/
theorem dyadicBlockEnd_def (m k : ℕ) :
    dyadicBlockEnd m k = 2 ^ (m + 1) - 2 ^ (m - k - 1) := rfl

/-- Definitional unfolding of `dyadicBlock`. -/
theorem dyadicBlock_def (m k : ℕ) :
    dyadicBlock m k = Set.Ico (dyadicBlockStart m k) (dyadicBlockEnd m k) := rfl

/-- Membership characterization for `dyadicBlock`. -/
@[simp, grind =]
theorem mem_dyadicBlock_iff {m k n : ℕ} :
    n ∈ dyadicBlock m k ↔ dyadicBlockStart m k ≤ n ∧ n < dyadicBlockEnd m k :=
  Set.mem_Ico

/-- For $k < m$, the left endpoint of the $(m, k)$-th dyadic sub-block is at least $2^m$. -/
theorem two_pow_le_dyadicBlockStart {m k : ℕ} (hk : k < m) :
    2 ^ m ≤ dyadicBlockStart m k := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  have hle : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  rw [dyadicBlockStart_def, hpow]
  omega

/-- For $k < m$, the right endpoint of the $(m, k)$-th dyadic sub-block exceeds the left
endpoint by $2^{m-k-1}$. -/
theorem dyadicBlockEnd_eq_add {m k : ℕ} (hk : k < m) :
    dyadicBlockEnd m k = dyadicBlockStart m k + 2 ^ (m - k - 1) := by
  have hpow : 2 ^ ((m - k - 1) + 1) = 2 ^ (m - k - 1) + 2 ^ (m - k - 1) := by
    rw [pow_succ, mul_two]
  rw [show (m - k - 1) + 1 = m - k by omega] at hpow
  have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  have hd : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hle : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  rw [dyadicBlockStart_def, dyadicBlockEnd_def, hpow, hpow1]
  omega

/-- For $k < m$, the right endpoint of the $(m, k)$-th dyadic sub-block is strictly less than
$2^{m+1}$. -/
theorem dyadicBlockEnd_lt_two_pow {m k : ℕ} (hk : k < m) :
    dyadicBlockEnd m k < 2 ^ (m + 1) := by
  have hpos : 1 ≤ 2 ^ (m - k - 1) := Nat.one_le_two_pow
  have hle : 2 ^ (m - k - 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [dyadicBlockEnd_def]
  omega

/-- For $k < m$, the $(m, k)$-th dyadic sub-block has strictly ordered endpoints. -/
theorem dyadicBlockStart_lt_dyadicBlockEnd {m k : ℕ} (hk : k < m) :
    dyadicBlockStart m k < dyadicBlockEnd m k := by
  have hpos : 1 ≤ 2 ^ (m - k - 1) := Nat.one_le_two_pow
  rw [dyadicBlockEnd_eq_add hk]
  omega

private lemma dyadicBlockEnd_le_dyadicBlockStart_of_lt {m k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    dyadicBlockEnd m k₁ ≤ dyadicBlockStart m k₂ := by
  have hpow : 2 ^ (m - k₂) ≤ 2 ^ (m - k₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [dyadicBlockEnd_def, dyadicBlockStart_def]
  exact Nat.sub_le_sub_left hpow (2 ^ (m + 1))

private lemma dyadicBlockEnd_lt_dyadicBlockStart_of_lt {m₁ k₁ m₂ k₂ : ℕ}
    (hk₁ : k₁ < m₁) (hk₂ : k₂ < m₂) (hm : m₁ < m₂) :
    dyadicBlockEnd m₁ k₁ < dyadicBlockStart m₂ k₂ := by
  have h1 : dyadicBlockEnd m₁ k₁ < 2 ^ (m₁ + 1) := dyadicBlockEnd_lt_two_pow hk₁
  have h2 : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ m₂ ≤ dyadicBlockStart m₂ k₂ := two_pow_le_dyadicBlockStart hk₂
  omega

private lemma disjoint_dyadicBlock_of_end_le {m₁ k₁ m₂ k₂ : ℕ}
    (hle : dyadicBlockEnd m₁ k₁ ≤ dyadicBlockStart m₂ k₂) :
    Disjoint (dyadicBlock m₁ k₁) (dyadicBlock m₂ k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_dyadicBlock_iff] at hx₁ hx₂
  omega

/-- Distinct pairs $(m_1, k_1) \ne (m_2, k_2)$ with $k_1 < m_1$ and $k_2 < m_2$ yield disjoint
dyadic sub-blocks. -/
theorem dyadicBlock_disjoint {m₁ k₁ m₂ k₂ : ℕ} (hk₁ : k₁ < m₁) (hk₂ : k₂ < m₂)
    (hne : (m₁, k₁) ≠ (m₂, k₂)) :
    Disjoint (dyadicBlock m₁ k₁) (dyadicBlock m₂ k₂) := by
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact disjoint_dyadicBlock_of_end_le
      (dyadicBlockEnd_lt_dyadicBlockStart_of_lt hk₁ hk₂ hm).le
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · exact disjoint_dyadicBlock_of_end_le (dyadicBlockEnd_le_dyadicBlockStart_of_lt hlt)
    · exact (disjoint_dyadicBlock_of_end_le (dyadicBlockEnd_le_dyadicBlockStart_of_lt hlt)).symm
  · exact (disjoint_dyadicBlock_of_end_le
      (dyadicBlockEnd_lt_dyadicBlockStart_of_lt hk₂ hk₁ hm).le).symm

/-- Index uniqueness for dyadic sub-blocks: an element $n \in \mathbb{N}$ belongs to at most
one block `dyadicBlock m k` with $k < m$. -/
theorem eq_of_mem_dyadicBlock {m₁ k₁ m₂ k₂ n : ℕ} (hk₁ : k₁ < m₁) (hk₂ : k₂ < m₂)
    (hn₁ : n ∈ dyadicBlock m₁ k₁) (hn₂ : n ∈ dyadicBlock m₂ k₂) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  by_contra hne
  have hpair : (m₁, k₁) ≠ (m₂, k₂) := fun h ↦ hne (Prod.mk.inj h)
  exact (dyadicBlock_disjoint hk₁ hk₂ hpair).notMem_of_mem_left hn₁ hn₂

/-- Every natural number $n$ either lies outside all dyadic sub-blocks `dyadicBlock p.1 p.2`
($p_2 < p_1$) or belongs to a unique such sub-block. -/
theorem existsUnique_dyadicBlock (n : ℕ) :
    (¬ ∃ p : ℕ × ℕ, p.2 < p.1 ∧ n ∈ dyadicBlock p.1 p.2) ∨
      ∃! p : ℕ × ℕ, p.2 < p.1 ∧ n ∈ dyadicBlock p.1 p.2 := by
  by_cases h : ∃ p : ℕ × ℕ, p.2 < p.1 ∧ n ∈ dyadicBlock p.1 p.2
  · obtain ⟨p, hp1, hp2⟩ := h
    refine Or.inr ⟨p, ⟨hp1, hp2⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
    obtain ⟨hm, hk⟩ := eq_of_mem_dyadicBlock hq1 hp1 hq2 hp2
    exact Prod.ext hm hk
  · exact Or.inl h

end DyadicSubBlocks

/-! ### 2. Buffered Active Task Sets `dyadicTaskSet` -/

section TaskSets

/-- Activation condition for the $(m, k)$-th dyadic block with buffer length $t(k)$ and threshold
$M_0(k)$: $\max(k + 1, M_0(k)) \le m$ and $t(k) < 2^{m-k-1}$. -/
def IsActiveDyadicBlock (t M₀ : ℕ → ℕ) (m k : ℕ) : Prop :=
  max (k + 1) (M₀ k) ≤ m ∧ t k < 2 ^ (m - k - 1)

/-- Definitional characterization of `IsActiveDyadicBlock`. -/
theorem isActiveDyadicBlock_def (t M₀ : ℕ → ℕ) (m k : ℕ) :
    IsActiveDyadicBlock t M₀ m k ↔ max (k + 1) (M₀ k) ≤ m ∧ t k < 2 ^ (m - k - 1) :=
  Iff.rfl

/-- The $k$-th buffered active task set, obtained by removing the initial buffer of length $t(k)$
from every active dyadic block $(m, k)$. -/
def dyadicTaskSet (t M₀ : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {n : ℕ | ∃ m : ℕ, IsActiveDyadicBlock t M₀ m k ∧
    dyadicBlockStart m k + t k ≤ n ∧ n < dyadicBlockEnd m k}

/-- Definitional unfolding of `dyadicTaskSet`. -/
theorem dyadicTaskSet_def (t M₀ : ℕ → ℕ) (k : ℕ) :
    dyadicTaskSet t M₀ k =
      {n : ℕ | ∃ m : ℕ, IsActiveDyadicBlock t M₀ m k ∧
        dyadicBlockStart m k + t k ≤ n ∧ n < dyadicBlockEnd m k} :=
  rfl

/-- Membership characterization for `dyadicTaskSet`. -/
@[simp, grind =]
theorem mem_dyadicTaskSet_iff {t M₀ : ℕ → ℕ} {k n : ℕ} :
    n ∈ dyadicTaskSet t M₀ k ↔
      ∃ m : ℕ, IsActiveDyadicBlock t M₀ m k ∧
        dyadicBlockStart m k + t k ≤ n ∧ n < dyadicBlockEnd m k :=
  Iff.rfl

/-- An element of an active $(m, k)$-th block above its buffer satisfies $k < m$ and lies in
`dyadicBlock m k`. -/
theorem mem_dyadicBlock_of_isActiveDyadicBlock {t M₀ : ℕ → ℕ} {m k n : ℕ}
    (hm : IsActiveDyadicBlock t M₀ m k)
    (hstart : dyadicBlockStart m k + t k ≤ n) (hend : n < dyadicBlockEnd m k) :
    k < m ∧ n ∈ dyadicBlock m k := by
  have hk : k < m := by have := hm.1; omega
  exact ⟨hk, mem_dyadicBlock_iff.mpr ⟨by omega, hend⟩⟩

/-- Every element of `dyadicTaskSet t M₀ k` lies in `dyadicBlock m k` for some witness $m$
with $k < m$. -/
theorem dyadicTaskSet_subset_dyadicBlock {t M₀ : ℕ → ℕ} {k n : ℕ}
    (hn : n ∈ dyadicTaskSet t M₀ k) :
    ∃ m : ℕ, k < m ∧ n ∈ dyadicBlock m k := by
  obtain ⟨m, hm, hstart, hend⟩ := hn
  exact ⟨m, mem_dyadicBlock_of_isActiveDyadicBlock hm hstart hend⟩

/-- The buffered active task sets `dyadicTaskSet t M₀ k` ($k \in \mathbb{N}$) are pairwise
disjoint. -/
theorem dyadicTaskSet_pairwiseDisjoint (t M₀ : ℕ → ℕ) :
    Pairwise (Disjoint on dyadicTaskSet t M₀) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨m₁, hk₁, hblk₁⟩ := dyadicTaskSet_subset_dyadicBlock hn₁
  obtain ⟨m₂, hk₂, hblk₂⟩ := dyadicTaskSet_subset_dyadicBlock hn₂
  exact hne (eq_of_mem_dyadicBlock hk₁ hk₂ hblk₁ hblk₂).2

/-- Elements in the initial buffer $[2^{m+1} - 2^{m-k}, 2^{m+1} - 2^{m-k} + t(k))$ of an active
block $(m, k)$ do not belong to `dyadicTaskSet t M₀ k'` for any $k' \in \mathbb{N}$. -/
theorem notMem_dyadicTaskSet_of_mem_buffer {t M₀ : ℕ → ℕ} {m k j : ℕ}
    (hm : IsActiveDyadicBlock t M₀ m k)
    (hj : j ∈ Set.Ico (dyadicBlockStart m k) (dyadicBlockStart m k + t k)) (k' : ℕ) :
    j ∉ dyadicTaskSet t M₀ k' := by
  intro hj'
  have hk : k < m := by have := hm.1; omega
  have hj_lt_end : j < dyadicBlockEnd m k := by
    rw [dyadicBlockEnd_eq_add hk]
    have := hm.2
    have := hj.2
    omega
  have hj_blk : j ∈ dyadicBlock m k := mem_dyadicBlock_iff.mpr ⟨hj.1, hj_lt_end⟩
  obtain ⟨m', hm', hstart', hend'⟩ := hj'
  obtain ⟨hk', hj_blk'⟩ := mem_dyadicBlock_of_isActiveDyadicBlock hm' hstart' hend'
  obtain ⟨rfl, rfl⟩ := eq_of_mem_dyadicBlock hk hk' hj_blk hj_blk'
  have := hj.2
  omega

/-- If $n$ lies strictly above the buffer in an active $(m, k)$-th block, then $n - 1$ still
belongs to `dyadicTaskSet t M₀ k`. -/
theorem sub_one_mem_dyadicTaskSet_of_gt {t M₀ : ℕ → ℕ} {m k n : ℕ}
    (hm : IsActiveDyadicBlock t M₀ m k)
    (hgt : dyadicBlockStart m k + t k < n) (hlt : n < dyadicBlockEnd m k) :
    n - 1 ∈ dyadicTaskSet t M₀ k :=
  ⟨m, hm, by omega, by omega⟩

/-- Quantitative lower bound on the lower asymptotic density of `dyadicTaskSet t M₀ k`:
$\underline{d}(\mathrm{dyadicTaskSet}(t, M_0, k)) \ge (1 / 2)^{k + 4}$. -/
theorem pow_le_lowerAsymptoticDensity_dyadicTaskSet (t M₀ : ℕ → ℕ) (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 4) ≤ lowerAsymptoticDensity (dyadicTaskSet t M₀ k) := by
  classical
  let m₀ : ℕ := max (max (k + 3) (M₀ k + 1)) (2 * t k + k + 3)
  have hm₀_ge1 : max (k + 3) (M₀ k + 1) ≤ m₀ := le_max_left _ _
  have hm₀_ge2 : 2 * t k + k + 3 ≤ m₀ := le_max_right _ _
  have hEv : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) ^ (k + 4) ≤ natInitialDensity (dyadicTaskSet t M₀ k) N := by
    refine eventually_atTop.mpr ⟨2 ^ m₀, fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos m₀) hN
    let m : ℕ := Nat.log 2 N
    have hm_ge : m₀ ≤ m := Nat.le_log_of_pow_le (by omega) hN
    have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
    have hlt_pow : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) N
    have hbuf_le : 2 * t k ≤ 2 ^ (m - k - 2) := by
      have hlin : 2 * t k ≤ m - k - 2 := by omega
      exact hlin.trans (Nat.lt_two_pow_self.le)
    have hact : IsActiveDyadicBlock t M₀ (m - 1) k := by
      refine ⟨by omega, ?_⟩
      rw [show (m - 1) - k - 1 = m - k - 2 by omega]
      have hpow_pos : 1 ≤ 2 ^ (m - k - 2) := Nat.one_le_two_pow
      omega
    have hk_lt : k < m - 1 := by omega
    have hsub : Finset.Ico (dyadicBlockStart (m - 1) k + t k) (dyadicBlockEnd (m - 1) k) ⊆
        (Finset.range N).filter (· ∈ dyadicTaskSet t M₀ k) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      have hend_lt : dyadicBlockEnd (m - 1) k < 2 ^ m := by
        have hlt := dyadicBlockEnd_lt_two_pow hk_lt
        rwa [show (m - 1) + 1 = m by omega] at hlt
      exact ⟨by omega, ⟨m - 1, hact, hx.1, hx.2⟩⟩
    have hcard_ico :
        2 ^ (m - k - 3) ≤
          (Finset.Ico (dyadicBlockStart (m - 1) k + t k) (dyadicBlockEnd (m - 1) k)).card := by
      rw [Nat.card_Ico, dyadicBlockEnd_eq_add hk_lt,
        show (m - 1) - k - 1 = (m - k - 3) + 1 by omega, pow_succ, mul_two]
      have hbuf_half : 2 * t k ≤ 2 ^ (m - k - 3) + 2 ^ (m - k - 3) := by
        rwa [show m - k - 2 = (m - k - 3) + 1 by omega, pow_succ, mul_two] at hbuf_le
      omega
    have hcard_le :
        2 ^ (m - k - 3) ≤ natInitialCount (dyadicTaskSet t M₀ k) N := by
      rw [natInitialCount_eq_card_filter]
      exact hcard_ico.trans (Finset.card_le_card hsub)
    have hcast_num : (2 : ℝ) ^ (m - k - 3) ≤ (natInitialCount (dyadicTaskSet t M₀ k) N : ℝ) := by
      exact_mod_cast hcard_le
    have hcast_den : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast hlt_pow.le
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hpow_add : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m - k - 3) * (2 : ℝ) ^ (k + 4) := by
      rw [← pow_add]
      congr 1
      omega
    rw [natInitialDensity_def, one_div_pow]
    calc
      1 / (2 : ℝ) ^ (k + 4)
          = (2 : ℝ) ^ (m - k - 3) / ((2 : ℝ) ^ (m - k - 3) * (2 : ℝ) ^ (k + 4)) := by
            rw [div_mul_cancel_left₀ (by positivity), one_div]
      _ = (2 : ℝ) ^ (m - k - 3) / (2 : ℝ) ^ (m + 1) := by rw [hpow_add]
      _ ≤ (2 : ℝ) ^ (m - k - 3) / (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hN_real_pos hcast_den
      _ ≤ (natInitialCount (dyadicTaskSet t M₀ k) N : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcast_num hN_real_pos.le
  exact le_liminf_of_le (isCoboundedUnder_ge_natInitialDensity (dyadicTaskSet t M₀ k)) hEv

/-- Every buffered active task set `dyadicTaskSet t M₀ k` has strictly positive lower asymptotic
density. -/
theorem lowerAsymptoticDensity_dyadicTaskSet_pos (t M₀ : ℕ → ℕ) (k : ℕ) :
    0 < lowerAsymptoticDensity (dyadicTaskSet t M₀ k) :=
  lt_of_lt_of_le (by positivity) (pow_le_lowerAsymptoticDensity_dyadicTaskSet t M₀ k)

end TaskSets

end Papers.arxiv_2201_00268
