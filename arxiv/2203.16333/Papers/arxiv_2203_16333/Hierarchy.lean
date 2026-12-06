module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On some nested floor functions
   and their jump discontinuities", arXiv:2203.16333 (v1), https://arxiv.org/abs/2203.16333.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16333.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2203_16333.JumpTwo

/-!
# Hierarchy of Discontinuity Sets and Growth on `[k, k + 1)`

Formalization of Subsections 3.2 and 3.3 of Luca Onnis,
*"On some nested floor functions and their jump discontinuities"* (`arXiv:2203.16333v1`).

## Main declarations

- `Papers.arxiv_2203_16333.discontSet_subset_succ` and
  `Papers.arxiv_2203_16333.discontSet_mono`: Theorem `t5`, proving the nested inclusion
  $P(f_1) \subseteq P(f_2) \subseteq \dots \subseteq P(f_n)$ for all $n \ge 1$ (and strict
  inclusion `discontSet_ssubset_succ`).
- `Papers.arxiv_2203_16333.finite_discontSetIco`: finiteness of $P(a, b, f_n)$ on every
  bounded interval $[a, b)$ for $n \ge 1$.
- `Papers.arxiv_2203_16333.pow_inv_mem_discontSetIco` and
  `Papers.arxiv_2203_16333.tendsto_ncard_discontSetIco_atTop`: Subsection 3.2 unlabelled
  Theorem (Theorem 6) proving
  $k + k^{-(n-1)} \in P(k, k+1, f_n) \setminus P(k, k+1, f_{n-1})$ and
  $\lim_{n \to \infty} |P(k, k+1, f_n)| = +\infty$ for $k \ge 2$ (plus
  `discontSetIco_one_two_eq` and `not_tendsto_ncard_discontSetIco_one_atTop` at $k = 1$).
- `Papers.arxiv_2203_16333.discontSetIco_two_three_three` and
  `Papers.arxiv_2203_16333.discontSetIco_three_four_two_and_three`: explicit discontinuity
  sets $P(2, 3, f_3)$ and $P(3, 4, f_2) \subsetneq P(3, 4, f_3)$.
- `Papers.arxiv_2203_16333.conjecture7Statement`,
  `Papers.arxiv_2203_16333.conjecture7_set_eq_false`, and
  `Papers.arxiv_2203_16333.conjecture7_false`: faithful formalization of Conjecture `conj7`
  together with a direct disproof of its set-equality clause via $(k, i, p) = (11, 5, 10)$
  ($11 + 5/9 \notin P(f_3)$).

## Source correspondence

- `main.tex` lines 361–372: `discontSetIco_three_four_two_and_three`.
- `main.tex` lines 373–443: `discontSet_subset_succ`, `discontSet_mono`, and
  `discontSet_ssubset_succ`.
- `main.tex` lines 444–526 (Subsection 3.2 Theorem): `finite_discontSetIco`,
  `pow_inv_mem_discontSetIco`, `le_ncard_discontSetIco`, `tendsto_ncard_discontSetIco_atTop`,
  `discontSetIco_one_two_eq`, and `not_tendsto_ncard_discontSetIco_one_atTop`.
- `main.tex` lines 527–536 (Subsection 3.3 Mathematica example): `discontSetIco_two_three_three`.
- `main.tex` lines 537–592: `tendsto_nestedFloor_three_thirtyfour_tenths`,
  `conjecture7Statement`, `conjecture7_set_eq_false`, and `conjecture7_false`.

## Formalization Notes

1. In `main.tex` lines 444–450, $\lim_{n \to +\infty} |P(k, k+1, f_n)| = \infty$ is stated for
   all $k \in \mathbb{Z}^+$, whereas for $k = 1$ we have $P(1, 2, f_n) = \{1\}$ and
   $|P(1, 2, f_n)| = 1$ for every $n \ge 1$ (`discontSetIco_one_two_eq`,
   `not_tendsto_ncard_discontSetIco_one_atTop`).
2. Conjecture `conj7` (`main.tex` lines 537–558) fails at $k = 11, i = 5, p = 10$ (where
   $11 + \frac{12 \cdot 5 + 10}{121 + 5} = 11 + \frac{5}{9} > 11 + \frac{6}{11}$ lies in an
   open interval where $f_3 \equiv 1467$) and at $k = 1$ in the jump formula
   $|J(k, f_3)| = k^2 + k + 1$. Its line 556 typo $P(f_3) \setminus P(f_2) \cap P(f_1)$ is
   normalized to `discontSet 3 \ discontSet 2` matching `main.tex` lines 574–576;
   `conjecture7_set_eq_false` refutes the set equality independently of all jump-length
   clauses.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_16333

open Filter Topology

/-! ### Local left- and right-hand constancy of `nestedFloor n` -/

private lemma floor_mul_const_left_right (L : ℕ) (d : ℝ) :
    ∃ (δ₁ δ₂ : ℝ) (M₁ M₂ : ℤ), 0 < δ₁ ∧ 0 < δ₂ ∧
      (∀ x ∈ Set.Ioo (d - δ₁) d, ⌊x * (L : ℝ)⌋ = M₁) ∧
      (∀ x ∈ Set.Ioo d (d + δ₂), ⌊x * (L : ℝ)⌋ = M₂) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨1, 1, 0, 0, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · intro x _; simp
    · intro x _; simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    set y₀ : ℝ := d * (L : ℝ)
    set m₀ : ℤ := ⌊y₀⌋
    have hm₀_le : (m₀ : ℝ) ≤ y₀ := Int.floor_le y₀
    have hy₀_lt : y₀ < (m₀ : ℝ) + 1 := Int.lt_floor_add_one y₀
    have hright : ∃ (δ₂ : ℝ) (M₂ : ℤ), 0 < δ₂ ∧
        ∀ x ∈ Set.Ioo d (d + δ₂), ⌊x * (L : ℝ)⌋ = M₂ := by
      refine ⟨((m₀ : ℝ) + 1 - y₀) / (L : ℝ), m₀, div_pos (by linarith) hL_pos, fun x hx => ?_⟩
      apply Int.floor_eq_iff.mpr
      constructor
      · have : y₀ ≤ x * (L : ℝ) := mul_le_mul_of_nonneg_right hx.1.le hL_pos.le
        linarith
      · have hmul : x * (L : ℝ) < (d + ((m₀ : ℝ) + 1 - y₀) / (L : ℝ)) * (L : ℝ) :=
          mul_lt_mul_of_pos_right hx.2 hL_pos
        have hident : (d + ((m₀ : ℝ) + 1 - y₀) / (L : ℝ)) * (L : ℝ) = (m₀ : ℝ) + 1 := by
          dsimp [y₀]
          field_simp [hL_pos.ne']
          ring
        linarith
    have hleft : ∃ (δ₁ : ℝ) (M₁ : ℤ), 0 < δ₁ ∧
        ∀ x ∈ Set.Ioo (d - δ₁) d, ⌊x * (L : ℝ)⌋ = M₁ := by
      rcases eq_or_lt_of_le hm₀_le with heq | hlt
      · refine ⟨1 / (L : ℝ), m₀ - 1, div_pos zero_lt_one hL_pos, fun x hx => ?_⟩
        apply Int.floor_eq_iff.mpr
        rw [Int.cast_sub, Int.cast_one]
        constructor
        · have hmul : (d - 1 / (L : ℝ)) * (L : ℝ) < x * (L : ℝ) :=
            mul_lt_mul_of_pos_right hx.1 hL_pos
          have hident : (d - 1 / (L : ℝ)) * (L : ℝ) = (m₀ : ℝ) - 1 := by
            have hdL : d * (L : ℝ) = (m₀ : ℝ) := heq.symm
            field_simp [hL_pos.ne']
            linarith
          linarith
        · have : x * (L : ℝ) < y₀ := mul_lt_mul_of_pos_right hx.2 hL_pos
          linarith
      · refine ⟨(y₀ - (m₀ : ℝ)) / (L : ℝ), m₀, div_pos (by linarith) hL_pos, fun x hx => ?_⟩
        apply Int.floor_eq_iff.mpr
        constructor
        · have hmul : (d - (y₀ - (m₀ : ℝ)) / (L : ℝ)) * (L : ℝ) < x * (L : ℝ) :=
            mul_lt_mul_of_pos_right hx.1 hL_pos
          have hident : (d - (y₀ - (m₀ : ℝ)) / (L : ℝ)) * (L : ℝ) = (m₀ : ℝ) := by
            dsimp [y₀]
            field_simp [hL_pos.ne']
            ring
          linarith
        · have : x * (L : ℝ) < y₀ := mul_lt_mul_of_pos_right hx.2 hL_pos
          linarith
    obtain ⟨δ₁, M₁, hδ₁, hL₁⟩ := hleft
    obtain ⟨δ₂, M₂, hδ₂, hL₂⟩ := hright
    exact ⟨δ₁, δ₂, M₁, M₂, hδ₁, hδ₂, hL₁, hL₂⟩

/-- For every $n \ge 1$ and $d > 0$, `nestedFloor n` is constant on a punctured left neighborhood
$(d - \delta_1, d)$ and on a punctured right neighborhood $(d, d + \delta_2)$ with nonnegative
integer values (`main.tex` lines 386–400). -/
theorem nestedFloor_eventually_const_left_right {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d) :
    ∃ (δ₁ δ₂ : ℝ) (L₁ L₂ : ℕ), 0 < δ₁ ∧ 0 < δ₂ ∧
      (∀ x ∈ Set.Ioo (d - δ₁) d, nestedFloor n x = (L₁ : ℤ)) ∧
      (∀ x ∈ Set.Ioo d (d + δ₂), nestedFloor n x = (L₂ : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    obtain ⟨δ₁, δ₂, M₁, M₂, hδ₁, hδ₂, h₁, h₂⟩ := floor_mul_const_left_right 1 d
    set δ₁' := min δ₁ (d / 2)
    have hδ₁' : 0 < δ₁' := lt_min hδ₁ (half_pos hd)
    have hM₁_nonneg : 0 ≤ M₁ := by
      have hx : d - δ₁' / 2 ∈ Set.Ioo (d - δ₁) d :=
        ⟨by linarith [min_le_left δ₁ (d / 2)], by linarith⟩
      have hx_nonneg : 0 ≤ d - δ₁' / 2 := by linarith [min_le_right δ₁ (d / 2)]
      rw [← h₁ _ hx]
      exact Int.floor_nonneg.mpr (by linarith)
    have hM₂_nonneg : 0 ≤ M₂ := by
      have hx : d + δ₂ / 2 ∈ Set.Ioo d (d + δ₂) := ⟨by linarith, by linarith⟩
      rw [← h₂ _ hx]
      exact Int.floor_nonneg.mpr (by linarith)
    refine ⟨δ₁', δ₂, M₁.toNat, M₂.toNat, hδ₁', hδ₂, ?_, ?_⟩
    · intro x hx
      rw [nestedFloor_one, Int.toNat_of_nonneg hM₁_nonneg]
      simpa using h₁ x ⟨by linarith [hx.1, min_le_left δ₁ (d / 2)], hx.2⟩
    · intro x hx
      rw [nestedFloor_one, Int.toNat_of_nonneg hM₂_nonneg]
      simpa using h₂ x hx
  | succ m ih =>
    obtain ⟨δ₁, δ₂, L₁, L₂, hδ₁, hδ₂, h₁, h₂⟩ := ih (Nat.succ_pos m)
    obtain ⟨η₁, _, M₁, _, hη₁, _, hL₁, _⟩ := floor_mul_const_left_right L₁ d
    obtain ⟨_, η₂, _, M₂, _, hη₂, _, hL₂⟩ := floor_mul_const_left_right L₂ d
    set δ₁' := min (min δ₁ η₁) (d / 2)
    set δ₂' := min δ₂ η₂
    have hδ₁' : 0 < δ₁' := lt_min (lt_min hδ₁ hη₁) (half_pos hd)
    have hδ₂' : 0 < δ₂' := lt_min hδ₂ hη₂
    have hM₁_nonneg : 0 ≤ M₁ := by
      have hx : d - δ₁' / 2 ∈ Set.Ioo (d - η₁) d :=
        ⟨by linarith [min_le_left (min δ₁ η₁) (d / 2), min_le_right δ₁ η₁], by linarith⟩
      have hx_nonneg : 0 ≤ d - δ₁' / 2 := by linarith [min_le_right (min δ₁ η₁) (d / 2)]
      rw [← hL₁ _ hx]
      exact Int.floor_nonneg.mpr (mul_nonneg hx_nonneg (Nat.cast_nonneg L₁))
    have hM₂_nonneg : 0 ≤ M₂ := by
      have hx : d + δ₂' / 2 ∈ Set.Ioo d (d + η₂) :=
        ⟨by linarith, by linarith [min_le_right δ₂ η₂]⟩
      rw [← hL₂ _ hx]
      exact Int.floor_nonneg.mpr (mul_nonneg (by linarith) (Nat.cast_nonneg L₂))
    refine ⟨δ₁', δ₂', M₁.toNat, M₂.toNat, hδ₁', hδ₂', ?_, ?_⟩
    · intro x hx
      have hx1 : x ∈ Set.Ioo (d - δ₁) d :=
        ⟨by linarith [hx.1, min_le_left (min δ₁ η₁) (d / 2), min_le_left δ₁ η₁], hx.2⟩
      have hx2 : x ∈ Set.Ioo (d - η₁) d :=
        ⟨by linarith [hx.1, min_le_left (min δ₁ η₁) (d / 2), min_le_right δ₁ η₁], hx.2⟩
      rw [nestedFloor_succ, h₁ x hx1, Int.cast_natCast, Int.toNat_of_nonneg hM₁_nonneg]
      exact hL₁ x hx2
    · intro x hx
      have hx1 : x ∈ Set.Ioo d (d + δ₂) := ⟨hx.1, by linarith [hx.2, min_le_left δ₂ η₂]⟩
      have hx2 : x ∈ Set.Ioo d (d + η₂) := ⟨hx.1, by linarith [hx.2, min_le_right δ₂ η₂]⟩
      rw [nestedFloor_succ, h₂ x hx1, Int.cast_natCast, Int.toNat_of_nonneg hM₂_nonneg]
      exact hL₂ x hx2

/-! ### Theorem `t5`: Nested inclusion of discontinuity sets (`main.tex` lines 373–443) -/

/-- Theorem `t5` (`main.tex` lines 373–378), step form: $P(f_n) \subseteq P(f_{n+1})$ for
every $n \ge 1$. -/
theorem discontSet_subset_succ {n : ℕ} (hn : 1 ≤ n) :
    discontSet n ⊆ discontSet (n + 1) := by
  intro d hd
  rw [mem_discontSet_iff] at hd
  rcases hd with ⟨hd1, hnotcont⟩
  rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
  · exact by simpa using nat_mem_discontSet (k := 1) (by omega) (by omega)
  · have hd_pos : 0 < d := by linarith
    obtain ⟨δ₁, δ₂, L₁, L₂, hδ₁, hδ₂, h₁, h₂⟩ :=
      nestedFloor_eventually_const_left_right hn hd_pos
    let δ := min (min δ₁ δ₂) ((d - 1) / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos (by linarith))
    have hδ_le1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le3 : δ ≤ (d - 1) / 2 := min_le_right _ _
    have hL₁_lt_L₂ : L₁ < L₂ := by
      by_contra hnotlt
      have hL₂_le_L₁ : L₂ ≤ L₁ := Nat.le_of_not_lt hnotlt
      have hxL_mem : d - δ / 2 ∈ Set.Ioo (d - δ₁) d := ⟨by linarith, by linarith⟩
      have hxR_mem : d + δ / 2 ∈ Set.Ioo d (d + δ₂) := ⟨by linarith, by linarith⟩
      have hmono1 : (L₁ : ℤ) ≤ nestedFloor n d := by
        rw [← h₁ _ hxL_mem]
        exact nestedFloor_mono_on_nonneg n (Set.mem_Ici.mpr (by linarith [hδ_le3, hd_gt1]))
          (Set.mem_Ici.mpr hd_pos.le) (by linarith [hδ_pos])
      have hmono2 : nestedFloor n d ≤ (L₂ : ℤ) := by
        rw [← h₂ _ hxR_mem]
        exact nestedFloor_mono_on_nonneg n (Set.mem_Ici.mpr hd_pos.le)
          (Set.mem_Ici.mpr (by linarith [hδ_pos])) (by linarith [hδ_pos])
      have hL_eq : L₁ = L₂ := by omega
      subst hL_eq
      apply not_mem_discontSet_of_const_on_Ioo (n := n) (a := d - δ) (b := d + δ) (c := d)
        (z := (L₁ : ℤ)) ⟨by linarith, by linarith⟩
      · intro x hx
        rcases lt_trichotomy x d with hlt | rfl | hgt
        · exact h₁ x ⟨by linarith [hx.1], hlt⟩
        · omega
        · exact h₂ x ⟨hgt, by linarith [hx.2]⟩
      · exact mem_discontSet_iff.mpr ⟨hd1, hnotcont⟩
    have hL₁_ge1 : 1 ≤ L₁ := by
      have hxL_mem : d - δ / 2 ∈ Set.Ioo (d - δ₁) d := ⟨by linarith, by linarith⟩
      have hxL_ge1 : 1 ≤ d - δ / 2 := by linarith
      have h1_val : nestedFloor n 1 = 1 :=
        nestedFloor_eq_one_of_Ico_one_two n ⟨le_rfl, by norm_num⟩
      have hmono : (1 : ℤ) ≤ (L₁ : ℤ) := by
        rw [← h1_val, ← h₁ _ hxL_mem]
        exact nestedFloor_mono_on_nonneg n (Set.mem_Ici.mpr zero_le_one)
          (Set.mem_Ici.mpr (by linarith [hδ_le3, hd_gt1])) hxL_ge1
      exact Int.ofNat_le.mp hmono
    have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁_ge1
    refine mem_discontSet_iff.mpr ⟨hd1, fun hcont => ?_⟩
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hη_pos, hη⟩ := hcont (1 / 2) (by norm_num)
    let ε := min (δ / 2) (η / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hη_pos)
    have hε_le1 : ε ≤ δ / 2 := min_le_left _ _
    have hε_le2 : ε ≤ η / 2 := min_le_right _ _
    have hxL_Ioo : d - ε ∈ Set.Ioo (d - δ₁) d := ⟨by linarith, by linarith⟩
    have hxR_Ioo : d + ε ∈ Set.Ioo d (d + δ₂) := ⟨by linarith, by linarith⟩
    have hleft_le : nestedFloorReal (n + 1) (d - ε) ≤ (⌊d * (L₁ : ℝ)⌋ : ℝ) := by
      rw [nestedFloorReal_def, nestedFloor_succ, h₁ _ hxL_Ioo, Int.cast_natCast]
      exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hL₁_pos.le))
    have hright_ge : (⌊d * (L₁ : ℝ)⌋ : ℝ) + 1 ≤ nestedFloorReal (n + 1) (d + ε) := by
      rw [nestedFloorReal_def, nestedFloor_succ, h₂ _ hxR_Ioo, Int.cast_natCast]
      have hL₂_ge : (L₁ : ℝ) + 1 ≤ (L₂ : ℝ) := by exact_mod_cast hL₁_lt_L₂
      have hprod : d * (L₁ : ℝ) + 1 ≤ (d + ε) * (L₂ : ℝ) := by
        calc d * (L₁ : ℝ) + 1 ≤ (d + ε) * (L₁ : ℝ) + (d + ε) := by
              have : d * (L₁ : ℝ) ≤ (d + ε) * (L₁ : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) hL₁_pos.le
              linarith
          _ = (d + ε) * ((L₁ : ℝ) + 1) := by ring
          _ ≤ (d + ε) * (L₂ : ℝ) :=
              mul_le_mul_of_nonneg_left hL₂_ge (by linarith)
      have hfl : ⌊d * (L₁ : ℝ)⌋ + 1 ≤ ⌊(d + ε) * (L₂ : ℝ)⌋ := by
        rw [← Int.floor_add_one]
        exact Int.floor_mono hprod
      exact_mod_cast hfl
    have hdistL : dist (nestedFloorReal (n + 1) (d - ε)) (nestedFloorReal (n + 1) d) < 1 / 2 := by
      apply hη
      rw [Real.dist_eq]
      have : d - ε - d = -ε := by ring
      rw [this, abs_neg, abs_of_pos hε_pos]
      linarith
    have hdistR : dist (nestedFloorReal (n + 1) (d + ε)) (nestedFloorReal (n + 1) d) < 1 / 2 := by
      apply hη
      rw [Real.dist_eq]
      have : d + ε - d = ε := by ring
      rw [this, abs_of_pos hε_pos]
      linarith
    rw [Real.dist_eq, abs_lt] at hdistL hdistR
    linarith

/-- Theorem `t5` (`main.tex` lines 373–378), transitive form: $P(f_m) \subseteq P(f_n)$ for
all $1 \le m \le n$. -/
theorem discontSet_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    discontSet m ⊆ discontSet n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k hk ih => exact ih.trans (discontSet_subset_succ (le_trans hm hk))

/-! ### Subsection 3.2 Unlabelled Theorem: Growth of $|P(k, k + 1, f_n)|$
(`main.tex` lines 444–526) -/

/-- Finiteness of $P(a, b, f_n)$ on any bounded interval $[a, b)$ for $n \ge 1$. -/
theorem finite_discontSetIco (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (discontSetIco a b n).Finite := by
  by_cases hab : b ≤ a
  · have hemp : discontSetIco a b n = ∅ := by
      ext x
      simp only [mem_discontSetIco_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hax hxb
      linarith
    rw [hemp]
    exact Set.finite_empty
  push Not at hab
  let a' := max a 1
  have ha'_pos : 0 < a' := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  have hsub_Icc : discontSetIco a b n ⊆ discontSet n ∩ Set.Icc a' b := by
    intro x hx
    obtain ⟨hx_disc, hax, hxb⟩ := mem_discontSetIco_iff.mp hx
    exact ⟨hx_disc, max_le hax (mem_discontSet_iff.mp hx_disc).1, hxb.le⟩
  suffices hfin : (discontSet n ∩ Set.Icc a' b).Finite from hfin.subset hsub_Icc
  have hcov : ∀ d ∈ Set.Icc a' b, ∃ U : Set ℝ, IsOpen U ∧ d ∈ U ∧
      ∀ y ∈ U, y ≠ d → y ∉ discontSet n := by
    intro d hd
    have hd_pos : 0 < d := lt_of_lt_of_le ha'_pos hd.1
    obtain ⟨δ₁, δ₂, L₁, L₂, hδ₁, hδ₂, h₁, h₂⟩ :=
      nestedFloor_eventually_const_left_right hn hd_pos
    refine ⟨Set.Ioo (d - δ₁) (d + δ₂), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun y hy hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_mem_discontSet_of_const_on_Ioo (n := n) (a := d - δ₁) (b := d)
        (z := (L₁ : ℤ)) ⟨hy.1, hlt⟩ h₁
    · exact not_mem_discontSet_of_const_on_Ioo (n := n) (a := d) (b := d + δ₂)
        (z := (L₂ : ℤ)) ⟨hgt, hy.2⟩ h₂
  choose U hU_open hdU hU_avoid using fun d : Set.Icc a' b => hcov d.1 d.2
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun d : Set.Icc a' b => U d)
    (fun d => hU_open d) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hdU ⟨x, hx⟩⟩)
  refine ((t.image Subtype.val).finite_toSet).subset ?_
  intro x ⟨hx_disc, hx_Icc⟩
  have hx_cov := ht hx_Icc
  simp only [Set.mem_iUnion, exists_prop] at hx_cov
  obtain ⟨d, hd_mem, hx_in_Ud⟩ := hx_cov
  simp only [Finset.coe_image, Finset.mem_coe, Set.mem_image]
  refine ⟨d, hd_mem, ?_⟩
  by_contra hne
  exact hU_avoid d x hx_in_Ud (Ne.symm hne) hx_disc

/-- Inductive interval values from the proof of Subsection 3.2 Theorem (`main.tex` lines 478–504):
for $k \ge 2$ and $n \ge 1$, $f_n(x) = k^n$ on $(k, k + k^{-(n-1)})$ and, for $n \ge 2$,
$f_n(x) = k^n + 1$ on $(k + k^{-(n-1)}, k + 2 k^{-(n-1)})$. -/
theorem nestedFloor_pow_interval_values {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1)),
      nestedFloor n x = ((k ^ n : ℕ) : ℤ)) ∧
    (2 ≤ n → ∀ x ∈ Set.Ioo ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1))
      ((k : ℝ) + 2 / (k : ℝ) ^ (n - 1)),
      nestedFloor n x = ((k ^ n + 1 : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    refine ⟨fun x hx => ?_, fun h2 => by omega⟩
    simp only [Nat.sub_self, pow_zero, div_one, pow_one] at hx ⊢
    rw [nestedFloor_one]
    exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2⟩
  | succ m ih =>
    obtain ⟨ih_left, _⟩ := ih (Nat.succ_pos m)
    let n' := m + 1
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ n' := by positivity
    have h2_le_prev : 2 / (k : ℝ) ^ n' ≤ 1 / (k : ℝ) ^ (n' - 1) := by
      have hpow_eq : (k : ℝ) ^ n' = (k : ℝ) * (k : ℝ) ^ (n' - 1) := by
        cases m with
        | zero => simp [n']
        | succ m' =>
          have : m' + 1 + 1 - 1 = m' + 1 := rfl
          simp [n', this, pow_succ']
      rw [hpow_eq]
      have hpow_prev_pos : (0 : ℝ) < (k : ℝ) ^ (n' - 1) := by positivity
      rw [div_le_div_iff₀ (mul_pos hk_pos hpow_prev_pos) hpow_prev_pos]
      nlinarith
    have h1_le_prev : 1 / (k : ℝ) ^ n' ≤ 1 / (k : ℝ) ^ (n' - 1) := by
      linarith [show (1 : ℝ) / (k : ℝ) ^ n' ≤ 2 / (k : ℝ) ^ n' by gcongr; norm_num]
    refine ⟨fun x hx => ?_, fun _ x hx => ?_⟩
    · have hx2 : x < (k : ℝ) + 1 / (k : ℝ) ^ n' := by simpa using hx.2
      have hx_prev : x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1 / (k : ℝ) ^ (n' - 1)) :=
        ⟨hx.1, by linarith⟩
      rw [nestedFloor_succ, ih_left x hx_prev, Int.cast_natCast, Nat.cast_pow]
      apply Int.floor_eq_iff.mpr
      simp only [Nat.succ_eq_add_one]
      push_cast
      constructor
      · calc (k : ℝ) ^ (n' + 1) = (k : ℝ) * (k : ℝ) ^ n' := by ring
          _ ≤ x * (k : ℝ) ^ n' := mul_le_mul_of_nonneg_right hx.1.le hpow_pos.le
      · have hmul : x * (k : ℝ) ^ n' < ((k : ℝ) + 1 / (k : ℝ) ^ n') * (k : ℝ) ^ n' :=
          mul_lt_mul_of_pos_right hx2 hpow_pos
        have hident : ((k : ℝ) + 1 / (k : ℝ) ^ n') * (k : ℝ) ^ n' =
            (k : ℝ) ^ (n' + 1) + 1 := by
          field_simp [hpow_pos.ne']
          ring
        dsimp [n'] at hmul hident
        linarith
    · have hx1 : (k : ℝ) + 1 / (k : ℝ) ^ n' < x := by simpa using hx.1
      have hx2 : x < (k : ℝ) + 2 / (k : ℝ) ^ n' := by simpa using hx.2
      have hx_gt_k : (k : ℝ) < x := by
        have : 0 < 1 / (k : ℝ) ^ n' := by positivity
        linarith
      have hx_prev : x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1 / (k : ℝ) ^ (n' - 1)) :=
        ⟨hx_gt_k, by linarith⟩
      rw [nestedFloor_succ, ih_left x hx_prev, Int.cast_natCast, Nat.cast_pow]
      apply Int.floor_eq_iff.mpr
      simp only [Nat.succ_eq_add_one]
      push_cast
      constructor
      · have hmul : ((k : ℝ) + 1 / (k : ℝ) ^ n') * (k : ℝ) ^ n' ≤ x * (k : ℝ) ^ n' :=
          mul_le_mul_of_nonneg_right hx1.le hpow_pos.le
        have hident : ((k : ℝ) + 1 / (k : ℝ) ^ n') * (k : ℝ) ^ n' =
            (k : ℝ) ^ (n' + 1) + 1 := by
          field_simp [hpow_pos.ne']
          ring
        dsimp [n'] at hmul hident
        linarith
      · have hmul : x * (k : ℝ) ^ n' < ((k : ℝ) + 2 / (k : ℝ) ^ n') * (k : ℝ) ^ n' :=
          mul_lt_mul_of_pos_right hx2 hpow_pos
        have hident : ((k : ℝ) + 2 / (k : ℝ) ^ n') * (k : ℝ) ^ n' =
            (k : ℝ) ^ (n' + 1) + 1 + 1 := by
          field_simp [hpow_pos.ne']
          ring
        dsimp [n'] at hmul hident
        linarith

/-- Witness from the proof of Subsection 3.2 Theorem (`main.tex` line 458): for $k \ge 2$ and
$n \ge 2$, $k + \frac{1}{k^{n-1}} \in P(k, k+1, f_n) \setminus P(k, k+1, f_{n-1})$. -/
theorem pow_inv_mem_discontSetIco {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (k : ℝ) + 1 / (k : ℝ) ^ (n - 1) ∈ discontSetIco (k : ℝ) ((k : ℝ) + 1) n ∧
    (k : ℝ) + 1 / (k : ℝ) ^ (n - 1) ∉ discontSetIco (k : ℝ) ((k : ℝ) + 1) (n - 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ (n - 1) := by positivity
  have hpow_gt1 : (1 : ℝ) < (k : ℝ) ^ (n - 1) := by
    calc (1 : ℝ) < 2 := by norm_num
      _ ≤ (k : ℝ) ^ 1 := by simpa using hk_real
      _ ≤ (k : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hfrac_lt1 : 1 / (k : ℝ) ^ (n - 1) < 1 := (div_lt_one hpow_pos).mpr hpow_gt1
  obtain ⟨hleft_val, hright_val⟩ := nestedFloor_pow_interval_values hk (by omega : 1 ≤ n)
  have hright_val' := hright_val hn
  have hltL : (k : ℝ) < (k : ℝ) + 1 / (k : ℝ) ^ (n - 1) := by
    have : 0 < 1 / (k : ℝ) ^ (n - 1) := by positivity
    linarith
  have hltR : (k : ℝ) + 1 / (k : ℝ) ^ (n - 1) < (k : ℝ) + 2 / (k : ℝ) ^ (n - 1) := by
    gcongr
    norm_num
  have hlimL : Tendsto (nestedFloorReal n)
      (𝓝[<] ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1))) (nhds ((k : ℝ) ^ n)) := by
    have hev : ∀ᶠ x in 𝓝[<] ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1)),
        nestedFloorReal n x = (k : ℝ) ^ n := by
      filter_upwards [Ioo_mem_nhdsLT hltL] with x hx
      rw [nestedFloorReal_def, hleft_val x hx, Int.cast_natCast, Nat.cast_pow]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hlimR : Tendsto (nestedFloorReal n)
      (𝓝[>] ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1))) (nhds ((k : ℝ) ^ n + 1)) := by
    have hev : ∀ᶠ x in 𝓝[>] ((k : ℝ) + 1 / (k : ℝ) ^ (n - 1)),
        nestedFloorReal n x = (k : ℝ) ^ n + 1 := by
      filter_upwards [Ioo_mem_nhdsGT hltR] with x hx
      rw [nestedFloorReal_def, hright_val' x hx, Int.cast_natCast, Nat.cast_add,
        Nat.cast_pow, Nat.cast_one]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hge1 : (1 : ℝ) ≤ (k : ℝ) + 1 / (k : ℝ) ^ (n - 1) := by
    have : 0 < 1 / (k : ℝ) ^ (n - 1) := by positivity
    linarith
  refine ⟨mem_discontSetIco_iff.mpr ⟨mem_discontSet_of_tendsto_ne hge1 hlimL hlimR (by linarith),
    ⟨by linarith, by linarith⟩⟩, ?_⟩
  intro hprev
  obtain ⟨hdisc_prev, _⟩ := mem_discontSetIco_iff.mp hprev
  obtain ⟨hprev_const, _⟩ := nestedFloor_pow_interval_values hk (by omega : 1 ≤ n - 1)
  have h2_le_prev : 2 / (k : ℝ) ^ (n - 1) ≤ 1 / (k : ℝ) ^ (n - 1 - 1) := by
    have hpow_eq : (k : ℝ) ^ (n - 1) = (k : ℝ) * (k : ℝ) ^ (n - 1 - 1) := by
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow_eq]
    have hpow_prev_pos : (0 : ℝ) < (k : ℝ) ^ (n - 1 - 1) := by positivity
    rw [div_le_div_iff₀ (mul_pos hk_pos hpow_prev_pos) hpow_prev_pos]
    nlinarith
  exact not_mem_discontSet_of_const_on_Ioo (n := n - 1)
    (a := (k : ℝ)) (b := (k : ℝ) + 1 / (k : ℝ) ^ (n - 1 - 1))
    (z := ((k ^ (n - 1) : ℕ) : ℤ))
    ⟨hltL, by linarith⟩ hprev_const hdisc_prev

/-- Strict inclusion $P(f_n) \subsetneq P(f_{n+1})$ for all $n \ge 1$ (Abstract & Theorem `t5`). -/
theorem discontSet_ssubset_succ {n : ℕ} (hn : 1 ≤ n) :
    discontSet n ⊂ discontSet (n + 1) := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨discontSet_subset_succ hn, fun heq => ?_⟩
  obtain ⟨hmem, hnotmem⟩ := pow_inv_mem_discontSetIco (k := 2) (n := n + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hmem hnotmem
  let hmem' := mem_discontSetIco_iff.mp hmem
  exact hnotmem (mem_discontSetIco_iff.mpr ⟨heq ▸ hmem'.1, hmem'.2⟩)

/-- Lower bound $n \le |P(k, k + 1, f_n)|$ for all $k \ge 2$ and $n \ge 1$. -/
theorem le_ncard_discontSetIco {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n ≤ (discontSetIco (k : ℝ) ((k : ℝ) + 1) n).ncard := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    have hmem : (k : ℝ) ∈ discontSetIco (k : ℝ) ((k : ℝ) + 1) 1 :=
      mem_discontSetIco_iff.mpr ⟨nat_mem_discontSet (by omega) (by omega), ⟨le_rfl, by linarith⟩⟩
    exact (Set.ncard_pos (finite_discontSetIco _ _ (by omega))).mpr ⟨(k : ℝ), hmem⟩
  | succ m ih =>
    have hsub : discontSetIco (k : ℝ) ((k : ℝ) + 1) (m + 1) ⊂
        discontSetIco (k : ℝ) ((k : ℝ) + 1) (m + 2) := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun x hx => let hx' := mem_discontSetIco_iff.mp hx;
        mem_discontSetIco_iff.mpr ⟨discontSet_subset_succ (by omega) hx'.1, hx'.2⟩, fun heq => ?_⟩
      obtain ⟨hmem, hnotmem⟩ := pow_inv_mem_discontSetIco hk (n := m + 2) (by omega)
      have hmem' : (k : ℝ) + 1 / (k : ℝ) ^ (m + 1) ∈ discontSetIco (k : ℝ) ((k : ℝ) + 1) (m + 2) :=
        by simpa using hmem
      have hnotmem' : (k : ℝ) + 1 / (k : ℝ) ^ (m + 1) ∉
          discontSetIco (k : ℝ) ((k : ℝ) + 1) (m + 1) := by simpa using hnotmem
      rw [← heq] at hmem'
      exact hnotmem' hmem'
    have hlt := Set.ncard_lt_ncard hsub (finite_discontSetIco _ _ (by omega))
    have hih := ih (Nat.succ_pos m)
    change m + 1 < (discontSetIco (k : ℝ) ((k : ℝ) + 1) (m + 2)).ncard
    exact lt_of_le_of_lt hih hlt

/-- Subsection 3.2 Theorem (`main.tex` lines 444–450): for every integer $k \ge 2$,
$\lim_{n \to +\infty} |P(k, k + 1, f_n)| = +\infty$. -/
theorem tendsto_ncard_discontSetIco_atTop {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n => (discontSetIco (k : ℝ) ((k : ℝ) + 1) n).ncard) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 1, fun n hn => ?_⟩
  exact le_trans (le_max_left b 1)
    (le_trans hn (le_ncard_discontSetIco hk (le_trans (le_max_right b 1) hn)))

/-- Boundary case $k = 1$ for Subsection 3.2 Theorem (`main.tex` line 445):
$P(1, 2, f_n) = \{1\}$ and $|P(1, 2, f_n)| = 1$ for every $n \ge 1$. -/
theorem discontSetIco_one_two_eq {n : ℕ} (hn : 1 ≤ n) :
    discontSetIco 1 2 n = {1} ∧ (discontSetIco 1 2 n).ncard = 1 := by
  have hset : discontSetIco 1 2 n = {1} := by
    ext x
    simp only [mem_discontSetIco_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdisc, hx1, hx2⟩
      by_contra hne
      have hgt : 1 < x := lt_of_le_of_ne hx1 (Ne.symm hne)
      exact not_mem_discontSet_of_const_on_Ioo (n := n) (a := 1) (b := 2) (z := 1)
        ⟨hgt, hx2⟩ (fun y hy => nestedFloor_eq_one_of_Ico_one_two n ⟨hy.1.le, hy.2⟩) hdisc
    · rintro rfl
      exact ⟨by simpa using nat_mem_discontSet (k := 1) (by omega) hn,
        ⟨le_rfl, by norm_num⟩⟩
  refine ⟨hset, ?_⟩
  rw [hset, Set.ncard_singleton]

/-- Counterexample at $k = 1$ to the literal $\forall k \in \mathbb{Z}^+$ statement of
Subsection 3.2 Theorem (`main.tex` lines 444–450): $|P(1, 2, f_n)|$ does not tend to
$+\infty$ as $n \to \infty$, since $|P(1, 2, f_n)| = 1$ for all $n \ge 1$. -/
theorem not_tendsto_ncard_discontSetIco_one_atTop :
    ¬ Tendsto (fun n => (discontSetIco (1 : ℝ) ((1 : ℝ) + 1) n).ncard) atTop atTop := by
  intro h
  rw [tendsto_atTop_atTop] at h
  obtain ⟨N, hN⟩ := h 2
  have h1 : (discontSetIco (1 : ℝ) ((1 : ℝ) + 1) (max N 1)).ncard = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact (discontSetIco_one_two_eq (n := max N 1) (le_max_right N 1)).2
  have h2 := hN (max N 1) (le_max_left N 1)
  omega

/-! ### Subsection 3.3: Explicit $f_3$ examples and Conjecture `conj7`
(`main.tex` lines 361–372, 527–592) -/

/-- On each open subinterval $(k + i / k, k + (i + 1) / k)$,
$f_3(x) = \lfloor (k^2 + i) x \rfloor$. -/
theorem nestedFloor_three_eq_on_Ioo {k i : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    ∀ x ∈ Set.Ioo ((k : ℝ) + (i : ℝ) / (k : ℝ)) ((k : ℝ) + ((i : ℝ) + 1) / (k : ℝ)),
      nestedFloor 3 x = ⌊x * ((k ^ 2 + i : ℕ) : ℝ)⌋ := by
  intro x hx
  have hf2 := nestedFloor_two_eq_on_Ico hk hi x ⟨hx.1.le, hx.2⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, nestedFloor_succ, hf2, Int.cast_natCast]

/-- Subsection 3.3 Mathematica example (`main.tex` lines 529–536):
$P(2, 3, f_3) = \{2, 9/4, 5/2, 13/5, 14/5\}$. -/
theorem discontSetIco_two_three_three :
    discontSetIco 2 3 3 = {2, 9 / 4, 5 / 2, 13 / 5, 14 / 5} := by
  ext x
  simp only [mem_discontSetIco_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hdisc, hx2, hx3⟩
    by_contra hnotin
    push Not at hnotin
    obtain ⟨hne2, hne94, hne52, hne135, hne145⟩ := hnotin
    by_cases hlt52 : x < 5 / 2
    · by_cases hlt94 : x < 9 / 4
      · refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := 2) (b := 9 / 4) (z := 8)
          ⟨lt_of_le_of_ne hx2 (Ne.symm hne2), hlt94⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 0) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
      · refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := 9 / 4) (b := 5 / 2) (z := 9)
          ⟨lt_of_le_of_ne (le_of_not_gt hlt94) (Ne.symm hne94), hlt52⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 0) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    · have hgt52 : 5 / 2 < x := lt_of_le_of_ne (le_of_not_gt hlt52) (Ne.symm hne52)
      by_cases hlt135 : x < 13 / 5
      · refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := 5 / 2) (b := 13 / 5) (z := 12)
          ⟨hgt52, hlt135⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
      · by_cases hlt145 : x < 14 / 5
        · refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := 13 / 5) (b := 14 / 5) (z := 13)
            ⟨lt_of_le_of_ne (le_of_not_gt hlt135) (Ne.symm hne135), hlt145⟩ (fun y hy => ?_) hdisc
          have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
            ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
          rw [hf3]
          exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        · refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := 14 / 5) (b := 3) (z := 14)
            ⟨lt_of_le_of_ne (le_of_not_gt hlt145) (Ne.symm hne145), hx3⟩ (fun y hy => ?_) hdisc
          have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
            ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
          rw [hf3]
          exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by simpa using nat_mem_discontSet (k := 2) (by omega) (by omega),
        ⟨le_rfl, by norm_num⟩⟩
    · refine ⟨mem_discontSet_of_tendsto_ne (by norm_num) (L₁ := 8) (L₂ := 9) ?_ ?_ (by norm_num),
        ⟨by norm_num, by norm_num⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (2 : ℝ) < 9 / 4 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 0) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 0 : ℕ) : ℝ)⌋ = 8 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (9 / 4 : ℝ) < 5 / 2 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 0) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 0 : ℕ) : ℝ)⌋ = 9 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num
    · have hmem2 : (5 / 2 : ℝ) ∈ discontSet 2 := by
        rw [discontSet_two_eq]
        exact ⟨2, 1, by omega, by omega, by norm_num⟩
      exact ⟨discontSet_subset_succ (by omega) hmem2, ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨mem_discontSet_of_tendsto_ne (by norm_num) (L₁ := 12) (L₂ := 13) ?_ ?_ (by norm_num),
        ⟨by norm_num, by norm_num⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (5 / 2 : ℝ) < 13 / 5 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 1 : ℕ) : ℝ)⌋ = 12 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (13 / 5 : ℝ) < 14 / 5 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 1 : ℕ) : ℝ)⌋ = 13 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num
    · refine ⟨mem_discontSet_of_tendsto_ne (by norm_num) (L₁ := 13) (L₂ := 14) ?_ ?_ (by norm_num),
        ⟨by norm_num, by norm_num⟩⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (13 / 5 : ℝ) < 14 / 5 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 1 : ℕ) : ℝ)⌋ = 13 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (14 / 5 : ℝ) < 3 by norm_num)] with y hy
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 2) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [nestedFloorReal_def, hf3]
        have hfl : ⌊y * ((2 ^ 2 + 1 : ℕ) : ℝ)⌋ = 14 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hfl]; norm_num

/-- Subsection 3.2 comparison example (`main.tex` lines 361–372):
$P(3, 4, f_2) = \{3, 3 + 1/3, 3 + 2/3\} \subsetneq P(3, 4, f_3)$ and
$|P(3, 4, f_2)| < |P(3, 4, f_3)|$. -/
theorem discontSetIco_three_four_two_and_three :
    discontSetIco 3 4 2 = {3, 3 + 1 / 3, 3 + 2 / 3} ∧
    discontSetIco 3 4 3 =
      {3, 3 + 1 / 9, 3 + 2 / 9, 3 + 1 / 3, 3 + 2 / 5, 3 + 1 / 2,
        3 + 3 / 5, 3 + 2 / 3, 3 + 8 / 11, 3 + 9 / 11, 3 + 10 / 11} ∧
    discontSetIco 3 4 2 ⊂ discontSetIco 3 4 3 ∧
    (discontSetIco 3 4 2).ncard < (discontSetIco 3 4 3).ncard := by
  have hP2 : discontSetIco 3 4 2 = {3, 3 + 1 / 3, 3 + 2 / 3} := by
    have h3 : discontSetIco (3 : ℝ) ((3 : ℝ) + 1) 2 =
        {x : ℝ | ∃ r : ℕ, r < 3 ∧ x = 3 + (r : ℝ) / 3} := by
      simpa using discontSetIco_two_nat_eq (k := 3) (by omega)
    norm_num at h3
    rw [h3]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩
      interval_cases r <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by norm_num⟩
      · exact ⟨1, by omega, by norm_num⟩
      · exact ⟨2, by omega, by norm_num⟩
  have hP3 : discontSetIco 3 4 3 =
      {3, 3 + 1 / 9, 3 + 2 / 9, 3 + 1 / 3, 3 + 2 / 5, 3 + 1 / 2,
        3 + 3 / 5, 3 + 2 / 3, 3 + 8 / 11, 3 + 9 / 11, 3 + 10 / 11} := by
    ext x
    simp only [mem_discontSetIco_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdisc, hx3, hx4⟩
      by_contra hnotin
      push Not at hnotin
      obtain ⟨h3, h19, h29, h13, h25, h12, h35, h23, h811, h911, h1011⟩ := hnotin
      have hconst_i0 : ∀ (a b : ℝ) (z : ℤ), 3 ≤ a → b ≤ 3 + 1 / 3 → a < x → x < b →
          (∀ y ∈ Set.Ioo a b, (z : ℝ) ≤ y * 9 ∧ y * 9 < (z : ℝ) + 1) → False := by
        intro a b z ha hb hax hxb hbounds
        refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := a) (b := b) (z := z)
          ⟨hax, hxb⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := 0) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        have hmul : ⌊y * ((3 ^ 2 + 0 : ℕ) : ℝ)⌋ = z :=
          Int.floor_eq_iff.mpr (by simpa using hbounds y hy)
        exact hmul
      have hconst_i1 : ∀ (a b : ℝ) (z : ℤ), 3 + 1 / 3 ≤ a → b ≤ 3 + 2 / 3 → a < x → x < b →
          (∀ y ∈ Set.Ioo a b, (z : ℝ) ≤ y * 10 ∧ y * 10 < (z : ℝ) + 1) → False := by
        intro a b z ha hb hax hxb hbounds
        refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := a) (b := b) (z := z)
          ⟨hax, hxb⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := 1) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        have hmul : ⌊y * ((3 ^ 2 + 1 : ℕ) : ℝ)⌋ = z :=
          Int.floor_eq_iff.mpr (by simpa using hbounds y hy)
        exact hmul
      have hconst_i2 : ∀ (a b : ℝ) (z : ℤ), 3 + 2 / 3 ≤ a → b ≤ 4 → a < x → x < b →
          (∀ y ∈ Set.Ioo a b, (z : ℝ) ≤ y * 11 ∧ y * 11 < (z : ℝ) + 1) → False := by
        intro a b z ha hb hax hxb hbounds
        refine not_mem_discontSet_of_const_on_Ioo (n := 3) (a := a) (b := b) (z := z)
          ⟨hax, hxb⟩ (fun y hy => ?_) hdisc
        have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := 2) (by omega) (by omega) y
          ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
        rw [hf3]
        have hmul : ⌊y * ((3 ^ 2 + 2 : ℕ) : ℝ)⌋ = z :=
          Int.floor_eq_iff.mpr (by simpa using hbounds y hy)
        exact hmul
      by_cases c13 : x < 3 + 1 / 3
      · by_cases c19 : x < 3 + 1 / 9
        · exact hconst_i0 3 (3 + 1 / 9) 27 (by norm_num) (by norm_num)
            (lt_of_le_of_ne hx3 (Ne.symm h3)) c19
            (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
        · by_cases c29 : x < 3 + 2 / 9
          · exact hconst_i0 (3 + 1 / 9) (3 + 2 / 9) 28 (by norm_num) (by norm_num)
              (lt_of_le_of_ne (le_of_not_gt c19) (Ne.symm h19)) c29
              (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          · exact hconst_i0 (3 + 2 / 9) (3 + 1 / 3) 29 (by norm_num) (by norm_num)
              (lt_of_le_of_ne (le_of_not_gt c29) (Ne.symm h29)) c13
              (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · have gt13 : 3 + 1 / 3 < x := lt_of_le_of_ne (le_of_not_gt c13) (Ne.symm h13)
        by_cases c23 : x < 3 + 2 / 3
        · by_cases c25 : x < 3 + 2 / 5
          · exact hconst_i1 (3 + 1 / 3) (3 + 2 / 5) 33 (by norm_num) (by norm_num) gt13 c25
              (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          · by_cases c12 : x < 3 + 1 / 2
            · exact hconst_i1 (3 + 2 / 5) (3 + 1 / 2) 34 (by norm_num) (by norm_num)
                (lt_of_le_of_ne (le_of_not_gt c25) (Ne.symm h25)) c12
                (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
            · by_cases c35 : x < 3 + 3 / 5
              · exact hconst_i1 (3 + 1 / 2) (3 + 3 / 5) 35 (by norm_num) (by norm_num)
                  (lt_of_le_of_ne (le_of_not_gt c12) (Ne.symm h12)) c35
                  (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
              · exact hconst_i1 (3 + 3 / 5) (3 + 2 / 3) 36 (by norm_num) (by norm_num)
                  (lt_of_le_of_ne (le_of_not_gt c35) (Ne.symm h35)) c23
                  (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
        · have gt23 : 3 + 2 / 3 < x := lt_of_le_of_ne (le_of_not_gt c23) (Ne.symm h23)
          by_cases c811 : x < 3 + 8 / 11
          · exact hconst_i2 (3 + 2 / 3) (3 + 8 / 11) 40 (by norm_num) (by norm_num) gt23 c811
              (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          · by_cases c911 : x < 3 + 9 / 11
            · exact hconst_i2 (3 + 8 / 11) (3 + 9 / 11) 41 (by norm_num) (by norm_num)
                (lt_of_le_of_ne (le_of_not_gt c811) (Ne.symm h811)) c911
                (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
            · by_cases c1011 : x < 3 + 10 / 11
              · exact hconst_i2 (3 + 9 / 11) (3 + 10 / 11) 42 (by norm_num) (by norm_num)
                  (lt_of_le_of_ne (le_of_not_gt c911) (Ne.symm h911)) c1011
                  (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
              · exact hconst_i2 (3 + 10 / 11) 4 43 (by norm_num) (by norm_num)
                  (lt_of_le_of_ne (le_of_not_gt c1011) (Ne.symm h1011)) hx4
                  (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
    · have hjump3 : ∀ {i : ℕ} {c a b : ℝ} {L₁ L₂ : ℤ},
          i < 3 → 3 + (i : ℝ) / 3 ≤ a → a < c → c < b → b ≤ 3 + ((i : ℝ) + 1) / 3 →
          3 ≤ c → c < 4 → (L₁ : ℝ) ≠ (L₂ : ℝ) →
          (∀ y ∈ Set.Ioo a c, (L₁ : ℝ) ≤ y * ((3 ^ 2 + i : ℕ) : ℝ) ∧
            y * ((3 ^ 2 + i : ℕ) : ℝ) < (L₁ : ℝ) + 1) →
          (∀ y ∈ Set.Ioo c b, (L₂ : ℝ) ≤ y * ((3 ^ 2 + i : ℕ) : ℝ) ∧
            y * ((3 ^ 2 + i : ℕ) : ℝ) < (L₂ : ℝ) + 1) →
          c ∈ discontSet 3 ∧ 3 ≤ c ∧ c < 4 := by
        intro i c a b L₁ L₂ hi ha hac hcb hb hc3 hc4 hne hL₁ hL₂
        refine ⟨mem_discontSet_of_tendsto_ne (by linarith) (L₁ := L₁) (L₂ := L₂) ?_ ?_ hne,
          hc3, hc4⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hac] with y hy
          have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := i) (by omega) hi y
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [nestedFloorReal_def, hf3, Int.floor_eq_iff.mpr (hL₁ y hy)]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hcb] with y hy
          have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := i) (by omega) hi y
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [nestedFloorReal_def, hf3, Int.floor_eq_iff.mpr (hL₂ y hy)]
      have hfrom2 : ∀ y ∈ ({3, 3 + 1 / 3, 3 + 2 / 3} : Set ℝ),
          y ∈ discontSet 3 ∧ 3 ≤ y ∧ y < 4 := by
        intro y hy
        have hy2 : y ∈ discontSetIco 3 4 2 := by rw [hP2]; exact hy
        let hy2' := mem_discontSetIco_iff.mp hy2
        exact ⟨discontSet_subset_succ (by omega) hy2'.1, hy2'.2⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hfrom2 _ (by simp)
      · exact hjump3 (i := 0) (a := 3) (b := 3 + 2 / 9) (L₁ := 27) (L₂ := 28)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hjump3 (i := 0) (a := 3 + 1 / 9) (b := 3 + 1 / 3) (L₁ := 28) (L₂ := 29)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hfrom2 _ (by simp)
      · exact hjump3 (i := 1) (a := 3 + 1 / 3) (b := 3 + 1 / 2) (L₁ := 33) (L₂ := 34)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hjump3 (i := 1) (a := 3 + 2 / 5) (b := 3 + 3 / 5) (L₁ := 34) (L₂ := 35)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hjump3 (i := 1) (a := 3 + 1 / 2) (b := 3 + 2 / 3) (L₁ := 35) (L₂ := 36)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hfrom2 _ (by simp)
      · exact hjump3 (i := 2) (a := 3 + 2 / 3) (b := 3 + 9 / 11) (L₁ := 40) (L₂ := 41)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hjump3 (i := 2) (a := 3 + 8 / 11) (b := 3 + 10 / 11) (L₁ := 41) (L₂ := 42)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
      · exact hjump3 (i := 2) (a := 3 + 9 / 11) (b := 4) (L₁ := 42) (L₂ := 43)
          (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
          (fun y hy => ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩)
  have hsub : discontSetIco 3 4 2 ⊂ discontSetIco 3 4 3 := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨fun x hx => let hx' := mem_discontSetIco_iff.mp hx;
      mem_discontSetIco_iff.mpr ⟨discontSet_subset_succ (by omega) hx'.1, hx'.2⟩, fun heq => ?_⟩
    have h19 : (3 + 1 / 9 : ℝ) ∈ discontSetIco 3 4 3 := by rw [hP3]; simp
    rw [← heq, hP2] at h19
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h19
    norm_num at h19
  exact ⟨hP2, hP3, hsub, Set.ncard_lt_ncard hsub (finite_discontSetIco 3 4 (by omega))⟩

/-- Subsection 3.3 example limit (`main.tex` line 591):
$\lim_{x \to (34 / 10)^-} f_3(x) = 33$. -/
theorem tendsto_nestedFloor_three_thirtyfour_tenths :
    Tendsto (nestedFloorReal 3) (𝓝[<] (34 / 10 : ℝ)) (nhds 33) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (10 / 3 : ℝ) < 34 / 10 by norm_num)] with x hx
  have hf3 := nestedFloor_three_eq_on_Ioo (k := 3) (i := 1) (by omega) (by omega) x
    ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
  rw [nestedFloorReal_def, hf3]
  have hfl : ⌊x * ((3 ^ 2 + 1 : ℕ) : ℝ)⌋ = 33 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
  rw [hfl]; norm_num

/-- Faithful statement of Conjecture `conj7` (`main.tex` lines 537–558) for the discontinuity
set $P(f_3)$ and its jump lengths. Following `main.tex` lines 574–576
($P(f_3) \setminus (P(f_1) \cup P(f_2))$ with $P(f_1) \subset P(f_2)$ from Theorem `t5`),
the ambiguous `main.tex` line 556 expression $P(f_3) \setminus P(f_2) \cap P(f_1)$ is
normalized to `discontSet 3 \ discontSet 2`. -/
@[nolint defsWithUnderscore]
def conjecture7Statement : Prop :=
  (discontSet 3 =
    discontSet 1 ∪ discontSet 2 ∪
      {x : ℝ | ∃ (k i p : ℕ), 1 ≤ k ∧ i < k ∧ p < k ∧
        x = (k : ℝ) + (((k : ℝ) + 1) * (i : ℝ) + (p : ℝ)) / ((k : ℝ) ^ 2 + (i : ℝ))}) ∧
  (∀ k : ℕ, 1 ≤ k → jumpLength (nestedFloorReal 3) (k : ℝ) = (k : ℝ) ^ 2 + (k : ℝ) + 1) ∧
  (∀ k r : ℕ, 1 ≤ k → 1 ≤ r → r < k →
    jumpLength (nestedFloorReal 3) ((k : ℝ) + (r : ℝ) / (k : ℝ)) = (k : ℝ) + 1) ∧
  (∀ x ∈ discontSet 3 \ discontSet 2, jumpLength (nestedFloorReal 3) x = 1)

/-- Unfolding characterization of `conjecture7Statement`. -/
theorem conjecture7Statement_def :
    conjecture7Statement ↔
      (discontSet 3 =
        discontSet 1 ∪ discontSet 2 ∪
          {x : ℝ | ∃ (k i p : ℕ), 1 ≤ k ∧ i < k ∧ p < k ∧
            x = (k : ℝ) +
              (((k : ℝ) + 1) * (i : ℝ) + (p : ℝ)) / ((k : ℝ) ^ 2 + (i : ℝ))}) ∧
      (∀ k : ℕ, 1 ≤ k → jumpLength (nestedFloorReal 3) (k : ℝ) = (k : ℝ) ^ 2 + (k : ℝ) + 1) ∧
      (∀ k r : ℕ, 1 ≤ k → 1 ≤ r → r < k →
        jumpLength (nestedFloorReal 3) ((k : ℝ) + (r : ℝ) / (k : ℝ)) = (k : ℝ) + 1) ∧
      (∀ x ∈ discontSet 3 \ discontSet 2, jumpLength (nestedFloorReal 3) x = 1) := by
  unfold conjecture7Statement
  rfl

/-- Direct disproof of the set equality in Conjecture `conj7` (`main.tex` lines 540–544),
independent of all three jump-length clauses (and hence independent of both the
`main.tex` line 556 typo and the $k = 1$ jump discrepancy at `main.tex` line 548): for
$k = 11, i = 5, p = 10$, the point
$x_0 = 11 + \frac{12 \cdot 5 + 10}{121 + 5} = 11 + \frac{5}{9} \in
(11 + \frac{6}{11}, 11 + \frac{7}{11})$
lies in the conjectured union yet $f_3 \equiv 1467$ near $x_0$, so $x_0 \notin P(f_3)$. -/
theorem conjecture7_set_eq_false :
    discontSet 3 ≠
      discontSet 1 ∪ discontSet 2 ∪
        {x : ℝ | ∃ (k i p : ℕ), 1 ≤ k ∧ i < k ∧ p < k ∧
          x = (k : ℝ) +
            (((k : ℝ) + 1) * (i : ℝ) + (p : ℝ)) / ((k : ℝ) ^ 2 + (i : ℝ))} := by
  intro hset
  let x₀ : ℝ := 11 + (((11 : ℝ) + 1) * 5 + 10) / ((11 : ℝ) ^ 2 + 5)
  have hx₀_in_rhs : x₀ ∈ discontSet 1 ∪ discontSet 2 ∪
      {x : ℝ | ∃ (k i p : ℕ), 1 ≤ k ∧ i < k ∧ p < k ∧
        x = (k : ℝ) + (((k : ℝ) + 1) * (i : ℝ) + (p : ℝ)) / ((k : ℝ) ^ 2 + (i : ℝ))} := by
    refine Or.inr ⟨11, 5, 10, by omega, by omega, by omega, ?_⟩
    dsimp [x₀]
  have hx₀_in_P3 : x₀ ∈ discontSet 3 := by
    rw [hset]
    exact hx₀_in_rhs
  have hx₀_val : x₀ = 104 / 9 := by
    dsimp [x₀]
    norm_num
  have hnot_in_P3 : x₀ ∉ discontSet 3 := by
    rw [hx₀_val]
    refine not_mem_discontSet_of_const_on_Ioo (n := 3)
      (a := (104 / 9 : ℝ) - 1 / 1143) (b := (104 / 9 : ℝ) + 1 / 1143) (z := 1467)
      ⟨by norm_num, by norm_num⟩ ?_
    intro y hy
    have hf3 := nestedFloor_three_eq_on_Ioo (k := 11) (i := 6) (by omega) (by omega) y
      ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
    rw [hf3]
    exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩
  exact hnot_in_P3 hx₀_in_P3

/-- Disproof of Conjecture `conj7` (`main.tex` lines 537–558) via
`conjecture7_set_eq_false`. -/
theorem conjecture7_false : ¬ conjecture7Statement := by
  rintro ⟨hset, _, _, _⟩
  exact conjecture7_set_eq_false hset

end Papers.arxiv_2203_16333

end
