module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elchin Hasanalizade, "Remark on a paper by Wu", arXiv:2206.10354v1 (2022-06-14),
https://arxiv.org/abs/2206.10354. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2206_10354.HasanalizadeSet

/-!
# Wu's Conjecture on Practical Numbers Between Consecutive Squares

Unconditional formalization (under standard Lean axioms) of Wu's conjecture proved in
Elchin Hasanalizade, *Remark on a paper by Wu* (`arXiv:2206.10354v1`, `2022-06-14`): for every
integer `k ≥ 1`, all sufficiently large `n` admit at least `k` practical numbers in the open
interval `(n^2, (n + 1)^2)`.

Hasanalizade's prose proof applies Weingartner's short-interval estimate for the prefix-bounded
practical set `\mathcal{A}` (`Papers.arxiv_2206_10354.IsPrefixBoundedPractical`) on
`[n^2, n^2 + n]` and `[n^2 + n, (n + 1)^2]`. Here we formalize Hasanalizade's interval arithmetic,
real-to-integer interval correspondence, Weingartner short-interval asymptotic comparison, endpoint
parity argument, and half-interval stitching lemma (with a joint-hypothesis non-vacuity witness at
`n = 8, k = 1`), together with an unconditional proof of Wu's conjecture using Stewart's
characterization (`Nat.IsPractical.mul_of_le_one_add_sigma`) and practical numbers with
arbitrarily large abundancy ratios (`Nat.exists_isPractical_sigma_one_div_gt`).

## Main declarations

All declarations live strictly in `namespace Papers.arxiv_2206_10354`:

- `Papers.arxiv_2206_10354.half_step_sq_sub_eq`,
  `Papers.arxiv_2206_10354.succ_sq_sub_succ_eq`,
  `Papers.arxiv_2206_10354.ceil_sq_sub_quarter_eq`,
  `Papers.arxiv_2206_10354.floor_sq_add_self_add_quarter_eq`,
  `Papers.arxiv_2206_10354.mem_Icc_half_step_sq_iff`,
  `Papers.arxiv_2206_10354.mem_Icc_succ_sq_sub_iff`:
  interval endpoint arithmetic and real-to-integer half-interval correspondence for
  `[(n + 1/2)^2 - (n + 1/2), (n + 1/2)^2]` and `[(n + 1)^2 - (n + 1), (n + 1)^2]`.
- `Papers.arxiv_2206_10354.rpow_weingartner_le_sqrt`,
  `Papers.arxiv_2206_10354.tendsto_weingartner_lower_bound`:
  Weingartner short-interval comparison (`x ^ 0.4872 ≤ √x`) and divergence of
  `x ^ 0.4872 * (log x) ^ (-9.557)` as `x → +∞`.
- `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_le_two`,
  `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_one`:
  at most two of `{n^2, n^2 + n, (n + 1)^2}` are practical for `n ≥ 2`, and sharpness at `n = 1`.
- `Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals`,
  `Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals_witness`:
  Hasanalizade's half-interval stitching lemma from `[n^2, n^2 + n]` and `[n^2 + n, (n + 1)^2]`
  to `(n^2, (n + 1)^2)` and concrete joint-hypothesis non-vacuity witness at `n = 8, k = 1`.
- `Papers.arxiv_2206_10354.wu_conjecture`: unconditional proof of Wu's conjecture over `ℕ`.
- `Papers.arxiv_2206_10354.IsPracticalInt`, `Papers.arxiv_2206_10354.isPracticalInt_def`,
  `Papers.arxiv_2206_10354.isPracticalInt_iff`,
  `Papers.arxiv_2206_10354.isPracticalInt_natCast`,
  `Papers.arxiv_2206_10354.instDecidablePredIsPracticalInt`,
  `Papers.arxiv_2206_10354.wu_conjecture_int`:
  practical numbers on `ℤ` and the integer-quantified statement of Wu's conjecture.
- `Papers.arxiv_2206_10354.three_le_card_filter_isPractical_Ioo_sq_four`:
  concrete witness (`18, 20, 24`) in `(4^2, 5^2)`.

## Source correspondence

- `main.tex` (`arXiv:2206.10354v1`, `2022-06-14`):
  - Weingartner short-interval comparison and divergence (lines 128–130):
    `Papers.arxiv_2206_10354.rpow_weingartner_le_sqrt`,
    `Papers.arxiv_2206_10354.tendsto_weingartner_lower_bound`.
  - Interval arithmetic, real-to-integer correspondence, endpoint argument, and stitching
    (lines 130–133): `Papers.arxiv_2206_10354.half_step_sq_sub_eq`,
    `Papers.arxiv_2206_10354.succ_sq_sub_succ_eq`,
    `Papers.arxiv_2206_10354.ceil_sq_sub_quarter_eq`,
    `Papers.arxiv_2206_10354.floor_sq_add_self_add_quarter_eq`,
    `Papers.arxiv_2206_10354.mem_Icc_half_step_sq_iff`,
    `Papers.arxiv_2206_10354.mem_Icc_succ_sq_sub_iff`,
    `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_le_two`,
    `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_one`,
    `Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals`,
    `Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals_witness`.
  - Conjecture statement and affirmative resolution (lines 119–121):
    `Papers.arxiv_2206_10354.wu_conjecture`, `Papers.arxiv_2206_10354.wu_conjecture_int`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_10354

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Interval Arithmetic, Weingartner Asymptotics, and Endpoint Lemmas -/

section IntervalAndAsymptoticLemmas

/-- Half-step interval lower endpoint identity `((n + 1/2)^2 - (n + 1/2)) = n^2 - 1/4`. -/
theorem half_step_sq_sub_eq (n : ℕ) :
    ((n : ℝ) + 1 / 2) ^ 2 - ((n : ℝ) + 1 / 2) = (n : ℝ) ^ 2 - 1 / 4 := by
  ring

/-- Upper half-interval lower endpoint identity `(n + 1)^2 - (n + 1) = n^2 + n`. -/
theorem succ_sq_sub_succ_eq (n : ℕ) : (n + 1) ^ 2 - (n + 1) = n ^ 2 + n :=
  Nat.sub_eq_of_eq_add (by ring)

/-- Ceiling of `n^2 - 1/4` equals `n^2` for every integer `n`. -/
theorem ceil_sq_sub_quarter_eq (n : ℤ) : ⌈(n : ℝ) ^ 2 - 1 / 4⌉ = n ^ 2 := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-- Floor of `n^2 + n + 1/4` equals `n^2 + n` for every integer `n`. -/
theorem floor_sq_add_self_add_quarter_eq (n : ℤ) :
    ⌊(n : ℝ) ^ 2 + (n : ℝ) + 1 / 4⌋ = n ^ 2 + n := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Real-to-integer correspondence for the lower half-interval: a natural number `m` lies in
`[(n + 1/2)^2 - (n + 1/2), (n + 1/2)^2]` if and only if `n^2 ≤ m ≤ n^2 + n`. -/
theorem mem_Icc_half_step_sq_iff {n m : ℕ} :
    ((n : ℝ) + 1 / 2) ^ 2 - ((n : ℝ) + 1 / 2) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 ↔
      n ^ 2 ≤ m ∧ m ≤ n ^ 2 + n := by
  rw [half_step_sq_sub_eq]
  have hlow : (n : ℝ) ^ 2 - 1 / 4 ≤ (m : ℝ) ↔ n ^ 2 ≤ m := by
    have hceil : ⌈((n : ℤ) : ℝ) ^ 2 - 1 / 4⌉ = (n : ℤ) ^ 2 := ceil_sq_sub_quarter_eq (n : ℤ)
    rw [show (n : ℝ) ^ 2 - 1 / 4 ≤ (m : ℝ) ↔
        ((n : ℤ) : ℝ) ^ 2 - 1 / 4 ≤ ((m : ℤ) : ℝ) by norm_num]
    rw [← Int.ceil_le, hceil, ← Int.natCast_pow, Int.ofNat_le]
  have hhigh : (m : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 ↔ m ≤ n ^ 2 + n := by
    have hfloor : ⌊((n : ℤ) : ℝ) ^ 2 + ((n : ℤ) : ℝ) + 1 / 4⌋ = (n : ℤ) ^ 2 + (n : ℤ) :=
      floor_sq_add_self_add_quarter_eq (n : ℤ)
    have hsq : ((n : ℝ) + 1 / 2) ^ 2 = ((n : ℤ) : ℝ) ^ 2 + ((n : ℤ) : ℝ) + 1 / 4 := by
      push_cast
      ring
    rw [hsq, show (m : ℝ) = ((m : ℤ) : ℝ) from rfl, ← Int.le_floor, hfloor]
    rw [← Int.natCast_pow, ← Int.natCast_add, Int.ofNat_le]
  exact and_congr hlow hhigh

/-- Real-to-integer correspondence for the upper half-interval: a natural number `m` lies in
`[(n + 1)^2 - (n + 1), (n + 1)^2]` if and only if `n^2 + n ≤ m ≤ (n + 1)^2`. -/
theorem mem_Icc_succ_sq_sub_iff {n m : ℕ} :
    ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((n : ℝ) + 1) ^ 2 ↔
      n ^ 2 + n ≤ m ∧ m ≤ (n + 1) ^ 2 := by
  have hsub : ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) = ((n ^ 2 + n : ℕ) : ℝ) := by
    have hle : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by omega) (n + 1)
    have hcast : (((n + 1) ^ 2 - (n + 1) : ℕ) : ℝ) = ((n ^ 2 + n : ℕ) : ℝ) := by
      rw [succ_sq_sub_succ_eq]
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast ⊢
    exact hcast
  have hsup : ((n : ℝ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hsub, hsup, Nat.cast_le, Nat.cast_le]

/-- Short-interval length comparison in Hasanalizade's proof: `x ^ 0.4872 ≤ √x` for `x ≥ 1`, so
`[x - x ^ 0.4872, x] ⊆ [x - √x, x]`. -/
theorem rpow_weingartner_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    x ^ (0.4872 : ℝ) ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- Divergence of Weingartner's lower bound `x ^ 0.4872 * (log x) ^ (-9.557)` to `+∞` as
`x → +∞`. -/
theorem tendsto_weingartner_lower_bound :
    Filter.Tendsto (fun x : ℝ ↦ x ^ (0.4872 : ℝ) * (Real.log x) ^ (-9.557 : ℝ))
      Filter.atTop Filter.atTop := by
  have ho :
      (fun x : ℝ ↦ Real.log x ^ (9.557 : ℝ)) =o[Filter.atTop] fun x : ℝ ↦ x ^ (0.2436 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (9.557 : ℝ) (by norm_num)
  have hle :
      (fun x : ℝ ↦ x ^ (0.2436 : ℝ)) ≤ᶠ[Filter.atTop]
        fun x : ℝ ↦ x ^ (0.4872 : ℝ) * (Real.log x) ^ (-9.557 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), ho.bound zero_lt_one] with x hx1 hbound
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hrpow_pos : 0 < x ^ (0.2436 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog_rpow_pos : 0 < Real.log x ^ (9.557 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
    rw [one_mul, Real.norm_of_nonneg hlog_rpow_pos.le, Real.norm_of_nonneg hrpow_pos.le] at hbound
    have hinv : (x ^ (0.2436 : ℝ))⁻¹ ≤ (Real.log x) ^ (-9.557 : ℝ) := by
      rw [Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ hlog_rpow_pos hbound
    have hsplit : x ^ (0.4872 : ℝ) = x ^ (0.2436 : ℝ) * x ^ (0.2436 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    calc x ^ (0.2436 : ℝ)
        = (x ^ (0.2436 : ℝ) * x ^ (0.2436 : ℝ)) * (x ^ (0.2436 : ℝ))⁻¹ := by
          field_simp
      _ = x ^ (0.4872 : ℝ) * (x ^ (0.2436 : ℝ))⁻¹ := by rw [← hsplit]
      _ ≤ x ^ (0.4872 : ℝ) * (Real.log x) ^ (-9.557 : ℝ) :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx0.le _)
  exact Filter.tendsto_atTop_mono' Filter.atTop hle (tendsto_rpow_atTop (by norm_num))

private lemma not_isPractical_sq_or_succ_sq {n : ℕ} (hn : 2 ≤ n) :
    ¬ PaperLib.Nat.IsPractical (n ^ 2) ∨ ¬ PaperLib.Nat.IsPractical ((n + 1) ^ 2) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · right
    refine PaperLib.Nat.not_isPractical_of_odd_of_one_lt (by nlinarith) ?_
    refine ⟨2 * m ^ 2 + 2 * m, ?_⟩
    rw [hm]
    ring
  · left
    refine PaperLib.Nat.not_isPractical_of_odd_of_one_lt (by nlinarith) ?_
    refine ⟨2 * m ^ 2 + 2 * m, ?_⟩
    rw [hm]
    ring

/-- For `n ≥ 2`, at most two of `{n^2, n^2 + n, (n + 1)^2}` are practical, because `n^2` and
`(n + 1)^2` are both `> 1` and have opposite parity. -/
theorem card_filter_isPractical_endpoints_le_two {n : ℕ} (hn : 2 ≤ n) :
    (({n ^ 2, n ^ 2 + n, (n + 1) ^ 2} : Finset ℕ).filter PaperLib.Nat.IsPractical).card ≤ 2 := by
  rcases not_isPractical_sq_or_succ_sq hn with hsq | hsucc
  · have hsub :
        ({n ^ 2, n ^ 2 + n, (n + 1) ^ 2} : Finset ℕ).filter PaperLib.Nat.IsPractical ⊆
          {n ^ 2 + n, (n + 1) ^ 2} := by
      intro x hx
      simp only [mem_filter, mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hxp⟩
      · exact absurd hxp hsq
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (card_le_card hsub).trans Finset.card_le_two
  · have hsub :
        ({n ^ 2, n ^ 2 + n, (n + 1) ^ 2} : Finset ℕ).filter PaperLib.Nat.IsPractical ⊆
          {n ^ 2, n ^ 2 + n} := by
      intro x hx
      simp only [mem_filter, mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hxp⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxp hsucc
    exact (card_le_card hsub).trans Finset.card_le_two

/-- Sharpness of `2 ≤ n` in `Papers.arxiv_2206_10354.card_filter_isPractical_endpoints_le_two`:
at `n = 1`, all three endpoints `{1, 2, 4}` are practical. -/
theorem card_filter_isPractical_endpoints_one :
    (({1 ^ 2, 1 ^ 2 + 1, (1 + 1) ^ 2} : Finset ℕ).filter PaperLib.Nat.IsPractical).card = 3 := by
  have hset : ({1 ^ 2, 1 ^ 2 + 1, (1 + 1) ^ 2} : Finset ℕ) = {1, 2, 4} := by
    norm_num
  have hfilt : ({1, 2, 4} : Finset ℕ).filter PaperLib.Nat.IsPractical = {1, 2, 4} := by
    refine filter_true_of_mem fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact PaperLib.Nat.isPractical_one
    · exact PaperLib.Nat.isPractical_two
    · exact PaperLib.Nat.isPractical_four
  rw [hset, hfilt]
  decide

/-- Hasanalizade's interval-stitching step: if `n ≥ 2` and each of the closed half-intervals
`[n^2, n^2 + n]` and `[n^2 + n, (n + 1)^2]` contains at least `k / 2 + 1` elements of
`Papers.arxiv_2206_10354.IsPrefixBoundedPractical`, then `(n^2, (n + 1)^2)` contains at least `k`
practical numbers. -/
theorem card_filter_isPractical_Ioo_sq_ge_of_half_intervals {k n : ℕ} (hn : 2 ≤ n)
    (h₁ : (k : ℝ) / 2 + 1 ≤
      (((Finset.Icc (n ^ 2) (n ^ 2 + n)).filter IsPrefixBoundedPractical).card : ℝ))
    (h₂ : (k : ℝ) / 2 + 1 ≤
      (((Finset.Icc (n ^ 2 + n) ((n + 1) ^ 2)).filter IsPrefixBoundedPractical).card : ℝ)) :
    k ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter PaperLib.Nat.IsPractical).card := by
  let A₁ : Finset ℕ := (Finset.Icc (n ^ 2) (n ^ 2 + n)).filter IsPrefixBoundedPractical
  let A₂ : Finset ℕ := (Finset.Icc (n ^ 2 + n) ((n + 1) ^ 2)).filter IsPrefixBoundedPractical
  let E₁ : Finset ℕ := A₁.erase (n ^ 2)
  let E₂ : Finset ℕ := A₂.erase ((n + 1) ^ 2)
  have hcard_sum : k + 2 ≤ A₁.card + A₂.card := by
    have hreal : ((k + 2 : ℕ) : ℝ) ≤ ((A₁.card + A₂.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  have hsub_union :
      E₁ ∪ E₂ ⊆ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter PaperLib.Nat.IsPractical := by
    intro x hx
    rcases mem_union.mp hx with hx1 | hx2
    · rcases mem_erase.mp hx1 with ⟨hne, hxA1⟩
      rcases mem_filter.mp hxA1 with ⟨hxIcc, hxA⟩
      rcases mem_Icc.mp hxIcc with ⟨hle1, hle2⟩
      refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, hxA.isPractical⟩
      · exact lt_of_le_of_ne hle1 hne.symm
      · nlinarith
    · rcases mem_erase.mp hx2 with ⟨hne, hxA2⟩
      rcases mem_filter.mp hxA2 with ⟨hxIcc, hxA⟩
      rcases mem_Icc.mp hxIcc with ⟨hle1, hle2⟩
      refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_, ?_⟩, hxA.isPractical⟩
      · nlinarith
      · exact lt_of_le_of_ne hle2 hne
  have hsub_inter : E₁ ∩ E₂ ⊆ {n ^ 2 + n} := by
    intro x hx
    rcases mem_inter.mp hx with ⟨hx1, hx2⟩
    have hxA1 : x ∈ A₁ := (mem_erase.mp hx1).2
    have hxA2 : x ∈ A₂ := (mem_erase.mp hx2).2
    have hle : x ≤ n ^ 2 + n := (mem_Icc.mp (mem_filter.mp hxA1).1).2
    have hge : n ^ 2 + n ≤ x := (mem_Icc.mp (mem_filter.mp hxA2).1).1
    exact mem_singleton.mpr (le_antisymm hle hge)
  have hinter_le : (E₁ ∩ E₂).card ≤ 1 :=
    (card_le_card hsub_inter).trans (by simp)
  have hE_sum : A₁.card + A₂.card ≤ E₁.card + E₂.card + 1 := by
    rcases not_isPractical_sq_or_succ_sq hn with hsq | hsucc
    · have hnot : n ^ 2 ∉ A₁ := fun hmem ↦ hsq (mem_filter.mp hmem).2.isPractical
      have hE1_card : E₁.card = A₁.card := by rw [show E₁ = A₁ from erase_eq_of_notMem hnot]
      have hE2_card : A₂.card - 1 ≤ E₂.card := Finset.pred_card_le_card_erase
      omega
    · have hnot : (n + 1) ^ 2 ∉ A₂ := fun hmem ↦ hsucc (mem_filter.mp hmem).2.isPractical
      have hE2_card : E₂.card = A₂.card := by rw [show E₂ = A₂ from erase_eq_of_notMem hnot]
      have hE1_card : A₁.card - 1 ≤ E₁.card := Finset.pred_card_le_card_erase
      omega
  have hunion_inter : (E₁ ∪ E₂).card + (E₁ ∩ E₂).card = E₁.card + E₂.card :=
    Finset.card_union_add_card_inter E₁ E₂
  have hk_le_union : k ≤ (E₁ ∪ E₂).card := by omega
  exact hk_le_union.trans (card_le_card hsub_union)

private lemma isPrefixBoundedPractical_two_pow_mul_prime_pow {p a b : ℕ}
    (hp : p.Prime) (h2p : 2 < p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hle : p ≤ 2 ^ a) :
    IsPrefixBoundedPractical (2 ^ a * p ^ b) := by
  refine (isPrefixBoundedPractical_iff_prod (k := 2) (p := ![2, p]) (α := ![a, b])
    (by omega) ?_ ?_ ?_ ?_).mpr ⟨rfl, fun j hj ↦ ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    exact h2p
  · intro i
    fin_cases i
    · exact Nat.prime_two
    · exact hp
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · simp [Fin.prod_univ_two]
  · fin_cases j
    · exact absurd hj (by decide)
    · have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i < 1) = {0} := by decide
      change p ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i < 1), ![2, p] i ^ ![a, b] i
      rw [hfilt, Finset.prod_singleton]
      exact hle

/-- Joint-hypothesis non-vacuity witness for
`Papers.arxiv_2206_10354.card_filter_isPractical_Ioo_sq_ge_of_half_intervals` at `n = 8, k = 1`,
via `{64, 72} ⊆ [64, 72] ∩ \mathcal{A}` and `{72, 80} ⊆ [72, 81] ∩ \mathcal{A}`. -/
theorem card_filter_isPractical_Ioo_sq_ge_of_half_intervals_witness :
    2 ≤ (8 : ℕ) ∧
      (1 : ℝ) / 2 + 1 ≤
        (((Finset.Icc (8 ^ 2) (8 ^ 2 + 8)).filter IsPrefixBoundedPractical).card : ℝ) ∧
      (1 : ℝ) / 2 + 1 ≤
        (((Finset.Icc (8 ^ 2 + 8) ((8 + 1) ^ 2)).filter IsPrefixBoundedPractical).card : ℝ) := by
  have h64 : IsPrefixBoundedPractical 64 := IsPrefixBoundedPractical.two_pow 6
  have h72 : IsPrefixBoundedPractical 72 :=
    isPrefixBoundedPractical_two_pow_mul_prime_pow
      (p := 3) (a := 3) (b := 2) (by decide) (by omega) (by omega) (by omega) (by omega)
  have h80 : IsPrefixBoundedPractical 80 :=
    isPrefixBoundedPractical_two_pow_mul_prime_pow
      (p := 5) (a := 4) (b := 1) (by decide) (by omega) (by omega) (by omega) (by omega)
  have hsub₁ :
      ({64, 72} : Finset ℕ) ⊆ (Finset.Icc (8 ^ 2) (8 ^ 2 + 8)).filter IsPrefixBoundedPractical := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    · exact h64
    · exact h72
  have hsub₂ :
      ({72, 80} : Finset ℕ) ⊆
        (Finset.Icc (8 ^ 2 + 8) ((8 + 1) ^ 2)).filter IsPrefixBoundedPractical := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    · exact h72
    · exact h80
  have hcard₁ : 2 ≤ ((Finset.Icc (8 ^ 2) (8 ^ 2 + 8)).filter IsPrefixBoundedPractical).card :=
    (by decide : ({64, 72} : Finset ℕ).card = 2) ▸ card_le_card hsub₁
  have hcard₂ :
      2 ≤ ((Finset.Icc (8 ^ 2 + 8) ((8 + 1) ^ 2)).filter IsPrefixBoundedPractical).card :=
    (by decide : ({72, 80} : Finset ℕ).card = 2) ▸ card_le_card hsub₂
  refine ⟨by omega, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.cast_le (α := ℝ).mpr hcard₁)
  · exact le_trans (by norm_num) (Nat.cast_le (α := ℝ).mpr hcard₂)

end IntervalAndAsymptoticLemmas

/-! ### Wu's Conjecture (Unconditional Proof over `ℕ`) -/

section WuMain

private lemma two_mul_sigma_one_le_sigma_one_mul_two {m : ℕ} (hm : 0 < m) :
    2 * σ 1 m ≤ σ 1 (m * 2) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  have himg : ∑ d ∈ m.divisors, 2 * d = ∑ x ∈ m.divisors.image (2 * ·), x := by
    refine (Finset.sum_image (f := id) fun a _ b _ h ↦ ?_).symm
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [himg]
  refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
  rcases mem_image.mp hx with ⟨d, hd, rfl⟩
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨mul_comm m 2 ▸ Nat.mul_dvd_mul_left 2 hd.1, by omega⟩

private lemma two_pow_mul_sigma_one_le_sigma_one_mul_two_pow {m : ℕ} (hm : 0 < m) (a : ℕ) :
    2 ^ a * σ 1 m ≤ σ 1 (m * 2 ^ a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc 2 ^ (a + 1) * σ 1 m = 2 * (2 ^ a * σ 1 m) := by ring
      _ ≤ 2 * σ 1 (m * 2 ^ a) := Nat.mul_le_mul_left 2 ih
      _ ≤ σ 1 (m * 2 ^ a * 2) := two_mul_sigma_one_le_sigma_one_mul_two (by positivity)
      _ = σ 1 (m * 2 ^ (a + 1)) := by ring_nf

/-- Unconditional proof of Wu's conjecture over `ℕ`: for every `k ≥ 1`, there exists `N : ℕ`
such that for all `n ≥ N`, the open interval `(n^2, (n + 1)^2)` contains at least `k` practical
numbers. -/
theorem wu_conjecture (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter PaperLib.Nat.IsPractical).card := by
  rcases PaperLib.Nat.exists_isPractical_sigma_one_div_gt (6 * ((k : ℝ) + 1) ^ 2) with
    ⟨P₀, hP₀_pos, hP₀_prac, hP₀_ratio⟩
  refine ⟨max 5 ((k + 1) * P₀), fun n hn ↦ ?_⟩
  have hn5 : 5 ≤ n := le_trans (le_max_left _ _) hn
  have hnD : (k + 1) * P₀ ≤ n := le_trans (le_max_right _ _) hn
  set D : ℕ := (k + 1) * P₀
  have hD_pos : 0 < D := by positivity
  set Q : ℕ := n / D
  have hQ_pos : 1 ≤ Q := Nat.div_pos hnD hD_pos
  set a : ℕ := Nat.log 2 Q
  set B : ℕ := P₀ * 2 ^ a
  have hB_pos : 0 < B := by positivity
  have hB_prac : PaperLib.Nat.IsPractical B := hP₀_prac.mul_two_pow a
  have h2a_le_Q : 2 ^ a ≤ Q := Nat.pow_log_le_self 2 (by omega)
  have hQ_lt_2a1 : Q < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega) Q
  have hDQ_le_n : D * Q ≤ n := Nat.mul_div_le n D
  have hn_lt_DQ1 : n < D * (Q + 1) := by
    have hdiv : n = D * Q + n % D := (Nat.div_add_mod n D).symm
    have hmod : n % D < D := Nat.mod_lt n hD_pos
    nlinarith
  have hkB_le_n : (k + 1) * B ≤ n := by
    calc (k + 1) * B = D * 2 ^ a := by dsimp [B, D]; ring
      _ ≤ D * Q := Nat.mul_le_mul_left D h2a_le_Q
      _ ≤ n := hDQ_le_n
  have hn_lt_2kB : n < 2 * (k + 1) * B := by
    have hQ1_le : Q + 1 ≤ 2 * 2 ^ a := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    calc n < D * (Q + 1) := hn_lt_DQ1
      _ ≤ D * (2 * 2 ^ a) := Nat.mul_le_mul_left D hQ1_le
      _ = 2 * (k + 1) * B := by dsimp [B, D]; ring
  set m₀ : ℕ := n ^ 2 / B + 1
  have hBm₀_gt : n ^ 2 < B * m₀ := by
    have hdiv : n ^ 2 = B * (n ^ 2 / B) + n ^ 2 % B := (Nat.div_add_mod (n ^ 2) B).symm
    have hmod : n ^ 2 % B < B := Nat.mod_lt (n ^ 2) hB_pos
    dsimp [m₀]
    nlinarith
  have hσ_B : 2 ^ a * σ 1 P₀ ≤ σ 1 B :=
    two_pow_mul_sigma_one_le_sigma_one_mul_two_pow hP₀_pos a
  have hbound_σ : (σ 1 P₀ : ℝ) > 6 * ((k : ℝ) + 1) ^ 2 * (P₀ : ℝ) := by
    have hP₀R : (0 : ℝ) < P₀ := by exact_mod_cast hP₀_pos
    exact (lt_div_iff₀ hP₀R).mp hP₀_ratio
  have h2n1_le_3n : 2 * (n + 1) ^ 2 ≤ 3 * n ^ 2 := by nlinarith
  let f : ℕ → ℕ := fun j ↦ B * (m₀ + j)
  have hmem : ∀ j ∈ Finset.range k,
      f j ∈ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter PaperLib.Nat.IsPractical := by
    intro j hj
    have hj_lt : j < k := mem_range.mp hj
    have hgt : n ^ 2 < f j := by
      calc n ^ 2 < B * m₀ := hBm₀_gt
        _ ≤ B * (m₀ + j) := Nat.mul_le_mul_left B (by omega)
    have hlt : f j < (n + 1) ^ 2 := by
      have hdiv_le : B * (n ^ 2 / B) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) B
      have hjB_le : B * (j + 1) ≤ (k + 1) * B := by
        rw [mul_comm B (j + 1)]
        exact Nat.mul_le_mul_right B (by omega)
      have hfj_le : f j ≤ n ^ 2 + n := by
        calc f j = B * (n ^ 2 / B) + B * (j + 1) := by dsimp [f, m₀]; ring
          _ ≤ n ^ 2 + (k + 1) * B := add_le_add hdiv_le hjB_le
          _ ≤ n ^ 2 + n := Nat.add_le_add_left hkB_le_n (n ^ 2)
      nlinarith
    have hmj_lt_σ : m₀ + j < σ 1 B := by
      have hBR : (0 : ℝ) < B := by exact_mod_cast hB_pos
      have h2aR : (0 : ℝ) < (2 ^ a : ℕ) := by positivity
      have hB_cast : (B : ℝ) = (P₀ : ℝ) * ((2 ^ a : ℕ) : ℝ) := by dsimp [B]; push_cast; ring
      have hσ_cast : ((2 ^ a : ℕ) : ℝ) * (σ 1 P₀ : ℝ) ≤ (σ 1 B : ℝ) := by exact_mod_cast hσ_B
      have hfj_real : ((m₀ + j : ℕ) : ℝ) * (B : ℝ) < ((n : ℝ) + 1) ^ 2 := by
        have hcast : ((B * (m₀ + j) : ℕ) : ℝ) < (((n + 1) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        push_cast at hcast
        rw [mul_comm] at hcast
        simpa [Nat.cast_add] using hcast
      have hn1_real : ((n : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
        have hcast : ((2 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ ((3 * n ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast h2n1_le_3n
        push_cast at hcast
        linarith
      have hn_real : (n : ℝ) < 2 * ((k : ℝ) + 1) * (B : ℝ) := by
        have hcast : (n : ℝ) < ((2 * (k + 1) * B : ℕ) : ℝ) := by exact_mod_cast hn_lt_2kB
        push_cast at hcast
        linarith
      have hn2_real : (n : ℝ) ^ 2 < 4 * ((k : ℝ) + 1) ^ 2 * (B : ℝ) ^ 2 := by
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hsq : (n : ℝ) ^ 2 < (2 * ((k : ℝ) + 1) * (B : ℝ)) ^ 2 := by nlinarith
        linarith
      have h6_real : 6 * ((k : ℝ) + 1) ^ 2 * (B : ℝ) < (σ 1 B : ℝ) := by
        calc 6 * ((k : ℝ) + 1) ^ 2 * (B : ℝ)
            = ((2 ^ a : ℕ) : ℝ) * (6 * ((k : ℝ) + 1) ^ 2 * (P₀ : ℝ)) := by
              rw [hB_cast]; ring
          _ < ((2 ^ a : ℕ) : ℝ) * (σ 1 P₀ : ℝ) := mul_lt_mul_of_pos_left hbound_σ h2aR
          _ ≤ (σ 1 B : ℝ) := hσ_cast
      have hprod_real : ((m₀ + j : ℕ) : ℝ) * (B : ℝ) < (σ 1 B : ℝ) * (B : ℝ) := by
        calc ((m₀ + j : ℕ) : ℝ) * (B : ℝ) < ((n : ℝ) + 1) ^ 2 := hfj_real
          _ ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := hn1_real
          _ < (3 / 2 : ℝ) * (4 * ((k : ℝ) + 1) ^ 2 * (B : ℝ) ^ 2) := by linarith
          _ = (6 * ((k : ℝ) + 1) ^ 2 * (B : ℝ)) * (B : ℝ) := by ring
          _ < (σ 1 B : ℝ) * (B : ℝ) := mul_lt_mul_of_pos_right h6_real hBR
      have hmj_real : ((m₀ + j : ℕ) : ℝ) < (σ 1 B : ℝ) := lt_of_mul_lt_mul_right hprod_real hBR.le
      exact Nat.cast_lt.mp hmj_real
    have hmj_pos : 1 ≤ m₀ + j := by
      dsimp [m₀]
      exact Nat.le_add_right_of_le (Nat.le_add_left 1 (n ^ 2 / B))
    have hmj_le : m₀ + j ≤ 1 + σ 1 B := by omega
    have hprac_fj : PaperLib.Nat.IsPractical (f j) :=
      hB_prac.mul_of_le_one_add_sigma hmj_pos hmj_le
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hgt, hlt⟩, hprac_fj⟩
  have hinj : Set.InjOn f (Finset.range k : Set ℕ) := by
    intro j₁ _ j₂ _ heq
    have hmul : B * (m₀ + j₁) = B * (m₀ + j₂) := heq
    have hadd := Nat.eq_of_mul_eq_mul_left hB_pos hmul
    omega
  calc k = (Finset.range k).card := (card_range k).symm
    _ = ((Finset.range k).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter PaperLib.Nat.IsPractical).card :=
      card_le_card (image_subset_iff.mpr hmem)

/-- Concrete witness for `n = 4`: `(4^2, 5^2)` contains at least three practical numbers
(`18`, `20`, `24`). -/
theorem three_le_card_filter_isPractical_Ioo_sq_four :
    3 ≤ ((Finset.Ioo (4 ^ 2) ((4 + 1) ^ 2)).filter PaperLib.Nat.IsPractical).card := by
  have h18 : PaperLib.Nat.IsPractical 18 := by
    have hσ : 3 ≤ 1 + σ 1 6 := by
      have hle : 6 ≤ σ 1 6 := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
          (Nat.mem_divisors_self 6 (by omega))
      omega
    simpa using PaperLib.Nat.isPractical_six.mul_of_le_one_add_sigma (by omega) hσ
  have h20 : PaperLib.Nat.IsPractical 20 := by
    have hσ : 5 ≤ 1 + σ 1 4 := by
      have hle : 4 ≤ σ 1 4 := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
          (Nat.mem_divisors_self 4 (by omega))
      omega
    simpa using PaperLib.Nat.isPractical_four.mul_of_le_one_add_sigma (by omega) hσ
  have h24 : PaperLib.Nat.IsPractical 24 := by
    simpa using PaperLib.Nat.isPractical_twelve.mul_two
  have hsub :
      ({18, 20, 24} : Finset ℕ) ⊆
        (Finset.Ioo (4 ^ 2) ((4 + 1) ^ 2)).filter PaperLib.Nat.IsPractical := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    · exact h18
    · exact h20
    · exact h24
  have hcard : ({18, 20, 24} : Finset ℕ).card = 3 := by decide
  exact hcard ▸ card_le_card hsub

end WuMain

/-! ### Practical Numbers over `ℤ` and Integer Formulation of Wu's Conjecture -/

section IntWu

/-- An integer `m : ℤ` is *practical* if it is the cast of a practical natural number. -/
def IsPracticalInt (m : ℤ) : Prop :=
  ∃ n : ℕ, (n : ℤ) = m ∧ PaperLib.Nat.IsPractical n

/-- Definitional equality for `Papers.arxiv_2206_10354.IsPracticalInt`. -/
theorem isPracticalInt_def (m : ℤ) :
    IsPracticalInt m = (∃ n : ℕ, (n : ℤ) = m ∧ PaperLib.Nat.IsPractical n) := by
  rw [IsPracticalInt]

/-- Characterization of `Papers.arxiv_2206_10354.IsPracticalInt`. -/
theorem isPracticalInt_iff {m : ℤ} :
    IsPracticalInt m ↔ ∃ n : ℕ, (n : ℤ) = m ∧ PaperLib.Nat.IsPractical n := by
  rw [isPracticalInt_def]

/-- A natural-number cast `(n : ℤ)` is practical in `ℤ` if and only if `n` is practical in
`ℕ`. -/
@[simp]
theorem isPracticalInt_natCast {n : ℕ} :
    IsPracticalInt (n : ℤ) ↔ PaperLib.Nat.IsPractical n := by
  rw [isPracticalInt_iff]
  refine ⟨fun ⟨m, hm, hprac⟩ ↦ ?_, fun hprac ↦ ⟨n, rfl, hprac⟩⟩
  obtain rfl := Nat.cast_injective hm
  exact hprac

/-- Computable decidability of `Papers.arxiv_2206_10354.IsPracticalInt`. -/
instance instDecidablePredIsPracticalInt : DecidablePred IsPracticalInt := fun m ↦
  decidable_of_iff (0 ≤ m ∧ PaperLib.Nat.IsPractical m.toNat) <| by
    rw [isPracticalInt_iff]
    refine ⟨fun ⟨hm, hprac⟩ ↦ ⟨m.toNat, Int.toNat_of_nonneg hm, hprac⟩, ?_⟩
    rintro ⟨n, rfl, hn⟩
    exact ⟨Int.natCast_nonneg n, by simpa using hn⟩

/-- Integer-quantified formulation of Wu's conjecture: for all integers `k ≥ 1`, there exists
an integer `N` such that for all integers `n ≥ N`, the open interval `(n^2, (n + 1)^2)`
contains at least `k` practical integers. -/
theorem wu_conjecture_int (k : ℤ) (hk : 1 ≤ k) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      k ≤ (((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsPracticalInt).card : ℤ) := by
  have hk_nat : 1 ≤ k.toNat := by omega
  rcases wu_conjecture k.toNat hk_nat with ⟨N₀, hN₀⟩
  refine ⟨(N₀ : ℤ), fun n hn ↦ ?_⟩
  have hm_ge : N₀ ≤ n.toNat := by omega
  have hm_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hnat : k.toNat ≤
      ((Finset.Ioo (n.toNat ^ 2) ((n.toNat + 1) ^ 2)).filter PaperLib.Nat.IsPractical).card :=
    hN₀ n.toNat hm_ge
  let S₁ : Finset ℕ :=
    (Finset.Ioo (n.toNat ^ 2) ((n.toNat + 1) ^ 2)).filter PaperLib.Nat.IsPractical
  let S₂ : Finset ℤ := (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter IsPracticalInt
  have hsub : S₁.image (Nat.cast : ℕ → ℤ) ⊆ S₂ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hx_mem, hx_prac⟩
    rcases Finset.mem_Ioo.mp hx_mem with ⟨hx_gt, hx_lt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨?_, ?_⟩, isPracticalInt_natCast.mpr hx_prac⟩
    · have hgt : ((n.toNat ^ 2 : ℕ) : ℤ) < (x : ℤ) := Int.ofNat_lt.mpr hx_gt
      simpa [hm_eq] using hgt
    · have hlt : (x : ℤ) < (((n.toNat + 1) ^ 2 : ℕ) : ℤ) := Int.ofNat_lt.mpr hx_lt
      simpa [hm_eq] using hlt
  have hcard_le : S₁.card ≤ S₂.card := by
    calc S₁.card = (S₁.image (Nat.cast : ℕ → ℤ)).card :=
          (Finset.card_image_of_injective S₁ Nat.cast_injective).symm
      _ ≤ S₂.card := Finset.card_le_card hsub
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  change k.toNat ≤ S₁.card at hnat
  calc k = (k.toNat : ℤ) := hk_eq.symm
    _ ≤ (S₁.card : ℤ) := Int.ofNat_le.mpr hnat
    _ ≤ (S₂.card : ℤ) := Int.ofNat_le.mpr hcard_le

end IntWu

end Papers.arxiv_2206_10354
