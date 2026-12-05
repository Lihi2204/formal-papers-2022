module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Raghavendra N. Bhat, "Sequences, Series and Uniform distribution of Square-Prime numbers",
arXiv:2210.04622, https://arxiv.org/abs/2210.04622. Original paper copyright (c) 2022
Raghavendra N. Bhat, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_04622.Counting

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Farey-Like Square-Prime Sequence `SPFarey_x`: Definitions and Möbius Structure (Section 3)

This module formalizes under standard Lean axioms the definition, concrete `X = 50` example,
Big-O growth theorem, and exact Möbius-inversion divisor identities for Section 3 of
`main.tex` (arXiv:2210.04622); the sharp asymptotic density and
Section 3 erratum refutation follow in `Papers.arxiv_2210_04622.SPFareyAsymptotic`.

- `spFareyFinset`, `spFareyCard`: the finite set $\mathrm{SPFarey}_x$ of reduced
  fractions $s_1 / s_2 \in (0, 1)$ with $s_1 < s_2 \le x$, $\gcd(s_1, s_2) = 1$, and
  $s_1, s_2 \in \mathrm{SP}$, together with its cardinality $\mathrm{SPFarey}(x)$.
- **Concrete benchmark** (`spFareyFinset_50_eq`, `spFareyCard_50_eq`):
  $\mathrm{SPFarey}_{50} = \{8/27, 8/45, 20/27, 27/28, 27/32, 27/44, 27/50, 28/45, 32/45, 44/45\}$
  of cardinality $10$.
- **Growth bound** (`spFareyCard_isBigO_sq_div_log_sq`,
  `spFareyCard_isBigO_sq_div_log_sq_literal`):
  $\mathrm{SPFarey}(x) = O(x^2 / (\log x)^2)$ (and hence $O(x^2 / \log(x^2))$).
- **Möbius inversion infrastructure** (`spDivCount`, `two_mul_spFareyCard_eq_sum_moebius`,
  `spSqDivFinset_eq_sum`, `spBadDivCount_le`, `tsum_moebius_div_pow_four`):
  exact reduction $2\,\mathrm{SPFarey}(x) = \sum_{d \le x} \mu(d)\, SP_d(x)^2$, decomposition of
  $SP_d(x)$ into square-divisor and bad-divisor parts, and
  $\sum_{d=1}^\infty \mu(d)/d^4 = 90/\pi^4$.

## Main declarations

- `spFareyFinset`, `spFareyCard`, `spFareyFinset_subset_Ioo`
- `spFareyFinset_50_eq`, `spFareyCard_50_eq`
- `spFareyCard_isBigO_sq_div_log_sq`, `spFareyCard_isBigO_sq_div_log_sq_literal`
- `spDivCount`, `two_mul_spFareyCard_eq_sum_moebius`, `tsum_moebius_div_pow_four`

## Source correspondence

- `main.tex` (arXiv:2210.04622), Section 3 (lines 60–71,
  `Theorem 3.1`, example `SPFarey_{50}`).

## Formalization Notes

See `Papers/arxiv_2210_04622/SPFareyAsymptotic.lean` for the sharp limit and refutation of lines
67–70 of `main.tex`.
-/

public section

open Asymptotics Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2210_04622

/-! ### 1. Definition, Basic Properties, and `X = 50` Example -/

/-- The finite set `SPFarey_x` of rational ratios `(s₁ : ℚ) / s₂` with `s₁ < s₂`,
`Nat.Coprime s₁ s₂`, and `s₁, s₂` SP numbers at most `x`. -/
noncomputable def spFareyFinset (x : ℝ) : Finset ℚ :=
  ((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
    (fun p ↦ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).image (fun p ↦ (p.1 : ℚ) / (p.2 : ℚ))

lemma spFareyFinset_def (x : ℝ) :
    spFareyFinset x =
      ((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
        (fun p ↦ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).image (fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)) := by
  rfl

/-- Cardinality `SPFarey(x)` of `spFareyFinset x`. -/
noncomputable def spFareyCard (x : ℝ) : ℕ :=
  (spFareyFinset x).card

lemma spFareyCard_def (x : ℝ) : spFareyCard x = (spFareyFinset x).card := by
  rfl

@[simp, grind =]
theorem mem_spFareyFinset {x : ℝ} {q : ℚ} :
    q ∈ spFareyFinset x ↔
      ∃ s₁ s₂ : ℕ, s₁ ∈ spLEFinset ⌊x⌋₊ ∧ s₂ ∈ spLEFinset ⌊x⌋₊ ∧
        s₁ < s₂ ∧ Nat.Coprime s₁ s₂ ∧ (s₁ : ℚ) / (s₂ : ℚ) = q := by
  simp only [spFareyFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, hlt, hcop⟩, heq⟩ ↦ ⟨a, b, ha, hb, hlt, hcop, heq⟩,
    fun ⟨a, b, ha, hb, hlt, hcop, heq⟩ ↦ ⟨a, b, ⟨⟨ha, hb⟩, hlt, hcop⟩, heq⟩⟩

/-- Every element of `spFareyFinset x` lies strictly inside `(0, 1)`. -/
theorem spFareyFinset_subset_Ioo (x : ℝ) : (spFareyFinset x : Set ℚ) ⊆ Set.Ioo 0 1 := by
  intro q hq
  rw [Finset.mem_coe, mem_spFareyFinset] at hq
  rcases hq with ⟨s₁, s₂, hs₁, hs₂, hlt, _, rfl⟩
  rw [mem_spLEFinset] at hs₁ hs₂
  have h1 : (0 : ℚ) < (s₁ : ℚ) := by exact_mod_cast hs₁.2.pos
  have h2 : (0 : ℚ) < (s₂ : ℚ) := by exact_mod_cast hs₂.2.pos
  refine ⟨div_pos h1 h2, (div_lt_one h2).mpr ?_⟩
  exact_mod_cast hlt

/-- Exact evaluation at `x = 50` matching the Farey-like SP example. -/
theorem spFareyFinset_50_eq :
    spFareyFinset 50 =
      {8 / 27, 8 / 45, 20 / 27, 27 / 28, 27 / 32,
        27 / 44, 27 / 50, 28 / 45, 32 / 45, 44 / 45} := by
  rw [spFareyFinset_def, show ⌊(50 : ℝ)⌋₊ = 50 by norm_num]
  have hpairs :
      (spLEFinset 50 ×ˢ spLEFinset 50).filter (fun p ↦ p.1 < p.2 ∧ Nat.Coprime p.1 p.2) =
        {(8, 27), (8, 45), (20, 27), (27, 28), (27, 32),
          (27, 44), (27, 50), (28, 45), (32, 45), (44, 45)} := by
    decide
  rw [hpairs]
  ext q
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨8, 27, by tauto, by norm_num⟩
    · exact ⟨8, 45, by tauto, by norm_num⟩
    · exact ⟨20, 27, by tauto, by norm_num⟩
    · exact ⟨27, 28, by tauto, by norm_num⟩
    · exact ⟨27, 32, by tauto, by norm_num⟩
    · exact ⟨27, 44, by tauto, by norm_num⟩
    · exact ⟨27, 50, by tauto, by norm_num⟩
    · exact ⟨28, 45, by tauto, by norm_num⟩
    · exact ⟨32, 45, by tauto, by norm_num⟩
    · exact ⟨44, 45, by tauto, by norm_num⟩

/-! ### 2. Pair-Counting Cardinality Identity and Big-O Growth -/

private lemma rat_div_injOn_coprime (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 0 < p.2 ∧ Nat.Coprime p.1 p.2) :
    Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ)) (S : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  rcases hS p hp with ⟨hp2, hcop_p⟩
  rcases hS q hq with ⟨hq2, hcop_q⟩
  have hp2_ne : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp2.ne'
  have hq2_ne : (q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq2.ne'
  have hmulQ : (p.1 : ℚ) * (q.2 : ℚ) = (q.1 : ℚ) * (p.2 : ℚ) :=
    (div_eq_div_iff hp2_ne hq2_ne).mp heq
  have hmul : p.1 * q.2 = q.1 * p.2 := by exact_mod_cast hmulQ
  have hd1 : p.2 ∣ p.1 * q.2 := by rw [hmul]; exact dvd_mul_left p.2 q.1
  have hd2 : q.2 ∣ q.1 * p.2 := by rw [← hmul]; exact dvd_mul_left q.2 p.1
  have hb1 : p.2 ∣ q.2 := hcop_p.symm.dvd_of_dvd_mul_left hd1
  have hb2 : q.2 ∣ p.2 := hcop_q.symm.dvd_of_dvd_mul_left hd2
  have h2 : p.2 = q.2 := Nat.dvd_antisymm hb1 hb2
  have h1 : p.1 = q.1 := by
    rw [h2] at hmul
    exact Nat.mul_right_cancel hq2 hmul
  exact Prod.ext h1 h2

lemma spFareyCard_eq_pair_card (x : ℝ) :
    spFareyCard x =
      ((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
        (fun p ↦ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)).card := by
  rw [spFareyCard_def, spFareyFinset_def, Finset.card_image_of_injOn]
  refine rat_div_injOn_coprime _ fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, mem_spLEFinset] at hp
  exact ⟨hp.1.2.2.pos, hp.2.2⟩

/-- Cardinality of `SPFarey_50` is `10`. -/
theorem spFareyCard_50_eq : spFareyCard 50 = 10 := by
  rw [spFareyCard_eq_pair_card, show ⌊(50 : ℝ)⌋₊ = 50 by norm_num]
  decide

private lemma two_mul_spFareyCard_eq_coprime_pairs (x : ℝ) :
    2 * spFareyCard x =
      ((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
        (fun p ↦ Nat.Coprime p.1 p.2)).card := by
  rw [spFareyCard_eq_pair_card]
  let S := spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊
  let A := S.filter (fun p ↦ p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  let B := S.filter (fun p ↦ p.2 < p.1 ∧ Nat.Coprime p.1 p.2)
  have hunion : S.filter (fun p ↦ Nat.Coprime p.1 p.2) = A ∪ B := by
    ext ⟨a, b⟩
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      mem_spLEFinset]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hcop⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hlt, hcop⟩
      · exfalso
        rw [Nat.coprime_self] at hcop
        have := ha2.eight_le
        omega
      · exact Or.inr ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hgt, hcop⟩
    · rintro (⟨hS, _, hcop⟩ | ⟨hS, _, hcop⟩) <;> exact ⟨hS, hcop⟩
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [A, B, Finset.mem_filter] at h1 h2
      omega
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h; rfl
    · intro ⟨a, b⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(b, a), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hAB, two_mul]

/-- Growth bound `SPFarey(x) = O(x^2 / (log x)^2)`. -/
theorem spFareyCard_isBigO_sq_div_log_sq :
    (fun x : ℝ ↦ (spFareyCard x : ℝ)) =O[atTop] fun x : ℝ ↦ x ^ 2 / (Real.log x) ^ 2 := by
  have hsp : (fun x : ℝ ↦ (spCountLE x : ℝ)) =O[atTop] fun x : ℝ ↦ x / Real.log x := by
    have herr : (fun x : ℝ ↦ (spCountLE x : ℝ) - (Real.pi ^ 2 / 6 - 1) * (x / Real.log x))
        =O[atTop] fun x : ℝ ↦ x / Real.log x := by
      refine spCountLE_sub_asymptotic_isBigO.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlogx1 : 1 ≤ Real.log x := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (div_nonneg hx_pos.le (sq_nonneg _)),
        abs_of_nonneg (div_nonneg hx_pos.le (by linarith))]
      calc x / (Real.log x) ^ 2
          = (x / Real.log x) / Real.log x := by ring
        _ ≤ x / Real.log x := div_le_self (div_nonneg hx_pos.le (by linarith)) hlogx1
    have hmain : (fun x : ℝ ↦ (Real.pi ^ 2 / 6 - 1) * (x / Real.log x)) =O[atTop]
        fun x : ℝ ↦ x / Real.log x :=
      (isBigO_refl _ _).const_mul_left _
    exact (herr.add hmain).congr_left fun x ↦ by ring
  have hsq : (fun x : ℝ ↦ (spCountLE x : ℝ) ^ 2) =O[atTop]
      fun x : ℝ ↦ x ^ 2 / (Real.log x) ^ 2 := by
    refine (hsp.mul hsp).congr (fun x ↦ ?_) (fun x ↦ ?_) <;> ring
  refine IsBigO.trans ?_ hsq
  refine IsBigO.of_bound 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  have hle : 2 * spFareyCard x ≤ (spLEFinset ⌊x⌋₊).card ^ 2 := by
    rw [two_mul_spFareyCard_eq_coprime_pairs]
    calc ((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
            (fun p ↦ Nat.Coprime p.1 p.2)).card
        ≤ (spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).card := Finset.card_filter_le _ _
      _ = (spLEFinset ⌊x⌋₊).card ^ 2 := by rw [Finset.card_product, sq]
  have hle' : spFareyCard x ≤ (spCountLE x) ^ 2 := by
    rw [spCountLE_def]
    omega
  exact_mod_cast hle'

/-- Corollary using the denominator `Real.log (x ^ 2) = 2 * Real.log x`:
`SPFarey(x) = O(x^2 / log(x^2))`. -/
theorem spFareyCard_isBigO_sq_div_log_sq_literal :
    (fun x : ℝ ↦ (spFareyCard x : ℝ)) =O[atTop] fun x : ℝ ↦ x ^ 2 / Real.log (x ^ 2) := by
  refine spFareyCard_isBigO_sq_div_log_sq.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hlogx2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlogsq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  rw [hlogsq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
  rw [div_le_div_iff₀ (pow_pos (by linarith : 0 < Real.log x) 2) (by linarith)]
  have hle_log : 2 * Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hle_log (sq_nonneg x)

/-! ### 3. Exact Möbius Inversion and Divisor Decomposition -/

/-- Count of SP numbers at most `x` divisible by `d`. -/
noncomputable def spDivCount (x : ℝ) (d : ℕ) : ℕ :=
  ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s)).card

lemma spDivCount_def (x : ℝ) (d : ℕ) :
    spDivCount x d = ((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s)).card := by
  rfl

@[simp]
lemma spDivCount_one (x : ℝ) : spDivCount x 1 = spCountLE x := by
  simp [spDivCount_def, spCountLE_def]

@[simp]
lemma spDivCount_zero (x : ℝ) : spDivCount x 0 = 0 := by
  rw [spDivCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [Finset.mem_filter, mem_spLEFinset] at hs
  exact hs.1.2.ne_zero (zero_dvd_iff.mp hs.2)

lemma spDivCount_le_spCountLE (x : ℝ) (d : ℕ) : spDivCount x d ≤ spCountLE x := by
  rw [spDivCount_def, spCountLE_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Exact Möbius inversion identity for `2 * spFareyCard x`. -/
lemma two_mul_spFareyCard_eq_sum_moebius (x : ℝ) :
    2 * (spFareyCard x : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (μ d : ℝ) * (spDivCount x d : ℝ) ^ 2 := by
  have hcard := two_mul_spFareyCard_eq_coprime_pairs x
  have hcast : 2 * (spFareyCard x : ℝ) =
      (((spLEFinset ⌊x⌋₊ ×ˢ spLEFinset ⌊x⌋₊).filter
        (fun p ↦ Nat.Coprime p.1 p.2)).card : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, Finset.card_filter, Nat.cast_sum]
  let S := spLEFinset ⌊x⌋₊
  have hstep : ∀ p ∈ S ×ˢ S,
      ((if Nat.Coprime p.1 p.2 then 1 else 0 : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ p.1 ∧ d ∣ p.2 then (μ d : ℝ) else 0 := by
    intro ⟨a, b⟩ hp
    rw [Finset.mem_product, mem_spLEFinset, mem_spLEFinset] at hp
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b hp.1.2.pos
    have hmoeb := congrArg (fun f : ArithmeticFunction ℤ ↦ (f (Nat.gcd a b) : ℝ))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmoeb
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hmoeb
    have hdiv_eq :
        (Nat.gcd a b).divisors = (Finset.Icc 1 ⌊x⌋₊).filter (fun d ↦ d ∣ a ∧ d ∣ b) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hda, hdb⟩, _⟩
        have hd0 : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ by
          subst h
          exact hp.1.2.ne_zero (zero_dvd_iff.mp hda)
        have hdx : d ≤ ⌊x⌋₊ := (Nat.le_of_dvd hp.1.2.pos hda).trans hp.1.1
        exact ⟨⟨hd0, hdx⟩, hda, hdb⟩
      · rintro ⟨⟨_, _⟩, hda, hdb⟩
        exact ⟨⟨hda, hdb⟩, hg_pos.ne'⟩
    rw [hdiv_eq, Finset.sum_filter] at hmoeb
    split_ifs with hcop
    · have hg1 : Nat.gcd a b = 1 := hcop
      simpa [hg1] using hmoeb.symm
    · have hg1 : Nat.gcd a b ≠ 1 := hcop
      simpa [hg1] using hmoeb.symm
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hprod : (S ×ˢ S).filter (fun p ↦ d ∣ p.1 ∧ d ∣ p.2) =
      (S.filter (fun s ↦ d ∣ s)) ×ˢ (S.filter (fun s ↦ d ∣ s)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.card_product, ← spDivCount_def]
  push_cast
  ring

private lemma sq_dvd_prime_mul_sq_iff {d p a : ℕ} (hd : Squarefree d) (hp : p.Prime) :
    d ^ 2 ∣ p * a ^ 2 ↔ d ∣ a := by
  constructor
  · intro hdvd
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hd'_sq : Squarefree d' := hd.of_mul_right
      have hp_ndvd : ¬ p ∣ d' := fun h ↦ hp.not_isUnit (hd p (mul_dvd_mul_left p h))
      rw [mul_pow] at hdvd
      have h1 : p * d' ^ 2 ∣ a ^ 2 := by
        have : p * (p * d' ^ 2) ∣ p * a ^ 2 := by
          calc p * (p * d' ^ 2) = p ^ 2 * d' ^ 2 := by ring
            _ ∣ p * a ^ 2 := hdvd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
      have hpa : p ∣ a := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p _) h1)
      have hd'2 : d' ^ 2 ∣ a ^ 2 := dvd_trans (dvd_mul_left (d' ^ 2) p) h1
      have hda : d' ∣ a := (hd'_sq.dvd_pow_iff_dvd (by decide)).mp (dvd_of_mul_left_dvd hd'2)
      have hcop : Nat.Coprime p d' :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr hp_ndvd
      exact hcop.mul_dvd_of_dvd_of_dvd hpa hda
    · have hcop : Nat.Coprime (d ^ 2) p :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm.pow_left 2
      have hda2 : d ^ 2 ∣ a ^ 2 := hcop.dvd_of_dvd_mul_left hdvd
      have hda2' : d ∣ a ^ 2 := dvd_trans (dvd_pow_self d (by decide)) hda2
      exact (hd.dvd_pow_iff_dvd (by decide)).mp hda2'
  · intro hda
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hda 2) p

/-- For squarefree `d ≥ 2`, the count of SP numbers `≤ x` divisible by `d^2` equals the double sum
`∑_{1 ≤ k ≤ √(x / (2 d^2))} π(⌊x / (d^2 k^2)⌋₊)`. -/
lemma spSqDivFinset_eq_sum {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : Squarefree d) (hd2 : 2 ≤ d) :
    (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊,
        (Nat.primeCounting ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hsqrt_eq : Nat.sqrt (⌊x⌋₊ / (2 * d ^ 2)) = ⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊ := by
    have hdiv : ⌊x⌋₊ / (2 * d ^ 2) = ⌊x / (2 * (d : ℝ) ^ 2)⌋₊ := by
      have h := Nat.floor_div_natCast x (2 * d ^ 2)
      push_cast at h
      exact h.symm
    rw [hdiv]
    refine Nat.eq_iff_le_and_ge.mpr ⟨?_, ?_⟩
    · rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) (by positivity)]
      have hsq_nat :
          ((Nat.sqrt ⌊x / (2 * (d : ℝ) ^ 2)⌋₊ : ℕ) : ℝ) ^ 2 ≤
            (⌊x / (2 * (d : ℝ) ^ 2)⌋₊ : ℝ) := by
        have hs : Nat.sqrt ⌊x / (2 * (d : ℝ) ^ 2)⌋₊ ^ 2 ≤ ⌊x / (2 * (d : ℝ) ^ 2)⌋₊ :=
          Nat.sqrt_le' _
        exact_mod_cast hs
      exact hsq_nat.trans (Nat.floor_le (by positivity))
    · rw [Nat.le_sqrt]
      have h1 : (⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊ : ℝ) ≤ Real.sqrt (x / (2 * (d : ℝ) ^ 2)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : (⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊ : ℝ) ^ 2 ≤ x / (2 * (d : ℝ) ^ 2) := by
        calc (⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊ : ℝ) ^ 2
            ≤ (Real.sqrt (x / (2 * (d : ℝ) ^ 2))) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = x / (2 * (d : ℝ) ^ 2) := Real.sq_sqrt (by positivity)
      exact Nat.le_floor (by simpa [sq] using h2)
  have hset : (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s) =
      (Finset.Icc 1 ⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊).biUnion fun k ↦
        (Nat.primesLE ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊).image (fun p ↦ p * (d * k) ^ 2) := by
    ext s
    simp only [Finset.mem_filter, mem_spLEFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Nat.mem_primesLE]
    have hdiv_eq : ∀ k : ℕ, ⌊x⌋₊ / (d * k) ^ 2 = ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ := fun k ↦ by
      have h := Nat.floor_div_natCast x ((d * k) ^ 2)
      push_cast at h
      rw [show ((d : ℝ) * (k : ℝ)) ^ 2 = (d : ℝ) ^ 2 * (k : ℝ) ^ 2 by ring] at h
      exact h.symm
    constructor
    · rintro ⟨⟨hs_le, p, a, hp, _, rfl⟩, hdvd⟩
      obtain ⟨k, rfl⟩ := (sq_dvd_prime_mul_sq_iff hd hp).mp hdvd
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
      have hk_sqrt : k ≤ ⌊Real.sqrt (x / (2 * (d : ℝ) ^ 2))⌋₊ := by
        rw [← hsqrt_eq, Nat.le_sqrt]
        have hp2 : 2 ≤ p := hp.two_le
        have hmul : (k * k) * (2 * d ^ 2) ≤ ⌊x⌋₊ := by
          calc (k * k) * (2 * d ^ 2) = 2 * (d * k) ^ 2 := by ring
            _ ≤ p * (d * k) ^ 2 := Nat.mul_le_mul_right _ hp2
            _ ≤ ⌊x⌋₊ := hs_le
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul
      have hp_div : p ≤ ⌊x / ((d : ℝ) ^ 2 * (k : ℝ) ^ 2)⌋₊ := by
        rw [← hdiv_eq k, Nat.le_div_iff_mul_le (by positivity)]
        exact hs_le
      exact ⟨k, ⟨hk1, hk_sqrt⟩, p, ⟨hp_div, hp⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, _⟩, p, ⟨hp_div, hp⟩, rfl⟩
      have hs_le : p * (d * k) ^ 2 ≤ ⌊x⌋₊ := by
        rw [← hdiv_eq k, Nat.le_div_iff_mul_le (by positivity)] at hp_div
        exact hp_div
      have hdk2 : 1 < d * k := by nlinarith
      exact ⟨⟨hs_le, p, d * k, hp, hdk2, rfl⟩,
        (sq_dvd_prime_mul_sq_iff hd hp).mpr (dvd_mul_right d k)⟩
  rw [hset, Finset.card_biUnion]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := by rw [Finset.mem_Icc] at hk; omega
    have hdk_ne : (d * k) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hd_pos hk_pos).ne'
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ hdk_ne),
      Nat.primesLE_card_eq_primeCounting]
  · intro k₁ hk₁ k₂ hk₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨p₁, hp₁, rfl⟩
    rcases hm₂ with ⟨p₂, hp₂, heq⟩
    rw [Nat.mem_primesLE] at hp₁ hp₂
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have huniq := IsSquarePrime.eq_of_prime_mul_sq hp₂.2 hp₁.2
      (mul_pos hd_pos (by omega)) (mul_pos hd_pos (by omega)) heq
    have hdk := mul_left_cancel₀ hd_pos.ne' huniq.2.symm
    exact hne hdk

/-- For squarefree `d`, the count of SP numbers `≤ x` divisible by `d` but not `d^2` is at most
`d.primeFactors.card * √(x / d)`. -/
lemma spBadDivCount_le {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : Squarefree d) :
    (((spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
        (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)).card : ℝ) ≤
      (d.primeFactors.card : ℝ) * Real.sqrt (x / (d : ℝ)) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  let bad := (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ∣ s) \
    (spLEFinset ⌊x⌋₊).filter (fun s ↦ d ^ 2 ∣ s)
  let box := d.primeFactors ×ˢ Finset.Icc 1 ⌊Real.sqrt (x / (d : ℝ))⌋₊
  have hsub : bad ⊆ box.image (fun pk ↦ pk.1 * ((d / pk.1) * pk.2) ^ 2) := by
    intro s hs
    simp only [bad, Finset.mem_sdiff, Finset.mem_filter, mem_spLEFinset] at hs
    rcases hs with ⟨⟨⟨hs_le, p, a, hp, _, rfl⟩, hd_dvd⟩, hndvd⟩
    have hpd : p ∣ d := by
      by_contra hnp
      have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
      have hda2 : d ∣ a ^ 2 := hcop.dvd_of_dvd_mul_left hd_dvd
      have hda : d ∣ a := (hd.dvd_pow_iff_dvd (n := 2) (by decide)).mp hda2
      exact hndvd ⟨⟨hs_le, p, a, hp, by omega, rfl⟩,
        (sq_dvd_prime_mul_sq_iff hd hp).mpr hda⟩
    have hpa_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_pos.ne'⟩
    obtain ⟨d', hd_eq⟩ := hpd
    have hp_le_d : p ≤ d := Nat.le_of_dvd hd_pos ⟨d', hd_eq⟩
    have hd'_sq : Squarefree d' := by
      rw [hd_eq] at hd
      exact hd.of_mul_right
    have hd'_dvd : d' ∣ a := by
      have hdvd' : p * d' ∣ p * a ^ 2 := by rw [← hd_eq]; exact hd_dvd
      have ha2 : d' ∣ a ^ 2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
      exact (hd'_sq.dvd_pow_iff_dvd (n := 2) (by decide)).mp ha2
    obtain ⟨k, rfl⟩ := hd'_dvd
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by subst h; omega
    have hd_div : d / p = d' := by rw [hd_eq, Nat.mul_div_cancel_left _ hp.pos]
    have hk_le : k ≤ ⌊Real.sqrt (x / (d : ℝ))⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg _) (div_nonneg hx (Nat.cast_nonneg _))]
      have hdsq : d ^ 2 * k ^ 2 ≤ p * ⌊x⌋₊ := by
        calc d ^ 2 * k ^ 2 = (p * d') ^ 2 * k ^ 2 := by rw [hd_eq]
          _ = p * (p * (d' * k) ^ 2) := by ring
          _ ≤ p * ⌊x⌋₊ := Nat.mul_le_mul_left p hs_le
      have hdx : d ^ 2 * k ^ 2 ≤ d * ⌊x⌋₊ :=
        hdsq.trans (Nat.mul_le_mul_right _ hp_le_d)
      have hdxR : (d : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (d : ℝ) * x := by
        have h1 : ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ (d : ℝ) * (⌊x⌋₊ : ℝ) := by exact_mod_cast hdx
        exact h1.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Nat.cast_nonneg _))
      have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      rw [le_div_iff₀ hdR_pos]
      nlinarith
    rw [Finset.mem_image]
    refine ⟨(p, k), Finset.mem_product.mpr ⟨hpa_mem, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩, ?_⟩
    rw [hd_div]
  have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Nat.card_Icc] at hc1
  have hc2 : bad.card ≤ d.primeFactors.card * ⌊Real.sqrt (x / (d : ℝ))⌋₊ := by
    refine hc1.trans (Nat.mul_le_mul_left _ ?_)
    omega
  have hcR : (bad.card : ℝ) ≤ (d.primeFactors.card : ℝ) * (⌊Real.sqrt (x / (d : ℝ))⌋₊ : ℝ) := by
    exact_mod_cast hc2
  exact hcR.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _))
    (Nat.cast_nonneg _))

private lemma moebius_div_pow_four_ple_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 * p.2 ≤ N),
        (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) = 1 := by
  let P := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let Ple := P.filter (fun p ↦ p.1 * p.2 ≤ N)
  have hbij :
      (∑ p ∈ Ple, (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (μ d : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / ((n / d : ℕ) : ℝ) ^ 4) := by
    let f : ℕ → ℕ → ℝ := fun n d ↦ (μ d : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / ((n / d : ℕ) : ℝ) ^ 4)
    have hsig : ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ n.divisors), f p.1 p.2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f n d :=
      Finset.sum_sigma (Finset.Icc 1 N) (fun n ↦ n.divisors) (fun p ↦ f p.1 p.2)
    rw [← hsig]
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) (fun s _ ↦ (s.2, s.1 / s.2))
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨d, k⟩ hp
      simp only [Ple, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      have hdk_pos : 0 < d * k := mul_pos hp.1.1.1 hp.1.2.1
      exact ⟨⟨hdk_pos, hp.2⟩, ⟨dvd_mul_right d k, hdk_pos.ne'⟩⟩
    · intro ⟨n, d⟩ hnd
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors,
        Ple, P, Finset.mem_filter, Finset.mem_product] at hnd ⊢
      obtain ⟨⟨hn1, hnN⟩, hd_dvd, _⟩ := hnd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn1
      have hk_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd_pos
      have hdn : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      refine ⟨⟨⟨hd_pos, (Nat.le_of_dvd hn1 hd_dvd).trans hnN⟩,
        ⟨hk_pos, (Nat.div_le_self n d).trans hnN⟩⟩, ?_⟩
      rw [hdn]
      exact hnN
    · intro ⟨d, k⟩ hp
      simp only [Ple, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Prod.ext rfl (Nat.mul_div_cancel_left k hp.1.1.1)
    · intro ⟨n, d⟩ hnd
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
      dsimp only
      rw [Nat.mul_div_cancel' hnd.2.1]
    · intro ⟨d, k⟩ hp
      simp only [Ple, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      dsimp only [f]
      rw [Nat.mul_div_cancel_left k hp.1.1.1]
  rw [hbij]
  have hinner : ∀ n ∈ Finset.Icc 1 N,
      (∑ d ∈ n.divisors, (μ d : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / ((n / d : ℕ) : ℝ) ^ 4)) =
        if n = 1 then 1 else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hterm : ∀ d ∈ n.divisors,
        (μ d : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / ((n / d : ℕ) : ℝ) ^ 4) =
          ((1 : ℝ) / (n : ℝ) ^ 4) * (μ d : ℝ) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn.1
      have hk_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn.1 hd.1) hd_pos
      have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hd.1
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hk_ne : ((n / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      rw [← hcast]
      field_simp [hd_ne, hk_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hmoeb := congrArg (fun f : ArithmeticFunction ℤ ↦ (f n : ℝ))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmoeb
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hmoeb
    rw [hmoeb]
    split_ifs with hn1
    · subst hn1; norm_num
    · ring
  have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [h1mem]

private lemma moebius_div_pow_four_pgt_bd (N : ℕ) :
    |∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ N < p.1 * p.2),
        (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)| ≤
      2 * (Real.pi ^ 4 / 90 - ∑ k ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (k : ℝ) ^ 4) *
        (Real.pi ^ 4 / 90) := by
  have hs_zeta : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 4) := hasSum_zeta_four.summable
  let P := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let Pgt := P.filter (fun p ↦ N < p.1 * p.2)
  let T := Finset.Icc (Nat.sqrt N + 1) N
  let B₁ := T ×ˢ Finset.Icc 1 N
  let B₂ := Finset.Icc 1 N ×ˢ T
  have hsub : Pgt ⊆ B₁ ∪ B₂ := by
    intro ⟨d, k⟩ hp
    simp only [Pgt, P, B₁, B₂, T, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    by_contra! hnot
    have hd_le : d ≤ Nat.sqrt N := by omega
    have hk_le : k ≤ Nat.sqrt N := by omega
    have hmul_le : d * k ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hd_le hk_le
    have hsq_le : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    omega
  have hterm_bd : ∀ p ∈ Pgt,
      |(μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)| ≤
        (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) := by
    intro ⟨d, k⟩ _
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ 4),
      abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ) ^ 4)]
    have hmoeb : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmoeb (by positivity))
      (by positivity)
  have hT_le : ∑ k ∈ T, (1 : ℝ) / (k : ℝ) ^ 4 ≤
      Real.pi ^ 4 / 90 - ∑ k ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (k : ℝ) ^ 4 := by
    have hdisj : Disjoint (Finset.range (Nat.sqrt N + 1)) T :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [T, Finset.mem_range, Finset.mem_Icc] at h1 h2
        omega
    have hsum_le :
        ∑ k ∈ Finset.range (Nat.sqrt N + 1) ∪ T, (1 : ℝ) / (k : ℝ) ^ 4 ≤ Real.pi ^ 4 / 90 := by
      rw [← hasSum_zeta_four.tsum_eq]
      exact hs_zeta.sum_le_tsum _ fun _ _ ↦ by positivity
    rw [Finset.sum_union hdisj] at hsum_le
    linarith
  have hIcc_le : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4 ≤ Real.pi ^ 4 / 90 := by
    rw [← hasSum_zeta_four.tsum_eq]
    exact hs_zeta.sum_le_tsum _ fun _ _ ↦ by positivity
  have hB1 : ∑ p ∈ B₁, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) ≤
      (Real.pi ^ 4 / 90 - ∑ k ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (k : ℝ) ^ 4) *
        (Real.pi ^ 4 / 90) := by
    rw [Finset.sum_product]
    have heq :
        (∑ d ∈ T, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / (k : ℝ) ^ 4)) =
          (∑ d ∈ T, (1 : ℝ) / (d : ℝ) ^ 4) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact mul_le_mul hT_le hIcc_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) hT_le)
  have hB2 : ∑ p ∈ B₂, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) ≤
      (Real.pi ^ 4 / 90) *
        (Real.pi ^ 4 / 90 - ∑ k ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (k : ℝ) ^ 4) := by
    rw [Finset.sum_product]
    have heq :
        (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ T, (1 : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / (k : ℝ) ^ 4)) =
          (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 4) * (∑ k ∈ T, (1 : ℝ) / (k : ℝ) ^ 4) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact mul_le_mul hIcc_le hT_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  calc |∑ p ∈ Pgt, (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)|
      ≤ ∑ p ∈ Pgt, |(μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Pgt, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) :=
        Finset.sum_le_sum hterm_bd
    _ ≤ ∑ p ∈ B₁ ∪ B₂, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ p ∈ B₁, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) +
          ∑ p ∈ B₂, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) := by
        classical
        have hd : Disjoint B₁ (B₂ \ B₁) := disjoint_sdiff_self_right
        have hsub_sum :
            ∑ p ∈ B₂ \ B₁, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) ≤
              ∑ p ∈ B₂, (1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hd]
        exact _root_.add_le_add le_rfl hsub_sum
    _ ≤ _ := by linarith

/-- Exact Dirichlet-series evaluation `∑' d, μ(d) / d^4 = 90 / π^4 = 1 / ζ(4)`. -/
lemma tsum_moebius_div_pow_four :
    (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 4) = 90 / Real.pi ^ 4 := by
  have hs_zeta : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 4) := hasSum_zeta_four.summable
  have hs_moeb : Summable (fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ 4) := by
    refine Summable.of_norm_bounded (g := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 4) hs_zeta fun d ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ 4)]
    have hmoeb : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact div_le_div_of_nonneg_right hmoeb (by positivity)
  have hprod_lim : Tendsto (fun N : ℕ ↦
      (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 4) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4)) atTop
      (𝓝 ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 4) * (Real.pi ^ 4 / 90))) := by
    have h1 : Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 4) atTop
        (𝓝 (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 4)) := by
      have ht := hs_moeb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : 0 ∉ Finset.Icc 1 N := by simp
      rw [Function.comp_apply, hsplit, Finset.sum_insert h0]
      simp
    have h2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4) atTop
        (𝓝 (Real.pi ^ 4 / 90)) := by
      have ht := hs_zeta.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      rw [hasSum_zeta_four.tsum_eq] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : 0 ∉ Finset.Icc 1 N := by simp
      rw [Function.comp_apply, hsplit, Finset.sum_insert h0]
      simp
    exact h1.mul h2
  have hprod_one : Tendsto (fun N : ℕ ↦
      (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 4) *
        (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4)) atTop (𝓝 1) := by
    have htail_eq : Tendsto (fun N : ℕ ↦
        (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 4) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4) - 1) atTop (𝓝 0) := by
      have htail4 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (1 : ℝ) / (k : ℝ) ^ 4) atTop
          (𝓝 (Real.pi ^ 4 / 90)) := by
        rw [← hasSum_zeta_four.tsum_eq]
        exact hs_zeta.hasSum.tendsto_sum_nat
      have htail_zero : Tendsto (fun N : ℕ ↦
          2 * (Real.pi ^ 4 / 90 - ∑ k ∈ Finset.range (Nat.sqrt N + 1), (1 : ℝ) / (k : ℝ) ^ 4) *
            (Real.pi ^ 4 / 90)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun N : ℕ ↦ Nat.sqrt N + 1) atTop atTop :=
          (tendsto_add_atTop_nat 1).comp <| tendsto_atTop_atTop.mpr fun B ↦
            ⟨B ^ 2, fun N hN ↦ Nat.le_sqrt.mpr (by simpa [sq] using hN)⟩
        have hsub := tendsto_const_nhds (x := Real.pi ^ 4 / 90) |>.sub (htail4.comp hcomp)
        rw [sub_self] at hsub
        simpa using (hsub.const_mul 2).mul_const (Real.pi ^ 4 / 90)
      refine squeeze_zero_norm' ?_ htail_zero
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hmul_sum :
          (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 4) *
            (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 4) =
            ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) := by
        rw [Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
            (fun d k ↦ (μ d : ℝ) / (d : ℝ) ^ 4 * ((1 : ℝ) / (k : ℝ) ^ 4)),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
      let P := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
      let Ple := P.filter (fun p ↦ p.1 * p.2 ≤ N)
      let Pgt := P.filter (fun p ↦ N < p.1 * p.2)
      have hP_split : P = Ple ∪ Pgt := by
        ext p
        simp only [P, Ple, Pgt, Finset.mem_union, Finset.mem_filter]
        by_cases hpN : p.1 * p.2 ≤ N
        · simp [hpN, not_lt.mpr hpN]
        · simp [hpN, not_le.mp hpN]
      have hP_disj : Disjoint Ple Pgt :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Ple, Pgt, Finset.mem_filter] at h1 h2
          omega
      have hsum_Pgt :
          (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4)) - 1 =
            ∑ p ∈ Pgt, (μ p.1 : ℝ) / (p.1 : ℝ) ^ 4 * ((1 : ℝ) / (p.2 : ℝ) ^ 4) := by
        change (∑ p ∈ P, _) - 1 = _
        rw [hP_split, Finset.sum_union hP_disj, moebius_div_pow_four_ple_eq N hN,
          add_sub_cancel_left]
      rw [Real.norm_eq_abs, hmul_sum, hsum_Pgt]
      exact moebius_div_pow_four_pgt_bd N
    have hadd := htail_eq.add_const (1 : ℝ)
    simpa using hadd
  have heq : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 4) * (Real.pi ^ 4 / 90) = 1 :=
    tendsto_nhds_unique hprod_lim hprod_one
  have hpi4 : Real.pi ^ 4 ≠ 0 := by
    have := Real.pi_pos
    positivity
  have hres : (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 4) * Real.pi ^ 4 = 90 := by linarith
  exact eq_div_of_mul_eq hpi4 hres

end Papers.arxiv_2210_04622
