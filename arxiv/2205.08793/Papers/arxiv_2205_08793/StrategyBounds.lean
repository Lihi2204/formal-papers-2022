module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2205_08793.RiffleMatrix

import Papers.arxiv_2205_08793.LyapunovBinomial
import Papers.arxiv_2205_08793.PoissonBinomialLocal

/-!
# Explicit Optimal Guessing Strategy, Tie-Breaking Bounds, and Mode-Sum Asymptotics

Formalizes the centrosymmetric optimal no-feedback guessing strategy, run-length block
multiplicities, single-riffle ($k = 1$) optimality for all deck sizes, the bottom-half boxed
formula tie-breaking discrepancy, quantitative binomial mode-gap and midpoint polynomial coupling
bounds, and telescoping square-root sum estimates from Tipaluck Krityakierne and Thotsaporn Aek
Thanatipanonda, *"No Feedback? No Worries! The art of guessing the right card"*
(`arXiv:2205.08793v1`, Sections 1 and 6).

## Main declarations

* `Papers.arxiv_2205_08793.add_one_div_two_pow_lt`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy_def`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy_zero`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy_apply_of_le`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy_apply_of_gt`,
  `Papers.arxiv_2205_08793.optimalRiffleStrategy_rev_of_ne`,
  `Papers.arxiv_2205_08793.riffleProbMatrix_pow_optimalRiffleStrategy_rev`:
  centrosymmetric guessing strategy $\mathcal{G}^*$, top/bottom half evaluation, and deck-reversal
  symmetry.
* `Papers.arxiv_2205_08793.card_filter_top_optimalRiffleStrategy_zero`,
  `Papers.arxiv_2205_08793.card_filter_top_optimalRiffleStrategy_interior`,
  `Papers.arxiv_2205_08793.card_filter_bottom_optimalRiffleStrategy_last`,
  `Papers.arxiv_2205_08793.card_filter_bottom_optimalRiffleStrategy_interior`:
  exact block multiplicities ($2^k - 1$ for boundary cards and $2^k$ for interior cards).
* `Papers.arxiv_2205_08793.isRowMaxStrategy_one_optimalRiffleStrategy`,
  `Papers.arxiv_2205_08793.isOptimalNoFeedbackStrategy_one_optimalRiffleStrategy`:
  row-maximum and expected-score optimality of `optimalRiffleStrategy 1 n` for all
  $n \in \mathbb{N}$.
* `Papers.arxiv_2205_08793.boxed_bottom_formula_not_rowMax`:
  counterexample for all $k \ge 1$ and $n \ge 2^{k+1}$ at $i_{\mathrm{tex}} = n + 1 - 2^k$ showing
  that the literal bottom-half floor expression guesses card $n$ while card $n - 1$ has strictly
  higher $k$-riffle probability.
* `Papers.arxiv_2205_08793.dyadicProb`, `Papers.arxiv_2205_08793.inv_add_one_le_binomial_mode`,
  `Papers.arxiv_2205_08793.binomial_dyadicProb_nonmode_gap`,
  `Papers.arxiv_2205_08793.binomial_dyadicProb_succ_gap_of_not_dvd`,
  `Papers.arxiv_2205_08793.binomial_dyadicProb_le_sub_gap_of_add_two_le`,
  `Papers.arxiv_2205_08793.branchComponentProb_pred_le_of_pos`,
  `Papers.arxiv_2205_08793.riffleProbMatrix_pow_pred_mode_le_mode`,
  `Papers.arxiv_2205_08793.riffleProbMatrix_pow_even_mid_rev_le`:
  dyadic probability $2^{-k}$, mode lower bound, non-mode and trial-drop binomial mass gaps,
  dyadic tie-breaking dominance, and even-deck midpoint reversal dominance.
* `Papers.arxiv_2205_08793.sum_inv_mul_sqrt_le_three`,
  `Papers.arxiv_2205_08793.abs_sum_inv_sqrt_sub_two_mul_sqrt_le`,
  `Papers.arxiv_2205_08793.exists_bound_sum_binomial_dyadicProb_mode`:
  telescoping bounds on $\sum_{m=1}^M m^{-3/2}$ and $\sum_{m=1}^M m^{-1/2} - 2\sqrt{M}$, and
  $O(1)$-error asymptotic expansion of cumulative dyadic binomial mode probabilities.

## Source correspondence

* Single-shuffle ($k = 1$) optimal guessing (`card2.tex`, lines 350–366): `optimalRiffleStrategy`,
  `isRowMaxStrategy_one_optimalRiffleStrategy`,
  `isOptimalNoFeedbackStrategy_one_optimalRiffleStrategy`.
* Section 6 optimal guessing strategy $\mathcal{G}^*$ and block multiplicities (`card2.tex`, lines
  963–980): `optimalRiffleStrategy`, `card_filter_top_optimalRiffleStrategy_zero`,
  `card_filter_top_optimalRiffleStrategy_interior`,
  `card_filter_bottom_optimalRiffleStrategy_last`,
  `card_filter_bottom_optimalRiffleStrategy_interior`, `branchComponentProb_pred_le_of_pos`,
  `riffleProbMatrix_pow_pred_mode_le_mode`, `riffleProbMatrix_pow_even_mid_rev_le`.
* Boundary binomial mode separation and mode-sum asymptotics for `\label{thm:main}` (`card2.tex`,
  lines 989–1011): `inv_add_one_le_binomial_mode`, `binomial_dyadicProb_nonmode_gap`,
  `binomial_dyadicProb_succ_gap_of_not_dvd`, `binomial_dyadicProb_le_sub_gap_of_add_two_le`,
  `sum_inv_mul_sqrt_le_three`, `abs_sum_inv_sqrt_sub_two_mul_sqrt_le`,
  `exists_bound_sum_binomial_dyadicProb_mode`.

## Formalization Notes

* **Bottom-half boxed floor formula at dyadic tie positions (`card2.tex`, line 967 vs. line 979)**:
  line 967 writes $j^*_i = \lfloor (n - i + 1)(1 - 2^{-k}) \rfloor + i$ for
  $i \ge \lceil (n + 1)/2 \rceil$ (from `\label{eq:mode2}` for $p_{[2,\dots,2]}$), whereas lines
  978–980 state the reverse-symmetric sequence ending with $2^k - 1$ copies of $n$ (namely
  $n - \lfloor (n + 1 - i) / 2^k \rfloor$). When $2^k \mid (n + 1 - i)$, $p_{[2,\dots,2]}$ ties
  between adjacent cards while the remaining mixture components favor the smaller card; at
  $i_{\mathrm{tex}} = n + 1 - 2^k$ for all $k \ge 1$ and $n \ge 2^{k+1}$, the boxed formula gives
  $n$ while $(P^{(1)})^k_{i, n} < (P^{(1)})^k_{i, n - 1}$ (`boxed_bottom_formula_not_rowMax`).
-/

@[expose] public section

open Finset MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal Matrix unitInterval

namespace Papers.arxiv_2205_08793

private lemma floor_nat_div_two_pow (m k : ℕ) : ⌊(m : ℝ) / (2 : ℝ) ^ k⌋₊ = m / 2 ^ k :=
  (Nat.floor_eq_iff (by positivity)).mpr
    ⟨(le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self m (2 ^ k)),
      (div_lt_iff₀ (by positivity)).mpr (by
        exact_mod_cast (mul_comm (2 ^ k) (m / 2 ^ k + 1) ▸
          Nat.lt_mul_div_succ m (by positivity)))⟩

/-! ### 1. Explicit optimal strategy, run-length multiplicities, and $k = 1$ optimality -/

/-- For $k \ge 1$ and any 0-based position `i : Fin n`, `(i.val + 1) / 2 ^ k < n`. -/
lemma add_one_div_two_pow_lt {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) : (i.val + 1) / 2 ^ k < n :=
  lt_of_le_of_lt (Nat.le_of_lt_succ
    (Nat.div_lt_self (Nat.succ_pos i.val) (Nat.one_lt_two_pow (by omega)))) i.isLt

/-- Centrosymmetric deterministic no-feedback guessing strategy $\mathcal{G}^*$ for $k$ unbiased
GSR riffle shuffles of an $n$-card deck: the identity for $k = 0$, $\lfloor (i + 1) / 2^k \rfloor$
when $2 i + 1 \le n$, and its reversal image when $n < 2 i + 1$. -/
def optimalRiffleStrategy (k n : ℕ) : NoFeedbackStrategy n := fun i ↦
  if hk : k = 0 then i else if 2 * i.val + 1 ≤ n then
    ⟨(i.val + 1) / 2 ^ k, add_one_div_two_pow_lt (Nat.one_le_iff_ne_zero.mpr hk) i⟩
  else Fin.rev ⟨((Fin.rev i).val + 1) / 2 ^ k,
    add_one_div_two_pow_lt (Nat.one_le_iff_ne_zero.mpr hk) (Fin.rev i)⟩

/-- Defining formula for `Papers.arxiv_2205_08793.optimalRiffleStrategy`. -/
lemma optimalRiffleStrategy_def (k n : ℕ) (i : Fin n) :
    optimalRiffleStrategy k n i = if hk : k = 0 then i else if 2 * i.val + 1 ≤ n then
      ⟨(i.val + 1) / 2 ^ k, add_one_div_two_pow_lt (Nat.one_le_iff_ne_zero.mpr hk) i⟩
    else Fin.rev ⟨((Fin.rev i).val + 1) / 2 ^ k,
      add_one_div_two_pow_lt (Nat.one_le_iff_ne_zero.mpr hk) (Fin.rev i)⟩ := rfl

/-- Before any shuffles ($k = 0$), `optimalRiffleStrategy 0 n` is the identity strategy. -/
@[simp, grind =]
theorem optimalRiffleStrategy_zero (n : ℕ) : optimalRiffleStrategy 0 n = id := rfl

/-- Evaluation of `optimalRiffleStrategy` in the top half $2 i + 1 \le n$ for $k \ge 1$. -/
theorem optimalRiffleStrategy_apply_of_le {k n : ℕ} (hk : 1 ≤ k) {i : Fin n}
    (hi : 2 * i.val + 1 ≤ n) :
    optimalRiffleStrategy k n i = ⟨(i.val + 1) / 2 ^ k, add_one_div_two_pow_lt hk i⟩ := by
  simp [optimalRiffleStrategy_def, show k ≠ 0 by omega, hi]

/-- Evaluation of `optimalRiffleStrategy` in the bottom half $n < 2 i + 1$ for $k \ge 1$. -/
theorem optimalRiffleStrategy_apply_of_gt {k n : ℕ} (hk : 1 ≤ k) {i : Fin n}
    (hi : n < 2 * i.val + 1) : optimalRiffleStrategy k n i =
      Fin.rev ⟨((Fin.rev i).val + 1) / 2 ^ k, add_one_div_two_pow_lt hk (Fin.rev i)⟩ := by
  simp [optimalRiffleStrategy_def, show k ≠ 0 by omega, not_le.mpr hi]

/-- Away from the middle card of an odd deck ($2 i + 1 \ne n$), `optimalRiffleStrategy k n`
commutes with `Fin.rev`. -/
theorem optimalRiffleStrategy_rev_of_ne {k n : ℕ} (hk : 1 ≤ k) {i : Fin n}
    (hne : 2 * i.val + 1 ≠ n) :
    optimalRiffleStrategy k n (Fin.rev i) = Fin.rev (optimalRiffleStrategy k n i) := by
  have hi_lt : i.val < n := i.isLt
  have hrev_val : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [optimalRiffleStrategy_apply_of_gt hk (by omega),
      optimalRiffleStrategy_apply_of_le hk hlt.le]
    exact congrArg Fin.rev (Fin.ext (by simp [Fin.rev_rev]))
  · rw [optimalRiffleStrategy_apply_of_le hk (by omega),
      optimalRiffleStrategy_apply_of_gt hk hgt, Fin.rev_rev]

/-- Centrosymmetry of $k$-riffle success probabilities along `optimalRiffleStrategy` at every
position $i$, including the middle position when $n$ is odd. -/
theorem riffleProbMatrix_pow_optimalRiffleStrategy_rev {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    (riffleProbMatrix n ^ k) (Fin.rev i) (optimalRiffleStrategy k n (Fin.rev i)) =
      (riffleProbMatrix n ^ k) i (optimalRiffleStrategy k n i) := by
  by_cases hmid : 2 * i.val + 1 = n
  · rw [show Fin.rev i = i from Fin.ext (by rw [Fin.val_rev]; omega)]
  · rw [optimalRiffleStrategy_rev_of_ne hk hmid, riffleProbMatrix_pow_rev]

private lemma floor_add_one_div_two_pow (k : ℕ) {n : ℕ} (i : Fin n) :
    ⌊(i.val + 1 : ℝ) / (2 : ℝ) ^ k⌋₊ = (i.val + 1) / 2 ^ k := by
  simpa using floor_nat_div_two_pow (i.val + 1) k

private lemma card_filter_top_block {k r n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * ((r + 1) * 2 ^ k - 1) ≤ n) (hrn : r < n) :
    (Finset.univ.filter fun i : Fin n ↦
      2 * i.val + 1 ≤ n ∧ optimalRiffleStrategy k n i = ⟨r, hrn⟩).card =
      ((r + 1) * 2 ^ k - 1) - (r * 2 ^ k - 1) := by
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hr1_eq : (r + 1) * 2 ^ k = r * 2 ^ k + 2 ^ k := by rw [add_mul, one_mul]
  have hr_or : r = 0 ∨ 2 ≤ r * 2 ^ k := (eq_or_ne r 0).imp_right fun hne ↦ by
    simpa using Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hne) h2k
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      2 * i.val + 1 ≤ n ∧ optimalRiffleStrategy k n i = ⟨r, hrn⟩) =
      Finset.univ.filter (fun i : Fin n ↦ r * 2 ^ k - 1 ≤ i.val ∧ i.val < (r + 1) * 2 ^ k - 1) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hle, hopt⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ⟨by omega, ?_⟩⟩
    · rw [optimalRiffleStrategy_apply_of_le hk hle, Fin.ext_iff] at hopt; dsimp only at hopt
      have hlo : r * 2 ^ k ≤ i.val + 1 := by rw [← hopt, mul_comm]; exact Nat.mul_div_le _ _
      have hhi : i.val + 1 < (r + 1) * 2 ^ k := by
        rw [← hopt, mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
      rcases hr_or with rfl | hr2 <;> omega
    · rw [optimalRiffleStrategy_apply_of_le hk (by omega)]; refine Fin.ext ?_; dsimp only
      have h1 : i.val + 1 < (r + 1) * 2 ^ k := by rcases hr_or with rfl | hr2 <;> omega
      have h2 : r * 2 ^ k ≤ i.val + 1 := by rcases hr_or with rfl | hr2 <;> omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h1))
        ((Nat.le_div_iff_mul_le (by positivity)).mpr h2)
  rw [hfilt]
  refine (Finset.card_bij (fun i _ ↦ i.val - (r * 2 ^ k - 1))
    (fun i hi ↦ mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
    (fun a ha b hb h ↦ Fin.ext (by
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega))
    (fun m hm ↦ ?_)).trans (card_range _)
  have hm' := mem_range.mp hm
  exact ⟨⟨r * 2 ^ k - 1 + m, by omega⟩,
    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, Nat.add_sub_cancel_left _ _⟩

private lemma card_filter_bottom_eq_top {k r n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * ((r + 1) * 2 ^ k - 1) ≤ n) (hrn : r < n) :
    (Finset.univ.filter fun i : Fin n ↦
      n < 2 * i.val + 1 ∧ optimalRiffleStrategy k n i = Fin.rev ⟨r, hrn⟩).card =
    (Finset.univ.filter fun i : Fin n ↦
      2 * i.val + 1 ≤ n ∧ optimalRiffleStrategy k n i = ⟨r, hrn⟩).card := by
  refine Finset.card_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
  · rcases (mem_filter.mp hi).2 with ⟨hgt, hopt⟩
    have hi_lt : i.val < n := i.isLt
    have hrev_val : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
    refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
    rw [optimalRiffleStrategy_rev_of_ne hk (by omega), hopt, Fin.rev_rev]
  · rcases (mem_filter.mp hj).2 with ⟨hle, hopt⟩
    have hopt' := hopt
    rw [optimalRiffleStrategy_apply_of_le hk hle, Fin.ext_iff] at hopt'; dsimp only at hopt'
    have hj_lt : j.val + 1 < (r + 1) * 2 ^ k := by
      rw [← hopt', mul_comm]; exact Nat.lt_mul_div_succ (j.val + 1) (by positivity)
    have hrev_val : (Fin.rev j).val = n - 1 - j.val := by rw [Fin.val_rev]; omega
    refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
    rw [optimalRiffleStrategy_rev_of_ne hk (by omega), hopt]

/-- In the top half of a deck of size $n \ge 2(2^k - 1)$ ($k \ge 1$), card `0` is guessed by
`optimalRiffleStrategy k n` exactly $2^k - 1$ times. -/
theorem card_filter_top_optimalRiffleStrategy_zero {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (2 ^ k - 1) ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ 2 * i.val + 1 ≤ n ∧ optimalRiffleStrategy k n i =
        ⟨0, lt_of_lt_of_le (by have := Nat.one_lt_two_pow (n := k) (by omega); omega) hn⟩).card =
      2 ^ k - 1 := by
  simpa using card_filter_top_block (r := 0) hk (by simpa using hn)
    (lt_of_lt_of_le (by have := Nat.one_lt_two_pow (n := k) (by omega); omega) hn)

/-- In the top half of a deck of size $n \ge 2((r + 1)2^k - 1)$ ($k \ge 1$, $r \ge 1$), card `r`
is guessed by `optimalRiffleStrategy k n` exactly $2^k$ times. -/
theorem card_filter_top_optimalRiffleStrategy_interior {k r n : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hn : 2 * ((r + 1) * 2 ^ k - 1) ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ 2 * i.val + 1 ≤ n ∧ optimalRiffleStrategy k n i =
        ⟨r, by
          have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
          have := Nat.mul_comm 2 (r + 1) ▸ Nat.mul_le_mul_left (r + 1) h2k
          omega⟩).card = 2 ^ k := by
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hr2 : 2 ≤ r * 2 ^ k := by simpa using Nat.mul_le_mul hr h2k
  have hr1_eq : (r + 1) * 2 ^ k = r * 2 ^ k + 2 ^ k := by rw [add_mul, one_mul]
  have hrp := Nat.mul_comm 2 (r + 1) ▸ Nat.mul_le_mul_left (r + 1) h2k
  rw [card_filter_top_block hk hn (by omega)]; omega

/-- In the bottom half of a deck of size $n \ge 2(2^k - 1)$ ($k \ge 1$), card `n - 1` is guessed
by `optimalRiffleStrategy k n` exactly $2^k - 1$ times. -/
theorem card_filter_bottom_optimalRiffleStrategy_last {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (2 ^ k - 1) ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n < 2 * i.val + 1 ∧ optimalRiffleStrategy k n i =
        ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le
          (by have := Nat.one_lt_two_pow (n := k) (by omega); omega) hn) Nat.one_pos⟩).card =
      2 ^ k - 1 := by
  have h0 : 0 < n := lt_of_lt_of_le (by have := Nat.one_lt_two_pow (n := k) (by omega); omega) hn
  simp_rw [show (⟨n - 1, Nat.sub_lt h0 Nat.one_pos⟩ : Fin n) = Fin.rev ⟨0, h0⟩ from
    Fin.ext (by simp [Fin.val_rev])]
  exact (card_filter_bottom_eq_top (r := 0) hk (by simpa using hn) h0).trans
    (card_filter_top_optimalRiffleStrategy_zero hk hn)

/-- In the bottom half of a deck of size $n \ge 2((r + 1)2^k - 1)$ ($k \ge 1$, $r \ge 1$), card
`n - 1 - r` is guessed by `optimalRiffleStrategy k n` exactly $2^k$ times. -/
theorem card_filter_bottom_optimalRiffleStrategy_interior {k r n : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hn : 2 * ((r + 1) * 2 ^ k - 1) ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n < 2 * i.val + 1 ∧ optimalRiffleStrategy k n i =
        ⟨n - 1 - r, by
          have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
          have := Nat.mul_comm 2 (r + 1) ▸ Nat.mul_le_mul_left (r + 1) h2k
          omega⟩).card = 2 ^ k := by
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hrp := Nat.mul_comm 2 (r + 1) ▸ Nat.mul_le_mul_left (r + 1) h2k
  have hrn : r < n := by omega
  simp_rw [show (⟨n - 1 - r, by omega⟩ : Fin n) = Fin.rev ⟨r, hrn⟩ from
    Fin.ext (by rw [Fin.val_rev]; dsimp only; omega)]
  exact (card_filter_bottom_eq_top hk hn hrn).trans
    (card_filter_top_optimalRiffleStrategy_interior hk hr hn)

private lemma half_binomial_singleton (m s : ℕ) :
    (binomial m ⟨1 / 2, by norm_num, by norm_num⟩).real {s} =
      (1 / 2 ^ m : ℝ) * (m.choose s : ℝ) := by
  rw [binomial_real_singleton]
  by_cases hsm : s ≤ m
  · change (m.choose s : ℝ) * (1 / 2 : ℝ) ^ s * (1 - (1 / 2 : ℝ)) ^ (m - s) = _
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hsm, one_div_pow]; ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hsm)]; simp

private lemma oneRiffleProb_le_optimal_of_le {n : ℕ} {i : Fin n} (hi : 2 * i.val + 1 ≤ n)
    (j : Fin n) : oneRiffleProb n i j ≤ oneRiffleProb n i (optimalRiffleStrategy 1 n i) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq1 : (q : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let g := optimalRiffleStrategy 1 n i
  have hg_val : g.val = (i.val + 1) / 2 := by
    dsimp only [g]; rw [optimalRiffleStrategy_apply_of_le le_rfl hi]; simp
  have hfl : ⌊((i.val : ℝ) + 1) * (q : ℝ)⌋₊ = g.val := by
    rw [show ((i.val : ℝ) + 1) * (q : ℝ) = (i.val + 1 : ℝ) / (2 : ℝ) ^ 1 by
      change ((i.val : ℝ) + 1) * (1 / 2 : ℝ) = _; ring,
      floor_add_one_div_two_pow, pow_one, hg_val]
  have hmode_le := isDiscreteMode_iff.mp (hfl ▸ isDiscreteMode_binomial_floor_add_one i.val hq1)
  have hg_lb : (binomial i.val q).real {g.val} ≤ 2 * oneRiffleProb n i g := by
    rw [oneRiffleProb_eq_avg_branch, riffleBranchEntry_false, riffleBranchEntry_true,
      half_binomial_singleton]
    have h2 : 0 ≤ (if i ≤ g then
        (1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (g.val - i.val) : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith
  suffices h2le : 2 * oneRiffleProb n i j ≤ 2 * oneRiffleProb n i g by linarith
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [oneRiffleProb_eq_avg_branch, riffleBranchEntry_false, riffleBranchEntry_true]
    simp only [hlt.le, ↓reduceIte, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp hlt), Nat.cast_zero,
      mul_zero, zero_add]
    rw [show 2 * ((1 / 2 : ℝ) * ((1 / 2 ^ (n - 1 - i.val) : ℝ) *
        ((n - 1 - i.val).choose (j.val - i.val) : ℝ))) =
        (1 / 2 ^ (n - 1 - i.val) : ℝ) * ((n - 1 - i.val).choose (j.val - i.val) : ℝ) by ring,
      ← half_binomial_singleton]
    have hmax := binomial_max_le_of_le (show i.val ≤ n - 1 - i.val by omega) hq1 (j.val - i.val)
    rw [hfl] at hmax; exact hmax.trans hg_lb
  · rcases lt_or_ge i.val 2 with hi2 | hi2
    · rw [show g = i from Fin.ext (by rw [hg_val]; omega)]
    · rw [oneRiffleProb_eq_avg_branch, riffleBranchEntry_false, riffleBranchEntry_true]
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      have hpow_le : (1 / 2 ^ (n - 1 - i.val) : ℝ) ≤ 1 / 2 ^ i.val :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hbin1 : (binomial i.val q).real {1} = (i.val : ℝ) / 2 ^ i.val := by
        rw [half_binomial_singleton, Nat.choose_one_right]; ring
      have h2i : (2 : ℝ) / 2 ^ i.val ≤ (i.val : ℝ) / 2 ^ i.val :=
        div_le_div_of_nonneg_right (by exact_mod_cast hi2) (by positivity)
      have hlhs := (by ring : 2 * ((1 / 2 : ℝ) * (1 / 2 ^ i.val + 1 / 2 ^ (n - 1 - i.val))) =
          1 / 2 ^ i.val + 1 / 2 ^ (n - 1 - i.val)).trans_le
        ((add_le_add_right hpow_le _).trans_eq (by ring : 1 / 2 ^ i.val + 1 / 2 ^ i.val =
          (2 : ℝ) / 2 ^ i.val))
      linarith [hmode_le 1]
  · rw [oneRiffleProb_eq_avg_branch, riffleBranchEntry_false, riffleBranchEntry_true]
    simp only [not_le_of_gt hgt, ↓reduceIte, add_zero]
    rw [show 2 * ((1 / 2 : ℝ) * ((1 / 2 ^ i.val : ℝ) * (i.val.choose j.val : ℝ))) =
        (1 / 2 ^ i.val : ℝ) * (i.val.choose j.val : ℝ) by ring, ← half_binomial_singleton]
    exact (hmode_le j.val).trans hg_lb

/-- After a single unbiased GSR riffle shuffle ($k = 1$), `optimalRiffleStrategy 1 n` selects a
row-wise maximum of $P^{(1)}$ at every position for every deck size $n \in \mathbb{N}$. -/
theorem isRowMaxStrategy_one_optimalRiffleStrategy (n : ℕ) :
    IsRowMaxStrategy 1 n (optimalRiffleStrategy 1 n) := by
  rw [isRowMaxStrategy_iff]; intro i j; rw [pow_one, riffleProbMatrix_apply, riffleProbMatrix_apply]
  by_cases hi : 2 * i.val + 1 ≤ n
  · exact oneRiffleProb_le_optimal_of_le hi j
  · have hi_lt : i.val < n := i.isLt
    have hrev_val : (Fin.rev i).val = n - 1 - i.val := by rw [Fin.val_rev]; omega
    have h2 := oneRiffleProb_rev n i (optimalRiffleStrategy 1 n i)
    rw [← optimalRiffleStrategy_rev_of_ne le_rfl (by omega)] at h2
    rw [← oneRiffleProb_rev n i j, ← h2]
    exact oneRiffleProb_le_optimal_of_le (by omega) (Fin.rev j)

/-- After a single unbiased GSR riffle shuffle ($k = 1$), `optimalRiffleStrategy 1 n` maximizes the
expected number of correct no-feedback guesses for every deck size $n \in \mathbb{N}$. -/
theorem isOptimalNoFeedbackStrategy_one_optimalRiffleStrategy (n : ℕ) :
    IsOptimalNoFeedbackStrategy 1 n (optimalRiffleStrategy 1 n) :=
  (isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy 1 n _).mpr
    (isRowMaxStrategy_one_optimalRiffleStrategy n)

/-! ### 2. Counterexample for the literal bottom-half floor expression at dyadic tie positions -/

private lemma branchComponentProb_bisectionWord_eq_coeff_mul (k n : ℕ) (i j : Fin n)
    (t : Fin (2 ^ k)) : branchComponentProb n i (bisectionWord k t) j =
      (binomialGenPoly (n - 1 - i.val) ((t.val : ℝ) / 2 ^ k) *
        binomialGenPoly i.val (((t.val : ℝ) + 1) / 2 ^ k)).coeff j.val := by
  rw [branchComponentProb_bisectionWord_eq_coeff, bisectionPoly_def,
    binomialGenPoly_def, binomialGenPoly_def, bernoulliFactor_def, bernoulliFactor_def,
    add_comm (C (1 - (t.val : ℝ) / 2 ^ k)) _,
    add_comm (C (1 - ((t.val : ℝ) + 1) / 2 ^ k)) _, Polynomial.coeff_mul_X]

private lemma riffleProbMatrix_pow_two_pow_sub_one_zero_lt_one {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 ^ (k + 1) ≤ n) :
    let h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
    let i' : Fin n := ⟨2 ^ k - 1, by rw [Nat.pow_succ] at hn; omega⟩
    (riffleProbMatrix n ^ k) i' ⟨0, by rw [Nat.pow_succ] at hn; omega⟩ <
      (riffleProbMatrix n ^ k) i' ⟨1, by rw [Nat.pow_succ] at hn; omega⟩ := by
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hn_bound : 2 * 2 ^ k ≤ n := by rw [Nat.pow_succ, mul_comm] at hn; exact hn
  let i' : Fin n := ⟨2 ^ k - 1, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  change (riffleProbMatrix n ^ k) i' j₀ < (riffleProbMatrix n ^ k) i' j₁
  rw [riffleProbMatrix_pow_apply_eq_avg_bisection, riffleProbMatrix_pow_apply_eq_avg_bisection]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let m₁ : ℕ := n - 2 ^ k; let m₂ : ℕ := 2 ^ k - 1
  have hm₁_eq : n - 1 - i'.val = m₁ := by change n - 1 - (2 ^ k - 1) = n - 2 ^ k; omega
  have hdiff (t : Fin (2 ^ k)) : branchComponentProb n i' (bisectionWord k t) j₁ -
      branchComponentProb n i' (bisectionWord k t) j₀ =
      (m₁ : ℝ) * ((t.val : ℝ) / 2 ^ k) * (1 - (t.val : ℝ) / 2 ^ k) ^ (m₁ - 1) *
          (1 - ((t.val : ℝ) + 1) / 2 ^ k) ^ m₂ +
        (t.val : ℝ) * (1 - (t.val : ℝ) / 2 ^ k) ^ m₁ *
          (1 - ((t.val : ℝ) + 1) / 2 ^ k) ^ (m₂ - 1) := by
    let a : ℝ := (t.val : ℝ) / 2 ^ k; let b : ℝ := ((t.val : ℝ) + 1) / 2 ^ k
    rw [branchComponentProb_bisectionWord_eq_coeff_mul,
      branchComponentProb_bisectionWord_eq_coeff_mul, hm₁_eq, show i'.val = m₂ from rfl]
    change (binomialGenPoly m₁ a * binomialGenPoly m₂ b).coeff 1 -
      (binomialGenPoly m₁ a * binomialGenPoly m₂ b).coeff 0 = _
    rw [Polynomial.mul_coeff_zero, Polynomial.coeff_mul,
      show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)]
    simp only [coeff_binomialGenPoly, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
      pow_zero, pow_one, Nat.sub_zero, one_mul]
    have hpow_m₂ : (1 - b) ^ m₂ = (1 - b) ^ (m₂ - 1) * (1 - b) := by
      conv_lhs => rw [show m₂ = (m₂ - 1) + 1 by omega, pow_succ]
    have hm₂_cast : ((m₂ : ℝ) + 1) * b - 1 = (t.val : ℝ) := by
      have hm₂_add : (m₂ : ℝ) + 1 = (2 : ℝ) ^ k := by
        dsimp [m₂]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      dsimp [b]; rw [hm₂_add, mul_div_cancel₀ _ (by positivity)]; ring
    have hsub : (1 - a) ^ m₁ * ((m₂ : ℝ) * b * (1 - b) ^ (m₂ - 1)) -
        (1 - a) ^ m₁ * (1 - b) ^ m₂ = (t.val : ℝ) * (1 - a) ^ m₁ * (1 - b) ^ (m₂ - 1) := by
      rw [hpow_m₂]; linear_combination (1 - a) ^ m₁ * (1 - b) ^ (m₂ - 1) * hm₂_cast
    linarith
  have hle_all (t : Fin (2 ^ k)) : branchComponentProb n i' (bisectionWord k t) j₀ ≤
      branchComponentProb n i' (bisectionWord k t) j₁ := by
    have h1a := sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast t.isLt.le : (t.val : ℝ) ≤ _)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))
    have h1b := sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast Nat.succ_le_of_lt t.isLt : (t.val : ℝ) + 1 ≤ _)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))
    have hnn : 0 ≤ branchComponentProb n i' (bisectionWord k t) j₁ -
        branchComponentProb n i' (bisectionWord k t) j₀ := by rw [hdiff t]; positivity
    linarith
  let t₁ : Fin (2 ^ k) := ⟨1, by omega⟩
  have ht₁_val : (t₁.val : ℝ) = 1 := by simp [t₁]
  refine Finset.sum_lt_sum (fun t _ ↦ hle_all t) ⟨t₁, mem_univ t₁, ?_⟩
  have h2k_real : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k
  have h1a_pos : 0 < 1 - (t₁.val : ℝ) / 2 ^ k := by
    rw [ht₁_val]; exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have h1b_nn : 0 ≤ 1 - ((t₁.val : ℝ) + 1) / 2 ^ k := by
    rw [ht₁_val]; exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have h1b_pow_pos : 0 < (1 - ((t₁.val : ℝ) + 1) / 2 ^ k) ^ (m₂ - 1) := by
    rcases eq_or_lt_of_le hk with hk1 | hk2
    · subst hk1; dsimp [m₂]; norm_num
    · have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
        by exact_mod_cast (Nat.pow_le_pow_right Nat.two_pos hk2 : 4 ≤ 2 ^ k)
      have h1b_pos : 0 < 1 - ((t₁.val : ℝ) + 1) / 2 ^ k := by
        rw [ht₁_val]; exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      exact pow_pos h1b_pos _
  have hterm1_nn : 0 ≤ (m₁ : ℝ) * ((t₁.val : ℝ) / 2 ^ k) *
      (1 - (t₁.val : ℝ) / 2 ^ k) ^ (m₁ - 1) * (1 - ((t₁.val : ℝ) + 1) / 2 ^ k) ^ m₂ := by
    have := h1a_pos.le; positivity
  have hterm2_pos : 0 < (t₁.val : ℝ) * (1 - (t₁.val : ℝ) / 2 ^ k) ^ m₁ *
      (1 - ((t₁.val : ℝ) + 1) / 2 ^ k) ^ (m₂ - 1) :=
    mul_pos (mul_pos (by rw [ht₁_val]; positivity) (pow_pos h1a_pos _)) h1b_pow_pos
  linarith [hdiff t₁]

/-- For every $k \ge 1$ and $n \ge 2^{k+1}$, at bottom-half position `i = ⟨n - 2 ^ k, _⟩`
($i_{\mathrm{tex}} = n + 1 - 2^k$), the literal floor expression
`⌊(n - 1 - i.val + 1) * (1 - 1 / 2 ^ k)⌋₊ + i.val` evaluates to `n - 1` (1-based card $n$),
whereas `optimalRiffleStrategy k n i = ⟨n - 2, _⟩` (1-based card $n - 1$) has strictly larger
$k$-riffle transition probability, so no strategy guessing `⟨n - 1, _⟩` at `i` is row-maximal or
optimal. -/
theorem boxed_bottom_formula_not_rowMax {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 2 ^ (k + 1) ≤ n) :
    let hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
    let i : Fin n := ⟨n - 2 ^ k, Nat.sub_lt hn0 (by positivity)⟩
    n + 1 ≤ 2 * (i.val + 1) ∧
      ⌊((n - 1 - i.val + 1 : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊ + i.val = n - 1 ∧
      optimalRiffleStrategy k n i = ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩ ∧
      (riffleProbMatrix n ^ k) i ⟨n - 1, Nat.sub_lt hn0 (by norm_num)⟩ <
        (riffleProbMatrix n ^ k) i ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩ ∧
      ∀ g : NoFeedbackStrategy n, g i = ⟨n - 1, Nat.sub_lt hn0 (by norm_num)⟩ →
        ¬ IsRowMaxStrategy k n g ∧ ¬ IsOptimalNoFeedbackStrategy k n g := by
  dsimp only
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have hn_bound : 2 * 2 ^ k ≤ n := by rw [Nat.pow_succ, mul_comm] at hn; exact hn
  have hn0 : 0 < n := by omega
  let i : Fin n := ⟨n - 2 ^ k, Nat.sub_lt hn0 (by positivity)⟩
  have hi_val : i.val = n - 2 ^ k := rfl
  have hfloor : ⌊((n - 1 - i.val + 1 : ℝ) * (1 - 1 / (2 : ℝ) ^ k))⌋₊ + i.val = n - 1 := by
    have hreal : ((n - 1 - i.val + 1 : ℝ) * (1 - 1 / (2 : ℝ) ^ k)) = ((2 ^ k - 1 : ℕ) : ℝ) := by
      rw [hi_val, Nat.cast_sub (by omega : 2 ^ k ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
      push_cast; field_simp; ring
    rw [hreal, Nat.floor_natCast, hi_val]; omega
  have hopt : optimalRiffleStrategy k n i = ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩ := by
    rw [optimalRiffleStrategy_apply_of_gt hk (by omega)]; refine Fin.ext ?_
    have hrev_i : (Fin.rev i).val + 1 = 2 ^ k := by rw [Fin.val_rev, hi_val]; omega
    rw [Fin.val_rev]; dsimp only; rw [hrev_i, Nat.div_self (by positivity)]
  have hprob_lt : (riffleProbMatrix n ^ k) i ⟨n - 1, Nat.sub_lt hn0 (by norm_num)⟩ <
      (riffleProbMatrix n ^ k) i ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩ := by
    let i' : Fin n := ⟨2 ^ k - 1, by omega⟩
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
    have hi_rev : Fin.rev i' = i := Fin.ext (by rw [Fin.val_rev, hi_val]; dsimp [i']; omega)
    have hj₀_rev : Fin.rev j₀ = ⟨n - 1, Nat.sub_lt hn0 (by norm_num)⟩ := Fin.ext (Fin.val_rev j₀)
    have hj₁_rev : Fin.rev j₁ = ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩ := Fin.ext (Fin.val_rev j₁)
    rw [← hi_rev, ← hj₀_rev, ← hj₁_rev, riffleProbMatrix_pow_rev, riffleProbMatrix_pow_rev]
    exact riffleProbMatrix_pow_two_pow_sub_one_zero_lt_one hk hn
  refine ⟨by omega, hfloor, hopt, hprob_lt, fun g hgi ↦ ?_⟩
  have hnot_row : ¬ IsRowMaxStrategy k n g := by
    rw [isRowMaxStrategy_iff]; intro hrow
    have hle := hrow i ⟨n - 2, Nat.sub_lt hn0 (by norm_num)⟩; rw [hgi] at hle; linarith
  exact ⟨hnot_row, mt (isOptimalNoFeedbackStrategy_iff_isRowMaxStrategy k n g).mp hnot_row⟩

/-! ### 3. Discrete binomial mode-gap, trial-drop, and midpoint polynomial coupling bounds -/

/-- Dyadic success probability $2^{-k} \in [0, 1]$ associated with $k$ riffle shuffles. -/
noncomputable def dyadicProb (k : ℕ) : unitInterval :=
  ⟨1 / (2 : ℝ) ^ k, by positivity, div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩

/-- Defining formula for `Papers.arxiv_2205_08793.dyadicProb`. -/
lemma dyadicProb_def (k : ℕ) : dyadicProb k =
    ⟨1 / (2 : ℝ) ^ k, by positivity,
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩ := rfl

/-- Coercion to $\mathbb{R}$ of `Papers.arxiv_2205_08793.dyadicProb`. -/
@[simp, grind =]
theorem coe_dyadicProb (k : ℕ) : (dyadicProb k : ℝ) = 1 / (2 : ℝ) ^ k := rfl

private lemma coe_dyadicProb_pos (k : ℕ) : 0 < (dyadicProb k : ℝ) := by
  rw [coe_dyadicProb]; positivity

private lemma coe_dyadicProb_lt_one {k : ℕ} (hk : 1 ≤ k) : (dyadicProb k : ℝ) < 1 := by
  rw [coe_dyadicProb]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
    by exact_mod_cast (Nat.one_lt_two_pow (n := k) (by omega) : 2 ≤ 2 ^ k)
  exact (div_lt_one (by positivity)).mpr (by linarith)

private lemma floor_mul_dyadicProb (k m : ℕ) :
    ⌊((m : ℝ) + 1) * (dyadicProb k : ℝ)⌋₊ = (m + 1) / 2 ^ k := by
  rw [coe_dyadicProb, mul_one_div]; simpa using floor_nat_div_two_pow (m + 1) k

/-- Averaging lower bound on the mode mass of a binomial distribution: for any $m \in \mathbb{N}$
and $q \in [0, 1)$ with $q < 1$, the mode $\lfloor (m + 1) q \rfloor$ carries probability at least
$1 / (m + 1)$. -/
theorem inv_add_one_le_binomial_mode (m : ℕ) {q : unitInterval} (hq1 : (q : ℝ) < 1) :
    1 / ((m : ℝ) + 1) ≤ (ProbabilityTheory.binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by
  have hmode := isDiscreteMode_iff.mp (isDiscreteMode_binomial_floor_add_one m hq1)
  have hsum_one : ∑ r ∈ Finset.range (m + 1), (binomial m q).real {r} = 1 := by
    simp_rw [binomial_real_singleton]
    calc ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (m - r)
        = ((q : ℝ) + (1 - (q : ℝ))) ^ m := by
          rw [add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 1 := by ring
  refine (div_le_iff₀' (by positivity)).mpr ?_
  calc (1 : ℝ) = ∑ r ∈ Finset.range (m + 1), (binomial m q).real {r} := hsum_one.symm
    _ ≤ ∑ _r ∈ Finset.range (m + 1), (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} :=
        Finset.sum_le_sum fun r _ ↦ hmode r
    _ = ((m : ℝ) + 1) * (binomial m q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma binomial_mono_below_mode (m : ℕ) {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊) :
    (binomial m q).real {a} ≤ (binomial m q).real {b} := by
  have hprod_nn : 0 ≤ ((m : ℝ) + 1) * (q : ℝ) := by positivity
  have hj₀_le_m : ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ ≤ m := Nat.lt_succ_iff.mp <| by
    exact_mod_cast (Nat.floor_le hprod_nn).trans_lt
      (mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < (m : ℝ) + 1) hq1)
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | halt
    · exact le_rfl
    · have hbm : b < m := lt_of_lt_of_le (Nat.lt_succ_self b) (hb.trans hj₀_le_m)
      have hb_le : (b : ℝ) + 1 ≤ ((m : ℝ) + 1) * (q : ℝ) := by
        have hb1 : ((b + 1 : ℕ) : ℝ) ≤ (⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ : ℝ) := by exact_mod_cast hb
        exact_mod_cast hb1.trans (Nat.floor_le hprod_nn)
      exact (ih (Nat.lt_succ_iff.mp halt) (Nat.le_of_succ_le hb)).trans
        ((eq_or_lt_of_le hb_le).elim
          (fun heq ↦ (binomial_real_singleton_eq_succ_of_eq hq1 hbm heq).le)
          (fun hlt ↦ (binomial_real_singleton_lt_succ_of_lt hq0 hq1 hbm hlt).le))

private lemma binomial_anti_above_mode (m : ℕ) {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a b : ℕ} (ha : ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ ≤ a) (hab : a ≤ b)
    (hbm : b ≤ m) : (binomial m q).real {b} ≤ (binomial m q).real {a} := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | halt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp halt
      have hb_lt_m : b < m := Nat.lt_of_succ_le hbm
      have hgt : ((m : ℝ) + 1) * (q : ℝ) < (b : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ (ha.trans hab'))
      exact (binomial_real_singleton_gt_succ_of_gt hq0 hq1 hb_lt_m hgt).le.trans
        (ih hab' hb_lt_m.le)

private lemma binomial_dyadic_step_below_gap {k m r : ℕ} (hr : r < m)
    (hrem : 1 ≤ (m + 1) - (r + 1) * 2 ^ k)
    (hlb : 1 / ((m : ℝ) + 1) ≤ (binomial m (dyadicProb k)).real {r + 1}) :
    1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
      (binomial m (dyadicProb k)).real {r + 1} - (binomial m (dyadicProb k)).real {r} := by
  let q := dyadicProb k
  have hid : ((m : ℝ) - (r : ℝ)) * (q : ℝ) *
      ((binomial m q).real {r + 1} - (binomial m q).real {r}) =
      (((m : ℝ) + 1) * (q : ℝ) - ((r : ℝ) + 1)) * (binomial m q).real {r + 1} := by
    linear_combination binomial_real_singleton_succ_mul hr q
  have hrem_real : ((r : ℝ) + 1) * (2 : ℝ) ^ k + 1 ≤ (m : ℝ) + 1 :=
    by exact_mod_cast (show (r + 1) * 2 ^ k + 1 ≤ m + 1 by omega)
  have hcoef : 1 / (2 : ℝ) ^ k ≤ ((m : ℝ) + 1) * (q : ℝ) - ((r : ℝ) + 1) := by
    rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl, mul_one_div, le_sub_iff_add_le]
    have hdiv := div_le_div_of_nonneg_right hrem_real (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)] at hdiv; linarith
  have hcoef_nn : 0 ≤ ((m : ℝ) + 1) * (q : ℝ) - ((r : ℝ) + 1) := le_trans (by positivity) hcoef
  have hdiff_nn : 0 ≤ (binomial m q).real {r + 1} - (binomial m q).real {r} :=
    nonneg_of_mul_nonneg_right (hid ▸ mul_nonneg hcoef_nn measureReal_nonneg)
      (mul_pos (sub_pos.mpr (by exact_mod_cast hr)) (coe_dyadicProb_pos k))
  have hlhs_le : ((m : ℝ) - (r : ℝ)) * (q : ℝ) ≤ ((m : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      (by positivity)
  have hmul := (mul_le_mul hcoef hlb (by positivity) hcoef_nn).trans
    (hid.symm ▸ mul_le_mul_of_nonneg_right hlhs_le hdiff_nn)
  have h1 : 1 / ((m : ℝ) + 1) ^ 2 ≤ (binomial m q).real {r + 1} - (binomial m q).real {r} := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hmul
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * ((m : ℝ) + 1))
    have hl : (2 : ℝ) ^ k * ((m : ℝ) + 1) * ((1 / (2 : ℝ) ^ k) * (1 / ((m : ℝ) + 1))) = 1 := by
      field_simp
    have hr' : (2 : ℝ) ^ k * ((m : ℝ) + 1) * ((((m : ℝ) + 1) / (2 : ℝ) ^ k) *
        ((binomial m q).real {r + 1} - (binomial m q).real {r})) =
        ((binomial m q).real {r + 1} - (binomial m q).real {r}) * ((m : ℝ) + 1) ^ 2 := by
      field_simp
    linarith
  exact (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans h1

/-- Quantitative mode-separation bound for `binomial m (dyadicProb k)` with $k \ge 1$: every
outcome $s$ distinct from the mode $r_0 = \lfloor (m + 1) / 2^k \rfloor$ (and from its tie partner
$r_0 - 1$ when $2^k \mid (m + 1)$) has probability at least $2^{-k} (m + 1)^{-2}$ strictly below
the mode probability. -/
theorem binomial_dyadicProb_nonmode_gap {k : ℕ} (hk : 1 ≤ k) (m s : ℕ)
    (hs : s ≠ (m + 1) / 2 ^ k) (htie : (s + 1) * 2 ^ k ≠ m + 1) :
    (ProbabilityTheory.binomial m (dyadicProb k)).real {s} +
        1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
      (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} := by
  let q := dyadicProb k
  have hq0 : 0 < (q : ℝ) := coe_dyadicProb_pos k; have hq1 : (q : ℝ) < 1 := coe_dyadicProb_lt_one hk
  let r₀ := (m + 1) / 2 ^ k
  have hfl : ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ = r₀ := floor_mul_dyadicProb k m
  have hr₀_lb : 1 / ((m : ℝ) + 1) ≤ (binomial m q).real {r₀} := by
    simpa only [hfl] using inv_add_one_le_binomial_mode m hq1
  have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
  have h2k_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hr₀_le_m : r₀ ≤ m := Nat.le_of_lt_succ (Nat.div_lt_self (Nat.succ_pos m) h2k)
  by_cases hsm : m < s
  · rw [binomial_real_singleton m s q, Nat.choose_eq_zero_of_lt hsm]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans hr₀_lb
  · have hs_le_m : s ≤ m := not_lt.mp hsm
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · by_cases hdvd : r₀ * 2 ^ k = m + 1
      · have hs1_ne : s + 1 ≠ r₀ := fun h ↦ htie (h ▸ hdvd)
        have hmono := binomial_mono_below_mode m hq0 hq1 (a := s) (b := r₀ - 2)
          (by omega) (by rw [hfl]; omega)
        have heq_tie : (binomial m q).real {r₀ - 1} = (binomial m q).real {r₀} := by
          have hr1_eq : r₀ - 1 + 1 = r₀ := by omega
          conv_rhs => rw [← hr1_eq]
          apply binomial_real_singleton_eq_succ_of_eq hq1 (by omega)
          have hcast : (r₀ : ℝ) * (2 : ℝ) ^ k = (m : ℝ) + 1 := by exact_mod_cast hdvd
          rw [show ((r₀ - 1 : ℕ) : ℝ) + 1 = (r₀ : ℝ) by exact_mod_cast hr1_eq,
            show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl, ← hcast]; field_simp
        have hrem2 : 1 ≤ (m + 1) - (r₀ - 2 + 1) * 2 ^ k := by
          rw [show r₀ - 2 + 1 = r₀ - 1 by omega, ← hdvd, Nat.sub_mul, one_mul]; omega
        have hstep := binomial_dyadic_step_below_gap (k := k) (m := m) (r := r₀ - 2)
          (by omega) hrem2 (by rw [show r₀ - 2 + 1 = r₀ - 1 by omega, heq_tie]; exact hr₀_lb)
        rw [show r₀ - 2 + 1 = r₀ - 1 by omega, heq_tie] at hstep; linarith
      · have hmono := binomial_mono_below_mode m hq0 hq1 (a := s) (b := r₀ - 1)
          (by omega) (by rw [hfl]; omega)
        have hle_div : r₀ * 2 ^ k ≤ m + 1 := Nat.div_mul_le_self (m + 1) (2 ^ k)
        have hstep := binomial_dyadic_step_below_gap (k := k) (m := m) (r := r₀ - 1) (by omega)
          (by rw [show r₀ - 1 + 1 = r₀ by omega]; omega)
          (by rw [show r₀ - 1 + 1 = r₀ by omega]; exact hr₀_lb)
        rw [show r₀ - 1 + 1 = r₀ by omega] at hstep; linarith
    · have hr₀_lt_m : r₀ < m := lt_of_lt_of_le hgt hs_le_m
      have hanti := binomial_anti_above_mode m hq0 hq1 (a := r₀ + 1) (b := s)
        (by rw [hfl]; omega) (by omega) hs_le_m
      have hid : ((r₀ : ℝ) + 1) * (1 - (q : ℝ)) *
          ((binomial m q).real {r₀} - (binomial m q).real {r₀ + 1}) =
          ((r₀ : ℝ) + 1 - ((m : ℝ) + 1) * (q : ℝ)) * (binomial m q).real {r₀} := by
        linear_combination -(binomial_real_singleton_succ_mul hr₀_lt_m q)
      have hrem_real : (m : ℝ) + 2 ≤ ((r₀ : ℝ) + 1) * (2 : ℝ) ^ k := by
        exact_mod_cast (mul_comm (2 ^ k) (r₀ + 1) ▸ Nat.lt_mul_div_succ (m + 1) (by positivity))
      have hcoef : 1 / (2 : ℝ) ^ k ≤ (r₀ : ℝ) + 1 - ((m : ℝ) + 1) * (q : ℝ) := by
        rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl, mul_one_div, le_sub_iff_add_le]
        have hdiv := div_le_div_of_nonneg_right hrem_real (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
        rw [mul_div_cancel_right₀ _ (by positivity),
          show ((m : ℝ) + 2) / (2 : ℝ) ^ k = ((m : ℝ) + 1 + 1) / (2 : ℝ) ^ k by ring,
          add_div] at hdiv; linarith
      have hlhs_le : ((r₀ : ℝ) + 1) * (1 - (q : ℝ)) ≤ (m : ℝ) + 1 := by
        have hr₀_real : (r₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr₀_lt_m
        nlinarith
      have hdiff_nn : 0 ≤ (binomial m q).real {r₀} - (binomial m q).real {r₀ + 1} := by
        linarith [binomial_anti_above_mode m hq0 hq1 (a := r₀) (b := r₀ + 1)
          (by rw [hfl]) (by omega) hr₀_lt_m]
      have hcoef_nn : 0 ≤ (r₀ : ℝ) + 1 - ((m : ℝ) + 1) * (q : ℝ) := le_trans (by positivity) hcoef
      have hmul := (mul_le_mul hcoef hr₀_lb (by positivity) hcoef_nn).trans
        (hid.symm ▸ mul_le_mul_of_nonneg_right hlhs_le hdiff_nn)
      have hstep_gap : 1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
          (binomial m q).real {r₀} - (binomial m q).real {r₀ + 1} := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hmul
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * ((m : ℝ) + 1))
        have hl : (2 : ℝ) ^ k * ((m : ℝ) + 1) * ((1 / (2 : ℝ) ^ k) * (1 / ((m : ℝ) + 1))) = 1 := by
          field_simp
        linarith
      linarith

private lemma binomial_succ_pascal (m : ℕ) (q : unitInterval) (s : ℕ) :
    (binomial (m + 1) q).real {s + 1} =
      (1 - (q : ℝ)) * (binomial m q).real {s + 1} + (q : ℝ) * (binomial m q).real {s} := by
  rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
    Nat.choose_succ_succ, Nat.cast_add, add_mul, add_mul, pow_succ (q : ℝ) s]
  rcases le_or_gt (s + 1) m with hsm | hsm
  · conv_lhs => lhs; rw [show m + 1 - (s + 1) = m - s by omega]
    conv_lhs => rhs; rw [show m + 1 - (s + 1) = (m - (s + 1)) + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt hsm, show m + 1 - (s + 1) = m - s by omega]
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]; ring

/-- One-step trial-drop mode gap when $2^k \nmid (m + 1)$: every point mass of
`binomial (m + 1) (dyadicProb k)` is at least $4^{-k} (m + 1)^{-2}$ strictly below the mode mass
of `binomial m (dyadicProb k)`. -/
theorem binomial_dyadicProb_succ_gap_of_not_dvd {k : ℕ} (hk : 1 ≤ k) {m : ℕ}
    (hdvd : ¬ (2 ^ k ∣ (m + 1))) (r : ℕ) :
    (ProbabilityTheory.binomial (m + 1) (dyadicProb k)).real {r} +
        1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
      (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} := by
  let q := dyadicProb k
  have hq0 : 0 < (q : ℝ) := coe_dyadicProb_pos k; have hq1 : (q : ℝ) < 1 := coe_dyadicProb_lt_one hk
  let r₀ := (m + 1) / 2 ^ k
  have hfl : ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊ = r₀ := floor_mul_dyadicProb k m
  have hmode : ∀ s : ℕ, (binomial m q).real {s} ≤ (binomial m q).real {r₀} :=
    hfl ▸ isDiscreteMode_iff.mp (isDiscreteMode_binomial_floor_add_one m hq1)
  have hnot_tie (s : ℕ) : (s + 1) * 2 ^ k ≠ m + 1 := fun h ↦ hdvd ⟨s + 1, by rw [← h, mul_comm]⟩
  have h4k_eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
    by exact_mod_cast (Nat.one_lt_two_pow (n := k) (by omega) : 2 ≤ 2 ^ k)
  have hq_gap : (q : ℝ) * (1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2)) =
      1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) := by
    rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl, h4k_eq]; field_simp
  rcases r with _ | s
  · rw [show (binomial (m + 1) q).real {0} = (1 - (q : ℝ)) * (binomial m q).real {0} by
      rw [binomial_real_singleton, binomial_real_singleton]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
        one_mul, pow_succ']]
    by_cases hr0 : r₀ = 0
    · rw [← hr0]
      have hlb : 1 / ((m : ℝ) + 1) ≤ (binomial m q).real {r₀} := by
        simpa only [hfl] using inv_add_one_le_binomial_mode m hq1
      have hden : (2 : ℝ) ^ k * ((m : ℝ) + 1) ≤ (4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2 := by
        rw [h4k_eq]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        have hprod := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ k) hm1
        nlinarith
      have hqp : 1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤ (q : ℝ) * (binomial m q).real {r₀} :=
        (one_div_le_one_div_of_le (by positivity) hden).trans <| by
          rw [show 1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1)) = (q : ℝ) * (1 / ((m : ℝ) + 1)) by
            rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl]; field_simp]
          exact mul_le_mul_of_nonneg_left hlb hq0.le
      linarith
    · have hgap := binomial_dyadicProb_nonmode_gap hk m 0 (Ne.symm hr0) (hnot_tie 0)
      have hle1 : (1 - (q : ℝ)) * (binomial m q).real {0} ≤ (binomial m q).real {0} :=
        mul_le_of_le_one_left measureReal_nonneg (by linarith)
      have h4_le_2 : 1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
          1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) := by
        rw [h4k_eq, mul_assoc]
        exact one_div_le_one_div_of_le (by positivity)
          (le_mul_of_one_le_left (by positivity) (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ k))
      linarith
  · rw [binomial_succ_pascal]
    have h1q_nn : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr hq1.le
    by_cases hs1 : s + 1 = r₀
    · linarith [mul_le_mul_of_nonneg_left (hmode (s + 1)) h1q_nn,
        mul_le_mul_of_nonneg_left
          (binomial_dyadicProb_nonmode_gap hk m s (by omega) (hnot_tie s)) hq0.le]
    · have h1q_ge : (q : ℝ) ≤ 1 - (q : ℝ) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2k_ge
        change 1 / (2 : ℝ) ^ k ≤ 1 - 1 / (2 : ℝ) ^ k; linarith
      have hq_le : 1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) ≤
          (1 - (q : ℝ)) * (1 / ((2 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2)) := by
        rw [← hq_gap]; exact mul_le_mul_of_nonneg_right h1q_ge (by positivity)
      linarith [mul_le_mul_of_nonneg_left
          (binomial_dyadicProb_nonmode_gap hk m (s + 1) hs1 (hnot_tie (s + 1))) h1q_nn,
        mul_le_mul_of_nonneg_left (hmode s) hq0.le]

/-- Two-step trial-drop mode gap for all $m \in \mathbb{N}$ and $m' \ge m + 2$ ($k \ge 1$):
every point mass of `binomial m' (dyadicProb k)` is at least $4^{-k} (m + 2)^{-2}$ strictly below
the mode mass of `binomial m (dyadicProb k)`. -/
theorem binomial_dyadicProb_le_sub_gap_of_add_two_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {m' : ℕ}
    (hm' : m + 2 ≤ m') (r : ℕ) :
    (ProbabilityTheory.binomial m' (dyadicProb k)).real {r} +
        1 / ((4 : ℝ) ^ k * ((m : ℝ) + 2) ^ 2) ≤
      (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} := by
  have hq1 : (dyadicProb k : ℝ) < 1 := coe_dyadicProb_lt_one hk
  have hmax_m' : (binomial m' (dyadicProb k)).real {r} ≤
      (binomial (m + 2) (dyadicProb k)).real {(m + 3) / 2 ^ k} := by
    simpa only [floor_mul_dyadicProb] using binomial_max_le_of_le hm' hq1 r
  by_cases hdvd : 2 ^ k ∣ (m + 1)
  · have hndvd2 : ¬ (2 ^ k ∣ (m + 2)) := fun hdvd2 ↦ by
      have h1 : 2 ^ k ∣ (m + 2) - (m + 1) := Nat.dvd_sub hdvd2 hdvd
      rw [show (m + 2) - (m + 1) = 1 by omega] at h1
      have hle := Nat.le_of_dvd Nat.one_pos h1
      have := Nat.one_lt_two_pow (n := k) (by omega); omega
    have hgap := binomial_dyadicProb_succ_gap_of_not_dvd hk hndvd2 ((m + 3) / 2 ^ k)
    have hstep : (binomial (m + 1) (dyadicProb k)).real {(m + 2) / 2 ^ k} ≤
        (binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k} := by
      simpa only [floor_mul_dyadicProb] using
        binomial_max_le_of_le (Nat.le_succ m) hq1 ((m + 2) / 2 ^ k)
    rw [show (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring] at hgap; linarith
  · have hstep : (binomial (m + 2) (dyadicProb k)).real {(m + 3) / 2 ^ k} ≤
        (binomial (m + 1) (dyadicProb k)).real {(m + 2) / 2 ^ k} := by
      simpa only [floor_mul_dyadicProb] using
        binomial_max_le_of_le (Nat.le_succ (m + 1)) hq1 ((m + 3) / 2 ^ k)
    have hgap := binomial_dyadicProb_succ_gap_of_not_dvd hk hdvd ((m + 2) / 2 ^ k)
    have hden : 1 / ((4 : ℝ) ^ k * ((m : ℝ) + 2) ^ 2) ≤
        1 / ((4 : ℝ) ^ k * ((m : ℝ) + 1) ^ 2) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
          (by positivity))
    linarith

private lemma coeff_mul_pred_le_of_step {U V : ℝ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hU0 : 0 ≤ U.coeff 0) (hU : ∀ s < r, U.coeff s ≤ U.coeff (s + 1))
    (hV : ∀ j, 0 ≤ V.coeff j) : (U * V).coeff (r - 1) ≤ (U * V).coeff r := by
  rw [mul_comm U V, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (r - 1).succ = r by omega, show r.succ = r + 1 from rfl, Finset.sum_range_succ]
  have hsum_le : (∑ j ∈ Finset.range r, V.coeff j * U.coeff (r - 1 - j)) ≤
      ∑ j ∈ Finset.range r, V.coeff j * U.coeff (r - j) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hj_lt : j < r := Finset.mem_range.mp hj
      rw [show r - j = (r - 1 - j) + 1 by omega]
      exact mul_le_mul_of_nonneg_left (hU (r - 1 - j) (by omega)) (hV j)
  have hlast : 0 ≤ V.coeff r * U.coeff (r - r) := by rw [Nat.sub_self]; exact mul_nonneg (hV r) hU0
  linarith

private lemma binomialGenPoly_coeff_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ (binomialGenPoly m p).coeff j := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  have h := coeff_binomialGenPoly_eq_binomial_real_singleton m q j
  change (binomialGenPoly m p).coeff j = (binomial m q).real {j} at h
  rw [h]; exact measureReal_nonneg

private lemma binomialGenPoly_coeff_step_of_le {m r : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : (r : ℝ) ≤ ((m : ℝ) + 1) * a) {s : ℕ} (hs : s < r) :
    (binomialGenPoly m a).coeff s ≤ (binomialGenPoly m a).coeff (s + 1) := by
  let q : unitInterval := ⟨a, ha0.le, ha1.le⟩
  have h1 := coeff_binomialGenPoly_eq_binomial_real_singleton m q s
  have h2 := coeff_binomialGenPoly_eq_binomial_real_singleton m q (s + 1)
  change (binomialGenPoly m a).coeff s = (binomial m q).real {s} at h1
  change (binomialGenPoly m a).coeff (s + 1) = (binomial m q).real {s + 1} at h2
  rw [h1, h2]
  have hs_le : (s : ℝ) + 1 ≤ ((m : ℝ) + 1) * (q : ℝ) :=
    (show (s : ℝ) + 1 ≤ (r : ℝ) by exact_mod_cast Nat.succ_le_of_lt hs).trans hr
  have hsm : s < m := by
    have hlt := hs_le.trans_lt (mul_lt_of_lt_one_right (by positivity) ha1)
    exact_mod_cast (by linarith : (s : ℝ) < (m : ℝ))
  exact (eq_or_lt_of_le hs_le).elim
    (fun heq ↦ (binomial_real_singleton_eq_succ_of_eq ha1 hsm heq).le)
    (fun hlt ↦ (binomial_real_singleton_lt_succ_of_lt ha0 ha1 hsm hlt).le)

private lemma prod_binomialGenPoly_pred_le {m₁ m₂ r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hr_bound : (r : ℝ) ≤ ((m₁ : ℝ) + 1) * a) :
    (binomialGenPoly m₁ a * binomialGenPoly m₂ b).coeff (r - 1) ≤
      (binomialGenPoly m₁ a * binomialGenPoly m₂ b).coeff r :=
  coeff_mul_pred_le_of_step hr (binomialGenPoly_coeff_nonneg _ ha0.le ha1.le 0)
    (fun _ hs ↦ binomialGenPoly_coeff_step_of_le ha0 ha1 hr_bound hs)
    (binomialGenPoly_coeff_nonneg _ hb0 hb1)

/-- In the top half $2 i + 1 \le n$ with $k \ge 1$ and $r = \lfloor (i + 1) / 2^k \rfloor \ge 1$,
every non-initial bisection component ($t \ge 1$) assigns at least as much mass to `r` as to
`r - 1`. -/
theorem branchComponentProb_pred_le_of_pos {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i : Fin n)
    (hi : 2 * i.val + 1 ≤ n) (hr : 1 ≤ (i.val + 1) / 2 ^ k) {t : Fin (2 ^ k)}
    (ht : 1 ≤ t.val) :
    let r := (i.val + 1) / 2 ^ k
    branchComponentProb n i (bisectionWord k t)
        ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (add_one_div_two_pow_lt hk i)⟩ ≤
      branchComponentProb n i (bisectionWord k t) ⟨r, add_one_div_two_pow_lt hk i⟩ := by
  dsimp only; rw [branchComponentProb_bisectionWord_eq_coeff_mul,
    branchComponentProb_bisectionWord_eq_coeff_mul]; dsimp only
  refine prod_binomialGenPoly_pred_le hr
    (div_pos (by exact_mod_cast (show 0 < t.val by omega)) (by positivity))
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast t.isLt)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt t.isLt) (by positivity)) ?_
  have hr_div : (((i.val + 1) / 2 ^ k : ℕ) : ℝ) ≤ ((i.val : ℝ) + 1) / 2 ^ k :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (i.val + 1) (2 ^ k))
  have hm1 : (i.val : ℝ) + 1 ≤ ((n - 1 - i.val : ℕ) : ℝ) + 1 :=
    by exact_mod_cast (show i.val + 1 ≤ n - 1 - i.val + 1 by omega)
  have ht1 : (1 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast ht
  exact hr_div.trans <| (div_le_div_of_nonneg_right hm1 (by positivity)).trans <| by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht1 (by positivity)) (by positivity)

/-- Tie-breaking dominance at dyadic multiples in the top half: when $2 i + 1 \le n$, $k \ge 1$,
$r = (i + 1) / 2^k \ge 1$, and $2^k \mid (i + 1)$, the $k$-riffle transition probability at card
`r` is at least that at card `r - 1`. -/
theorem riffleProbMatrix_pow_pred_mode_le_mode {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (i : Fin n)
    (hi : 2 * i.val + 1 ≤ n) (hr : 1 ≤ (i.val + 1) / 2 ^ k) (hdvd : 2 ^ k ∣ (i.val + 1)) :
    let r := (i.val + 1) / 2 ^ k
    (riffleProbMatrix n ^ k) i
        ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (add_one_div_two_pow_lt hk i)⟩ ≤
      (riffleProbMatrix n ^ k) i ⟨r, add_one_div_two_pow_lt hk i⟩ := by
  dsimp only
  let r := (i.val + 1) / 2 ^ k
  let j₀ : Fin n := ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) (add_one_div_two_pow_lt hk i)⟩
  let j₁ : Fin n := ⟨r, add_one_div_two_pow_lt hk i⟩
  change (riffleProbMatrix n ^ k) i j₀ ≤ (riffleProbMatrix n ^ k) i j₁
  rw [riffleProbMatrix_pow_apply_eq_avg_bisection, riffleProbMatrix_pow_apply_eq_avg_bisection]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  rcases eq_or_ne t 0 with rfl | ht_ne
  · rw [bisectionWord_zero, branchComponentProb_replicate_false,
      branchComponentProb_replicate_false]
    have hbin (j : Fin n) : (i.val.choose j.val : ℝ) * (1 / 2 ^ k : ℝ) ^ j.val *
        (1 - 1 / 2 ^ k : ℝ) ^ (i.val - j.val) = (binomial i.val (dyadicProb k)).real {j.val} := by
      rw [binomial_real_singleton, coe_dyadicProb]
    rw [hbin j₀, hbin j₁]
    change (binomial i.val (dyadicProb k)).real {r - 1} ≤
      (binomial i.val (dyadicProb k)).real {r}
    have hr_le_i : r ≤ i.val := Nat.le_of_lt_succ
      (Nat.div_lt_self (Nat.succ_pos i.val) (Nat.one_lt_two_pow (n := k) (by omega)))
    have heq_mode : (((r - 1 : ℕ) : ℝ) + 1) = ((i.val : ℝ) + 1) * (dyadicProb k : ℝ) := by
      have hmul_real : (r : ℝ) * (2 : ℝ) ^ k = (i.val : ℝ) + 1 :=
        by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by exact_mod_cast Nat.sub_add_cancel hr,
        coe_dyadicProb, ← hmul_real]; field_simp
    have heq := binomial_real_singleton_eq_succ_of_eq (coe_dyadicProb_lt_one hk)
      (by omega : r - 1 < i.val) heq_mode
    rw [Nat.sub_add_cancel hr] at heq; exact heq.le
  · exact branchComponentProb_pred_le_of_pos hk i hi hr
      (Nat.one_le_iff_ne_zero.mpr fun hv ↦ ht_ne (Fin.ext hv))

/-- Midpoint reversal dominance for an even deck of size $2 m$ when $k \ge 1$ and $2^k \mid m$:
at the last position `⟨m - 1, _⟩` of the top half, card `r = m / 2 ^ k` has $k$-riffle transition
probability at least that of its reversed counterpart `Fin.rev ⟨r, _⟩`. -/
theorem riffleProbMatrix_pow_even_mid_rev_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m)
    (hdvd : 2 ^ k ∣ m) :
    let i : Fin (2 * m) := ⟨m - 1, by omega⟩
    let r := m / 2 ^ k
    (riffleProbMatrix (2 * m) ^ k) i
        (Fin.rev ⟨r, lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) (by omega)⟩) ≤
      (riffleProbMatrix (2 * m) ^ k) i
        ⟨r, lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) (by omega)⟩ := by
  dsimp only
  let i : Fin (2 * m) := ⟨m - 1, by omega⟩; let r := m / 2 ^ k
  have hr_pos : 1 ≤ r := by
    rcases hdvd with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦ by simp [hc0] at hc; omega
    dsimp [r]; rw [hc, Nat.mul_div_cancel_left _ (by positivity)]; exact hc_pos
  let j_r : Fin (2 * m) := ⟨r, lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) (by omega)⟩
  change (riffleProbMatrix (2 * m) ^ k) i (Fin.rev j_r) ≤ (riffleProbMatrix (2 * m) ^ k) i j_r
  rw [riffleProbMatrix_pow_apply_eq_avg_bisection, riffleProbMatrix_pow_apply_eq_avg_bisection]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrev_sum :
      (∑ t : Fin (2 ^ k), branchComponentProb (2 * m) i (bisectionWord k t) (Fin.rev j_r)) =
        ∑ t : Fin (2 ^ k), branchComponentProb (2 * m) (Fin.rev i) (bisectionWord k t) j_r := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Fin.revPerm_apply, ← map_not_bisectionWord]
    simpa [Fin.rev_rev] using branchComponentProb_rev (2 * m) (Fin.rev i) (bisectionWord k t) j_r
  rw [hrev_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
  let a : ℝ := (t.val : ℝ) / 2 ^ k; let b : ℝ := ((t.val : ℝ) + 1) / 2 ^ k
  let W : ℝ[X] := binomialGenPoly (m - 1) a * binomialGenPoly (m - 1) b
  have hrevi_val : (Fin.rev i).val = m := by rw [Fin.val_rev]; dsimp [i]; omega
  have hfactor (p : ℝ) : binomialGenPoly m p = bernoulliFactor p * binomialGenPoly (m - 1) p := by
    conv_lhs => rw [binomialGenPoly_def, show m = (m - 1) + 1 by omega, pow_succ']
    rw [← binomialGenPoly_def]
  have hlin_coeff (p : ℝ) :
      (bernoulliFactor p * W).coeff r = (1 - p) * W.coeff r + p * W.coeff (r - 1) := by
    rw [bernoulliFactor_def, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul]
    conv_lhs => rhs; rhs; rw [mul_comm, show r = (r - 1) + 1 by omega, Polynomial.coeff_mul_X]
  rw [branchComponentProb_bisectionWord_eq_coeff_mul,
    show 2 * m - 1 - (Fin.rev i).val = m - 1 by rw [hrevi_val]; omega, hrevi_val, hfactor b,
    show binomialGenPoly (m - 1) a * (bernoulliFactor b * binomialGenPoly (m - 1) b) =
      bernoulliFactor b * W by dsimp [W]; ring, hlin_coeff b,
    branchComponentProb_bisectionWord_eq_coeff_mul,
    show 2 * m - 1 - i.val = m by dsimp [i]; omega, show i.val = m - 1 from rfl, hfactor a,
    show bernoulliFactor a * binomialGenPoly (m - 1) a * binomialGenPoly (m - 1) b =
      bernoulliFactor a * W by dsimp [W]; ring, hlin_coeff a]
  have hW_step : W.coeff (r - 1) ≤ W.coeff r := by
    rcases eq_or_ne t 0 with rfl | ht_ne
    · have hW0 : W = binomialGenPoly (m - 1) (dyadicProb k : ℝ) := by
        dsimp [W, a, b]; rw [binomialGenPoly_def, bernoulliFactor_def]; simp
      rw [hW0, coeff_binomialGenPoly_eq_binomial_real_singleton,
        coeff_binomialGenPoly_eq_binomial_real_singleton]
      have h2k : 2 ≤ 2 ^ k := Nat.one_lt_two_pow (by omega)
      have hmul : r * 2 ^ k = m := Nat.div_mul_cancel hdvd
      have hr_lt_m : r < m := by nlinarith
      have heq_mode :
          (((r - 1 : ℕ) : ℝ) + 1) = (((m - 1 : ℕ) : ℝ) + 1) * (dyadicProb k : ℝ) := by
        have hmul_real : (r : ℝ) * (2 : ℝ) ^ k = (m : ℝ) := by exact_mod_cast hmul
        rw [show ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) by exact_mod_cast Nat.sub_add_cancel hr_pos,
          show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm,
          coe_dyadicProb, ← hmul_real]; field_simp
      have heq := binomial_real_singleton_eq_succ_of_eq (coe_dyadicProb_lt_one hk)
        (by omega : r - 1 < m - 1) heq_mode
      rw [Nat.sub_add_cancel hr_pos] at heq; exact heq.le
    · have ht1 : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr fun hv ↦ ht_ne (Fin.ext hv)
      refine prod_binomialGenPoly_pred_le hr_pos
        (div_pos (by exact_mod_cast (show 0 < t.val by omega)) (by positivity))
        ((div_lt_one (by positivity)).mpr (by exact_mod_cast t.isLt)) (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt t.isLt) (by positivity)) ?_
      have hmul_real : (r : ℝ) * (2 : ℝ) ^ k = (m : ℝ) :=
        by exact_mod_cast Nat.div_mul_cancel hdvd
      have ht_real : (1 : ℝ) ≤ (t.val : ℝ) := by exact_mod_cast ht1
      rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm,
        ← hmul_real]; dsimp [a]
      exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left ht_real (by positivity))).trans_eq
        (by field_simp)
  have hnn : 0 ≤ (b - a) * (W.coeff r - W.coeff (r - 1)) := by
    rw [show b - a = 1 / 2 ^ k by dsimp [a, b]; ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hW_step)
  linarith

/-! ### 4. Telescoping square-root sum bounds and cumulative binomial mode asymptotics -/

private lemma sqrt_succ_sub_mul_add {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
  calc (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x)
      = Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
    _ = (x + 1) - x := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hx]
    _ = 1 := by ring

private lemma inv_mul_sqrt_succ_le_sub (m : ℕ) (hm : 1 ≤ m) :
    1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
      2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  let x : ℝ := (m : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hm
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsx1_pos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hx1_pos
  have hs_lt : Real.sqrt x < Real.sqrt (x + 1) := Real.sqrt_lt_sqrt hx_pos.le (by linarith)
  rw [show ((m + 1 : ℕ) : ℝ) = x + 1 by dsimp [x]; push_cast; rfl]
  have hrhs : 2 / Real.sqrt x - 2 / Real.sqrt (x + 1) =
      2 / (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x)) := by
    have hsum_ne : Real.sqrt (x + 1) + Real.sqrt x ≠ 0 := by positivity
    field_simp [hsx_pos.ne', hsx1_pos.ne', hsum_ne]; nlinarith [sqrt_succ_sub_mul_add hx_pos.le]
  rw [hrhs, show 1 / ((x + 1) * Real.sqrt (x + 1)) = 2 / (2 * (x + 1) * Real.sqrt (x + 1)) by
    field_simp [hx1_pos.ne', hsx1_pos.ne']]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have hprod_le : Real.sqrt x * Real.sqrt (x + 1) ≤ x + 1 :=
    (mul_le_mul_of_nonneg_right hs_lt.le hsx1_pos.le).trans_eq (Real.mul_self_sqrt hx1_pos.le)
  have hsum_le : Real.sqrt (x + 1) + Real.sqrt x ≤ 2 * Real.sqrt (x + 1) := by linarith
  exact (mul_le_mul hprod_le hsum_le (by positivity) hx1_pos.le).trans_eq (by ring)

private lemma sum_inv_mul_sqrt_le_three_sub (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, 1 / ((m : ℝ) * Real.sqrt m)) ≤ 3 - 2 / Real.sqrt M := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp; norm_num
    · rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      linarith [ih hm1, inv_mul_sqrt_succ_le_sub m hm1]

/-- Telescoping upper bound $\sum_{m=1}^M m^{-3/2} \le 3$ for every $M \in \mathbb{N}$. -/
theorem sum_inv_mul_sqrt_le_three (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, 1 / ((m : ℝ) * Real.sqrt m)) ≤ 3 := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with rfl | hM
  · simp
  · linarith [sum_inv_mul_sqrt_le_three_sub M hM,
      show (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) by positivity]

private lemma sum_inv_sqrt_bounds (M : ℕ) :
    2 * Real.sqrt ((M + 1 : ℕ) : ℝ) - 2 ≤ (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) ∧
      (∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    let x : ℝ := ((m + 1 : ℕ) : ℝ)
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by positivity)
    have hlo_step : 2 * (Real.sqrt (x + 1) - Real.sqrt x) ≤ 1 / Real.sqrt x := by
      rw [le_div_iff₀ hsx_pos]
      nlinarith [sqrt_succ_sub_mul_add (show 0 ≤ x by positivity),
        Real.sqrt_le_sqrt (show x ≤ x + 1 by linarith)]
    have hhi_step : 1 / Real.sqrt x ≤ 2 * (Real.sqrt x - Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hsx_pos, show x = (m : ℝ) + 1 by dsimp [x]; push_cast; rfl]
      nlinarith [sqrt_succ_sub_mul_add (Nat.cast_nonneg m),
        Real.sqrt_le_sqrt (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)]
    refine ⟨?_, by linarith [ih.2]⟩
    rw [show ((m + 1 + 1 : ℕ) : ℝ) = x + 1 by dsimp [x]; push_cast; ring]; linarith [ih.1]

/-- Telescoping approximation $\left|\sum_{m=1}^M m^{-1/2} - 2\sqrt{M}\right| \le 2$ for every
$M \in \mathbb{N}$. -/
theorem abs_sum_inv_sqrt_sub_two_mul_sqrt_le (M : ℕ) :
    |(∑ m ∈ Finset.Icc 1 M, 1 / Real.sqrt (m : ℝ)) - 2 * Real.sqrt (M : ℝ)| ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := sum_inv_sqrt_bounds M
  have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Uniform $O(1)$-error asymptotic expansion of the cumulative mode probabilities of
`binomial m (dyadicProb k)` for $k \ge 1$: there exists $C \ge 0$ such that for all
$M \in \mathbb{N}$,
$\left|\sum_{m=0}^{M-1} \mathrm{Bin}(m, 2^{-k})(\{\lfloor (m + 1)/2^k \rfloor\}) -
\frac{2^{k+1}}{\sqrt{2\pi(2^k - 1)}} \sqrt{M}\right| \le C$. -/
theorem exists_bound_sum_binomial_dyadicProb_mode {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      |(∑ m ∈ Finset.range M,
          (ProbabilityTheory.binomial m (dyadicProb k)).real {(m + 1) / 2 ^ k}) -
        ((2 : ℝ) ^ k * 2 / Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1))) *
          Real.sqrt (M : ℝ)| ≤ C := by
  let q := dyadicProb k
  have hq0 : 0 < (q : ℝ) := coe_dyadicProb_pos k; have hq1 : (q : ℝ) < 1 := coe_dyadicProb_lt_one hk
  let α : ℝ := (q : ℝ) * (1 - (q : ℝ))
  have hα_pos : 0 < α := mul_pos hq0 (sub_pos.mpr hq1)
  let κ : ℝ := (2 : ℝ) ^ k / Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1))
  have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
      by exact_mod_cast (Nat.one_lt_two_pow (n := k) (by omega) : 2 ≤ 2 ^ k)
    linarith
  have hκ_nn : 0 ≤ κ := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  let C : ℝ := 1 + (1000 / (α * Real.sqrt α)) * 3 + κ * 3
  refine ⟨C, by positivity, fun M ↦ ?_⟩
  rcases M with _ | N
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero,
      sub_self, abs_zero]; positivity
  · rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    let a : ℕ → ℝ := fun m ↦ (binomial m q).real {(m + 1) / 2 ^ k}
    let g : ℕ → ℝ := fun m ↦ 1 / Real.sqrt (2 * Real.pi * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
    have hg_eq (m : ℕ) (hm : 1 ≤ m) : g m = κ * (1 / Real.sqrt (m : ℝ)) := by
      have hα_eq : α = ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k) ^ 2 := by
        change (1 / (2 : ℝ) ^ k) * (1 - 1 / (2 : ℝ) ^ k) = _; field_simp
      have harg : 2 * Real.pi * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) =
          ((2 * Real.pi * ((2 : ℝ) ^ k - 1)) / ((2 : ℝ) ^ k) ^ 2) * (m : ℝ) := by
        rw [show (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = (m : ℝ) * α by dsimp [α]; ring, hα_eq]; ring
      have hsq_sqrt : Real.sqrt (2 * Real.pi * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) =
          (Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1)) / (2 : ℝ) ^ k) * Real.sqrt (m : ℝ) := by
        rw [harg, Real.sqrt_mul (by positivity),
          Real.sqrt_div (mul_nonneg (by positivity) (by linarith)), Real.sqrt_sq (by positivity)]
      dsimp [g, κ]; rw [hsq_sqrt]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hden_pos : 0 < Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1)) :=
        Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
      field_simp [hden_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
    have hnear (m : ℕ) : |(((m + 1) / 2 ^ k : ℕ) : ℝ) - (m : ℝ) * (q : ℝ)| ≤ 1 := by
      have hle_mul : (((m + 1) / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (m : ℝ) + 1 :=
        by exact_mod_cast Nat.div_mul_le_self (m + 1) (2 ^ k)
      have hlt_mul : (m : ℝ) + 1 < ((((m + 1) / 2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k := by
        exact_mod_cast (mul_comm (2 ^ k) ((m + 1) / 2 ^ k + 1) ▸
          Nat.lt_mul_div_succ (m + 1) (by positivity))
      have hmq : (m : ℝ) * (q : ℝ) = (m : ℝ) / (2 : ℝ) ^ k := by
        rw [show (q : ℝ) = 1 / (2 : ℝ) ^ k from rfl]; ring
      have hdiv1 := div_le_div_of_nonneg_right hle_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      have hdiv2 := div_le_div_of_nonneg_right hlt_mul.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      rw [mul_div_cancel_right₀ _ (by positivity), add_div] at hdiv1 hdiv2
      have h1 : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hpos1 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have herr_sum : |∑ m ∈ Finset.Icc 1 N, (a m - g m)| ≤ (1000 / (α * Real.sqrt α)) * 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun m : ℕ ↦ (1000 / (α * Real.sqrt α)) *
          (1 / ((m : ℝ) * Real.sqrt (m : ℝ)))) fun m hm ↦ ?_).trans ?_
      · have hloc := abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one
          (Finset.mem_Icc.mp hm).1 hq0 hq1 (hnear m)
        have hrw : 1000 / ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) *
            Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) =
            (1000 / (α * Real.sqrt α)) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
          rw [show (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = (m : ℝ) * α by dsimp [α]; ring,
            Real.sqrt_mul (Nat.cast_nonneg m)]
          field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hα_pos).ne']
        rwa [hrw] at hloc
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three N) (by positivity)
    have hsum_g : ∑ m ∈ Finset.Icc 1 N, g m =
        κ * ∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ hg_eq m (Finset.mem_Icc.mp hm).1
    have hsqrt_sum :
        |(∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ)) -
            2 * Real.sqrt ((N + 1 : ℕ) : ℝ)| ≤ 3 := by
      have hfull := abs_sum_inv_sqrt_sub_two_mul_sqrt_le (N + 1)
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)] at hfull
      have hlast_nn : 0 ≤ 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
      have hlast_le : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀
        (by simpa only [Real.sqrt_one] using
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)))
        (by positivity)
      rw [abs_le] at hfull ⊢; exact ⟨by linarith, by linarith⟩
    have ha0_abs : |a 0| ≤ 1 := (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
    change |(a 0 + ∑ m ∈ Finset.Icc 1 N, a m) -
      ((2 : ℝ) ^ k * 2 / Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1))) *
        Real.sqrt ((N + 1 : ℕ) : ℝ)| ≤ C
    rw [show (a 0 + ∑ m ∈ Finset.Icc 1 N, a m) -
        ((2 : ℝ) ^ k * 2 / Real.sqrt (2 * Real.pi * ((2 : ℝ) ^ k - 1))) *
          Real.sqrt ((N + 1 : ℕ) : ℝ) = a 0 + (∑ m ∈ Finset.Icc 1 N, (a m - g m)) +
            κ * ((∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ)) -
              2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) by
      rw [Finset.sum_sub_distrib, hsum_g]; dsimp [κ]; ring]
    have htri1 := abs_add_le (a 0 + ∑ m ∈ Finset.Icc 1 N, (a m - g m))
      (κ * ((∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ)) - 2 * Real.sqrt ((N + 1 : ℕ) : ℝ)))
    have htri2 := abs_add_le (a 0) (∑ m ∈ Finset.Icc 1 N, (a m - g m))
    have hκ_mul : |κ * ((∑ m ∈ Finset.Icc 1 N, 1 / Real.sqrt (m : ℝ)) -
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ))| ≤ κ * 3 := by
      rw [abs_mul, abs_of_nonneg hκ_nn]; exact mul_le_mul_of_nonneg_left hsqrt_sum hκ_nn
    dsimp [C]; linarith

end Papers.arxiv_2205_08793
