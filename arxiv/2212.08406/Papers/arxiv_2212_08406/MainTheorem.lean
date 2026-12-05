module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Combinatorics.SetFamily.LYM
public import Papers.arxiv_2212_08406.Optimality
public import Papers.arxiv_2212_08406.ShadowLemma

/-!
# Antichain Codes: Main Theorem and Inductive Falling Bound

Formalization of Theorem 1.1 (`\label{thm:main}`, lines 112–115) and its Section 2 proof
(`lines 260–274`) from Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
*Antichain Codes* (`arXiv:2212.08406`, `Temp_Antichains.tex`),
together with a verified repair and Graham–Sloane counterexample for the proof-step inequality
at lines 271–272:

1. **Inductive falling-set bounds**: defines `Papers.«arxiv-2212.08406».inductiveLayers`, proves
   the one-step shadow-falling inequality `Papers.«arxiv-2212.08406».falling_step_le` from
   `Papers.«arxiv-2212.08406».shadow_expansion_lemma`, iterates it to
   `Papers.«arxiv-2212.08406».inductive_falling_bound`, and repairs lines 271–272 via
   `Papers.«arxiv-2212.08406».repaired_inductive_and_bottom_layer_bound` by splitting at
   `(n + 1) / 2` and bounding the bottom residue layer `k - r` directly via
   `Papers.«arxiv-2212.08406».card_mul_choose_le_of_isDistCode`.
2. **Main theorem and optimality equivalence**: proves the uniform upper bound
   `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound`, its finite-type variant
   `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound_of_fintype`, the extremal upper
   bound `Papers.«arxiv-2212.08406».maxAntichainCodeCard_le_const_mul`, the asymptotic
   `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isBigO` and
   `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isTheta` bounds (combining with
   `Papers.«arxiv-2212.08406».two_pow_mul_rpow_isBigO_maxAntichainCodeCard`), and a concrete
   witness connecting `Papers.«arxiv-2212.08406».fanoFinSeven` with the upper bound.
3. **Graham–Sloane counterexamples to lines 271–272**: defines
   `Papers.«arxiv-2212.08406».grahamSloaneFiber`, proves it is an antichain and a distance-`3`
   code, gives a concrete counterexample at `n = 240, r = 1, i = 121, k = 122`
   (`Papers.«arxiv-2212.08406».lines_271_272_counterexample_240`), and refutes the unsplit
   inequality for arbitrarily large `n`
   (`Papers.«arxiv-2212.08406».lines_271_272_counterexample`).

## Main declarations

* `Papers.«arxiv-2212.08406».inductiveLayers`, `Papers.«arxiv-2212.08406».inductiveLayers_def`,
  `Papers.«arxiv-2212.08406».mem_inductiveLayers`.
* `Papers.«arxiv-2212.08406».falling_step_le`.
* `Papers.«arxiv-2212.08406».inductive_falling_bound`.
* `Papers.«arxiv-2212.08406».repaired_inductive_and_bottom_layer_bound`.
* `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound`,
  `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound_of_fintype`.
* `Papers.«arxiv-2212.08406».maxAntichainCodeCard_le_const_mul`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isBigO`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isTheta`.
* `Papers.«arxiv-2212.08406».antichain_isDistCode_fanoFinSeven_witness`.
* `Papers.«arxiv-2212.08406».grahamSloaneFiber`,
  `Papers.«arxiv-2212.08406».grahamSloaneFiber_def`,
  `Papers.«arxiv-2212.08406».mem_grahamSloaneFiber`,
  `Papers.«arxiv-2212.08406».grahamSloaneFiber_isAntichain`,
  `Papers.«arxiv-2212.08406».grahamSloaneFiber_isDistCode`.
* `Papers.«arxiv-2212.08406».lines_271_272_counterexample_240`,
  `Papers.«arxiv-2212.08406».lines_271_272_counterexample`.

## Source correspondence

From `Temp_Antichains.tex` (`arXiv:2212.08406`):

* Theorem 1.1 (`\label{thm:main}`, `lines 112–115`):
  `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound`,
  `Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound_of_fintype`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_le_const_mul`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isBigO`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_isTheta`.
* Section 2 (`lines 265–266`): `Papers.«arxiv-2212.08406».falling_step_le`.
* Eq. `\eqref{eq:inductive}` (`lines 267–269`): `Papers.«arxiv-2212.08406».inductiveLayers`,
  `Papers.«arxiv-2212.08406».inductive_falling_bound`.
* Section 2 (`lines 271–273`, repaired):
  `Papers.«arxiv-2212.08406».repaired_inductive_and_bottom_layer_bound`,
  `Papers.«arxiv-2212.08406».lines_271_272_counterexample_240`,
  `Papers.«arxiv-2212.08406».lines_271_272_counterexample`.

## Formalization notes

In Section 2 (`Temp_Antichains.tex`, `arXiv:2212.08406`, `lines 271–272`), the proof chooses
`k ≥ n / 2` minimal with `k ≡ i - 2r [MOD 3r]` and applies Eq. `\eqref{eq:inductive}` to claim
that for `n` sufficiently large, `(n ^ r / (4 * (2 * r) ^ (3 * r))) * (|A| - 1.9 ^ n) ≤ |S_k|`.
Two discrepancies arise here:

1. When `k ≥ n / 2 + r`, the bottom layer `l = k - r` satisfies `l ≥ n / 2` and `l ≡ i [MOD 3r]`
   while `l < k`, so `A # (k - r)` is omitted from `inductiveLayers n r k`. Taking `r = 1`,
   `n = 6 * m`, `i = 3 * m + 1`, `k = 3 * m + 2`, and a maximum Graham–Sloane fiber in layer
   `3 * m + 1` yields `falling k A = ∅` while `#A > 1.9 ^ n` for arbitrarily large `n`
   (`Papers.«arxiv-2212.08406».lines_271_272_counterexample`, with concrete witness at `n = 240`
   in `Papers.«arxiv-2212.08406».lines_271_272_counterexample_240`).
2. Line 271 also prints `k < n / 2` in place of `l < n / 2` (and since the paper omits floors
   and ceilings per line 158, splitting at `(n + 1) / 2` ensures elements of the upper half
   satisfy `(n : ℝ) / 2 ≤ #x` for odd `n` as well).

Both issues are resolved in `Papers.«arxiv-2212.08406».repaired_inductive_and_bottom_layer_bound`
by splitting at `(n + 1) / 2` and bounding the single bottom layer `k - r` directly via
`Papers.«arxiv-2212.08406».card_mul_choose_le_of_isDistCode`.
-/

public section

namespace Papers.arxiv_2212_08406

open Finset
open scoped FinsetFamily

/-! ### 1. Inductive falling-set bounds -/

section InductiveFalling

/-- The layers `l ∈ [k, 3n / 4 - 3r]` congruent to `k + 2r` modulo `3r` summed in the inductive
falling bound. -/
noncomputable def inductiveLayers (n r k : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun l ↦
    k ≤ l ∧ (l : ℝ) ≤ 3 * (n : ℝ) / 4 - 3 * r ∧ l ≡ k + 2 * r [MOD 3 * r]

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».inductiveLayers`. -/
theorem inductiveLayers_def (n r k : ℕ) :
    inductiveLayers n r k =
      (Finset.range (n + 1)).filter fun l ↦
        k ≤ l ∧ (l : ℝ) ≤ 3 * (n : ℝ) / 4 - 3 * r ∧ l ≡ k + 2 * r [MOD 3 * r] := by
  rfl

/-- Elementwise membership characterization of `Papers.«arxiv-2212.08406».inductiveLayers`. -/
@[simp, grind =]
theorem mem_inductiveLayers {n r k l : ℕ} :
    l ∈ inductiveLayers n r k ↔
      l ≤ n ∧ k ≤ l ∧ (l : ℝ) ≤ 3 * (n : ℝ) / 4 - 3 * r ∧ l ≡ k + 2 * r [MOD 3 * r] := by
  rw [inductiveLayers_def, mem_filter, mem_range, Nat.lt_succ_iff]

/-- One inductive step of the falling-set inequality: for `1 ≤ r`, `8 * r ≤ Fintype.card α`, an
antichain distance-`(2r + 1)` code `A`, and `Fintype.card α / 2 ≤ k ≤ 3 * Fintype.card α / 4 - 3r`,
passing from `falling (k + 3r) A` down to `falling k A` gains at least
`(Fintype.card α) ^ r * #(A # (k + 2r)) / (4 * (2r) ^ (3r))`. -/
theorem falling_step_le {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    (hk_lo : (Fintype.card α : ℝ) / 2 ≤ k) (hk_hi : (k : ℝ) ≤ 3 * Fintype.card α / 4 - 3 * r)
    {A : Finset (Finset α)} (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset α)))
    (hDist : IsDistCode (2 * r + 1) A) :
    (#(falling (k + 3 * r) A) : ℝ) +
        (Fintype.card α : ℝ) ^ r * (#(A # (k + 2 * r)) : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) ≤
      (#(falling k A) : ℝ) := by
  have hk'_lo : (Fintype.card α : ℝ) / 2 + 3 * r ≤ ((k + 3 * r : ℕ) : ℝ) := by
    push_cast; linarith
  have hk'_hi : ((k + 3 * r : ℕ) : ℝ) ≤ 3 * Fintype.card α / 4 := by
    push_cast; linarith
  have hS : falling (k + 3 * r) A ⊆ powersetCard (k + 3 * r) univ := by
    intro s hs
    rw [mem_powersetCard]
    exact ⟨subset_univ s, (mem_falling.mp hs).2⟩
  have hA' :
      A # (k + 2 * r) ⊆ powersetCard ((k + 3 * r) - r) univ \ ∂^[r] (falling (k + 3 * r) A) := by
    intro x hx
    rw [mem_slice] at hx
    rw [mem_sdiff, mem_powersetCard, show k + 3 * r - r = k + 2 * r by omega]
    refine ⟨⟨subset_univ x, hx.2⟩, fun hsh ↦ ?_⟩
    rw [mem_shadow_iterate_iff_exists_sdiff] at hsh
    obtain ⟨s, hs, hxs, _⟩ := hsh
    rw [mem_falling] at hs
    obtain ⟨⟨t, ht, hst⟩, hscard⟩ := hs
    have hxt : x ⊆ t := hxs.trans hst
    have hcard_lt : #x < #t := by
      have := card_le_card hst
      omega
    have hx_ne : x ≠ t := fun h ↦ by rw [h] at hcard_lt; exact lt_irrefl _ hcard_lt
    exact hAnti hx.1 ht hx_ne hxt
  have hDist' : IsDistCode (2 * r + 1) (A # (k + 2 * r)) := hDist.subset slice_subset
  have hlem := shadow_expansion_lemma hr hnr hk'_lo hk'_hi hS hA' hDist'
  have hsub : ∂^[3 * r] (falling (k + 3 * r) A) ∪ ∂^[2 * r] (A # (k + 2 * r)) ⊆ falling k A := by
    intro u hu
    rw [mem_union] at hu
    rw [mem_falling]
    rcases hu with hu | hu
    · rw [mem_shadow_iterate_iff_exists_sdiff] at hu
      obtain ⟨s, hs, hus, hdiff⟩ := hu
      rw [mem_falling] at hs
      obtain ⟨⟨t, ht, hst⟩, hscard⟩ := hs
      have hcard := card_sdiff_add_card_eq_card hus
      refine ⟨⟨t, ht, hus.trans hst⟩, by omega⟩
    · rw [mem_shadow_iterate_iff_exists_sdiff] at hu
      obtain ⟨s, hs, hus, hdiff⟩ := hu
      rw [mem_slice] at hs
      have hcard := card_sdiff_add_card_eq_card hus
      refine ⟨⟨s, hs.1, hus⟩, by omega⟩
  have hcard_le :
      (#(∂^[3 * r] (falling (k + 3 * r) A) ∪ ∂^[2 * r] (A # (k + 2 * r))) : ℝ) ≤
        (#(falling k A) : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hlem.trans hcard_le

private lemma eq_of_modEq_of_lt_add {a b M : ℕ} (hmod : a % M = b % M)
    (hab : a < b + M) (hba : b < a + M) : a = b := by
  have ha := Nat.div_add_mod a M
  have hb := Nat.div_add_mod b M
  rcases lt_trichotomy (a / M) (b / M) with h | h | h
  · have : M * (a / M + 1) ≤ M * (b / M) := Nat.mul_le_mul_left M h
    nlinarith
  · nlinarith
  · have : M * (b / M + 1) ≤ M * (a / M) := Nat.mul_le_mul_left M h
    nlinarith

private lemma inductiveLayers_subset_insert {n r k : ℕ} (hr : 1 ≤ r) :
    inductiveLayers n r k ⊆ insert (k + 2 * r) (inductiveLayers n r (k + 3 * r)) := by
  intro l hl
  rw [mem_inductiveLayers] at hl
  rcases hl with ⟨hln, hkl, hhi, hmod⟩
  rw [mem_insert, mem_inductiveLayers]
  by_cases hstep : k + 3 * r ≤ l
  · refine Or.inr ⟨hln, hstep, hhi, ?_⟩
    rw [show k + 3 * r + 2 * r = (k + 2 * r) + 3 * r by ring]
    exact hmod.trans (by rw [Nat.ModEq, Nat.add_mod_right])
  · left
    have hlt : l < k + 3 * r := lt_of_not_ge hstep
    have hdiff_mod : (l - k) % (3 * r) = (2 * r) % (3 * r) := by
      have hmod' : k + (l - k) ≡ k + 2 * r [MOD 3 * r] := by
        simpa only [Nat.add_sub_of_le hkl] using hmod
      exact Nat.ModEq.add_left_cancel' k hmod'
    have hl_sub : l - k < 3 * r := by omega
    have h2r_lt : 2 * r < 3 * r := by omega
    rw [Nat.mod_eq_of_lt hl_sub, Nat.mod_eq_of_lt h2r_lt] at hdiff_mod
    omega

/-- Iterated falling-set bound: for `1 ≤ r`, `8 * r ≤ Fintype.card α`, an antichain
distance-`(2r + 1)` code `A`, and `Fintype.card α / 2 ≤ k`, the size of `falling k A` is at least
`((Fintype.card α) ^ r / (4 * (2r) ^ (3r))) * ∑ l ∈ inductiveLayers (Fintype.card α) r k, #(A # l)`.
-/
theorem inductive_falling_bound {α : Type*} [Fintype α] [DecidableEq α] {r k : ℕ}
    (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α) (hk_lo : (Fintype.card α : ℝ) / 2 ≤ k)
    {A : Finset (Finset α)} (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset α)))
    (hDist : IsDistCode (2 * r + 1) A) :
    ((Fintype.card α : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) *
        ∑ l ∈ inductiveLayers (Fintype.card α) r k, (#(A # l) : ℝ) ≤
      (#(falling k A) : ℝ) := by
  let P : ℕ → Prop := fun d ↦
    ∀ k : ℕ, Fintype.card α - k = d → (Fintype.card α : ℝ) / 2 ≤ k →
      ((Fintype.card α : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) *
          ∑ l ∈ inductiveLayers (Fintype.card α) r k, (#(A # l) : ℝ) ≤
        (#(falling k A) : ℝ)
  suffices hP : ∀ d, P d from hP (Fintype.card α - k) k rfl hk_lo
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hd hk_lo'
    by_cases hhi : (k : ℝ) ≤ 3 * Fintype.card α / 4 - 3 * r
    · have hk_add : k + 3 * r ≤ Fintype.card α := by
        have h4 : (4 : ℝ) * (k + 3 * r) ≤ 4 * Fintype.card α := by linarith
        exact_mod_cast (by linarith : (k : ℝ) + 3 * r ≤ Fintype.card α)
      have hd_lt : Fintype.card α - (k + 3 * r) < d := by omega
      have hk_lo_next : (Fintype.card α : ℝ) / 2 ≤ ((k + 3 * r : ℕ) : ℝ) := by
        push_cast; linarith
      have hih := ih (Fintype.card α - (k + 3 * r)) hd_lt (k + 3 * r) rfl hk_lo_next
      have hstep := falling_step_le hr hnr hk_lo' hhi hAnti hDist
      have hnot_mem : k + 2 * r ∉ inductiveLayers (Fintype.card α) r (k + 3 * r) := by
        intro hmem
        rw [mem_inductiveLayers] at hmem
        omega
      have hsum_le :
          ∑ l ∈ inductiveLayers (Fintype.card α) r k, (#(A # l) : ℝ) ≤
            (#(A # (k + 2 * r)) : ℝ) +
              ∑ l ∈ inductiveLayers (Fintype.card α) r (k + 3 * r), (#(A # l) : ℝ) := by
        calc
          ∑ l ∈ inductiveLayers (Fintype.card α) r k, (#(A # l) : ℝ)
              ≤ ∑ l ∈ insert (k + 2 * r) (inductiveLayers (Fintype.card α) r (k + 3 * r)),
                  (#(A # l) : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (inductiveLayers_subset_insert hr)
                  fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (#(A # (k + 2 * r)) : ℝ) +
                ∑ l ∈ inductiveLayers (Fintype.card α) r (k + 3 * r), (#(A # l) : ℝ) :=
                sum_insert hnot_mem
      have hc_nonneg : 0 ≤ (Fintype.card α : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_le hc_nonneg
      have hring :
          (Fintype.card α : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r)) *
              ((#(A # (k + 2 * r)) : ℝ) +
                ∑ l ∈ inductiveLayers (Fintype.card α) r (k + 3 * r), (#(A # l) : ℝ)) =
            (Fintype.card α : ℝ) ^ r * (#(A # (k + 2 * r)) : ℝ) / (4 * (2 * r : ℝ) ^ (3 * r)) +
              (Fintype.card α : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r)) *
                ∑ l ∈ inductiveLayers (Fintype.card α) r (k + 3 * r), (#(A # l) : ℝ) := by
        ring
      linarith
    · have hemp : inductiveLayers (Fintype.card α) r k = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro l hl
        rw [mem_inductiveLayers] at hl
        have : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl.2.1
        linarith
      rw [hemp, sum_empty, mul_zero]
      exact Nat.cast_nonneg _

private lemma bottom_layer_card_bound {α : Type*} [Fintype α] [DecidableEq α]
    {r k : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    {B_bot : Finset (Finset α)} (hDist : IsDistCode (2 * r + 1) B_bot)
    (hlo : ∀ x ∈ B_bot, (Fintype.card α + 1) / 2 ≤ #x)
    (hcard : ∀ x ∈ B_bot, #x = k - r) :
    (#B_bot : ℝ) ≤
      (2 * r : ℝ) ^ r * (Fintype.card α : ℝ) ^ (-(r : ℝ)) *
        ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by
  let n : ℕ := Fintype.card α
  rcases B_bot.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_eq : #x₀ = k - r := hcard x₀ hx₀
    have hx₀_lo : (n + 1) / 2 ≤ #x₀ := hlo x₀ hx₀
    have hn_le_kr : n ≤ 2 * (k - r) := by omega
    have hn_half_le : (n : ℝ) / 2 ≤ ((k - r : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((k - r : ℕ) : ℝ) := by exact_mod_cast hn_le_kr
      linarith
    have hBbot_sub : B_bot ⊆ powersetCard (k - r) univ := fun x hx ↦
      mem_powersetCard.mpr ⟨subset_univ x, hcard x hx⟩
    have hkr_ge_r : r ≤ k - r := by omega
    have hmul_real : (#B_bot : ℝ) * ((k - r).choose r : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      exact_mod_cast (card_mul_choose_le_of_isDistCode hDist hBbot_sub hkr_ge_r).trans
        (Nat.choose_le_middle (k - r - r) n)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow_choose : ((n : ℝ) / (2 * r : ℝ)) ^ r ≤ ((k - r).choose r : ℝ) := by
      have hdiv_le : (n : ℝ) / (2 * r : ℝ) ≤ ((k - r : ℕ) : ℝ) / r := by
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        nlinarith
      exact (pow_le_pow_left₀ (by positivity) hdiv_le r).trans
        (pow_div_le_choose hr hkr_ge_r)
    have hBbot_mul_pow :
        (#B_bot : ℝ) * ((n : ℝ) / (2 * r : ℝ)) ^ r ≤ (n.choose (n / 2) : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_choose (Nat.cast_nonneg _)).trans hmul_real
    have hrpow_eq : (n : ℝ) ^ (-(r : ℝ)) = ((n : ℝ) ^ r)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    rw [hrpow_eq]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    rw [div_pow] at hBbot_mul_pow
    calc
      (#B_bot : ℝ)
          = ((#B_bot : ℝ) * ((n : ℝ) ^ r / (2 * r : ℝ) ^ r)) *
              ((2 * r : ℝ) ^ r * ((n : ℝ) ^ r)⁻¹) := by field_simp
      _ ≤ (n.choose (n / 2) : ℝ) * ((2 * r : ℝ) ^ r * ((n : ℝ) ^ r)⁻¹) :=
            mul_le_mul_of_nonneg_right hBbot_mul_pow (by positivity)
      _ = (2 * r : ℝ) ^ r * ((n : ℝ) ^ r)⁻¹ * (n.choose (n / 2) : ℝ) := by ring

/-- Repaired inductive and bottom-layer bound: for `1 ≤ r`, `8 * r ≤ Fintype.card α`, and an
antichain distance-`(2r + 1)` code `B` supported on layers `l ∈ [(n + 1) / 2, 3n / 4 - 3r)` in a
single residue class `l ≡ i [MOD 3r]`, splitting `B` at the smallest `k ≥ (n + 1) / 2` with
`k + 2r ≡ i [MOD 3r]` leaves at most one bottom layer `k - r` (bounded directly via
`Papers.«arxiv-2212.08406».card_mul_choose_le_of_isDistCode`) plus the inductive layers bounded by
`Papers.«arxiv-2212.08406».inductive_falling_bound`. -/
theorem repaired_inductive_and_bottom_layer_bound {α : Type*} [Fintype α] [DecidableEq α]
    {r i : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    {B : Finset (Finset α)} (hAnti : IsAntichain (· ⊆ ·) (B : Set (Finset α)))
    (hDist : IsDistCode (2 * r + 1) B)
    (hlo : ∀ x ∈ B, (Fintype.card α + 1) / 2 ≤ #x)
    (hmod : ∀ x ∈ B, #x ≡ i [MOD 3 * r])
    (hhi : ∀ x ∈ B, (#x : ℝ) < 3 * Fintype.card α / 4 - 3 * r) :
    (#B : ℝ) ≤
      ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
        (Fintype.card α : ℝ) ^ (-(r : ℝ)) *
        ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) := by
  let n : ℕ := Fintype.card α
  let m : ℕ := (n + 1) / 2
  let M : ℕ := 3 * r
  have hM_pos : 0 < M := by omega
  let d : ℕ := ((i + r) % M + M - m % M) % M
  let k : ℕ := m + d
  have hm_le_k : m ≤ k := Nat.le_add_right m d
  have hk_lt_m : k < m + M := Nat.add_lt_add_left (Nat.mod_lt _ hM_pos) m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_mod : k + 2 * r ≡ i [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hsub : m % M ≤ (i + r) % M + M := (Nat.mod_lt m hM_pos).le.trans (Nat.le_add_left _ _)
    have hd_cast : ((d : ℕ) : ZMod M) = (i : ZMod M) + (r : ZMod M) - (m : ZMod M) := by
      dsimp only [d]
      rw [ZMod.natCast_mod, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_mod,
        ZMod.natCast_mod, ZMod.natCast_self, add_zero, Nat.cast_add]
    push_cast [k]
    rw [hd_cast]
    have hM_eq : (2 : ZMod M) * (r : ZMod M) + (r : ZMod M) = 0 := by
      have hcast : ((2 * r + r : ℕ) : ZMod M) = (2 : ZMod M) * (r : ZMod M) + (r : ZMod M) := by
        push_cast; rfl
      rw [← hcast, show 2 * r + r = M by omega, ZMod.natCast_self]
    calc
      (m : ZMod M) + ((i : ZMod M) + (r : ZMod M) - (m : ZMod M)) + 2 * (r : ZMod M)
          = (i : ZMod M) + (2 * (r : ZMod M) + (r : ZMod M)) := by ring
      _ = (i : ZMod M) := by rw [hM_eq, add_zero]
  let B_bot : Finset (Finset α) := B.filter fun x ↦ #x < k
  let B_ind : Finset (Finset α) := B.filter fun x ↦ k ≤ #x
  have hB_card : #B = #B_bot + #B_ind := by
    simpa only [B_bot, B_ind, not_lt] using
      (card_filter_add_card_filter_not (s := B) (p := fun x ↦ #x < k)).symm
  have hbot_card : ∀ x ∈ B_bot, #x = k - r := by
    intro x hx
    rw [mem_filter] at hx
    have hxm : m ≤ #x := hlo x hx.1
    have hx_mod : #x ≡ k - r [MOD M] := by
      have hkr : k + 2 * r = (k - r) + M := by omega
      have h1 : #x ≡ k + 2 * r [MOD M] := (hmod x hx.1).trans hk_mod.symm
      rw [hkr] at h1
      exact h1.trans (by rw [Nat.ModEq, Nat.add_mod_right])
    exact eq_of_modEq_of_lt_add hx_mod (by omega) (by omega)
  have hbot_bound :
      (#B_bot : ℝ) ≤ (2 * r : ℝ) ^ r * (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) :=
    bottom_layer_card_bound hr hnr (hDist.subset (filter_subset _ _))
      (fun x hx ↦ hlo x (mem_filter.mp hx).1) hbot_card
  have hind_bound :
      (#B_ind : ℝ) ≤
        4 * (2 * r : ℝ) ^ (3 * r) * (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) := by
    have hBind_sub : B_ind ⊆ B := filter_subset _ _
    have hk_lo_real : (n : ℝ) / 2 ≤ k := by
      have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
      linarith
    have hfall := inductive_falling_bound hr hnr hk_lo_real
      (hAnti.subset (coe_subset.mpr hBind_sub)) (hDist.subset hBind_sub)
    have hfall_sub : falling k B_ind ⊆ powersetCard k univ := fun s hs ↦
      mem_powersetCard.mpr ⟨subset_univ s, (mem_falling.mp hs).2⟩
    have hfall_le : (#(falling k B_ind) : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      have h1 : #(falling k B_ind) ≤ n.choose k := by
        simpa only [card_powersetCard, card_univ] using card_le_card hfall_sub
      exact_mod_cast h1.trans (Nat.choose_le_middle k n)
    have hmaps : ∀ x ∈ B_ind, #x ∈ inductiveLayers n r k := fun x hx ↦ by
      rw [mem_filter] at hx
      rw [mem_inductiveLayers]
      exact ⟨card_le_univ x, hx.2, (hhi x hx.1).le, (hmod x hx.1).trans hk_mod.symm⟩
    have hcard_ind :
        (#B_ind : ℝ) = ∑ l ∈ inductiveLayers n r k, (#(B_ind # l) : ℝ) := by
      exact_mod_cast (by
        rw [card_eq_sum_card_fiberwise hmaps]
        refine sum_congr rfl fun l _ ↦ congrArg card (ext fun x ↦ ?_)
        rw [mem_filter, mem_slice] : #B_ind = ∑ l ∈ inductiveLayers n r k, #(B_ind # l))
    have hcomb :
        ((n : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) * (#B_ind : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      rw [hcard_ind]
      exact hfall.trans hfall_le
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    calc
      (#B_ind : ℝ)
          = (((n : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) * (#B_ind : ℝ)) *
              (4 * (2 * r : ℝ) ^ (3 * r) * ((n : ℝ) ^ r)⁻¹) := by field_simp
      _ ≤ (n.choose (n / 2) : ℝ) * (4 * (2 * r : ℝ) ^ (3 * r) * ((n : ℝ) ^ r)⁻¹) :=
            mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = 4 * (2 * r : ℝ) ^ (3 * r) * ((n : ℝ) ^ r)⁻¹ * (n.choose (n / 2) : ℝ) := by ring
  have hB_cast : (#B : ℝ) = (#B_bot : ℝ) + (#B_ind : ℝ) := by exact_mod_cast hB_card
  rw [hB_cast]
  linarith

end InductiveFalling

/-! ### 2. Main theorem and asymptotic optimality -/

section MainTheorem

private lemma upper_half_antichain_isDistCode_bound {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) (hnr : 8 * r ≤ Fintype.card α)
    {A : Finset (Finset α)} (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset α)))
    (hDist : IsDistCode (2 * r + 1) A)
    (hlo : ∀ x ∈ A, (Fintype.card α + 1) / 2 ≤ #x) :
    (#A : ℝ) ≤
      (3 * r : ℝ) * ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
        (Fintype.card α : ℝ) ^ (-(r : ℝ)) *
        ((Fintype.card α).choose (Fintype.card α / 2) : ℝ) +
      ∑ l ∈ (range (Fintype.card α + 1)).filter
        (fun l : ℕ ↦ (3 : ℝ) * Fintype.card α / 4 - 3 * r ≤ (l : ℝ)),
        ((Fintype.card α).choose l : ℝ) := by
  classical
  let n : ℕ := Fintype.card α
  let A_tail : Finset (Finset α) := A.filter fun x ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (#x : ℝ)
  let A_mid : Finset (Finset α) := A.filter fun x ↦ (#x : ℝ) < 3 * n / 4 - 3 * r
  have hA_card : #A = #A_mid + #A_tail := by
    have h := card_filter_add_card_filter_not (s := A)
      (p := fun x ↦ (#x : ℝ) < 3 * n / 4 - 3 * r)
    simpa only [A_mid, A_tail, not_lt] using h.symm
  let F_tail := (range (n + 1)).filter fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)
  have hmaps_tail : ∀ x ∈ A_tail, #x ∈ F_tail := fun x hx ↦ by
    rw [mem_filter] at hx
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨card_le_univ x, hx.2⟩
  have htail_le : (#A_tail : ℝ) ≤ ∑ l ∈ F_tail, (n.choose l : ℝ) := by
    have hnat : #A_tail ≤ ∑ l ∈ F_tail, n.choose l := by
      rw [card_eq_sum_card_fiberwise hmaps_tail]
      refine sum_le_sum fun l _ ↦ ?_
      have hsub : {x ∈ A_tail | #x = l} ⊆ powersetCard l univ := fun x hx ↦
        mem_powersetCard.mpr ⟨subset_univ x, (mem_filter.mp hx).2⟩
      simpa only [card_powersetCard, card_univ] using card_le_card hsub
    exact_mod_cast hnat
  have hM_pos : 0 < 3 * r := by omega
  have hmaps_mid : ∀ x ∈ A_mid, #x % (3 * r) ∈ range (3 * r) := fun x _ ↦
    mem_range.mpr (Nat.mod_lt #x hM_pos)
  have hmid_fiber : #A_mid = ∑ i ∈ range (3 * r), #{x ∈ A_mid | #x % (3 * r) = i} :=
    card_eq_sum_card_fiberwise hmaps_mid
  have hmid_each : ∀ i ∈ range (3 * r),
      (#{x ∈ A_mid | #x % (3 * r) = i} : ℝ) ≤
        ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
          (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) := by
    intro i hi
    let B := {x ∈ A_mid | #x % (3 * r) = i}
    have hB_sub : B ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have hB_anti : IsAntichain (· ⊆ ·) (B : Set (Finset α)) :=
      hAnti.subset (coe_subset.mpr hB_sub)
    have hB_dist : IsDistCode (2 * r + 1) B := hDist.subset hB_sub
    have hB_lo : ∀ x ∈ B, (n + 1) / 2 ≤ #x := fun x hx ↦ hlo x (hB_sub hx)
    have hB_mod : ∀ x ∈ B, #x ≡ i [MOD 3 * r] := fun x hx ↦ by
      have h1 : #x % (3 * r) = i := (mem_filter.mp hx).2
      have h2 : i < 3 * r := mem_range.mp hi
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt h2]
    have hB_hi : ∀ x ∈ B, (#x : ℝ) < 3 * n / 4 - 3 * r := fun x hx ↦
      (mem_filter.mp (mem_filter.mp hx).1).2
    exact repaired_inductive_and_bottom_layer_bound hr hnr hB_anti hB_dist hB_lo hB_mod hB_hi
  have hmid_le :
      (#A_mid : ℝ) ≤
        (3 * r : ℝ) * ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
          (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) := by
    have hsum : (#A_mid : ℝ) = ∑ i ∈ range (3 * r), (#{x ∈ A_mid | #x % (3 * r) = i} : ℝ) := by
      exact_mod_cast hmid_fiber
    rw [hsum]
    calc
      ∑ i ∈ range (3 * r), (#{x ∈ A_mid | #x % (3 * r) = i} : ℝ)
          ≤ ∑ _i ∈ range (3 * r),
              ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
                (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) := sum_le_sum hmid_each
      _ = (3 * r : ℝ) * ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r)) *
            (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have hA_cast : (#A : ℝ) = (#A_mid : ℝ) + (#A_tail : ℝ) := by exact_mod_cast hA_card
  rw [hA_cast]
  exact add_le_add hmid_le htail_le

private lemma isAntichain_compls {α : Type*} [Fintype α] [DecidableEq α] {A : Finset (Finset α)}
    (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset α))) :
    IsAntichain (· ⊆ ·) (Aᶜˢ : Set (Finset α)) := by
  intro u hu v hv huv hsub
  rw [mem_coe, mem_compls] at hu hv
  have hsub' : vᶜ ⊆ uᶜ := compl_subset_compl.mpr hsub
  have huv' : vᶜ ≠ uᶜ := fun h ↦ huv (compl_injective h).symm
  exact hAnti hv hu huv' hsub'

private lemma choose_middle_le_two_pow_mul_neg_half {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) :=
    choose_middle_le_two_pow_div_sqrt n
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h2 : (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos) hsqrt_le
  have h3 : (2 : ℝ) ^ n / Real.sqrt (n : ℝ) = (2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  exact (h1.trans h2).trans_eq h3

private lemma exists_nat_one_point_nine_pow_le (r : ℕ) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n ≥ N₁,
      (1.9 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r + 1) * (1.9 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one (r + 1) (by positivity) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hrpow_le : (n : ℝ) ^ ((r : ℝ) + 1 / 2) ≤ (n : ℝ) ^ (r + 1) := by
    have h1 : (n : ℝ) ^ ((r : ℝ) + 1 / 2) ≤ (n : ℝ) ^ ((r + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_one (by push_cast; linarith)
    simpa only [Real.rpow_natCast] using h1
  have hprod_le : (n : ℝ) ^ ((r : ℝ) + 1 / 2) * (1.9 / 2 : ℝ) ^ n ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hrpow_le (by positivity : 0 ≤ (1.9 / 2 : ℝ) ^ n)
    exact hmul.trans hdist.le
  have hrpow_neg : (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) = ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹ :=
    Real.rpow_neg hn_pos.le _
  rw [hrpow_neg]
  have hpos_rpow : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) + 1 / 2) := by positivity
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_pow] at hprod_le
  calc
    (1.9 : ℝ) ^ n
        = ((n : ℝ) ^ ((r : ℝ) + 1 / 2) * ((1.9 : ℝ) ^ n / (2 : ℝ) ^ n)) *
            ((2 : ℝ) ^ n * ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹) := by field_simp
    _ ≤ 1 * ((2 : ℝ) ^ n * ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
    _ = (2 : ℝ) ^ n * ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹ := one_mul _

/-- Antichain code upper bound: for every `r : ℕ`, there exists a constant `C > 0` depending only
on `r` such that every family `A : Finset (Finset (Fin n))` (`n ≥ 1`) that is both an antichain
and a distance-`(2r + 1)` code satisfies `#A ≤ C * (2 ^ n * n ^ (-(r + 1 / 2)))`. -/
theorem antichain_isDistCode_card_bound (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ A : Finset (Finset (Fin n)),
        IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) →
        IsDistCode (2 * r + 1) A →
        (#A : ℝ) ≤ C * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · refine ⟨1, zero_lt_one, fun {n} hn A hAnti _ ↦ ?_⟩
    have hsper : (#A : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
      exact_mod_cast by simpa [Fintype.card_fin] using IsAntichain.sperner hAnti
    simpa only [Nat.cast_zero, zero_add, one_mul] using
      hsper.trans (choose_middle_le_two_pow_mul_neg_half hn)
  · have hr : 1 ≤ r := hr_pos
    obtain ⟨N₀, hN₀⟩ := sum_choose_tail_le_one_point_nine r
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_nat_one_point_nine_pow_le r
    let N_max : ℕ := max (8 * r) (max N₀ N₁)
    let C_mid : ℝ := (3 * r : ℝ) * ((2 * r : ℝ) ^ r + 4 * (2 * r : ℝ) ^ (3 * r))
    let C : ℝ := max (2 * (C_mid + 1)) ((N_max : ℝ) ^ (r + 1))
    have hN_max_pos : 1 ≤ N_max := hN₁_pos.trans ((le_max_right N₀ N₁).trans (le_max_right _ _))
    have hC_pos : 0 < C := by
      have : 0 < (N_max : ℝ) ^ (r + 1) := by positivity
      exact lt_of_lt_of_le this (le_max_right _ _)
    refine ⟨C, hC_pos, fun {n} hn A hAnti hDist ↦ ?_⟩
    by_cases hn_large : N_max ≤ n
    · have hnr : 8 * r ≤ Fintype.card (Fin n) := by
        simpa [Fintype.card_fin] using (le_max_left (8 * r) (max N₀ N₁)).trans hn_large
      have hn_N₀ : N₀ ≤ n :=
        ((le_max_left N₀ N₁).trans (le_max_right _ _)).trans hn_large
      have hn_N₁ : N₁ ≤ n :=
        ((le_max_right N₀ N₁).trans (le_max_right _ _)).trans hn_large
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let A_up : Finset (Finset (Fin n)) := A.filter fun x ↦ (n + 1) / 2 ≤ #x
      let A_lo : Finset (Finset (Fin n)) := A.filter fun x ↦ #x < (n + 1) / 2
      have hA_split : #A = #A_up + #A_lo := by
        simpa only [A_up, A_lo, not_le] using
          (card_filter_add_card_filter_not (s := A) (p := fun x ↦ (n + 1) / 2 ≤ #x)).symm
      have hA_lo_card : #A_lo = #(A_loᶜˢ) := (card_compls A_lo).symm
      have h_half_bound : ∀ {B : Finset (Finset (Fin n))},
          IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))) →
          IsDistCode (2 * r + 1) B →
          (∀ x ∈ B, (n + 1) / 2 ≤ #x) →
          (#B : ℝ) ≤ (C_mid + 1) * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by
        intro B hB_anti hB_dist hB_lo
        have hB_lo' : ∀ x ∈ B, (Fintype.card (Fin n) + 1) / 2 ≤ #x := by
          simpa [Fintype.card_fin] using hB_lo
        have hup := upper_half_antichain_isDistCode_bound hr hnr hB_anti hB_dist hB_lo'
        rw [Fintype.card_fin] at hup
        have hmid_comb :
            (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) ≤
              (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
          have hcm := mul_le_mul_of_nonneg_left (choose_middle_le_two_pow_mul_neg_half hn)
            (Real.rpow_nonneg hn_pos.le (-(r : ℝ)))
          refine hcm.trans_eq ?_
          have hrpow_sum :
              (n : ℝ) ^ (-(r : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
                (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
          calc
            (n : ℝ) ^ (-(r : ℝ)) * ((2 : ℝ) ^ n * (n : ℝ) ^ (-(1 / 2 : ℝ)))
                = (2 : ℝ) ^ n * ((n : ℝ) ^ (-(r : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
            _ = (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by rw [hrpow_sum]
        have hC_mid_nonneg : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
        have h1 :
            C_mid * (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) ≤
              C_mid * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by
          rw [mul_assoc C_mid]
          exact mul_le_mul_of_nonneg_left hmid_comb hC_mid_nonneg
        have h2 :
            ∑ l ∈ (range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)),
              (n.choose l : ℝ) ≤
              (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) :=
          (hN₀ n hn_N₀).trans (hN₁ n hn_N₁)
        have hup' :
            (#B : ℝ) ≤
              C_mid * (n : ℝ) ^ (-(r : ℝ)) * (n.choose (n / 2) : ℝ) +
                ∑ l ∈ (range (n + 1)).filter
                  (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)), (n.choose l : ℝ) := hup
        linarith
      have hup_le := h_half_bound (hAnti.subset (coe_subset.mpr (filter_subset _ _)))
        (hDist.subset (filter_subset _ _)) (fun x hx ↦ (mem_filter.mp hx).2)
      have hlo_anti : IsAntichain (· ⊆ ·) (A_loᶜˢ : Set (Finset (Fin n))) :=
        isAntichain_compls (hAnti.subset (coe_subset.mpr (filter_subset _ _)))
      have hlo_dist : IsDistCode (2 * r + 1) (A_loᶜˢ) :=
        (hDist.subset (filter_subset _ _)).compls
      have hlo_mem : ∀ y ∈ A_loᶜˢ, (n + 1) / 2 ≤ #y := by
        intro y hy
        rw [mem_compls] at hy
        have hlt : #yᶜ < (n + 1) / 2 := (mem_filter.mp hy).2
        rw [card_compl, Fintype.card_fin] at hlt
        have hy_le : #y ≤ n := by simpa [Fintype.card_fin] using card_le_univ y
        omega
      have hlo_le := h_half_bound hlo_anti hlo_dist hlo_mem
      rw [← hA_lo_card] at hlo_le
      have hC_ge : 2 * (C_mid + 1) ≤ C := le_max_left _ _
      have htarget_nonneg : 0 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by positivity
      calc
        (#A : ℝ) = (#A_up : ℝ) + (#A_lo : ℝ) := by exact_mod_cast hA_split
        _ ≤ 2 * (C_mid + 1) * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by linarith
        _ ≤ C * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) :=
              mul_le_mul_of_nonneg_right hC_ge htarget_nonneg
    · have hn_lt : n < N_max := lt_of_not_ge hn_large
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hA_pow : (#A : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast by
          simpa only [card_univ, Fintype.card_finset, Fintype.card_fin] using card_le_univ A
      have hn_le_N : (n : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hn_lt.le
      have hrpow_le : (n : ℝ) ^ ((r : ℝ) + 1 / 2) ≤ (N_max : ℝ) ^ (r + 1) := by
        have h1 : (n : ℝ) ^ ((r : ℝ) + 1 / 2) ≤ (n : ℝ) ^ ((r + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)
        rw [Real.rpow_natCast] at h1
        exact h1.trans (pow_le_pow_left₀ hn_pos.le hn_le_N (r + 1))
      have hrpow_neg : (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) = ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹ :=
        Real.rpow_neg hn_pos.le _
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) + 1 / 2) := by positivity
      have hN_le_C : (N_max : ℝ) ^ (r + 1) ≤ C := le_max_right _ _
      calc
        (#A : ℝ) ≤ (2 : ℝ) ^ n := hA_pow
        _ = (n : ℝ) ^ ((r : ℝ) + 1 / 2) * ((2 : ℝ) ^ n * ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹) := by
            field_simp
        _ ≤ C * ((2 : ℝ) ^ n * ((n : ℝ) ^ ((r : ℝ) + 1 / 2))⁻¹) :=
            mul_le_mul_of_nonneg_right (hrpow_le.trans hN_le_C) (by positivity)
        _ = C * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by rw [hrpow_neg]

/-- Upper bound on the extremal function
`Papers.«arxiv-2212.08406».maxAntichainCodeCard n (2 * r + 1)`: for every `r : ℕ`, there exists
`C > 0` such that for all `n ≥ 1`,
`(maxAntichainCodeCard n (2 * r + 1) : ℝ) ≤ C * (2 ^ n * n ^ (-(r + 1 / 2)))`. -/
theorem maxAntichainCodeCard_le_const_mul (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      (maxAntichainCodeCard n (2 * r + 1) : ℝ) ≤
        C * ((2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by
  obtain ⟨C, hC, hbound⟩ := antichain_isDistCode_card_bound r
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  obtain ⟨A, hAnti, hDist, hcard⟩ :=
    exists_antichain_isDistCode_card_eq_maxAntichainCodeCard n (2 * r + 1)
  exact hcard ▸ hbound hn A hAnti hDist

/-- General finite-ground-type antichain code upper bound: for every `r : ℕ`, there exists a
uniform constant `C > 0` such that every antichain distance-`(2r + 1)` code `A` on any nonempty
`[Fintype α]` satisfies `#A ≤ C * (2 ^ Fintype.card α * (Fintype.card α) ^ (-(r + 1 / 2)))`. -/
theorem antichain_isDistCode_card_bound_of_fintype (r : ℕ) :
    ∃ C > 0, ∀ {α : Type*} [Fintype α] [DecidableEq α], 1 ≤ Fintype.card α →
      ∀ A : Finset (Finset α),
        IsAntichain (· ⊆ ·) (A : Set (Finset α)) →
        IsDistCode (2 * r + 1) A →
        (#A : ℝ) ≤
          C * ((2 : ℝ) ^ Fintype.card α * (Fintype.card α : ℝ) ^ (-((r : ℝ) + 1 / 2))) := by
  obtain ⟨C, hC, hmax⟩ := maxAntichainCodeCard_le_const_mul r
  refine ⟨C, hC, fun {α} _ _ hcard A hAnti hDist ↦ ?_⟩
  have hle : (#A : ℝ) ≤ (maxAntichainCodeCard (Fintype.card α) (2 * r + 1) : ℝ) := by
    exact_mod_cast card_le_maxAntichainCodeCard hAnti hDist rfl
  exact hle.trans (hmax hcard)

/-- Asymptotic upper bound on `Papers.«arxiv-2212.08406».maxAntichainCodeCard`: for every `r : ℕ`,
`maxAntichainCodeCard n (2 * r + 1) =O[Filter.atTop] (2 ^ n * n ^ (-(r + 1 / 2)))`. -/
theorem maxAntichainCodeCard_isBigO (r : ℕ) :
    (fun n : ℕ ↦ (maxAntichainCodeCard n (2 * r + 1) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := maxAntichainCodeCard_le_const_mul r
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hf_nonneg : 0 ≤ (maxAntichainCodeCard n (2 * r + 1) : ℝ) := Nat.cast_nonneg _
  have hg_nonneg : 0 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) := by positivity
  rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
  exact hbound hn

/-- Tight asymptotic growth of `Papers.«arxiv-2212.08406».maxAntichainCodeCard` combining the
upper bound with the BCH-shift lower bound: for every `r : ℕ`,
`maxAntichainCodeCard n (2 * r + 1) =Θ[Filter.atTop] (2 ^ n * n ^ (-(r + 1 / 2)))`. -/
theorem maxAntichainCodeCard_isTheta (r : ℕ) :
    (fun n : ℕ ↦ (maxAntichainCodeCard n (2 * r + 1) : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ n * (n : ℝ) ^ (-((r : ℝ) + 1 / 2)) :=
  (maxAntichainCodeCard_isBigO r).antisymm
    (two_pow_mul_rpow_isBigO_maxAntichainCodeCard r)

/-- Concrete positive witness at `r = 1, n = 7`: `Papers.«arxiv-2212.08406».fanoFinSeven`
realizes a distance-`3` antichain code of size `7` to which
`Papers.«arxiv-2212.08406».antichain_isDistCode_card_bound` applies. -/
theorem antichain_isDistCode_fanoFinSeven_witness :
    ∃ C > 0,
      IsAntichain (· ⊆ ·) (fanoFinSeven : Set (Finset (Fin 7))) ∧
      IsDistCode 3 fanoFinSeven ∧
      #fanoFinSeven = 7 ∧
      (7 : ℝ) ≤ C * ((2 : ℝ) ^ 7 * (7 : ℝ) ^ (-((1 : ℝ) + 1 / 2))) := by
  obtain ⟨C, hC, hbound⟩ := antichain_isDistCode_card_bound 1
  obtain ⟨hDist, hcard, _⟩ := isDistCode_fanoFinSeven
  have hup := hbound (n := 7) (by omega) fanoFinSeven isAntichain_fanoFinSeven hDist
  rw [hcard, Nat.cast_ofNat] at hup
  exact ⟨C, hC, isAntichain_fanoFinSeven, hDist, hcard, by simpa using hup⟩

end MainTheorem

/-! ### 3. Graham–Sloane fiber and counterexample to lines 271–272 -/

section Counterexample

/-- The Graham–Sloane fiber of `k`-subsets of `Fin n` whose element-index sum in `ZMod n` equals
`c`. -/
def grahamSloaneFiber (n k : ℕ) (c : ZMod n) : Finset (Finset (Fin n)) :=
  (powersetCard k (univ : Finset (Fin n))).filter fun x : Finset (Fin n) ↦
    (∑ i ∈ x, ((i : ℕ) : ZMod n)) = c

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».grahamSloaneFiber`. -/
theorem grahamSloaneFiber_def (n k : ℕ) (c : ZMod n) :
    grahamSloaneFiber n k c =
      (powersetCard k (univ : Finset (Fin n))).filter fun x : Finset (Fin n) ↦
        (∑ i ∈ x, ((i : ℕ) : ZMod n)) = c := by
  rfl

/-- Elementwise membership characterization of `Papers.«arxiv-2212.08406».grahamSloaneFiber`. -/
@[simp, grind =]
theorem mem_grahamSloaneFiber {n k : ℕ} {c : ZMod n} {x : Finset (Fin n)} :
    x ∈ grahamSloaneFiber n k c ↔ #x = k ∧ (∑ i ∈ x, ((i : ℕ) : ZMod n)) = c := by
  rw [grahamSloaneFiber_def, mem_filter, mem_powersetCard]
  simp only [subset_univ, true_and]

/-- Every `Papers.«arxiv-2212.08406».grahamSloaneFiber n k c` lies in layer `k`, hence is an
antichain. -/
theorem grahamSloaneFiber_isAntichain (n k : ℕ) (c : ZMod n) :
    IsAntichain (· ⊆ ·) (grahamSloaneFiber n k c : Set (Finset (Fin n))) := by
  have hsub : grahamSloaneFiber n k c ⊆ powersetCard k (univ : Finset (Fin n)) := by
    rw [grahamSloaneFiber_def]
    exact filter_subset _ _
  have hM : IsAntichain (· ⊆ ·)
      ((powersetCard k (univ : Finset (Fin n))) : Set (Finset (Fin n))) :=
    (Set.sized_powersetCard (univ : Finset (Fin n)) k).isAntichain
  exact hM.subset (coe_subset.mpr hsub)

/-- Every `Papers.«arxiv-2212.08406».grahamSloaneFiber n k c` is a distance-`3` code (in fact
distance-`4`). -/
theorem grahamSloaneFiber_isDistCode (n k : ℕ) (c : ZMod n) :
    IsDistCode 3 (grahamSloaneFiber n k c) := by
  rw [isDistCode_iff]
  intro x hx y hy hxy
  rw [mem_grahamSloaneFiber] at hx hy
  have hcard_eq : #(x \ y) = #(y \ x) := by
    have h1 := card_sdiff_add_card_inter x y
    have h2 := card_sdiff_add_card_inter y x
    rw [inter_comm y x] at h2
    omega
  have hpos_yx : 1 ≤ #(y \ x) := by
    by_contra h0
    have hemp : y \ x = ∅ := card_eq_zero.mp (by omega)
    have hsub : y ⊆ x := sdiff_eq_empty_iff_subset.mp hemp
    exact hxy (eq_of_subset_of_card_le hsub (by omega)).symm
  have hne1 : #(x \ y) ≠ 1 := by
    intro h1
    have h2 : #(y \ x) = 1 := hcard_eq.symm.trans h1
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    obtain ⟨b, hb⟩ := card_eq_one.mp h2
    have ha_mem : a ∈ x \ y := ha ▸ mem_singleton_self a
    have hb_mem : b ∈ y \ x := hb ▸ mem_singleton_self b
    have hab : a ≠ b := fun h ↦
      (mem_sdiff.mp ha_mem).2 (h ▸ (mem_sdiff.mp hb_mem).1)
    have hx_ins : x = insert a (x ∩ y) := by
      calc
        x = (x \ y) ∪ (x ∩ y) := (sdiff_union_inter x y).symm
        _ = {a} ∪ (x ∩ y) := by rw [ha]
        _ = insert a (x ∩ y) := singleton_union _ _
    have hy_ins : y = insert b (x ∩ y) := by
      calc
        y = (y \ x) ∪ (y ∩ x) := (sdiff_union_inter y x).symm
        _ = {b} ∪ (x ∩ y) := by rw [hb, inter_comm y x]
        _ = insert b (x ∩ y) := singleton_union _ _
    have ha_not : a ∉ x ∩ y := fun h ↦ (mem_sdiff.mp ha_mem).2 (mem_inter.mp h).2
    have hb_not : b ∉ x ∩ y := fun h ↦ (mem_sdiff.mp hb_mem).2 (mem_inter.mp h).1
    have hsum_x : ((a : ℕ) : ZMod n) + ∑ i ∈ x ∩ y, ((i : ℕ) : ZMod n) = c := by
      have hx2 := hx.2
      rw [hx_ins, sum_insert ha_not] at hx2
      exact hx2
    have hsum_y : ((b : ℕ) : ZMod n) + ∑ i ∈ x ∩ y, ((i : ℕ) : ZMod n) = c := by
      have hy2 := hy.2
      rw [hy_ins, sum_insert hb_not] at hy2
      exact hy2
    have hcast_eq : ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) :=
      add_right_cancel (hsum_x.trans hsum_y.symm)
    have hval_eq : (a : ℕ) = (b : ℕ) := by
      have ha_val := ZMod.val_natCast_of_lt a.isLt
      have hb_val := ZMod.val_natCast_of_lt b.isLt
      rw [← ha_val, ← hb_val, hcast_eq]
    exact hab (Fin.ext hval_eq)
  have hge2 : 2 ≤ #(x \ y) := by omega
  have hsymm : #(symmDiff x y) = #(x \ y) + #(y \ x) := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

private lemma graham_sloane_240_tail_le (n : ℕ) (hn : n = 16 * 15) :
    ∑ l ∈ (range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * 1 ≤ (l : ℝ)),
      (n.choose l : ℝ) ≤ (1.9 : ℝ) ^ n := by
  have hn4 : n = 4 * 60 := by omega
  have hn60 : 60 = 3 * 20 := by rfl
  let F := (range (n + 1)).filter fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * 1 ≤ (l : ℝ)
  let S : ℝ := ∑ l ∈ F, (n.choose l : ℝ)
  have hl_ge : ∀ l ∈ F, 177 ≤ l := fun l hl ↦ by
    have hfl : (3 : ℝ) * n / 4 - 3 * 1 ≤ (l : ℝ) := (mem_filter.mp hl).2
    have hn_real : (n : ℝ) = 240 := by exact_mod_cast hn
    exact_mod_cast (by linarith : (177 : ℝ) ≤ (l : ℝ))
  have hS_tilt : (3 : ℝ) ^ 177 * S ≤ (4 : ℝ) ^ n := by
    calc
      (3 : ℝ) ^ 177 * S = ∑ l ∈ F, (n.choose l : ℝ) * (3 : ℝ) ^ 177 := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ l ∈ F, (n.choose l : ℝ) * (3 : ℝ) ^ l :=
          sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (hl_ge l hl)) (Nat.cast_nonneg _)
      _ ≤ ∑ l ∈ range (n + 1), (n.choose l : ℝ) * (3 : ℝ) ^ l :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (3 + 1 : ℝ) ^ n := by
          rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ = (4 : ℝ) ^ n := by norm_num
  have hbase : (4 : ℝ) ^ 4 / ((3 : ℝ) ^ 3 * (1.9 : ℝ) ^ 4) ≤ 3 / 4 := by norm_num
  have h34_pow : ((3 / 4 : ℝ) ^ 3) ^ 20 ≤ (1 / 2 : ℝ) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) 20
  have h27_half : (27 : ℝ) * (1 / 2 : ℝ) ^ 20 ≤ 1 := by norm_num
  have hpow4 : (4 : ℝ) ^ n = ((4 : ℝ) ^ 4) ^ 60 := by rw [hn4, pow_mul]
  have hpow19 : (1.9 : ℝ) ^ n = ((1.9 : ℝ) ^ 4) ^ 60 := by rw [hn4, pow_mul]
  have hpow3 : (3 : ℝ) ^ 180 = ((3 : ℝ) ^ 3) ^ 60 := by
    rw [show (180 : ℕ) = 3 * 60 by rfl, pow_mul]
  have h3_split : (3 : ℝ) ^ 180 = 27 * (3 : ℝ) ^ 177 := by
    rw [show (180 : ℕ) = 3 + 177 by rfl, pow_add]; norm_num
  have hratio_pow :
      (((4 : ℝ) ^ 4 / ((3 : ℝ) ^ 3 * (1.9 : ℝ) ^ 4)) ^ 60) ≤ (1 / 2 : ℝ) ^ 20 := by
    calc
      ((4 : ℝ) ^ 4 / ((3 : ℝ) ^ 3 * (1.9 : ℝ) ^ 4)) ^ 60
          ≤ (3 / 4 : ℝ) ^ 60 := pow_le_pow_left₀ (by norm_num) hbase 60
      _ = ((3 / 4 : ℝ) ^ 3) ^ 20 := by rw [hn60, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ 20 := h34_pow
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ 177 := by norm_num
  have hS_bound : S ≤ (4 : ℝ) ^ n / (3 : ℝ) ^ 177 := by
    rw [le_div_iff₀ h3_pos]; linarith
  have hdiv_eq :
      (4 : ℝ) ^ n / (3 : ℝ) ^ 177 / (1.9 : ℝ) ^ n =
        27 * ((4 : ℝ) ^ 4 / ((3 : ℝ) ^ 3 * (1.9 : ℝ) ^ 4)) ^ 60 := by
    rw [hpow4, hpow19, div_pow, mul_pow, ← hpow3, h3_split]
    field_simp
  have hfrac_le : (4 : ℝ) ^ n / (3 : ℝ) ^ 177 / (1.9 : ℝ) ^ n ≤ 1 := by
    rw [hdiv_eq]
    exact (mul_le_mul_of_nonneg_left hratio_pow (by norm_num)).trans h27_half
  exact hS_bound.trans ((div_le_one (by positivity : (0 : ℝ) < (1.9 : ℝ) ^ n)).mp hfrac_le)

private lemma graham_sloane_fiber_exists_ge (n l : ℕ) (hn : 0 < n) :
    ∃ c : ZMod n, n.choose l ≤ n * #(grahamSloaneFiber n l c) := by
  let φ : Finset (Fin n) → ℕ := fun x ↦ (∑ t ∈ x, (t : ℕ)) % n
  have hmaps : ∀ x ∈ powersetCard l (univ : Finset (Fin n)), φ x ∈ range n := fun x _ ↦
    mem_range.mpr (Nat.mod_lt _ hn)
  have hsum_all :
      n.choose l = ∑ j ∈ range n, #{x ∈ powersetCard l (univ : Finset (Fin n)) | φ x = j} := by
    rw [show n.choose l = #(powersetCard l (univ : Finset (Fin n))) by
      rw [card_powersetCard, card_univ, Fintype.card_fin], card_eq_sum_card_fiberwise hmaps]
  obtain ⟨j, _, hj_max⟩ := exists_max_image (range n)
    (fun j ↦ #(grahamSloaneFiber n l ((j : ℕ) : ZMod n))) ⟨0, mem_range.mpr hn⟩
  let A : Finset (Finset (Fin n)) := grahamSloaneFiber n l ((j : ℕ) : ZMod n)
  have hfib_sub : ∀ c ∈ range n,
      {x ∈ powersetCard l (univ : Finset (Fin n)) | φ x = c} ⊆
        grahamSloaneFiber n l ((c : ℕ) : ZMod n) := by
    intro c _ x hx
    rw [mem_filter, mem_powersetCard] at hx
    rw [mem_grahamSloaneFiber]
    refine ⟨hx.1.2, ?_⟩
    have hcast : ((φ x : ℕ) : ZMod n) = (((∑ t ∈ x, (t : ℕ) : ℕ)) : ZMod n) :=
      ZMod.natCast_mod _ n
    rw [← hx.2, hcast]
    push_cast
    rfl
  refine ⟨((j : ℕ) : ZMod n), ?_⟩
  calc
    n.choose l = ∑ c ∈ range n, #{x ∈ powersetCard l (univ : Finset (Fin n)) | φ x = c} :=
        hsum_all
    _ ≤ ∑ c ∈ range n, #(grahamSloaneFiber n l ((c : ℕ) : ZMod n)) :=
          sum_le_sum fun c hc ↦ card_le_card (hfib_sub c hc)
    _ ≤ ∑ _c ∈ range n, #A := sum_le_sum fun c hc ↦ hj_max c hc
    _ = n * #A := by rw [sum_const, card_range, smul_eq_mul]

private lemma graham_sloane_240_exists_fiber (n : ℕ) (hn : n = 16 * 15) :
    ∃ c : ZMod n, (1.9 : ℝ) ^ n < (#(grahamSloaneFiber n 121 c) : ℝ) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨c, hchoose_le⟩ := graham_sloane_fiber_exists_ge n 121 hn_pos
  let A : Finset (Finset (Fin n)) := grahamSloaneFiber n 121 c
  have hchoose_step : n.choose 120 ≤ 2 * n.choose 121 := by
    have hpas := Nat.choose_succ_right_eq n 120
    rw [show n - 120 = 120 by omega] at hpas
    have hmul : 121 * n.choose 120 ≤ 121 * (2 * n.choose 121) := by
      calc
        121 * n.choose 120 ≤ 240 * n.choose 120 := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n.choose 120 * 120) := by ring
        _ = 2 * (n.choose 121 * 121) := by rw [← hpas]
        _ = 121 * (2 * n.choose 121) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hmid_lb : (2 : ℝ) ^ n / 32 ≤ (n.choose 120 : ℝ) := by
    have h1 := two_pow_div_sqrt_le_choose_middle (n := n) (by omega)
    rw [show n / 2 = 120 by omega] at h1
    have hn_real : (n : ℝ) = 240 := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 16 := by
      calc
        Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((16 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        _ = 16 := Real.sqrt_sq (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith)).trans h1
  have hA_lb : (2 : ℝ) ^ n / (64 * (n : ℝ)) ≤ (#A : ℝ) := by
    have h1 : (n.choose 120 : ℝ) ≤ 2 * (n.choose 121 : ℝ) := by exact_mod_cast hchoose_step
    have h2 : (n.choose 121 : ℝ) ≤ (n : ℝ) * (#A : ℝ) := by exact_mod_cast hchoose_le
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hcomb : (2 : ℝ) ^ n / 32 ≤ 2 * (n : ℝ) * (#A : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h16 : (1.9 / 2 : ℝ) ^ 16 < 1 / 2 := by norm_num
  have h15 : ((1.9 / 2 : ℝ) ^ 16) ^ 15 < (1 / 2 : ℝ) ^ 15 :=
    pow_lt_pow_left₀ h16 (by positivity) (by omega)
  have hn_real : (n : ℝ) = 240 := by exact_mod_cast hn
  have hinv_lt : (1 / 2 : ℝ) ^ 15 < (64 * (n : ℝ))⁻¹ := by
    rw [hn_real]
    norm_num
  have hratio : (1.9 / 2 : ℝ) ^ n < (64 * (n : ℝ))⁻¹ := by
    calc
      (1.9 / 2 : ℝ) ^ n = ((1.9 / 2 : ℝ) ^ 16) ^ 15 := by rw [hn, pow_mul]
      _ < (1 / 2 : ℝ) ^ 15 := h15
      _ < (64 * (n : ℝ))⁻¹ := hinv_lt
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h19_lt_div : (1.9 : ℝ) ^ n < (2 : ℝ) ^ n / (64 * (n : ℝ)) := by
    rw [div_pow] at hratio
    calc
      (1.9 : ℝ) ^ n = ((1.9 : ℝ) ^ n / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by field_simp
      _ < (64 * (n : ℝ))⁻¹ * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hratio h2n_pos
      _ = (2 : ℝ) ^ n / (64 * (n : ℝ)) := by ring
  exact ⟨c, h19_lt_div.trans_le hA_lb⟩

private lemma graham_sloane_counterexample_aux (n : ℕ) (hn : n = 16 * 15) :
    ∃ (r k i : ℕ) (A : Finset (Finset (Fin n))),
      1 ≤ r ∧
      8 * r ≤ n ∧
      (∑ l ∈ (range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)),
        (n.choose l : ℝ) ≤ (1.9 : ℝ) ^ n) ∧
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧
      IsDistCode (2 * r + 1) A ∧
      (∀ x ∈ A, n / 2 ≤ #x) ∧
      (∀ x ∈ A, #x ≡ i [MOD 3 * r]) ∧
      n / 2 ≤ k ∧
      (k + 2 * r) ≡ i [MOD 3 * r] ∧
      (∀ k', n / 2 ≤ k' → (k' + 2 * r) ≡ i [MOD 3 * r] → k ≤ k') ∧
      (#(falling k A) : ℝ) <
        ((n : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) * ((#A : ℝ) - (1.9 : ℝ) ^ n) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨c, hc⟩ := graham_sloane_240_exists_fiber n hn
  let A : Finset (Finset (Fin n)) := grahamSloaneFiber n 121 c
  have hfalling_empty : falling 122 A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_falling] at hs
    obtain ⟨⟨t, ht, hst⟩, _⟩ := hs
    rw [mem_grahamSloaneFiber] at ht
    have := card_le_card hst
    omega
  refine ⟨1, 122, 121, A, le_rfl, by omega,
    by simpa only [Nat.cast_one] using graham_sloane_240_tail_le n hn,
    grahamSloaneFiber_isAntichain n 121 c, grahamSloaneFiber_isDistCode n 121 c,
    fun x hx ↦ by rw [mem_grahamSloaneFiber] at hx; omega,
    fun x hx ↦ by rw [mem_grahamSloaneFiber] at hx; rw [hx.1],
    by omega, by norm_num [Nat.ModEq],
    fun k' hk' hmod' ↦ by rw [Nat.ModEq] at hmod'; omega, ?_⟩
  rw [hfalling_empty, card_empty, Nat.cast_zero]
  have hcoeff_pos : 0 < (n : ℝ) ^ 1 / (4 * (2 * (1 : ℕ) : ℝ) ^ (3 * 1)) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    positivity
  exact mul_pos hcoeff_pos (sub_pos.mpr hc)

/-- Concrete Graham–Sloane counterexample at `n = 240`, `r = 1`, `i = 121`, `k = 122`: a maximum
Graham–Sloane fiber `A` in layer `121` satisfies the tail bound, `n / 2 ≤ #x`, `#x ≡ i [MOD 3r]`,
and minimal `k ≥ n / 2` with `k + 2r ≡ i [MOD 3r]`, yet `falling k A = ∅` while `#A > 1.9 ^ n`,
violating `(n ^ r / (4 * (2 * r) ^ (3 * r))) * (#A - 1.9 ^ n) ≤ #(falling k A)`. -/
theorem lines_271_272_counterexample_240 :
    ∃ (n r k i : ℕ) (A : Finset (Finset (Fin n))),
      1 ≤ r ∧
      8 * r ≤ n ∧
      (∑ l ∈ (range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)),
        (n.choose l : ℝ) ≤ (1.9 : ℝ) ^ n) ∧
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧
      IsDistCode (2 * r + 1) A ∧
      (∀ x ∈ A, n / 2 ≤ #x) ∧
      (∀ x ∈ A, #x ≡ i [MOD 3 * r]) ∧
      n / 2 ≤ k ∧
      (k + 2 * r) ≡ i [MOD 3 * r] ∧
      (∀ k', n / 2 ≤ k' → (k' + 2 * r) ≡ i [MOD 3 * r] → k ≤ k') ∧
      (#(falling k A) : ℝ) <
        ((n : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) * ((#A : ℝ) - (1.9 : ℝ) ^ n) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 16 * 15 := ⟨240, rfl⟩
  exact ⟨n, graham_sloane_counterexample_aux n hn⟩

/-- Asymptotic Graham–Sloane counterexample to the unsplit lower-layer step: for every threshold
`N₀ : ℕ`, there exist `n ≥ N₀`, `r ≥ 1` (`8 * r ≤ n`), `k`, `i`, and an antichain
distance-`(2r + 1)` code `A` satisfying the upper-tail `1.9 ^ n` bound, `(n : ℝ) / 2 ≤ #x` and
`#x ≡ i [MOD 3r]` for every `x ∈ A`, and minimal `k ≥ n / 2` with `k + 2r ≡ i [MOD 3r]`, yet
`falling k A = ∅` while `#A > 1.9 ^ n`, refuting the unsplit inequality for arbitrarily large
`n`. -/
theorem lines_271_272_counterexample (N₀ : ℕ) :
    ∃ (n r k i : ℕ) (A : Finset (Finset (Fin n))),
      N₀ ≤ n ∧
      1 ≤ r ∧
      8 * r ≤ n ∧
      (∑ l ∈ (range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)),
        (n.choose l : ℝ) ≤ (1.9 : ℝ) ^ n) ∧
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧
      IsDistCode (2 * r + 1) A ∧
      (∀ x ∈ A, (n : ℝ) / 2 ≤ (#x : ℝ)) ∧
      (∀ x ∈ A, #x ≡ i [MOD 3 * r]) ∧
      (n : ℝ) / 2 ≤ (k : ℝ) ∧
      (k + 2 * r) ≡ i [MOD 3 * r] ∧
      (∀ k' : ℕ, (n : ℝ) / 2 ≤ (k' : ℝ) → (k' + 2 * r) ≡ i [MOD 3 * r] → k ≤ k') ∧
      (#(falling k A) : ℝ) <
        ((n : ℝ) ^ r / (4 * (2 * r : ℝ) ^ (3 * r))) * ((#A : ℝ) - (1.9 : ℝ) ^ n) := by
  obtain ⟨N_tail, hN_tail⟩ := sum_choose_tail_le_one_point_nine 1
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1.9 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) (by norm_num)
  obtain ⟨N_pow, hN_pow⟩ := Metric.tendsto_atTop.mp htend (1 / 8 : ℝ) (by norm_num)
  let m : ℕ := max (max N₀ (max N_tail N_pow)) 2
  let n : ℕ := 6 * m
  have hm_ge2 : 2 ≤ m := le_max_right _ _
  have hm_le_n : m ≤ n := Nat.le_mul_of_pos_left m (by norm_num)
  have hn_pos : 0 < n := by omega
  have hn_ge_N0 : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hm_le_n
  have hn_ge_tail : N_tail ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hm_le_n)
  have hn_ge_pow : N_pow ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hm_le_n)
  let l : ℕ := 3 * m + 1
  let k : ℕ := 3 * m + 2
  obtain ⟨c, hchoose_le⟩ := graham_sloane_fiber_exists_ge n l hn_pos
  let A : Finset (Finset (Fin n)) := grahamSloaneFiber n l c
  have hchoose_step : n.choose (3 * m) ≤ 2 * n.choose l := by
    have hpas := Nat.choose_succ_right_eq n (3 * m)
    rw [show n - 3 * m = 3 * m by omega] at hpas
    have hmul : (3 * m + 1) * n.choose (3 * m) ≤ (3 * m + 1) * (2 * n.choose (3 * m + 1)) := by
      calc
        (3 * m + 1) * n.choose (3 * m) ≤ (2 * (3 * m)) * n.choose (3 * m) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (n.choose (3 * m) * (3 * m)) := by ring
        _ = 2 * (n.choose (3 * m + 1) * (3 * m + 1)) := by rw [← hpas]
        _ = (3 * m + 1) * (2 * n.choose (3 * m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hmid_lb : (2 : ℝ) ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) ≤ (n.choose (3 * m) : ℝ) := by
    simpa [show n / 2 = 3 * m by omega] using two_pow_div_sqrt_le_choose_middle (n := n) hn_pos
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
    have hle : (n : ℝ) + 1 ≤ (2 * (n : ℝ)) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
    calc
      Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((2 * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hA_lb : (2 : ℝ) ^ n / (8 * (n : ℝ) ^ 2) ≤ (#A : ℝ) := by
    have h1 : (n.choose (3 * m) : ℝ) ≤ 2 * (n.choose l : ℝ) := by exact_mod_cast hchoose_step
    have h2 : (n.choose l : ℝ) ≤ (n : ℝ) * (#A : ℝ) := by exact_mod_cast hchoose_le
    have hden_le : 4 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      linarith
    have hdiv_le : (2 : ℝ) ^ n / (8 * (n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ n / (4 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hmid_comb :
        (2 : ℝ) ^ n / (4 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) ≤ (#A : ℝ) := by
      have hprod : (n.choose (3 * m) : ℝ) ≤ 2 * (n : ℝ) * (#A : ℝ) := by linarith
      have hsqrt_pos : 0 ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by positivity
      rw [div_le_iff₀ (by positivity)] at hmid_lb ⊢
      calc
        (2 : ℝ) ^ n ≤ (n.choose (3 * m) : ℝ) * (2 * Real.sqrt ((n : ℝ) + 1)) := hmid_lb
        _ ≤ (2 * (n : ℝ) * (#A : ℝ)) * (2 * Real.sqrt ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hprod hsqrt_pos
        _ = (#A : ℝ) * (4 * (n : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by ring
    exact hdiv_le.trans hmid_comb
  have hpow_lt : (1.9 : ℝ) ^ n < (2 : ℝ) ^ n / (8 * (n : ℝ) ^ 2) := by
    have hdist := hN_pow n hn_ge_pow
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have h8 : 8 * ((n : ℝ) ^ 2 * (1.9 / 2 : ℝ) ^ n) < 1 := by linarith
    rw [div_pow] at h8
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [lt_div_iff₀ (by positivity)]
    calc
      (1.9 : ℝ) ^ n * (8 * (n : ℝ) ^ 2)
          = (8 * ((n : ℝ) ^ 2 * ((1.9 : ℝ) ^ n / (2 : ℝ) ^ n))) * (2 : ℝ) ^ n := by field_simp
      _ < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right h8 h2n_pos
      _ = (2 : ℝ) ^ n := one_mul _
  have hA_gt : (1.9 : ℝ) ^ n < (#A : ℝ) := hpow_lt.trans_le hA_lb
  have hfalling_empty : falling k A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro s hs
    rw [mem_falling] at hs
    obtain ⟨⟨t, ht, hst⟩, _⟩ := hs
    rw [mem_grahamSloaneFiber] at ht
    have := card_le_card hst
    omega
  have hn_half_eq : (n : ℝ) / 2 = ((3 * m : ℕ) : ℝ) := by
    have hn6 : (n : ℝ) = 6 * (m : ℝ) := by exact_mod_cast (rfl : n = 6 * m)
    push_cast; linarith
  refine ⟨n, 1, k, l, A, hn_ge_N0, le_rfl, by omega,
    by simpa only [Nat.cast_one] using hN_tail n hn_ge_tail,
    grahamSloaneFiber_isAntichain n l c, grahamSloaneFiber_isDistCode n l c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_grahamSloaneFiber] at hx
    rw [hn_half_eq]
    exact_mod_cast (by omega : 3 * m ≤ #x)
  · intro x hx
    rw [mem_grahamSloaneFiber] at hx
    rw [hx.1]
  · rw [hn_half_eq]
    exact_mod_cast (by omega : 3 * m ≤ k)
  · rw [Nat.ModEq, show k + 2 * 1 = l + 3 * 1 by omega, Nat.add_mod_right]
  · intro k' hk' hmod'
    rw [hn_half_eq, Nat.cast_le] at hk'
    rw [Nat.ModEq] at hmod'
    omega
  · rw [hfalling_empty, card_empty, Nat.cast_zero]
    have hcoeff_pos : 0 < (n : ℝ) ^ 1 / (4 * (2 * (1 : ℕ) : ℝ) ^ (3 * 1)) := by positivity
    exact mul_pos hcoeff_pos (sub_pos.mpr hA_gt)

end Counterexample

end Papers.arxiv_2212_08406
