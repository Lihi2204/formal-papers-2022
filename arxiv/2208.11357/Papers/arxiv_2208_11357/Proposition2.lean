module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11357.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Finset.Nat

/-!
# Proposition 2: Structural Decomposition under Quarter-Flatness

This module formalizes the core structural decomposition of `Proposition 2` for disjoint
difference sets `A, B ⊆ ℕ` achieving extremal upper product density `2` along a strictly
increasing positive sequence `x : ℕ → ℕ`, together with the subsequence extraction lemma
`exists_subseq_proposition2`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_11357.tendsto_right_realCount_div_uniform_of_left_quarter_flat`:
  uniform linear growth `B(r) / B(x n) - r / x n → 0` on `[0, x n]` when `IsQuarterFlat A x`.
- `Papers.arxiv_2208_11357.proposition2_of_left_quarter_flat`,
  `Papers.arxiv_2208_11357.proposition2_of_right_quarter_flat`: existence of `y n → ∞`
  with `y n = o(x n)` and `z n = x n - y n` splitting the quarter-flat set evenly (`1 / 2`) into
  `[0, y n]` and `(z n, x n]` with `o(A(x n))` (resp. `o(B(x n))`) middle elements and uniform
  linear growth of the complementary set on `(y n, z n)`.
- `Papers.arxiv_2208_11357.exists_subseq_proposition2`: subsequence repair extracting
  quarter-flatness of `A` or `B` along a strictly increasing subsequence `x ∘ φ ∘ ψ`.
- `Papers.arxiv_2208_11357.proposition2_subseq`: combined subsequence-repaired `Proposition 2`
  unpacking `(φ, y, z)` and either alternative (i) or (ii) without exposing `IsQuarterFlat`.

## Source correspondence

Corresponds to Section 2 (`Proposition 2`, lines 322–417) of
`main.tex`.

## Formalization Notes

See `Papers.arxiv-2208.11357.Errata` (`errata_proposition2_counterexample`) for the verified
counterexample showing that `main.tex` lines 322–326 require passing to a subsequence and that
the middle-interval error is `o(A(x n))` (resp. `o(B(x n))`) rather than `o(x n)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

section Proposition2

private lemma tendsto_prod_div_of_le_half {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc_half : c ≤ 1 / 2) :
    Filter.Tendsto
      (fun n ↦ (A.realCount (c * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds c) :=
  tendsto_squeeze_missing hAB hx_mono hx_pos hlim
    (fun n ↦ by
      have := realCount_mul_ge_sub_missing hAB (X := x n) (y := c * (x n : ℝ))
        (by positivity) (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
      linarith)
    (fun n ↦ by
      have := realCount_mul_le_add_missing hAB (X := x n) (y := c * (x n : ℝ))
        (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
      linarith)

private lemma tendsto_sub_div_zero_of_prod_le {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    {y u v : ℕ → ℝ}
    (hy : ∀ᶠ n in Filter.atTop,
      0 ≤ y n ∧ y n ≤ u n ∧ u n ≤ v n ∧ v n ≤ (x n : ℝ) - y n ∧ v n - u n ≤ y n)
    {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ᶠ n in Filter.atTop,
      δ ≤ ((B.realCount (v n) - B.realCount (u n) : ℕ) : ℝ) / (B.realCount (x n) : ℝ)) :
    Filter.Tendsto
      (fun n ↦ ((A.realCount (v n) - A.realCount (u n) : ℕ) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds 0) := by
  have hm := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
  have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
  have hnum : Filter.Tendsto
      (fun n ↦ (2 * (missingSumCount A B (x n) : ℝ) + 1) / (x n : ℝ))
      Filter.atTop (nhds 0) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hm).add hinv
    rw [show (2 : ℝ) * 0 + 0 = 0 by norm_num] at ht
    exact ht.congr fun n ↦ by ring
  have hq : Filter.Tendsto
      (fun n ↦ ((2 * (missingSumCount A B (x n) : ℝ) + 1) / (x n : ℝ)) /
        (δ * ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))))
      Filter.atTop (nhds 0) := by
    have ht := hnum.div ((tendsto_const_nhds (x := δ)).mul hlim) (by positivity)
    rw [zero_div] at ht
    exact ht
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [hy, hB, hA_ev, hB_ev] with n ⟨hy0, hyu, huv, hvz, hvu⟩ hBn ha hb
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have hmid := three_block_middle_prod_le hAB hy0 hyu huv hvz hvu
    have hA0 : 0 ≤ ((A.realCount (v n) - A.realCount (u n) : ℕ) : ℝ) /
        (A.realCount (x n) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hBn hA0
    have hdiv : (((A.realCount (v n) - A.realCount (u n) : ℕ) : ℝ) / (A.realCount (x n) : ℝ)) *
        (((B.realCount (v n) - B.realCount (u n) : ℕ) : ℝ) / (B.realCount (x n) : ℝ)) ≤
        (2 * (missingSumCount A B (x n) : ℝ) + 1) /
          ((A.realCount (x n) : ℝ) * (B.realCount (x n) : ℝ)) := by
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_right hmid (by positivity)
    have hle1 : ((A.realCount (v n) - A.realCount (u n) : ℕ) : ℝ) / (A.realCount (x n) : ℝ) * δ ≤
        (2 * (missingSumCount A B (x n) : ℝ) + 1) /
          ((A.realCount (x n) : ℝ) * (B.realCount (x n) : ℝ)) := hmul.trans hdiv
    refine ((le_div_iff₀ hδ).mpr hle1).trans_eq ?_
    field_simp

private lemma left_lower_tail_pow_of_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) :
    ∀ k : ℕ, Filter.Tendsto
      (fun n ↦ (A.realCount ((x n : ℝ) / ((2 ^ k + 1 : ℕ) : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have hhalf := tendsto_half_div_left hAB hx_mono hx_pos hlim
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hk1 : Filter.Tendsto
      (fun n ↦ (A.realCount ((x n : ℝ) / 3) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hq4 : Filter.Tendsto
        (fun n ↦ (A.realCount ((x n : ℝ) / 4) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have hsub := hhalf.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hflat)
      rw [show (1 / 2 : ℝ) * (1 - 0) = 1 / 2 by norm_num] at hsub
      refine hsub.congr' ?_
      have hAh := hhalf (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hA_ev, hAh] with n ha hda
      have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
      have ha2 : (0 : ℝ) < (A.realCount ((x n : ℝ) / 2) : ℝ) :=
        (div_pos_iff_of_pos_right haR).mp hda
      have hle42 : A.realCount ((x n : ℝ) / 4) ≤ A.realCount ((x n : ℝ) / 2) :=
        A.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
      rw [Int.cast_sub]
      simp only [Int.cast_natCast]
      field_simp; ring
    exact tendsto_realCount_div_squeeze hq4 hhalf
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
  intro k
  induction k with
  | zero => simpa using hhalf
  | succ k ih =>
    rcases k with _ | k
    · simpa using hk1
    · set m : ℕ := k + 1
      let c₁ : ℝ := 1 / ((2 ^ m + 1 : ℕ) : ℝ)
      let c₂ : ℝ := 2 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ)
      let c₃ : ℝ := 1 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ)
      have hc₁_pos : 0 < c₁ := by positivity
      have hc₁₂ : c₁ < c₂ := by
        dsimp only [c₁, c₂]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hp : 2 ^ (m + 1) + 1 = 2 * 2 ^ m + 1 := by rw [pow_succ']
        exact_mod_cast (by rw [hp]; omega : 1 * (2 ^ (m + 1) + 1) < 2 * (2 ^ m + 1))
      have hc₂_half : c₂ ≤ 1 / 2 := by
        dsimp only [c₂]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hp : 4 ≤ 2 ^ (m + 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m + 1)
        exact_mod_cast (by omega : 2 * 2 ≤ 1 * (2 ^ (m + 1) + 1))
      have hc₃_le : c₃ ≤ c₁ := by
        dsimp only [c₃, c₁]
        exact one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr (Nat.add_le_add_right
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ m)) 1))
      have hc₂_lim : Filter.Tendsto
          (fun n ↦ (A.realCount (c₂ * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
          Filter.atTop (nhds (1 / 2)) :=
        tendsto_realCount_div_squeeze
          (g := fun n ↦ c₂ * (x n : ℝ)) (h := fun n ↦ (x n : ℝ) / 2)
          (by simpa [c₁, div_eq_mul_inv, mul_comm] using ih) hhalf
          (fun n ↦ mul_le_mul_of_nonneg_right hc₁₂.le (Nat.cast_nonneg _))
          (fun n ↦ (mul_le_mul_of_nonneg_right hc₂_half (Nat.cast_nonneg _)).trans_eq (by ring))
      have hAc₁₂ : Filter.Tendsto
          (fun n ↦ (A.realCount (c₂ * (x n : ℝ)) : ℝ) / (A.realCount (c₁ * (x n : ℝ)) : ℝ))
          Filter.atTop (nhds 1) := by
        have ht := hc₂_lim.div ih (by norm_num)
        rw [div_self (by norm_num)] at ht
        refine ht.congr' ?_
        filter_upwards [hA_ev] with n ha
        have haR : (A.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast (show A.realCount (x n) ≠ 0 by
          have : 1 ≤ A.realCount (x n) := ha; omega)
        have hc1eq : c₁ * (x n : ℝ) = (x n : ℝ) / ((2 ^ m + 1 : ℕ) : ℝ) := by dsimp only [c₁]; ring
        change ((A.realCount (c₂ * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) /
            ((A.realCount ((x n : ℝ) / ((2 ^ m + 1 : ℕ) : ℝ)) : ℝ) /
              (A.realCount (x n) : ℝ)) = _
        rw [hc1eq]; field_simp
      have hp1 := tendsto_prod_div_of_le_half hAB hx_mono hx_pos hlim hc₁_pos.le
        (hc₁₂.le.trans hc₂_half)
      have hp2 := tendsto_prod_div_of_le_half hAB hx_mono hx_pos hlim (by positivity) hc₂_half
      have hsub : Filter.Tendsto
          (fun n ↦ (A.realCount (c₂ * (x n : ℝ)) * B.realCount (c₂ * (x n : ℝ)) : ℝ) /
            (x n : ℝ) -
            ((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
              ((A.realCount (c₁ * (x n : ℝ)) * B.realCount (c₁ * (x n : ℝ)) : ℝ) /
                (x n : ℝ)))
          Filter.atTop (nhds (c₂ - 1 * c₁)) := hp2.sub (hAc₁₂.mul hp1)
      rw [one_mul] at hsub
      have hih := ih (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hsub_ge := hsub (Ici_mem_nhds (by linarith [sub_pos.mpr hc₁₂] :
        (c₂ - c₁) / 2 < c₂ - c₁))
      have hlim_le := hlim (Iic_mem_nhds (by norm_num : (2 : ℝ) < 4))
      have hB_low : ∀ᶠ n in Filter.atTop, (c₂ - c₁) / 8 ≤
          ((B.realCount (c₂ * (x n : ℝ)) - B.realCount (c₃ * (x n : ℝ)) : ℕ) : ℝ) /
            (B.realCount (x n) : ℝ) := by
        filter_upwards [hA_ev, hB_ev, hih, hsub_ge, hlim_le] with n ha hb hda hs hl
        have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
        have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
        have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
        have hc₁A : (0 : ℝ) < (A.realCount (c₁ * (x n : ℝ)) : ℝ) := by
          have := (div_pos_iff_of_pos_right haR).mp hda
          simpa [c₁, one_div, div_eq_mul_inv, mul_comm] using this
        have hB31 : (B.realCount (c₃ * (x n : ℝ)) : ℝ) ≤ B.realCount (c₁ * (x n : ℝ)) := by
          exact_mod_cast B.realCount_mono (by nlinarith)
        have hleB : B.realCount (c₃ * (x n : ℝ)) ≤ B.realCount (c₂ * (x n : ℝ)) :=
          B.realCount_mono (by nlinarith)
        have hleA : (A.realCount (c₂ * (x n : ℝ)) : ℝ) ≤ A.realCount (x n) := by
          exact_mod_cast A.realCount_mono (by nlinarith)
        have hge : (c₂ - c₁) / 2 ≤ ((A.realCount (c₂ * (x n : ℝ)) : ℝ) *
            ((B.realCount (c₂ * (x n : ℝ)) : ℝ) - B.realCount (c₃ * (x n : ℝ)))) / (x n : ℝ) := by
          have hsub_B : (A.realCount (c₂ * (x n : ℝ)) : ℝ) * B.realCount (c₃ * (x n : ℝ)) ≤
              ((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
                (A.realCount (c₁ * (x n : ℝ)) * B.realCount (c₁ * (x n : ℝ))) := by
            rw [← mul_assoc, div_mul_cancel₀ _ hc₁A.ne']
            exact mul_le_mul_of_nonneg_left hB31 (Nat.cast_nonneg _)
          have hs' : (c₂ - c₁) / 2 ≤
              (A.realCount (c₂ * (x n : ℝ)) * B.realCount (c₂ * (x n : ℝ)) : ℝ) / (x n : ℝ) -
                (((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
                  (A.realCount (c₁ * (x n : ℝ)) * B.realCount (c₁ * (x n : ℝ)))) / (x n : ℝ) := by
            linarith [show ((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
                ((A.realCount (c₁ * (x n : ℝ)) * B.realCount (c₁ * (x n : ℝ)) : ℝ) / (x n : ℝ)) =
                (((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
                  (A.realCount (c₁ * (x n : ℝ)) *
                    B.realCount (c₁ * (x n : ℝ)))) / (x n : ℝ) by ring,
              show (c₂ - c₁) / 2 ≤
                (A.realCount (c₂ * (x n : ℝ)) * B.realCount (c₂ * (x n : ℝ)) : ℝ) / (x n : ℝ) -
                  ((A.realCount (c₂ * (x n : ℝ)) : ℝ) / A.realCount (c₁ * (x n : ℝ))) *
                    ((A.realCount (c₁ * (x n : ℝ)) * B.realCount (c₁ * (x n : ℝ)) : ℝ) /
                      (x n : ℝ)) from hs]
          rw [← sub_div] at hs'
          exact hs'.trans (div_le_div_of_nonneg_right (by linarith) hxR.le)
        have hnum : (c₂ - c₁) / 2 ≤ ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) *
            (((B.realCount (c₂ * (x n : ℝ)) - B.realCount (c₃ * (x n : ℝ)) : ℕ) : ℝ) /
              (B.realCount (x n) : ℝ)) := by
          have h1 : ((A.realCount (c₂ * (x n : ℝ)) : ℝ) *
              ((B.realCount (c₂ * (x n : ℝ)) : ℝ) - B.realCount (c₃ * (x n : ℝ)))) / (x n : ℝ) ≤
              ((A.realCount (x n) : ℝ) *
                ((B.realCount (c₂ * (x n : ℝ)) - B.realCount (c₃ * (x n : ℝ)) : ℕ) : ℝ)) /
                (x n : ℝ) := by
            rw [Nat.cast_sub hleB]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hleA (sub_nonneg.mpr (by exact_mod_cast hleB))) hxR.le
          calc (c₂ - c₁) / 2 ≤ _ := hge.trans h1
            _ = _ := by field_simp
        have hAB_pos : 0 < (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) := by positivity
        calc (c₂ - c₁) / 8 = ((c₂ - c₁) / 2) / 4 := by ring
          _ ≤ ((c₂ - c₁) / 2) / ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hAB_pos hl
          _ ≤ _ := (div_le_iff₀' hAB_pos).mpr hnum
      have hstep := tendsto_sub_div_zero_of_prod_le hAB hx_mono hx_pos hlim
        (y := fun n ↦ c₃ * (x n : ℝ)) (u := fun n ↦ c₃ * (x n : ℝ))
        (v := fun n ↦ c₂ * (x n : ℝ))
        (Filter.Eventually.of_forall fun n ↦ by
          have hxnn : (0 : ℝ) ≤ (x n : ℝ) := Nat.cast_nonneg _
          have h3 : 3 * c₃ ≤ 1 := by
            dsimp only [c₃]; rw [mul_one_div, div_le_one (by positivity)]
            have : 4 ≤ 2 ^ (m + 1) := by
              simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m + 1)
            exact_mod_cast (by omega : 3 ≤ 2 ^ (m + 1) + 1)
          have hc23 : c₂ = 2 * c₃ := by dsimp only [c₂, c₃]; ring
          exact ⟨by positivity, le_rfl, by nlinarith, by nlinarith, by nlinarith⟩)
        (by positivity : 0 < (c₂ - c₁) / 8) hB_low
      have hdiff_eq : Filter.Tendsto
          (fun n ↦ (A.realCount (c₃ * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
          Filter.atTop (nhds (1 / 2)) := by
        have ht := hc₂_lim.sub hstep
        rw [sub_zero] at ht
        refine ht.congr' ?_
        filter_upwards [hA_ev] with n _
        have hleA : A.realCount (c₃ * (x n : ℝ)) ≤ A.realCount (c₂ * (x n : ℝ)) :=
          A.realCount_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
        rw [Nat.cast_sub hleA]; ring
      simpa [c₃, one_div, div_eq_mul_inv, mul_comm] using hdiff_eq

private lemma left_lower_tail_of_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {c : ℝ} (hc0 : 0 < c) (hc_half : c ≤ 1 / 2) :
    Filter.Tendsto (fun n ↦ (A.realCount (c * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hkc : ((2 ^ k + 1 : ℕ) : ℝ)⁻¹ ≤ c := by
    have hk_le : (1 : ℝ) / c < (2 ^ k + 1 : ℕ) :=
      hk.trans (by exact_mod_cast Nat.lt_succ_of_le Nat.lt_two_pow_self.le)
    rw [one_div] at hk_le
    exact (inv_le_comm₀ hc0 (by positivity)).mp hk_le.le
  exact tendsto_realCount_div_squeeze
    (g := fun n ↦ c * (x n : ℝ)) (h := fun n ↦ (x n : ℝ) / 2)
    (left_lower_tail_pow_of_quarter_flat hAB hx_mono hx_pos hlim hflat k)
    (tendsto_half_div_left hAB hx_mono hx_pos hlim)
    (fun n ↦ by
      rw [div_eq_mul_inv, mul_comm (x n : ℝ)]
      exact mul_le_mul_of_nonneg_right hkc (Nat.cast_nonneg _))
    (fun n ↦ (mul_le_mul_of_nonneg_right hc_half (Nat.cast_nonneg _)).trans_eq (by ring))

private lemma right_ratio_of_left_flat_point {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {C : ℝ} (_hC0 : 0 < C) (hC1 : C < 1)
    (hAC : Filter.Tendsto (fun n ↦ (A.realCount (C * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)))
    {c : ℝ} (hc0 : 0 < c) (hcC : c ≤ C) :
    Filter.Tendsto (fun n ↦ (B.realCount (c * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ))
      Filter.atTop (nhds c) := by
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hAc : Filter.Tendsto
      (fun n ↦ (A.realCount (c * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    by_cases hch : c ≤ 1 / 2
    · exact left_lower_tail_of_quarter_flat hAB hx_mono hx_pos hlim hflat hc0 hch
    · exact tendsto_realCount_div_squeeze
        (by simpa [div_eq_mul_inv, mul_comm] using tendsto_half_div_left hAB hx_mono hx_pos hlim)
        hAC
        (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
        (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
  have hc1 : c < 1 := hcC.trans_lt hC1
  have hprod : Filter.Tendsto
      (fun n ↦ (A.realCount (c * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (min (ε / 4) (c / 2)) (1 / 2)
    have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    have hδh : δ ≤ 1 / 2 := min_le_right _ _
    have hδc : δ ≤ c := ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
    have hδe : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hAδ := left_lower_tail_of_quarter_flat hAB hx_mono hx_pos hlim hflat hδ0 hδh
    have hdiffA : Filter.Tendsto
        (fun n ↦ ((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
          (A.realCount (x n) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [sub_div] using hAc.sub hAδ
    have hm := tendsto_missingSumCount_div hAB hx_mono hx_pos hlim
    have hinv : Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop)
    have hlim_le := hlim (Iic_mem_nhds (by norm_num : (2 : ℝ) < 3))
    have hdiff_small := hdiffA (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 12))
    have hm_small := hm (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 2))
    have hinv_small := hinv (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4))
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hA_ev, hlim_le, hdiff_small, hm_small, hinv_small] with
      n ha hl hd hmn hin
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hd hmn hin
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hxR.le)] at hmn
    rw [abs_of_nonneg (div_nonneg zero_le_one hxR.le)] at hin
    have hlow : c - ε / 2 <
        (A.realCount (c * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ) := by
      have hge := realCount_mul_ge_sub_missing hAB (X := x n) (y := c * (x n : ℝ))
        (by positivity) (by nlinarith)
      have hge_div := div_le_div_of_nonneg_right hge hxR.le
      rw [sub_div, mul_div_cancel_right₀ _ hxR.ne'] at hge_div
      linarith
    have hpack : (A.realCount (δ * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) ≤
        (δ + c) * (x n : ℝ) + 1 := by
      have hle := hAB.ncard_mul_ncard_le_of_sum_Icc
        (u₁ := 0) (v₁ := ⌊δ * (x n : ℝ)⌋₊) (u₂ := 0) (v₂ := ⌊c * (x n : ℝ)⌋₊)
        (S_A := A ∩ Set.Iic ⌊δ * (x n : ℝ)⌋₊) (S_B := B ∩ Set.Iic ⌊c * (x n : ℝ)⌋₊)
        (fun _ ⟨haA, haI⟩ ↦ ⟨haA, Nat.zero_le _, haI⟩)
        (fun _ ⟨hbB, hbI⟩ ↦ ⟨hbB, Nat.zero_le _, hbI⟩) (Nat.zero_le _) (Nat.zero_le _)
      rw [← Set.natCount_def, ← Set.natCount_def,
        ← A.realCount_eq_natCount_floor (by positivity),
        ← B.realCount_eq_natCount_floor (by positivity)] at hle
      have hreal : (A.realCount (δ * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) ≤
          (⌊δ * (x n : ℝ)⌋₊ : ℝ) + (⌊c * (x n : ℝ)⌋₊ : ℝ) + 1 := by
        have : ((A.realCount (δ * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℕ) : ℝ) ≤
            ((⌊δ * (x n : ℝ)⌋₊ + ⌊c * (x n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at this ⊢; linarith
      have hfl1 : (⌊δ * (x n : ℝ)⌋₊ : ℝ) ≤ δ * (x n : ℝ) := Nat.floor_le (by positivity)
      have hfl2 : (⌊c * (x n : ℝ)⌋₊ : ℝ) ≤ c * (x n : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hsplit : (A.realCount (c * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ) =
        (((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
          (A.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ)) +
        (A.realCount (δ * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ) := by
      field_simp; ring
    have hBx : (A.realCount (x n) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ) ≤ 3 := by
      have hBc : B.realCount (c * (x n : ℝ)) ≤ B.realCount (x n) :=
        B.realCount_mono (by nlinarith)
      have : (A.realCount (x n) * B.realCount (c * (x n : ℝ)) : ℝ) ≤
          A.realCount (x n) * B.realCount (x n) := by exact_mod_cast Nat.mul_le_mul_left _ hBc
      exact (div_le_div_of_nonneg_right this hxR.le).trans hl
    have hterm1 : (((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
        (A.realCount (x n) : ℝ)) *
        ((A.realCount (x n) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ)) < ε / 4 := by
      have h1 : (((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
          (A.realCount (x n) : ℝ)) < ε / 12 := (abs_lt.mp hd).2
      have h0 : 0 ≤ ((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
          (A.realCount (x n) : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (A.realCount_mono (by nlinarith)))) haR.le
      calc (((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
            (A.realCount (x n) : ℝ)) *
            ((A.realCount (x n) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ))
          ≤ (((A.realCount (c * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
              (A.realCount (x n) : ℝ)) * 3 := mul_le_mul_of_nonneg_left hBx h0
        _ < (ε / 12) * 3 := mul_lt_mul_of_pos_right h1 (by norm_num)
        _ = ε / 4 := by ring
    have hterm2 : (A.realCount (δ * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ) <
        c + ε / 2 := by
      have hdiv := div_le_div_of_nonneg_right hpack hxR.le
      have hrhs : ((δ + c) * (x n : ℝ) + 1) / (x n : ℝ) = δ + c + 1 / (x n : ℝ) := by field_simp
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdiv : Filter.Tendsto
      (fun n ↦ ((A.realCount (c * (x n : ℝ)) * B.realCount (c * (x n : ℝ)) : ℝ) / (x n : ℝ)) /
        (((A.realCount (c * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ)) *
          ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))))
      Filter.atTop (nhds (c / ((1 / 2) * 2))) := hprod.div (hAc.mul hlim) (by norm_num)
  rw [show c / ((1 / 2 : ℝ) * 2) = c by norm_num] at hdiv
  refine hdiv.congr' ?_
  have hAc_pos := hAc (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hA_ev, hB_ev, hAc_pos] with n ha hb hdc
  have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
  have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  have ha_c : (0 : ℝ) < (A.realCount (c * (x n : ℝ)) : ℝ) :=
    (div_pos_iff_of_pos_right haR).mp hdc
  field_simp

private lemma upper_tail_step_cov {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {X : ℕ} (hX : 0 < X) {δ c₂' c₁' c₃' : ℝ}
    (hδ0 : 0 < δ) (hc₂_nn : 0 ≤ c₂') (hc₃₁ : c₃' < 1) (hc₁₃ : c₁' < c₃')
    (hgap : c₁' - (c₂' + δ) = δ) (hδ₁ : δ ≤ 1) :
    δ * (X : ℝ) - 1 ≤
      (A.realCount (X : ℝ) : ℝ) *
        ((B.realCount (c₃' * (X : ℝ)) - B.realCount (c₂' * (X : ℝ)) : ℕ) : ℝ) +
      ((A.realCount (c₁' * (X : ℝ)) - A.realCount (δ * (X : ℝ)) : ℕ) : ℝ) *
        (B.realCount (X : ℝ) : ℝ) + (missingSumCount A B X : ℝ) := by
  have hxR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hc₁_lt1 : c₁' < 1 := hc₁₃.trans hc₃₁
  have hc₁_nn : 0 ≤ c₁' := by linarith
  let U : ℕ := ⌊(c₂' + δ) * (X : ℝ)⌋₊
  let V : ℕ := ⌊c₁' * (X : ℝ)⌋₊
  have hV_le : V ≤ 2 * X := by
    have h1 : V ≤ X := Nat.floor_le_of_le (by nlinarith)
    omega
  let SA1 : Set ℕ := {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ δ * (X : ℝ)}
  let SB1 : Set ℕ := {b : ℕ | b ∈ B ∧ c₂' * (X : ℝ) < (b : ℝ) ∧ (b : ℝ) ≤ c₃' * (X : ℝ)}
  let SA2 : Set ℕ := {a : ℕ | a ∈ A ∧ δ * (X : ℝ) < (a : ℝ) ∧ (a : ℝ) ≤ c₁' * (X : ℝ)}
  let SB2 : Set ℕ := {b : ℕ | b ∈ B ∧ (b : ℝ) ≤ (X : ℝ)}
  have hcov := ncard_Icc_le_of_two_sum_covers (SA1 := SA1) (SB1 := SB1) (SA2 := SA2)
    (SB2 := SB2) hAB (u := U + 1) (v := V) hV_le
    ((Set.finite_Iic X).subset fun a h ↦
      Nat.cast_le.mp (h.2.trans (mul_le_of_le_one_left hxR.le hδ₁)))
    ((Set.finite_Iic X).subset fun b h ↦
      Nat.cast_le.mp (h.2.2.trans (mul_le_of_le_one_left hxR.le hc₃₁.le)))
    ((Set.finite_Iic X).subset fun a h ↦
      Nat.cast_le.mp (h.2.2.trans (mul_le_of_le_one_left hxR.le hc₁_lt1.le)))
    ((Set.finite_Iic X).subset fun b h ↦ Nat.cast_le.mp h.2)
    fun m hm a ha b hb _ hbX hab ↦ by
      simp only [Set.mem_Icc] at hm
      have hm_gt : (c₂' + δ) * (X : ℝ) < (a : ℝ) + (b : ℝ) := by
        have := Nat.lt_of_floor_lt (Nat.succ_le_iff.mp hm.1)
        exact_mod_cast (hab ▸ this)
      have hm_le : (a : ℝ) + (b : ℝ) ≤ c₁' * (X : ℝ) := by
        have h1 : ((m : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast hm.2
        have h2 : (V : ℝ) ≤ c₁' * (X : ℝ) := Nat.floor_le (mul_nonneg hc₁_nn hxR.le)
        have h3 : (a : ℝ) + (b : ℝ) = (m : ℝ) := by exact_mod_cast hab
        linarith
      by_cases haδ : (a : ℝ) ≤ δ * (X : ℝ)
      · exact Or.inl ⟨⟨ha, haδ⟩, ⟨hb, by linarith, by nlinarith⟩⟩
      · exact Or.inr ⟨⟨ha, lt_of_not_ge haδ, by linarith [Nat.cast_nonneg (α := ℝ) b]⟩,
          ⟨hb, by exact_mod_cast hbX⟩⟩
  have hIcc_card : (Set.Icc (U + 1) V).ncard = V - U := by
    have hcoe : ((Finset.Icc (U + 1) V : Finset ℕ) : Set ℕ) = Set.Icc (U + 1) V := by
      ext k; simp
    rw [← hcoe, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hSA1 : SA1.ncard ≤ A.realCount (X : ℝ) := by
    rw [Set.realCount_natCast, Set.natCount_def]
    exact Set.ncard_le_ncard (fun a ⟨ha, haδ⟩ ↦
      ⟨ha, Nat.cast_le.mp (haδ.trans (mul_le_of_le_one_left hxR.le hδ₁))⟩)
      ((Set.finite_Iic X).inter_of_right A)
  have hSB1 : SB1.ncard = B.realCount (c₃' * (X : ℝ)) - B.realCount (c₂' * (X : ℝ)) :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc B (by nlinarith)).symm
  have hSA2 : SA2.ncard = A.realCount (c₁' * (X : ℝ)) - A.realCount (δ * (X : ℝ)) :=
    (Set.realCount_sub_realCount_eq_ncard_Ioc A (by nlinarith)).symm
  have hSB2 : SB2.ncard = B.realCount (X : ℝ) := by
    rw [Set.realCount_natCast, Set.natCount_def]
    congr 1; ext b; simp [SB2, Set.mem_Iic, Nat.cast_le]
  rw [hIcc_card, hSB1, hSA2, hSB2] at hcov
  have hnat : V - U ≤ A.realCount (X : ℝ) *
      (B.realCount (c₃' * (X : ℝ)) - B.realCount (c₂' * (X : ℝ))) +
      (A.realCount (c₁' * (X : ℝ)) - A.realCount (δ * (X : ℝ))) * B.realCount (X : ℝ) +
      missingSumCount A B X := by
    have := Nat.mul_le_mul_right
      (B.realCount (c₃' * (X : ℝ)) - B.realCount (c₂' * (X : ℝ))) hSA1
    omega
  have hU_le_V : U ≤ V := Nat.floor_mono (by nlinarith)
  have hUV_ge : δ * (X : ℝ) - 1 ≤ (V - U : ℝ) := by
    have hU_fl : (U : ℝ) ≤ (c₂' + δ) * (X : ℝ) := Nat.floor_le (by positivity)
    have hV_fl : c₁' * (X : ℝ) - 1 < (V : ℝ) := Nat.sub_one_lt_floor _
    have hdiff : c₁' * (X : ℝ) - (c₂' + δ) * (X : ℝ) = δ * (X : ℝ) := by rw [← sub_mul, hgap]
    linarith
  have hreal : ((V - U : ℕ) : ℝ) ≤
      (A.realCount (X : ℝ) : ℝ) *
        ((B.realCount (c₃' * (X : ℝ)) - B.realCount (c₂' * (X : ℝ)) : ℕ) : ℝ) +
      ((A.realCount (c₁' * (X : ℝ)) - A.realCount (δ * (X : ℝ)) : ℕ) : ℝ) *
        (B.realCount (X : ℝ) : ℝ) + (missingSumCount A B X : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hU_le_V] at hreal
  linarith

private lemma left_upper_tail_pow_of_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) :
    ∀ k : ℕ, 1 ≤ k → Filter.Tendsto
      (fun n ↦ (A.realCount ((1 - 1 / ((2 ^ k + 1 : ℕ) : ℝ)) * (x n : ℝ)) : ℝ) /
        (A.realCount (x n) : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  have hhalfA := tendsto_half_div_left hAB hx_mono hx_pos hlim
  have hhalfB := tendsto_half_div_right hAB hx_mono hx_pos hlim
  have hA_ev := (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
  have hB_half : ∀ {c : ℝ}, 0 < c → c ≤ 1 / 2 →
      Filter.Tendsto (fun n ↦ (B.realCount (c * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds c) := fun hc0 hc_half ↦
    right_ratio_of_left_flat_point hAB hx_mono hx_pos hlim hflat (by norm_num) (by norm_num)
      (by simpa [div_eq_mul_inv, mul_comm] using hhalfA) hc0 hc_half
  have hk1 : Filter.Tendsto
      (fun n ↦ (A.realCount ((1 - 1 / ((2 ^ 1 + 1 : ℕ) : ℝ)) * (x n : ℝ)) : ℝ) /
        (A.realCount (x n) : ℝ)) Filter.atTop (nhds (1 / 2)) := by
    have hB_third := hB_half (c := 1 / 3) (by norm_num) (by norm_num)
    have hB_diff := hhalfB.sub hB_third
    rw [show (1 / 2 : ℝ) - 1 / 3 = 1 / 6 by norm_num] at hB_diff
    have hB_low : ∀ᶠ n in Filter.atTop, (1 / 12 : ℝ) ≤
        ((B.realCount ((2 / 3 : ℝ) * (x n : ℝ)) - B.realCount ((1 / 3 : ℝ) * (x n : ℝ)) : ℕ) :
          ℝ) / (B.realCount (x n) : ℝ) := by
      filter_upwards [hB_diff (Ioi_mem_nhds (by norm_num : (1 / 12 : ℝ) < 1 / 6)), hB_ev] with
        n hdn hb
      have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
      have hle12 : B.realCount ((1 / 3 : ℝ) * (x n : ℝ)) ≤ B.realCount ((x n : ℝ) / 2) :=
        B.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
      have hle23 : B.realCount ((x n : ℝ) / 2) ≤ B.realCount ((2 / 3 : ℝ) * (x n : ℝ)) :=
        B.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
      rw [Nat.cast_sub (hle12.trans hle23)]
      have hdn' : 1 / 12 < ((B.realCount ((x n : ℝ) / 2) : ℝ) -
          B.realCount ((1 / 3 : ℝ) * (x n : ℝ))) / (B.realCount (x n) : ℝ) := by
        rw [sub_div]; exact hdn
      have hsub : (B.realCount ((x n : ℝ) / 2) : ℝ) - B.realCount ((1 / 3 : ℝ) * (x n : ℝ)) ≤
          B.realCount ((2 / 3 : ℝ) * (x n : ℝ)) - B.realCount ((1 / 3 : ℝ) * (x n : ℝ)) := by
        linarith [show (B.realCount ((x n : ℝ) / 2) : ℝ) ≤ B.realCount ((2 / 3 : ℝ) * (x n : ℝ))
          from Nat.cast_le.mpr hle23]
      exact hdn'.le.trans (div_le_div_of_nonneg_right hsub hbR.le)
    have hstep := tendsto_sub_div_zero_of_prod_le hAB hx_mono hx_pos hlim
      (y := fun n ↦ (1 / 3 : ℝ) * (x n : ℝ)) (u := fun n ↦ (1 / 3 : ℝ) * (x n : ℝ))
      (v := fun n ↦ (2 / 3 : ℝ) * (x n : ℝ))
      (Filter.Eventually.of_forall fun n ↦ by
        have hxnn : (0 : ℝ) ≤ (x n : ℝ) := Nat.cast_nonneg _
        exact ⟨by positivity, le_rfl, by linarith, by linarith, by linarith⟩)
      (by norm_num : (0 : ℝ) < 1 / 12) hB_low
    have hA_third := left_lower_tail_of_quarter_flat hAB hx_mono hx_pos hlim hflat
      (c := 1 / 3) (by norm_num) (by norm_num)
    have ht := hA_third.add hstep
    rw [add_zero] at ht
    have hgoal : Filter.Tendsto
        (fun n ↦ (A.realCount ((2 / 3 : ℝ) * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      refine ht.congr' ?_
      filter_upwards [hA_ev] with n _
      have hle : A.realCount ((1 / 3 : ℝ) * (x n : ℝ)) ≤
          A.realCount ((2 / 3 : ℝ) * (x n : ℝ)) :=
        A.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x n)])
      rw [Nat.cast_sub hle]; ring
    have h23 : (1 : ℝ) - 1 / ((2 ^ 1 + 1 : ℕ) : ℝ) = 2 / 3 := by norm_num
    rw [h23]; exact hgoal
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hk1
  | succ m hm ih =>
    let c₁' : ℝ := 1 - 1 / ((2 ^ m + 1 : ℕ) : ℝ)
    let c₂' : ℝ := 1 - 2 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ)
    let c₃' : ℝ := 1 - 1 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ)
    let η : ℝ := c₁' - c₂'
    let δ : ℝ := η / 2
    have hpow_ge : 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have hc₂_ge_half : 1 / 2 ≤ c₂' := by
      dsimp only [c₂']
      have : (2 : ℝ) / ((2 ^ (m + 1) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (by rw [pow_succ']; omega : 2 * 2 ≤ 1 * (2 ^ (m + 1) + 1))
      linarith
    have hη_pos : 0 < η := by
      dsimp only [η, c₁', c₂']
      have : (1 : ℝ) / ((2 ^ m + 1 : ℕ) : ℝ) < 2 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast (by rw [pow_succ']; omega : 1 * (2 ^ (m + 1) + 1) < 2 * (2 ^ m + 1))
      linarith
    have hδ_pos : 0 < δ := by positivity
    have hδ_half : δ ≤ 1 / 2 := by
      have hc₁_lt : c₁' < 1 := by
        dsimp only [c₁']; linarith [show (0 : ℝ) < 1 / ((2 ^ m + 1 : ℕ) : ℝ) by positivity]
      dsimp only [δ, η]; linarith
    have hc₁₃ : c₁' < c₃' := by
      dsimp only [c₁', c₃']
      have : (1 : ℝ) / ((2 ^ (m + 1) + 1 : ℕ) : ℝ) < 1 / ((2 ^ m + 1 : ℕ) : ℝ) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        exact_mod_cast (by rw [pow_succ']; omega : 2 ^ m + 1 < 2 ^ (m + 1) + 1)
      linarith
    have hc₃_lt1 : c₃' < 1 := by
      dsimp only [c₃']; linarith [show (0 : ℝ) < 1 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ) by positivity]
    have hAc₂' : Filter.Tendsto
        (fun n ↦ (A.realCount (c₂' * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) :=
      tendsto_realCount_div_squeeze (g := fun n ↦ c₂' * (x n : ℝ))
        (h := fun n ↦ c₁' * (x n : ℝ))
        (by simpa [div_eq_mul_inv, mul_comm] using hhalfA) ih
        (fun n ↦ mul_le_mul_of_nonneg_right hc₂_ge_half (Nat.cast_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hAδ := left_lower_tail_of_quarter_flat hAB hx_mono hx_pos hlim hflat hδ_pos hδ_half
    have hdiffA : Filter.Tendsto
        (fun n ↦ ((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
          (A.realCount (x n) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [c₁', sub_div] using ih.sub hAδ
    have hB_low : ∀ᶠ n in Filter.atTop, δ / 8 ≤
        ((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
          (B.realCount (x n) : ℝ) := by
      have hm_ev := (tendsto_missingSumCount_div hAB hx_mono hx_pos hlim)
        (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 8))
      have hinv := (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop) :
        Filter.Tendsto (fun n ↦ (1 : ℝ) / (x n : ℝ)) Filter.atTop (nhds 0))
        (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 8))
      have hd_ev := hdiffA (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 24))
      have hlim_le := hlim (Iic_mem_nhds (by norm_num : (2 : ℝ) < 3))
      filter_upwards [hA_ev, hB_ev, hm_ev, hinv, hd_ev, hlim_le] with
        n ha hb hmn hin hd hl
      have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
      have haR : (0 : ℝ) < (A.realCount (x n) : ℝ) := by exact_mod_cast ha
      have hbR : (0 : ℝ) < (B.realCount (x n) : ℝ) := by exact_mod_cast hb
      have hl' : (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) ≤ 3 := hl
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hmn hin hd
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hxR.le)] at hmn
      rw [abs_of_nonneg (div_nonneg zero_le_one hxR.le)] at hin
      have hcov := upper_tail_step_cov hAB (hx_pos n) (δ := δ) (c₂' := c₂') (c₁' := c₁')
        (c₃' := c₃') hδ_pos (by linarith) hc₃_lt1 hc₁₃ (by dsimp only [δ, η]; ring)
        (by linarith)
      have hdiv_x := div_le_div_of_nonneg_right hcov hxR.le
      have hleA_c : A.realCount (δ * (x n : ℝ)) ≤ A.realCount (c₁' * (x n : ℝ)) :=
        A.realCount_mono (by nlinarith)
      have hA_term : ((A.realCount (c₁' * (x n : ℝ)) - A.realCount (δ * (x n : ℝ)) : ℕ) : ℝ) *
          (B.realCount (x n) : ℝ) / (x n : ℝ) < δ / 8 := by
        rw [Nat.cast_sub hleA_c]
        have h1 : (((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
            (A.realCount (x n) : ℝ)) < δ / 24 := (abs_lt.mp hd).2
        have hd0 : 0 ≤ ((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
            (A.realCount (x n) : ℝ) :=
          div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hleA_c)) haR.le
        have hmul : (((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
            (A.realCount (x n) : ℝ)) *
            ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) < (δ / 24) * 3 := by
          nlinarith
        have heq : (((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) /
            (A.realCount (x n) : ℝ)) *
            ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) =
            (((A.realCount (c₁' * (x n : ℝ)) : ℝ) - A.realCount (δ * (x n : ℝ))) *
              (B.realCount (x n) : ℝ)) / (x n : ℝ) := by field_simp
        linarith
      have hB_prod : 3 *
          (((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
            (B.realCount (x n) : ℝ)) ≥ 3 * (δ / 8) := by
        have h1 : δ - 1 / (x n : ℝ) ≤
            (A.realCount (x n) : ℝ) *
              ((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
              (x n : ℝ) +
            ((A.realCount (c₁' * (x n : ℝ)) - A.realCount (δ * (x n : ℝ)) : ℕ) : ℝ) *
              (B.realCount (x n) : ℝ) / (x n : ℝ) +
            (missingSumCount A B (x n) : ℝ) / (x n : ℝ) := by
          calc δ - 1 / (x n : ℝ) = (δ * (x n : ℝ) - 1) / (x n : ℝ) := by field_simp
            _ ≤ _ := hdiv_x.trans_eq (by ring)
        have hrhs : (A.realCount (x n) : ℝ) *
            ((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
            (x n : ℝ) =
            ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) *
              (((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
                (B.realCount (x n) : ℝ)) := by field_simp
        have h2 : 5 / 8 * δ ≤ ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) *
            (((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
              (B.realCount (x n) : ℝ)) := by linarith
        have h3 : ((A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ)) *
            (((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
              (B.realCount (x n) : ℝ)) ≤
            3 * (((B.realCount (c₃' * (x n : ℝ)) - B.realCount (c₂' * (x n : ℝ)) : ℕ) : ℝ) /
              (B.realCount (x n) : ℝ)) :=
          mul_le_mul_of_nonneg_right hl' (by positivity)
        linarith
      linarith
    have hstep := tendsto_sub_div_zero_of_prod_le hAB hx_mono hx_pos hlim
      (y := fun n ↦ (1 - c₃') * (x n : ℝ)) (u := fun n ↦ c₂' * (x n : ℝ))
      (v := fun n ↦ c₃' * (x n : ℝ))
      (Filter.Eventually.of_forall fun n ↦ by
        have hxnn : (0 : ℝ) ≤ (x n : ℝ) := Nat.cast_nonneg _
        have h1c3 : 1 - c₃' = 1 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ) := by dsimp only [c₃']; ring
        have hc32 : c₃' - c₂' = 1 - c₃' := by dsimp only [c₂', c₃']; ring
        have h3_le : 1 - c₃' ≤ c₂' := by
          have hp : 4 ≤ 2 ^ (m + 1) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m + 1)
          have h3 : (3 : ℝ) ≤ ((2 ^ (m + 1) + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 3 ≤ 2 ^ (m + 1) + 1)
          have h3d : 3 * (1 / ((2 ^ (m + 1) + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]; exact h3
          dsimp only [c₂', c₃']; linarith
        exact ⟨by positivity, by nlinarith, by nlinarith, by linarith, by nlinarith⟩)
      (by positivity : 0 < δ / 8) hB_low
    have ht := hAc₂'.add hstep
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards with n
    have hle : A.realCount (c₂' * (x n : ℝ)) ≤ A.realCount (c₃' * (x n : ℝ)) :=
      A.realCount_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
    rw [Nat.cast_sub hle]; ring

private lemma tendsto_right_realCount_div_of_left_quarter_flat {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Filter.Tendsto (fun n ↦ (B.realCount (c * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ))
      Filter.atTop (nhds c) := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hB_top := tendsto_realCount_right_atTop_real hAB hx_mono hx_pos hlim
    have h0 : Filter.Tendsto (fun n ↦ (B.realCount 0 : ℝ) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hB_top
    simpa using h0
  · rcases eq_or_lt_of_le hc1 with rfl | hc_lt1
    · have hB_ev := (tendsto_realCount_right_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hB_ev] with n hb
      have hb1 : 1 ≤ B.realCount (x n) := hb
      have hbR : (B.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast (by omega : B.realCount (x n) ≠ 0)
      rw [one_mul]
      simp only [Set.realCount_natCast] at hbR ⊢
      exact (div_self hbR).symm
    · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - c))
      let m : ℕ := max k 1
      have hm1 : 1 ≤ m := le_max_right k 1
      have hk_le : 1 / (1 - c) < ((2 ^ m + 1 : ℕ) : ℝ) := by
        have : k < 2 ^ m + 1 := Nat.lt_succ_of_le (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left k 1)))
        exact hk.trans (by exact_mod_cast this)
      let C : ℝ := 1 - 1 / ((2 ^ m + 1 : ℕ) : ℝ)
      have hC0 : 0 < C := by
        dsimp only [C]
        have : (3 : ℝ) ≤ ((2 ^ m + 1 : ℕ) : ℝ) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm1
          exact_mod_cast (by omega : 3 ≤ 2 ^ m + 1)
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hC1 : C < 1 := by
        dsimp only [C]; linarith [show (0 : ℝ) < 1 / ((2 ^ m + 1 : ℕ) : ℝ) by positivity]
      have hcC : c ≤ C := by
        have hc1_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
        rw [one_div] at hk_le
        have hle := (inv_lt_comm₀ hc1_pos (by positivity)).mp hk_le
        dsimp only [C]; rw [one_div]; linarith
      exact right_ratio_of_left_flat_point hAB hx_mono hx_pos hlim hflat hC0 hC1
        (left_upper_tail_pow_of_quarter_flat hAB hx_mono hx_pos hlim hflat m hm1) hc_pos hcC

/-- Uniform linear convergence `B(r) / B(x n) - r / x n → 0` on `[0, x n]` under
`IsQuarterFlat A x`. -/
theorem tendsto_right_realCount_div_uniform_of_left_quarter_flat {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ r : ℝ, 0 ≤ r → r ≤ (x n : ℝ) →
      |(B.realCount r : ℝ) / (B.realCount (x n) : ℝ) - r / (x n : ℝ)| < ε := by
  intro ε hε
  let K : ℕ := ⌈2 / ε⌉₊ + 1
  have hK0 : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_eps : 2 / (K : ℝ) < ε := by
    have h1 : 2 / ε < (K : ℝ) := by
      have hc : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hK_eq : (K : ℝ) = (⌈2 / ε⌉₊ : ℝ) + 1 := by push_cast [K]; rfl
      linarith
    exact (div_lt_iff₀ hK0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp h1)
  have hgrid : ∀ᶠ n in Filter.atTop, ∀ i ∈ Finset.range (K + 1),
      |(B.realCount (((i : ℝ) / (K : ℝ)) * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) -
        (i : ℝ) / (K : ℝ)| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hiK : (i : ℝ) / (K : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hK0.le
    exact (tendsto_right_realCount_div_of_left_quarter_flat hAB hx_mono hx_pos hlim hflat
      (by positivity) hiK) (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  filter_upwards [hgrid] with n hn r hr0 hrX
  have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  let t : ℝ := r / (x n : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hr0 hxR.le
  have ht1 : t ≤ 1 := (div_le_one hxR).mpr hrX
  let i : ℕ := min ⌊t * (K : ℝ)⌋₊ (K - 1)
  have hi_lt : i < K := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)
  have hi_mem : i ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hi1_mem : i + 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hlo_t : (i : ℝ) / (K : ℝ) ≤ t := by
    rw [div_le_iff₀ hK0]
    exact (show (i : ℝ) ≤ ⌊t * (K : ℝ)⌋₊ from by exact_mod_cast min_le_left _ _).trans
      (Nat.floor_le (by positivity))
  have hhi_t : t ≤ ((i + 1 : ℕ) : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK0]
    dsimp only [i]
    by_cases hfl : ⌊t * (K : ℝ)⌋₊ ≤ K - 1
    · rw [min_eq_left hfl]
      exact (Nat.lt_floor_add_one (t * (K : ℝ))).le.trans_eq (by push_cast; ring)
    · rw [min_eq_right (Nat.le_of_not_ge hfl), show K - 1 + 1 = K by omega]
      exact mul_le_of_le_one_left hK0.le ht1
  have hlo_r : ((i : ℝ) / (K : ℝ)) * (x n : ℝ) ≤ r := by
    simpa [t, div_mul_cancel₀ _ hxR.ne'] using mul_le_mul_of_nonneg_right hlo_t hxR.le
  have hhi_r : r ≤ (((i + 1 : ℕ) : ℝ) / (K : ℝ)) * (x n : ℝ) := by
    simpa [t, div_mul_cancel₀ _ hxR.ne'] using mul_le_mul_of_nonneg_right hhi_t hxR.le
  have hB_lo : (B.realCount (((i : ℝ) / (K : ℝ)) * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) ≤
      (B.realCount r : ℝ) / (B.realCount (x n) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (B.realCount_mono hlo_r)) (Nat.cast_nonneg _)
  have hB_hi : (B.realCount r : ℝ) / (B.realCount (x n) : ℝ) ≤
      (B.realCount ((((i + 1 : ℕ) : ℝ) / (K : ℝ)) * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (B.realCount_mono hhi_r)) (Nat.cast_nonneg _)
  have hgi : |(B.realCount (((i : ℝ) / (K : ℝ)) * (x n : ℝ)) : ℝ) / (B.realCount (x n) : ℝ) -
      (i : ℝ) / (K : ℝ)| < ε / 4 := by
    simpa only [Real.dist_eq] using hn i hi_mem
  have hgi1 : |(B.realCount ((((i + 1 : ℕ) : ℝ) / (K : ℝ)) * (x n : ℝ)) : ℝ) /
      (B.realCount (x n) : ℝ) - ((i + 1 : ℕ) : ℝ) / (K : ℝ)| < ε / 4 := by
    simpa only [Real.dist_eq] using hn (i + 1) hi1_mem
  have hgi' := abs_lt.mp hgi
  have hgi1' := abs_lt.mp hgi1
  have hstep : (((i + 1 : ℕ) : ℝ) / (K : ℝ)) - (i : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
    push_cast; ring
  have hK_eps' : 1 / (K : ℝ) < ε / 2 := by
    linarith [show 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) by ring]
  dsimp only [t] at hlo_t hhi_t
  push_cast at hhi_t hB_hi hgi1' hstep
  rw [abs_lt]
  constructor <;> linarith

private def diagIndex (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ N k ≤ n).sup id

private lemma diagIndex_le {N : ℕ → ℕ} {n : ℕ} (hn0 : N 0 ≤ n) :
    N (diagIndex N n) ≤ n := by
  let S := (Finset.range (n + 1)).filter fun k ↦ N k ≤ n
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hn0⟩⟩
  obtain ⟨m, hm, hsup⟩ := S.exists_mem_eq_sup hne id
  change diagIndex N n = m at hsup; rw [hsup]; exact (Finset.mem_filter.mp hm).2

private lemma diagIndex_tendsto {N : ℕ → ℕ} (hN_mono : StrictMono N) :
    Filter.Tendsto (diagIndex N) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro K; refine ⟨N K, fun n hn ↦ ?_⟩
  have hKN : K ≤ N K := hN_mono.id_le K
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩)

/-- **Proposition 2 (left quarter-flat case)**: if `A, B ⊆ ℕ` have disjoint differences,
`A(x n) * B(x n) / x n → 2`, and `IsQuarterFlat A x`, then there exist `y, z : ℕ → ℝ` with
`0 < y n < z n < x n`, `z n = x n - y n` eventually, `y n → ∞`, `y n / x n → 0`, such that `A`
splits evenly (`1 / 2`) into `[0, y n]` and `(z n, x n]` with `o(A(x n))` points in `(y n, z n]`,
while `B(r) / B(x n) - r / x n → 0` uniformly on `(y n, z n)`. -/
theorem proposition2_of_left_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat A x) :
    ∃ y z : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, 0 < y n ∧ y n < z n ∧ z n < (x n : ℝ) ∧ z n = (x n : ℝ) - y n) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ y n / (x n : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (y n) : ℝ) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto
        (fun n ↦ ((A.realCount (z n) : ℝ) - (A.realCount (y n) : ℝ)) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n ↦ ((A.realCount (x n) : ℝ) - (A.realCount (z n) : ℝ)) / (A.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ r : ℝ, y n < r → r < z n →
        |(B.realCount r : ℝ) / (B.realCount (x n) : ℝ) - r / (x n : ℝ)| < ε) := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k + 4 : ℕ) : ℝ)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ_lt : ∀ k, δ k < 1 / 2 := fun k ↦ by
    dsimp only [δ]; rw [one_div_lt (by positivity) (by norm_num)]; norm_num; linarith
  have hspec : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      ((k + 1 : ℕ) : ℝ) ≤ δ k * (x n : ℝ) ∧ 0 < A.realCount (x n) ∧
      |(A.realCount (δ k * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k ∧
      |(A.realCount ((1 - δ k) * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k := by
    intro k
    have h1 : ∀ᶠ n in Filter.atTop, ((k + 1 : ℕ) : ℝ) ≤ δ k * (x n : ℝ) :=
      ((tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop).const_mul_atTop
        (hδ_pos k)).eventually (Filter.Ici_mem_atTop _)
    have h2 : ∀ᶠ n in Filter.atTop, 0 < A.realCount (x n) :=
      (tendsto_realCount_left_atTop hAB hx_mono hx_pos hlim) (Filter.Ici_mem_atTop 1)
    have h3 : ∀ᶠ n in Filter.atTop,
        |(A.realCount (δ k * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k := by
      have ht := left_lower_tail_of_quarter_flat hAB hx_mono hx_pos hlim hflat (hδ_pos k)
        (hδ_lt k).le
      simpa [Real.dist_eq] using ht (Metric.ball_mem_nhds (1 / 2) (hδ_pos k))
    have h4 : ∀ᶠ n in Filter.atTop,
        |(A.realCount ((1 - δ k) * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k := by
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ k)
      let M' : ℕ := max m 1
      have hup := left_upper_tail_pow_of_quarter_flat hAB hx_mono hx_pos hlim hflat M'
        (le_max_right m 1)
      have hhalfA := tendsto_half_div_left hAB hx_mono hx_pos hlim
      have hle_M : 1 - δ k ≤ 1 - 1 / ((2 ^ M' + 1 : ℕ) : ℝ) := by
        have hm' : 1 / δ k < ((2 ^ M' + 1 : ℕ) : ℝ) := hm.trans (by
          exact_mod_cast Nat.lt_succ_of_le (Nat.lt_two_pow_self.le.trans
            (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left m 1))))
        rw [one_div] at hm'
        have hlt := (inv_lt_comm₀ (hδ_pos k) (by positivity)).mp hm'
        rw [one_div]; linarith
      have hlim_c := tendsto_realCount_div_squeeze
        (g := fun n ↦ (1 - δ k) * (x n : ℝ))
        (by simpa [div_eq_mul_inv, mul_comm] using hhalfA) hup
        (fun n ↦ by nlinarith [hδ_lt k, Nat.cast_nonneg (α := ℝ) (x n)])
        (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) (x n)])
      simpa [Real.dist_eq] using hlim_c (Metric.ball_mem_nhds (1 / 2) (hδ_pos k))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
    exact ⟨N, fun n hn ↦ hN n hn⟩
  let M_of : ℕ → ℕ := fun k ↦ by classical exact Nat.find (hspec k)
  have hM_spec : ∀ k n, M_of k ≤ n →
      ((k + 1 : ℕ) : ℝ) ≤ δ k * (x n : ℝ) ∧ 0 < A.realCount (x n) ∧
      |(A.realCount (δ k * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k ∧
      |(A.realCount ((1 - δ k) * (x n : ℝ)) : ℝ) / (A.realCount (x n) : ℝ) - 1 / 2| < δ k := by
    intro k n hn; classical exact Nat.find_spec (hspec k) n hn
  let N : ℕ → ℕ := Nat.rec (M_of 0) fun k prev ↦ max (prev + 1) (M_of (k + 1))
  have hN_mono : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, M_of k ≤ N k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  let kAt : ℕ → ℕ := diagIndex N
  have hkAt_le : ∀ n, N 0 ≤ n → N (kAt n) ≤ n := fun _ hn0 ↦ diagIndex_le hn0
  have hkAt_top : Filter.Tendsto kAt Filter.atTop Filter.atTop := diagIndex_tendsto hN_mono
  let y : ℕ → ℝ := fun n ↦ δ (kAt n) * (x n : ℝ)
  let z : ℕ → ℝ := fun n ↦ (x n : ℝ) - y n
  have hδ_top : Filter.Tendsto (fun n ↦ δ (kAt n)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 4)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (ht.comp hkAt_top).congr fun n ↦ by dsimp only [δ]; push_cast; rfl
  have hy_lim : Filter.Tendsto (fun n ↦ (A.realCount (y n) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hδ_top ε hε
    refine ⟨max (N 0) M1, fun n hn ↦ ?_⟩
    have hsp := (hM_spec (kAt n) n ((hN_ge _).trans (hkAt_le n ((le_max_left _ _).trans hn)))).2.2.1
    have hδ_lt_ε : δ (kAt n) < ε := by
      simpa [Real.dist_eq, abs_of_pos (hδ_pos (kAt n))] using hM1 n ((le_max_right _ _).trans hn)
    simpa [Real.dist_eq, y] using hsp.trans hδ_lt_ε
  have hz_lim : Filter.Tendsto (fun n ↦ (A.realCount (z n) : ℝ) / (A.realCount (x n) : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hδ_top ε hε
    refine ⟨max (N 0) M1, fun n hn ↦ ?_⟩
    have hsp := (hM_spec (kAt n) n ((hN_ge _).trans (hkAt_le n ((le_max_left _ _).trans hn)))).2.2.2
    have hδ_lt_ε : δ (kAt n) < ε := by
      simpa [Real.dist_eq, abs_of_pos (hδ_pos (kAt n))] using hM1 n ((le_max_right _ _).trans hn)
    have hzeq : z n = (1 - δ (kAt n)) * (x n : ℝ) := by dsimp only [z, y]; ring
    simpa [Real.dist_eq, hzeq] using hsp.trans hδ_lt_ε
  refine ⟨y, z, ?_, ?_, ?_, hy_lim, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (N 0)] with n _
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have hy_pos : 0 < y n := mul_pos (hδ_pos _) hxR
    have hy_lt_half : y n < (x n : ℝ) / 2 := by nlinarith [hδ_lt (kAt n)]
    exact ⟨hy_pos, by dsimp only [z]; linarith, by dsimp only [z]; linarith, rfl⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro B; obtain ⟨K, hK⟩ := exists_nat_ge B
    have hev : ∀ᶠ n in Filter.atTop, B ≤ y n := by
      filter_upwards [Filter.eventually_ge_atTop (N 0), hkAt_top (Filter.Ici_mem_atTop K)] with
        n hn0 hkK
      have hsp := (hM_spec (kAt n) n ((hN_ge _).trans (hkAt_le n hn0))).1
      have hkK' : K ≤ kAt n := hkK
      have hBK : B ≤ ((kAt n + 1 : ℕ) : ℝ) :=
        hK.trans (by exact_mod_cast (by omega : K ≤ kAt n + 1))
      exact hBK.trans hsp
    exact Filter.eventually_atTop.mp hev
  · refine hδ_top.congr' ?_
    filter_upwards with n
    have hxR : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
    dsimp only [y]; field_simp
  · have hsub := hz_lim.sub hy_lim
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by ring
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz_lim
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (N 0)] with n hn0
    have ha := (hM_spec (kAt n) n ((hN_ge _).trans (hkAt_le n hn0))).2.1
    have haR : (A.realCount (x n) : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  · intro ε hε
    filter_upwards [tendsto_right_realCount_div_uniform_of_left_quarter_flat
        hAB hx_mono hx_pos hlim hflat ε hε,
      Filter.eventually_ge_atTop (N 0)] with n huni _ r hyr hrz
    have hxR : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
    have hy0 : 0 ≤ y n := mul_nonneg (hδ_pos _).le hxR.le
    have hzX : z n ≤ (x n : ℝ) := by dsimp only [z]; linarith
    exact huni r (hy0.trans hyr.le) (hrz.le.trans hzX)

/-- **Proposition 2 (right quarter-flat case)**: symmetric structural decomposition when
`IsQuarterFlat B x`. -/
theorem proposition2_of_right_quarter_flat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (hflat : IsQuarterFlat B x) :
    ∃ y z : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, 0 < y n ∧ y n < z n ∧ z n < (x n : ℝ) ∧ z n = (x n : ℝ) - y n) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ y n / (x n : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (B.realCount (y n) : ℝ) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto
        (fun n ↦ ((B.realCount (z n) : ℝ) - (B.realCount (y n) : ℝ)) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n ↦ ((B.realCount (x n) : ℝ) - (B.realCount (z n) : ℝ)) / (B.realCount (x n) : ℝ))
        Filter.atTop (nhds (1 / 2)) ∧
      (∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ r : ℝ, y n < r → r < z n →
        |(A.realCount r : ℝ) / (A.realCount (x n) : ℝ) - r / (x n : ℝ)| < ε) :=
  proposition2_of_left_quarter_flat hAB.symm hx_mono hx_pos (by simpa [mul_comm] using hlim) hflat

/-- **Subsequence-repaired Proposition 2**: for any strictly increasing `φ : ℕ → ℕ`, there exists
a strictly increasing `ψ : ℕ → ℕ` such that either `A` or `B` is quarter-flat along `x ∘ φ ∘ ψ`
(and hence the corresponding structural decomposition holds along `x ∘ φ ∘ ψ`). -/
theorem exists_subseq_proposition2 {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (IsQuarterFlat A (x ∘ φ ∘ ψ) ∨ IsQuarterFlat B (x ∘ φ ∘ ψ)) := by
  let x' : ℕ → ℕ := x ∘ φ
  have hx'_mono : StrictMono x' := hx_mono.comp hφ
  have hx'_pos : ∀ n, 0 < x' n := fun n ↦ hx_pos (φ n)
  have hlim' : Filter.Tendsto
      (fun n ↦ (A.realCount (x' n) * B.realCount (x' n) : ℝ) / (x' n : ℝ))
      Filter.atTop (nhds 2) := hlim.comp hφ.tendsto_atTop
  by_cases hA : IsQuarterFlat A x'
  · exact ⟨id, strictMono_id, Or.inl hA⟩
  · let u : ℕ → ℝ := fun n ↦
      (((A.realCount ((x' n : ℝ) / 2) - A.realCount ((x' n : ℝ) / 4) : ℤ) : ℝ) /
        (A.realCount ((x' n : ℝ) / 2) : ℝ))
    let v : ℕ → ℝ := fun n ↦
      (((B.realCount ((x' n : ℝ) / 2) - B.realCount ((x' n : ℝ) / 4) : ℤ) : ℝ) /
        (B.realCount ((x' n : ℝ) / 2) : ℝ))
    have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ by
      have hle : A.realCount ((x' n : ℝ) / 4) ≤ A.realCount ((x' n : ℝ) / 2) :=
        A.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x' n)])
      have hnum : (0 : ℝ) ≤
          ((A.realCount ((x' n : ℝ) / 2) - A.realCount ((x' n : ℝ) / 4) : ℤ) : ℝ) := by
        rw [Int.cast_sub]; exact sub_nonneg.mpr (by exact_mod_cast hle)
      exact div_nonneg hnum (Nat.cast_nonneg _)
    have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ by
      have hle : B.realCount ((x' n : ℝ) / 4) ≤ B.realCount ((x' n : ℝ) / 2) :=
        B.realCount_mono (by linarith [Nat.cast_nonneg (α := ℝ) (x' n)])
      have hnum : (0 : ℝ) ≤
          ((B.realCount ((x' n : ℝ) / 2) - B.realCount ((x' n : ℝ) / 4) : ℤ) : ℝ) := by
        rw [Int.cast_sub]; exact sub_nonneg.mpr (by exact_mod_cast hle)
      exact div_nonneg hnum (Nat.cast_nonneg _)
    have hnot : ∃ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ε ≤ u n := by
      rw [isQuarterFlat_def, Metric.tendsto_atTop] at hA
      push Not at hA
      obtain ⟨ε, hε, hfreq⟩ := hA
      refine ⟨ε, hε, fun N ↦ ?_⟩
      obtain ⟨n, hn, hle⟩ := hfreq N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn n)] at hle
      exact ⟨n, hn, hle⟩
    obtain ⟨ε, hε, hfreq⟩ := hnot
    let step : ℕ → ℕ := fun N ↦ Nat.find (hfreq N)
    have hstep : ∀ N, N ≤ step N ∧ ε ≤ u (step N) := fun N ↦ Nat.find_spec (hfreq N)
    let ψ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep (ψ k + 1)).1
    have huψ : ∀ k, ε ≤ u (ψ k) := fun k ↦ by
      cases k with | zero => exact (hstep 0).2 | succ k => exact (hstep (ψ k + 1)).2
    have huv_lim : Filter.Tendsto (fun k ↦ u (ψ k) * v (ψ k)) Filter.atTop (nhds 0) :=
      (tendsto_quarter_prod_zero hAB hx'_mono hx'_pos hlim').comp hψ.tendsto_atTop
    have hv_lim : Filter.Tendsto (fun k ↦ v (ψ k)) Filter.atTop (nhds 0) := by
      have hhi : Filter.Tendsto (fun k ↦ (u (ψ k) * v (ψ k)) / ε) Filter.atTop (nhds 0) := by
        simpa using huv_lim.div_const ε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun k ↦ hv_nn (ψ k)) (fun k ↦ ?_)
      rw [le_div_iff₀ hε]
      calc v (ψ k) * ε = ε * v (ψ k) := mul_comm _ _
        _ ≤ u (ψ k) * v (ψ k) := mul_le_mul_of_nonneg_right (huψ k) (hv_nn (ψ k))
    exact ⟨ψ, hψ, Or.inr hv_lim⟩

/-- Combined subsequence-repaired **Proposition 2**: for any disjoint difference sets `A, B ⊆ ℕ`
with `A(x n) * B(x n) / x n → 2` along a strictly increasing positive sequence `x`, there exists
a strictly increasing subsequence `φ : ℕ → ℕ` together with `y, z : ℕ → ℝ` (`y k < z k < x (φ k)`,
`y k → ∞`, `y k = o(x (φ k))`, `z k = x (φ k) - y k`) satisfying either (i) or (ii) along `x ∘ φ`
(with the stronger `o(A(x (φ k)))` / `o(B(x (φ k)))` middle bound). -/
theorem proposition2_subseq {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    ∃ (φ : ℕ → ℕ) (y z : ℕ → ℝ), StrictMono φ ∧
      (∀ᶠ k in Filter.atTop,
        0 < y k ∧ y k < z k ∧ z k < (x (φ k) : ℝ) ∧ z k = (x (φ k) : ℝ) - y k) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ y k / (x (φ k) : ℝ)) Filter.atTop (nhds 0) ∧
      ((Filter.Tendsto
          (fun k ↦ (A.realCount (y k) : ℝ) / (A.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds (1 / 2)) ∧
        Filter.Tendsto
          (fun k ↦ ((A.realCount (z k) : ℝ) - (A.realCount (y k) : ℝ)) /
            (A.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun k ↦ ((A.realCount (x (φ k)) : ℝ) - (A.realCount (z k) : ℝ)) /
            (A.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds (1 / 2)) ∧
        (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ r : ℝ, y k < r → r < z k →
          |(B.realCount r : ℝ) / (B.realCount (x (φ k)) : ℝ) - r / (x (φ k) : ℝ)| < ε)) ∨
       (Filter.Tendsto
          (fun k ↦ (B.realCount (y k) : ℝ) / (B.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds (1 / 2)) ∧
        Filter.Tendsto
          (fun k ↦ ((B.realCount (z k) : ℝ) - (B.realCount (y k) : ℝ)) /
            (B.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun k ↦ ((B.realCount (x (φ k)) : ℝ) - (B.realCount (z k) : ℝ)) /
            (B.realCount (x (φ k)) : ℝ))
          Filter.atTop (nhds (1 / 2)) ∧
        (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ r : ℝ, y k < r → r < z k →
          |(A.realCount r : ℝ) / (A.realCount (x (φ k)) : ℝ) - r / (x (φ k) : ℝ)| < ε))) := by
  obtain ⟨φ, hφ, hflat⟩ := exists_subseq_proposition2 hAB hx_mono hx_pos hlim id strictMono_id
  have hxφ_mono : StrictMono (x ∘ φ) := hx_mono.comp hφ
  have hxφ_pos : ∀ k, 0 < (x ∘ φ) k := fun k ↦ hx_pos (φ k)
  have hlimφ : Filter.Tendsto
      (fun k ↦ (A.realCount ((x ∘ φ) k) * B.realCount ((x ∘ φ) k) : ℝ) / ((x ∘ φ) k : ℝ))
      Filter.atTop (nhds 2) := hlim.comp hφ.tendsto_atTop
  rcases hflat with hA | hB
  · obtain ⟨y, z, hyz, hy_top, hy_o, hyA, hzyA, hzxA, hBuni⟩ :=
      proposition2_of_left_quarter_flat hAB hxφ_mono hxφ_pos hlimφ hA
    exact ⟨φ, y, z, hφ, hyz, hy_top, hy_o, Or.inl ⟨hyA, hzyA, hzxA, hBuni⟩⟩
  · obtain ⟨y, z, hyz, hy_top, hy_o, hyB, hzyB, hzxB, hAuni⟩ :=
      proposition2_of_right_quarter_flat hAB hxφ_mono hxφ_pos hlimφ hB
    exact ⟨φ, y, z, hφ, hyz, hy_top, hy_o, Or.inr ⟨hyB, hzyB, hzxB, hAuni⟩⟩

end Proposition2

end Papers.arxiv_2208_11357
